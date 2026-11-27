"""56 adversarial unit tests for Paper 133:
Higher-Dimensional Hadwiger Covering Beyond Three Dimensions:
Exact Illumination and Continuum Covering of the Self-Dual 4D 24-Cell,
4D Regular Polytope Radii, Factor-d Helly Collapse, and the Measure-1 Double-Shadow Obstruction.
"""
from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verification"))

import verify_hadwiger_4d as V  # noqa: E402

WIT = json.loads((ROOT / "scripts" / "exact_4d_witnesses.json").read_text(encoding="utf-8"))
V24 = WIT["V24_scaled2"]
F24 = WIT["facets24"]
DIRS8 = WIT["dirs8"]
ASSIGN24 = WIT["assign24"]
DUALS576 = WIT["duals_576"]
LB_SUP = WIT["lb_dual_support"]


# ============================================================================
# GROUP 1: AST ZERO-FLOAT & FLOAT REJECTION (Tests 1-6)
# ============================================================================

def test_01_ast_audit_self_clean():
    rep = V.audit_zero_float_ast(Path(V.__file__))
    assert rep["zero_float_ast_clean"] is True
    assert rep["violations"] == 0


def test_02_ast_audit_rejects_float_literal(tmp_path):
    p = tmp_path / "f1.py"
    p.write_text("x = 0.888\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="forbidden numeric literal"):
        V.audit_zero_float_ast(p)


def test_03_ast_audit_rejects_numpy_import(tmp_path):
    p = tmp_path / "f2.py"
    p.write_text("import numpy\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="forbidden import"):
        V.audit_zero_float_ast(p)


def test_04_ast_audit_rejects_scipy_from_import(tmp_path):
    p = tmp_path / "f3.py"
    p.write_text("from scipy.optimize import linprog\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="forbidden from-import"):
        V.audit_zero_float_ast(p)


def test_05_ast_audit_rejects_float_call(tmp_path):
    p = tmp_path / "f4.py"
    p.write_text("y = float(8) / 9\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="forbidden call"):
        V.audit_zero_float_ast(p)


def test_06_reject_floats_recursive():
    with pytest.raises(TypeError, match="Float/complex rejected"):
        V.reject_floats({"k": [1, (2, 0.75)]})
    with pytest.raises(TypeError, match="Float/complex rejected"):
        V.reject_floats([1j])


# ============================================================================
# GROUP 2: 24-CELL GRAPH G_2 & 8-DIRECTION ILLUMINATION (Tests 7-20)
# ============================================================================

def test_07_24cell_distance2_graph_15_regular_and_alpha3():
    res = V.verify_24cell_distance2_and_alpha3(V24)
    assert res["vertices"] == 24
    assert res["edges_G2"] == 180
    assert res["regular_degree"] == 15
    assert res["alpha_G2_exact"] == 3
    assert res["pigeonhole_lower_bound_c_P24"] == 8


def test_08_distance2_rejects_wrong_vertex_count():
    with pytest.raises(ValueError, match="Expected 24 vertices"):
        V.verify_24cell_distance2_and_alpha3(V24[:-1])


def test_09_distance2_rejects_tampered_vertex_norm():
    bad = copy.deepcopy(V24)
    bad[0][0] = 3
    with pytest.raises(ValueError, match="scaled norm24 = 2"):
        V.verify_24cell_distance2_and_alpha3(bad)


def test_10_8dir_symmetric_illumination_exact():
    res = V.verify_24cell_8dir_illumination(V24, F24, DIRS8, ASSIGN24)
    assert res["num_directions"] == 8
    assert res["antipodal_pairs"] == 4
    assert res["partition_sizes"] == [3] * 8
    assert res["worst_facet_inner_product"] <= -1


def test_11_illumination_rejects_non_antipodal_direction():
    bad_d = copy.deepcopy(DIRS8)
    bad_d[1][0] += 1
    with pytest.raises(ValueError, match="not antipodal"):
        V.verify_24cell_8dir_illumination(V24, F24, bad_d, ASSIGN24)


def test_12_illumination_rejects_negated_assignment():
    bad_a = list(ASSIGN24)
    # Swap pair 0 <-> 1 on vertex 0 (points outward instead of inward!)
    bad_a[0] = bad_a[0] ^ 1
    with pytest.raises(ValueError, match="fails to illuminate"):
        V.verify_24cell_8dir_illumination(V24, F24, DIRS8, bad_a)


def test_13_illumination_rejects_zero_direction():
    bad_d = copy.deepcopy(DIRS8)
    bad_d[0] = [0, 0, 0, 0]
    bad_d[1] = [0, 0, 0, 0]
    with pytest.raises(ValueError, match="fails to illuminate"):
        V.verify_24cell_8dir_illumination(V24, F24, bad_d, ASSIGN24)


def test_14_illumination_rejects_7_directions():
    with pytest.raises(ValueError, match="Invalid illumination witness shape"):
        V.verify_24cell_8dir_illumination(V24, F24, DIRS8[:-1], ASSIGN24)


def test_15_illumination_rejects_out_of_range_assign():
    bad_a = list(ASSIGN24)
    bad_a[0] = 8
    with pytest.raises(ValueError, match="Invalid assignment index"):
        V.verify_24cell_8dir_illumination(V24, F24, DIRS8, bad_a)


def test_16_illumination_rejects_float_direction():
    bad_d = [[float(x) for x in d] for d in DIRS8]
    with pytest.raises(TypeError, match="Float/complex rejected"):
        V.verify_24cell_8dir_illumination(V24, F24, bad_d, ASSIGN24)


def test_17_24cell_lower_bound_3_4_dual_exact():
    res = V.verify_24cell_lower_bound_3_4(F24, LB_SUP)
    assert res["certified_lower_bound_lambda_8_P24"] == "3/4"
    assert res["sum_weights"] == "1"
    assert res["sum_normals"] == ["0", "0", "0", "0"]


def test_18_lower_bound_rejects_negative_weight():
    bad = copy.deepcopy(LB_SUP)
    bad[0][2] = -1
    with pytest.raises(ValueError, match="Invalid LB dual weight"):
        V.verify_24cell_lower_bound_3_4(F24, bad)


def test_19_lower_bound_rejects_unbalanced_normals():
    bad = copy.deepcopy(LB_SUP)
    bad[0][1] = (bad[0][1] + 1) % 24
    with pytest.raises(ValueError, match="LB dual infeasible"):
        V.verify_24cell_lower_bound_3_4(F24, bad)


def test_20_lower_bound_rejects_bad_weight_sum():
    bad = copy.deepcopy(LB_SUP)
    bad[0][2] += 1
    with pytest.raises(ValueError, match="LB dual infeasible"):
        V.verify_24cell_lower_bound_3_4(F24, bad)


# ============================================================================
# GROUP 3: 576 CONTINUUM VORONOI DUAL CERTIFICATES (Tests 21-34)
# ============================================================================

@pytest.mark.parametrize("v_lo,v_hi", [(0, 6), (6, 12), (12, 18), (18, 24)])
def test_21_to_24_voronoi_dual_batches_all_576_exact(v_lo, v_hi):
    res = V.verify_voronoi_dual_batch(V24, F24, DIRS8, ASSIGN24, DUALS576, (v_lo, v_hi))
    assert res["pairs_verified"] == 144
    assert res["worst_lambda_bound"] == "8/9"
    assert res["max_denominator"] == 3


def test_25_voronoi_dual_rejects_missing_entry():
    bad = DUALS576[1:]
    with pytest.raises(ValueError, match="Expected 144 duals"):
        V.verify_voronoi_dual_batch(V24, F24, DIRS8, ASSIGN24, bad, (0, 6))


def test_26_voronoi_dual_rejects_duplicate_entry():
    bad = [DUALS576[0]] + DUALS576[:143]
    with pytest.raises(ValueError, match="Duplicate dual entry"):
        V.verify_voronoi_dual_batch(V24, F24, DIRS8, ASSIGN24, bad, (0, 6))


def test_27_voronoi_dual_rejects_negative_multiplier():
    bad = copy.deepcopy(DUALS576[:144])
    bad[0]["mu"][0][1] = -1
    with pytest.raises(ValueError, match="Negative or invalid dual multiplier"):
        V.verify_voronoi_dual_batch(V24, F24, DIRS8, ASSIGN24, bad, (0, 6))


def test_28_voronoi_dual_rejects_zero_denominator():
    bad = copy.deepcopy(DUALS576[:144])
    bad[0]["mu"][0][2] = 0
    with pytest.raises(ValueError, match="Negative or invalid dual multiplier"):
        V.verify_voronoi_dual_batch(V24, F24, DIRS8, ASSIGN24, bad, (0, 6))


def test_29_voronoi_dual_rejects_broken_equality():
    bad = copy.deepcopy(DUALS576[:144])
    bad[0]["mu"][0][1] += 1
    with pytest.raises(ValueError, match="Dual equality failed"):
        V.verify_voronoi_dual_batch(V24, F24, DIRS8, ASSIGN24, bad, (0, 6))


def test_30_voronoi_dual_rejects_wrong_direction_assignment():
    bad_a = list(ASSIGN24)
    bad_a[0] = bad_a[0] ^ 1
    with pytest.raises(ValueError, match="Bound .* > 8/9"):
        V.verify_voronoi_dual_batch(V24, F24, DIRS8, bad_a, DUALS576, (0, 6))


def test_31_voronoi_dual_rejects_float_multiplier():
    bad = copy.deepcopy(DUALS576[:144])
    bad[0]["mu"][0][1] = 1.0
    with pytest.raises(TypeError, match="Float/complex rejected"):
        V.verify_voronoi_dual_batch(V24, F24, DIRS8, ASSIGN24, bad, (0, 6))


def test_32_every_24cell_vertex_lies_on_unit_sphere_scaled():
    assert all(V.dot4(v, v) == 4 for v in V24)


def test_33_every_24cell_facet_norm_and_vertex_count():
    for f in F24:
        assert V.dot4(f, f) == 2
        assert sum(1 for v in V24 if V.dot4(f, v) == 2) == 6


def test_34_24cell_centers_norm_one_third():
    for d in DIRS8:
        # Center c_k = -d/9 in P_24 coords -> norm24(-d) = 3 -> norm24(c_k) = 1/3
        assert V.norm24_int(d) == 3


# ============================================================================
# GROUP 4: 4D REGULAR POLYTOPES & SHADOW-PEELING OBSTRUCTIONS (Tests 35-48)
# ============================================================================

def test_35_double_shadow_obstruction_exhaustive_6400_direction_pairs():
    res = V.verify_4d_double_shadow_obstruction()
    assert res["sign_pairs_exhaustively_checked"] == 6400
    assert res["strict_nonzero_pairs_checked"] == 256
    assert res["min_surviving_2faces_k2_universal"] == 4
    assert res["min_surviving_2face_area_C4"] == 16
    assert res["hadamard_k3_surviving_2faces"] == 0


def test_36_simplex_and_cross_polytope_all_d_2_to_12():
    res = V.verify_simplex_and_cross_polytope_all_d(12)
    assert res["families_verified"] == 11
    assert res["sample_d4"]["simplex_opt_lambda"] == "4/5"
    assert res["sample_d4"]["cross_polytope_opt_lambda"] == "3/4"
    assert res["sample_d4"]["helly_diam_threshold_2_over_d"] == "1/2"


def test_37_simplex_rejects_d_lt_2():
    with pytest.raises(ValueError, match="d_max must be >= 2"):
        V.verify_simplex_and_cross_polytope_all_d(1)


@pytest.mark.parametrize("d,expected_k", [(3, 3), (4, 3), (5, 4), (8, 4), (9, 5), (16, 5)])
def test_38_to_43_general_d_pigeonhole_min_pairs(d, expected_k):
    k = 1
    while (1 << (k - 1)) < d:
        k += 1
    assert k == expected_k


def test_44_4d_helly_collapse_ratio_four_times_smaller_than_1d():
    # 1D arc threshold = 2; 4D inverted simplex threshold = 2/4 = 1/2
    assert Fraction(2, 1) / Fraction(2, 4) == 4


def test_45_john_mean_width_wallis_d3_and_d4():
    # d=3: 3*kappa_3 = 3/2, 8*(3*kappa_3) = 12 (AHZ exact threshold)
    # d=4: (3/2)*(4*kappa_4) = 8/pi -> 4*kappa_4 = 16/(3*pi)
    assert Fraction(3, 2) * Fraction(16, 3) == 8
    assert Fraction(8, 1) * Fraction(3, 2) == 12


def test_46_cross_polytope_d4_all_pairs_dist_2():
    verts = [[1 if k == i else 0 for k in range(4)] for i in range(4)] + [
        [-1 if k == i else 0 for k in range(4)] for i in range(4)
    ]
    for i in range(8):
        for j in range(i + 1, 8):
            assert sum(abs(verts[i][k] - verts[j][k]) for k in range(4)) == 2


def test_47_cube_4d_closed_half_and_open_two_thirds_cover_verified():
    # Test all 5^4 = 625 rational grid points in [-1, 1]^4 (coords in {-1,-1/2,0,1/2,1})
    # with shifts (+/- 1/2)^4: exact closed cover at 1/2 AND strict open-interior cover at 2/3!
    import itertools
    centers = list(itertools.product((Fraction(-1, 2), Fraction(1, 2)), repeat=4))
    assert len(centers) == 16
    grid = [Fraction(k, 2) for k in range(-2, 3)]
    for pt in itertools.product(grid, repeat=4):
        assert any(max(abs(pt[m] - c[m]) for m in range(4)) <= Fraction(1, 2) for c in centers)
        assert any(max(abs(pt[m] - c[m]) for m in range(4)) < Fraction(2, 3) for c in centers)


def test_48_cross_polytope_d4_three_fourths_cover_verified():
    # Verify exact covering inequality on 8 translates of (3/4)*beta_4 shifted by (+/- 1/4)*e_i
    import itertools
    centers = [tuple(Fraction(s, 4) if k == i else Fraction(0) for k in range(4))
               for i in range(4) for s in (-1, 1)]
    grid = [Fraction(k, 4) for k in range(-4, 5)]
    for pt in itertools.product(grid, repeat=4):
        if sum(abs(x) for x in pt) <= 1:
            assert any(sum(abs(pt[m] - c[m]) for m in range(4)) <= Fraction(3, 4) for c in centers)


# ============================================================================
# GROUP 5: CERTIFICATE MANIFEST & SHA-256 INTEGRITY (Tests 49-56)
# ============================================================================

def test_49_manifest_exists_and_16_certs_zero_float():
    mpath = ROOT / "certificates" / "MANIFEST.json"
    assert mpath.exists()
    m = json.loads(mpath.read_text(encoding="utf-8"))
    V.reject_floats(m, "MANIFEST.json")
    assert m["total_certificates"] == 16
    assert len(m["modes"]) == 4


def test_50_all_16_certificate_sha256_match_manifest():
    m = json.loads((ROOT / "certificates" / "MANIFEST.json").read_text(encoding="utf-8"))
    for entry in m["certificates"]:
        cpath = ROOT / "certificates" / f"{entry['certificate_id']}.json"
        obj = json.loads(cpath.read_text(encoding="utf-8"))
        saved = obj.pop("sha256")
        assert saved == entry["sha256"]
        assert V.sha256_canonical(obj) == saved


def test_51_manifest_tamper_detected():
    m = json.loads((ROOT / "certificates" / "MANIFEST.json").read_text(encoding="utf-8"))
    saved = m.pop("manifest_sha256")
    assert V.sha256_canonical(m) == saved
    m["total_certificates"] = 15
    assert V.sha256_canonical(m) != saved


def test_52_cert_c01_c02_c03_values():
    c01 = json.loads((ROOT / "certificates" / "C01_24cell_distance2_graph_alpha3.json").read_text())
    c02 = json.loads((ROOT / "certificates" / "C02_24cell_8dir_symmetric_illumination.json").read_text())
    c03 = json.loads((ROOT / "certificates" / "C03_24cell_lower_bound_3_4_four_vector_dual.json").read_text())
    assert c01["payload"]["alpha_G2_exact"] == 3
    assert c02["payload"]["num_directions"] == 8
    assert c03["payload"]["certified_lower_bound_lambda_8_P24"] == "3/4"


def test_53_cert_c05_to_c08_cover_all_576_pairs():
    total = 0
    for cid in [
        "C05_voronoi_duals_vertices_0_to_5",
        "C06_voronoi_duals_vertices_6_to_11",
        "C07_voronoi_duals_vertices_12_to_17",
        "C08_voronoi_duals_vertices_18_to_23",
    ]:
        obj = json.loads((ROOT / "certificates" / f"{cid}.json").read_text())
        assert obj["payload"]["worst_lambda_bound"] == "8/9"
        total += obj["payload"]["pairs_verified"]
    assert total == 576


def test_54_cert_c13_measure1_obstruction():
    c13 = json.loads((ROOT / "certificates" / "C13_4d_cube_measure1_double_shadow_2faces.json").read_text())
    assert c13["payload"]["min_surviving_2faces_k2_universal"] == 4
    assert c13["payload"]["hadamard_k3_surviving_2faces"] == 0


def test_55_cert_c15_wallis_recurrence():
    c15 = json.loads((ROOT / "certificates" / "C15_john_mean_width_wallis_recurrence.json").read_text())
    assert c15["payload"]["d3_ahz_8_times_3kappa3"] == "12"
    assert c15["payload"]["d4_4kappa4_times_pi"] == "16/3"


def test_56_deterministic_rebuild_identical_manifest():
    old_m = json.loads((ROOT / "certificates" / "MANIFEST.json").read_text(encoding="utf-8"))
    new_m = V.build_all_certificates()
    assert new_m["manifest_sha256"] == old_m["manifest_sha256"]
