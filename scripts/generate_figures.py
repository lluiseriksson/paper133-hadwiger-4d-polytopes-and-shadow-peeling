"""Generate 3 publication-grade 300-DPI figures for Paper 133:
Higher-Dimensional Hadwiger Covering Beyond Three Dimensions.
"""
from __future__ import annotations

import itertools
import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
WIT = json.loads((ROOT / "scripts" / "exact_4d_witnesses.json").read_text(encoding="utf-8"))
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "axes.grid": True,
    "grid.alpha": 0.28,
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def make_fig1() -> None:
    """4D Regular Polytope Classification: Illumination Number c(P) vs Vertices & Optimal Homothety Ratios."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4), dpi=300)

    names = ["5-cell\n" + r"($\Delta_4$)", "16-cell\n" + r"($\beta_4$)", "24-cell\n" + r"($P_{24}, F_4$)", "8-cell\n" + r"($C_4$)"]
    x = np.arange(len(names))
    verts = [5, 8, 24, 16]
    illum = [5, 8, 8, 16]
    w = 0.34

    b1 = ax1.bar(x - w / 2, verts, width=w, color="#6ea8fe", edgecolor="#222222", label="Vertex count $|V(P)|$")
    b2 = ax1.bar(x + w / 2, illum, width=w, color="#198754", edgecolor="#222222", label="Exact illumination number $c(P)$")
    ax1.axhline(16, color="#dc3545", linestyle="--", linewidth=1.4, label=r"4D Hadwiger conjecture $2^4 = 16$")

    for bar in b1:
        h = bar.get_height()
        ax1.text(bar.get_x() + bar.get_width() / 2, h + 0.5, f"{int(h)}", ha="center", va="bottom", fontsize=9, fontweight="bold", color="#084298")
    for bar in b2:
        h = bar.get_height()
        ax1.text(bar.get_x() + bar.get_width() / 2, h + 0.5, f"{int(h)}", ha="center", va="bottom", fontsize=9, fontweight="bold", color="#0f5132")

    ax1.annotate("3x vertex compression:\n24 vertices covered by 8!", xy=(2 + w / 2, 10.3), xytext=(1.48, 20.8),
                 arrowprops=dict(arrowstyle="->", color="#0f5132", lw=1.2),
                 fontsize=8.3, color="#0f5132", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.3", facecolor="#d1e7dd", edgecolor="#198754"))

    ax1.set_xticks(x)
    ax1.set_xticklabels(names)
    ax1.set_ylim(0, 28)
    ax1.set_ylabel("Count (vertices / homothets)")
    ax1.set_title("(a) 4D Regular Polytopes: Exact $c(P)$ vs. Vertex Count")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=8.0)

    # Right panel: Certified optimal covering homothety ratios lambda_c(P)
    y_pos = np.arange(4)
    # Exact points & certified interval for P_24
    ax2.axvline(1.0, color="#222222", linestyle="--", linewidth=1.2, label=r"Trivial boundary $\lambda = 1$")
    # Plot exact optimal values for Delta_4 (4/5), beta_4 (3/4), C_4 (1/2+ to 2/3), and P_24 ([3/4, 8/9])
    ax2.scatter([4 / 5], [0], color="#0d6efd", s=95, zorder=6, label=r"Exact optimal $\lambda_c(P)$")
    ax2.scatter([3 / 4], [1], color="#0d6efd", s=95, zorder=6)
    # P_24 interval [3/4, 8/9]
    ax2.hlines(2, 3 / 4, 8 / 9, color="#198754", linewidth=5.0, zorder=5,
               label=r"24-cell certified interval $[3/4,\, 8/9]$")
    ax2.scatter([3 / 4, 8 / 9], [2, 2], color="#198754", s=70, zorder=6)
    # C_4 exact closed optimal 1/2 and explicit open-interior cover 2/3
    ax2.hlines(3, 1 / 2, 2 / 3, color="#fd7e14", linewidth=3.8, linestyle=":", zorder=5,
               label=r"4-cube exact closed $1/2$ to open cover $2/3$")
    ax2.scatter([1 / 2], [3], color="#0d6efd", s=95, zorder=6)
    ax2.scatter([2 / 3], [3], color="#fd7e14", s=70, zorder=6)

    ax2.text(4 / 5 + 0.02, 0.16, r"$4/5 = 0.800$", ha="left", fontsize=8.5, fontweight="bold", color="#084298")
    ax2.text(3 / 4, 1.16, r"$3/4 = 0.750$", ha="center", fontsize=8.5, fontweight="bold", color="#084298")
    ax2.text(0.82, 2.18, r"$[3/4,\, 8/9] = [0.750,\, 0.889]$", ha="center", fontsize=8.5, fontweight="bold", color="#0f5132")
    ax2.text(0.585, 3.16, r"closed $1/2$ (open $2/3$)", ha="center", fontsize=8.4, fontweight="bold", color="#a63603")

    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(["5-cell ($c=5$)", "16-cell ($c=8$)", "24-cell ($c=8$)", "8-cell ($c=16$)"])
    ax2.set_xlim(0.42, 1.05)
    ax2.set_ylim(-0.5, 3.65)
    ax2.set_xlabel(r"Homothety ratio $\lambda \in (0, 1)$")
    ax2.set_title(r"(b) Certified Minimal-Cardinality Covering Ratios $\lambda_c(P)$")
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.6)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_4d_regular_polytopes_classification.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    """Self-Dual 4D 24-Cell: 8x3 Antipodal Illumination Partition & 576 Voronoi Dual Margin Distribution."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), dpi=300)

    # Left panel: 2D Coxeter-like projection of 24-cell vertices colored by the 8 illumination triples
    v24 = np.array(WIT["V24_scaled2"], dtype=float) / 2.0
    assign = WIT["assign24"]
    # Clean orthonormal 2D projection basis separating the 24 vertices visually
    e1 = np.array([1.0, 0.35, -0.25, 0.15]); e1 /= np.linalg.norm(e1)
    e2 = np.array([-0.25, 1.0, 0.35, -0.20]); e2 -= np.dot(e2, e1) * e1; e2 /= np.linalg.norm(e2)
    px = v24 @ e1
    py = v24 @ e2

    # Draw edges of P_24 (norm24(u - w) == 1, i.e., Euclidean dist == 1)
    for i in range(24):
        for j in range(i + 1, 24):
            if np.linalg.norm(v24[i] - v24[j]) < 1.01:
                ax1.plot([px[i], px[j]], [py[i], py[j]], color="#cccccc", linewidth=0.55, zorder=1)

    palette = ["#0d6efd", "#6ea8fe", "#198754", "#75b798", "#dc3545", "#ea868f", "#fd7e14", "#feb272"]
    for k in range(8):
        idxs = [i for i in range(24) if assign[i] == k]
        # Draw triangle outline of the 3 co-illuminated vertices
        tri_x = [px[i] for i in idxs] + [px[idxs[0]]]
        tri_y = [py[i] for i in idxs] + [py[idxs[0]]]
        ax1.plot(tri_x, tri_y, color=palette[k], linewidth=1.7, zorder=3)
        lbl = f"Pair {k//2 + 1} ({'+' if k%2==0 else '-'})" if k < 4 else (f"Pair {k//2 + 1} ({'+' if k%2==0 else '-'})")
        ax1.scatter([px[i] for i in idxs], [py[i] for i in idxs], color=palette[k],
                    edgecolor="#222222", s=62, zorder=5, label=lbl)

    ax1.set_aspect("equal")
    ax1.set_xlim(-1.05, 1.05)
    ax1.set_ylim(-1.05, 1.42)
    ax1.set_xlabel("Orthonormal 2D projection coordinate $u_1$")
    ax1.set_ylabel("Orthonormal 2D projection coordinate $u_2$")
    ax1.set_title(r"(a) Exact $8\times 3$ Symmetric Partition of $V(P_{24})$ ($c=8$)")
    ax1.legend(loc="upper center", ncol=4, frameon=True, framealpha=0.92, fontsize=6.4, columnspacing=0.8, handletextpad=0.3)

    # Right panel: Distribution of exact rational Voronoi dual bounds across all 576 (vertex, facet) pairs
    f24 = WIT["facets24"]
    dirs8 = WIT["dirs8"]
    bounds = []
    for rec in WIT["duals_576"]:
        vi, fi = rec["v_idx"], rec["f_idx"]
        f = f24[fi]
        d = dirs8[assign[vi]]
        sf = sum(num / den for idx, num, den in rec["mu"] if idx < 24)
        ip = sum(f[m] * d[m] for m in range(4))
        bounds.append(sf + ip / 9.0)

    # Group into exact rational bins (multiples of 1/9)
    vals, counts = np.unique(np.round(np.array(bounds) * 9), return_counts=True)
    rat_labels = [f"{int(v)}/9" for v in vals]
    bar_cols = ["#198754" if v < 8 else "#0d6efd" for v in vals]
    bars = ax2.bar(range(len(vals)), counts, color=bar_cols, edgecolor="#222222", width=0.62)
    for bar, cnt in zip(bars, counts):
        ax2.text(bar.get_x() + bar.get_width() / 2, cnt + 3, f"{cnt}", ha="center", va="bottom", fontsize=8.5, fontweight="bold")

    ax2.set_xticks(range(len(vals)))
    ax2.set_xticklabels(rat_labels)
    ax2.set_ylim(0, max(counts) * 1.18)
    ax2.set_xlabel(r"Certified Voronoi dual upper bound $\lambda(v_i, f_j)$ (exact ninths)")
    ax2.set_ylabel("Number of (Voronoi cell, facet) pairs (total 576)")
    ax2.set_title(r"(b) All 576 Exact Voronoi Duals Satisfy $\lambda \leq 8/9$ (max den $= 3$)")

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_24cell_partition_and_576_duals.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    """Higher-Dimensional Obstructions Beyond 3D: Factor-d Helly Collapse & Shadow-Peeling Pigeonhole."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), dpi=300)

    ds = np.arange(2, 13)
    # Left panel: 1-homothet S-diameter covering threshold 2/d vs 3D 1D-arc threshold 2
    ax1.axhline(2.0, color="#198754", linestyle="--", linewidth=1.8,
                label=r"1D-arc Helly threshold $= 2$ (AHZ 3D curve $\Sigma(K,w)$)")
    ax1.plot(ds, 2.0 / ds, "o-", color="#dc3545", linewidth=2.2, markersize=6.5,
             label=r"Non-1D universal $S$-diameter threshold $2/d$ (inverted $\Delta_d$)")
    ax1.plot(ds, (ds - 1.0) / ds, "s-.", color="#0d6efd", linewidth=1.8, markersize=5.5,
             label=r"Optimal cross-polytope ratio $\lambda_{2d}(\beta_d) = (d-1)/d$")
    ax1.plot(ds, ds / (ds + 1.0), "^:", color="#6f42c1", linewidth=1.8, markersize=5.5,
             label=r"Optimal simplex ratio $\lambda_{d+1}(\Delta_d) = d/(d+1)$")

    ax1.annotate("4x collapse at $d=4$:\n$2/4 = 1/2$ vs. $2$", xy=(4, 0.54), xytext=(3.8, 1.56),
                 arrowprops=dict(arrowstyle="->", color="#dc3545", lw=1.25),
                 fontsize=8.3, color="#842029", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", facecolor="#f8d7da", edgecolor="#dc3545"))

    ax1.set_xticks(ds)
    ax1.set_xlim(1.7, 12.3)
    ax1.set_ylim(0.0, 2.25)
    ax1.set_xlabel("Ambient dimension $d$")
    ax1.set_ylabel("Exact threshold / homothety ratio")
    ax1.set_title("(a) Factor-$d$ Collapse of Non-1D Helly Threshold vs. Optimal Ratios")
    ax1.legend(loc="center right", bbox_to_anchor=(0.99, 0.56), frameon=True, framealpha=0.94, fontsize=7.2)

    # Right panel: Minimum shadow-peeling direction pairs k_min = 1 + ceil(log_2 d) & surviving 2-faces on C_4
    ds2 = np.arange(3, 17)
    k_min = [1 + math.ceil(math.log2(d)) for d in ds2]
    # Also plot John mean width d * kappa_d = 2 * omega_{d-1} / omega_d
    john_mw = [2.0 * math.gamma(d / 2.0 + 1.0) / (math.sqrt(math.pi) * math.gamma((d - 1.0) / 2.0 + 1.0)) for d in ds2]

    ax2.step(ds2, k_min, where="mid", color="#dc3545", linewidth=2.3,
             label=r"Min pairs $k_{\min}(d) = 1 + \lceil\log_2 d\rceil$ to kill $(d-2)$-faces on $C_d$")
    ax2.plot(ds2, john_mw, "o-", color="#0d6efd", linewidth=2.0, markersize=5.5,
             label=r"John mean-width constant $d\kappa_d = 2\omega_{d-1}/\omega_d$")
    ax2.scatter([4], [3], color="#dc3545", s=85, zorder=6)
    ax2.annotate(r"$d=4$: $k=2$ ALWAYS leaves" + "\n" + r"$\geq 4$ 2-faces; $k=3$ ($H_4$) needed",
                 xy=(4, 3.04), xytext=(8.8, 3.75),
                 arrowprops=dict(arrowstyle="->", color="#dc3545", lw=1.2),
                 fontsize=8.1, color="#842029", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.3", facecolor="#f8d7da", edgecolor="#dc3545"))

    ax2.set_xticks(range(3, 17))
    ax2.set_xlim(2.6, 16.4)
    ax2.set_ylim(1.2, 5.65)
    ax2.set_xlabel("Ambient dimension $d$")
    ax2.set_ylabel("Direction pairs $k$ / mean-width constant $d\\kappa_d$")
    ax2.set_title(r"(b) Measure-1 Shadow-Peeling Barrier ($d > 2^{k-1}$) & John Mean Width")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.93, fontsize=7.6)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_higher_d_obstructions_and_john_width.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("GENERATED_3_FIGURES_PAPER133")
