/-
Points of the Clifford torus and the circles of the standard Heegaard diagram of genus one.
-/
import Canon.Lemmas.Manifold3.HeegaardDiagram

/-!
# Points of the Clifford torus and the standard circles

On the Clifford torus of the unit sphere of `ℂ × ℂ`, every point is `(p, q) / √2` with `p`, `q`
of modulus one.  For the circles `u ↦ (u, 1) / √2` and `u ↦ (1, u) / √2` of the standard
Heegaard diagram of genus one, such a point lies on the first circle exactly when `q = 1` and
on the second exactly when `p = 1`.

## Main results

* `Manifold3.cliffordTorus_mem_inter`: the points `(p, q) / √2` lie on the Clifford torus.
* `Manifold3.cliffordTorus_eq_iff`: two such points agree exactly when their coordinates do.
* `Manifold3.cliffordTorus_mem_lower_iff`, `Manifold3.cliffordTorus_mem_upper_iff`: the points
  of the two circles.
* `Manifold3.cliffordTorus_mem_sdiff_iff`: the points of the torus off the two circles.
-/

open Set

namespace Manifold3

variable {y y' : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}} {p q p' q' : Circle}

/-- The point `(p, q) / √2`, with `p` and `q` of modulus one, lies on the Clifford torus, the
common boundary of the two solid tori `‖p.1‖ ≤ ‖p.2‖` and `‖p.2‖ ≤ ‖p.1‖`. -/
theorem cliffordTorus_mem_inter (hy : (y : ℂ × ℂ) = ((p : ℂ) / √2, (q : ℂ) / √2)) :
    y ∈ {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} := by
  have hs : ∀ u : Circle, ‖(u : ℂ) / ((√2 : ℝ) : ℂ)‖ = 1 / √2 := fun u => by
    rw [norm_div, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  change ‖(y : ℂ × ℂ).1‖ ≤ ‖(y : ℂ × ℂ).2‖ ∧ ‖(y : ℂ × ℂ).2‖ ≤ ‖(y : ℂ × ℂ).1‖
  rw [hy]
  change ‖(p : ℂ) / ((√2 : ℝ) : ℂ)‖ ≤ ‖(q : ℂ) / ((√2 : ℝ) : ℂ)‖ ∧
    ‖(q : ℂ) / ((√2 : ℝ) : ℂ)‖ ≤ ‖(p : ℂ) / ((√2 : ℝ) : ℂ)‖
  rw [hs, hs]
  exact ⟨le_rfl, le_rfl⟩

/-- Two points `(p, q) / √2` and `(p', q') / √2` agree exactly when `p = p'` and `q = q'`. -/
theorem cliffordTorus_eq_iff (hy : (y : ℂ × ℂ) = ((p : ℂ) / √2, (q : ℂ) / √2))
    (hy' : (y' : ℂ × ℂ) = ((p' : ℂ) / √2, (q' : ℂ) / √2)) : y = y' ↔ p = p' ∧ q = q' := by
  have hcne : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2)).ne'
  rw [← Subtype.coe_inj, hy, hy', Prod.mk_inj, div_left_inj' hcne, div_left_inj' hcne,
    Circle.coe_inj, Circle.coe_inj]

variable {n : ℕ} {α β : Fin (n + 1) → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}

/-- The point `(p, q) / √2` lies on a circle `u ↦ (u, a) / √2` exactly when `q = a`. -/
theorem cliffordTorus_mem_lower_iff {a : Circle}
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, (a : ℂ) / √2))
    (hy : (y : ℂ × ℂ) = ((p : ℂ) / √2, (q : ℂ) / √2)) : y ∈ ⋃ i, range (α i) ↔ q = a := by
  rw [mem_iUnion]
  constructor
  · rintro ⟨i, u, rfl⟩
    exact ((cliffordTorus_eq_iff (hα i u) hy).1 rfl).2.symm
  · rintro rfl
    exact ⟨0, p, (cliffordTorus_eq_iff (hα 0 p) hy).2 ⟨rfl, rfl⟩⟩

/-- The point `(p, q) / √2` lies on a circle `u ↦ (b, u) / √2` exactly when `p = b`. -/
theorem cliffordTorus_mem_upper_iff {b : Circle}
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((b : ℂ) / √2, (u : ℂ) / √2))
    (hy : (y : ℂ × ℂ) = ((p : ℂ) / √2, (q : ℂ) / √2)) : y ∈ ⋃ j, range (β j) ↔ p = b := by
  rw [mem_iUnion]
  constructor
  · rintro ⟨j, u, rfl⟩
    exact ((cliffordTorus_eq_iff (hβ j u) hy).1 rfl).1.symm
  · rintro rfl
    exact ⟨0, q, (cliffordTorus_eq_iff (hβ 0 q) hy).2 ⟨rfl, rfl⟩⟩

/-- The point `(p, q) / √2` lies on the Clifford torus off the circles `u ↦ (u, a) / √2` and
`u ↦ (b, u) / √2` exactly when `p ≠ b` and `q ≠ a`. -/
theorem cliffordTorus_mem_sdiff_iff {a b : Circle}
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, (a : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((b : ℂ) / √2, (u : ℂ) / √2))
    (hy : (y : ℂ × ℂ) = ((p : ℂ) / √2, (q : ℂ) / √2)) :
    y ∈ ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        ((⋃ i, range (α i)) ∪ ⋃ j, range (β j)) ↔ p ≠ b ∧ q ≠ a := by
  rw [mem_sdiff, mem_union, cliffordTorus_mem_lower_iff hα hy, cliffordTorus_mem_upper_iff hβ hy,
    not_or]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨cliffordTorus_mem_inter hy, h.2, h.1⟩⟩

end Manifold3
