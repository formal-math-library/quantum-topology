/-
The blend of a rectangle of the cylinder with the cones over its ends stays in the cylinder.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Defs

/-!
# The blend stays in the cylinder

The cylinder `Skein.RelKauffmanCylinder.cyl` is closed and convex and its centre is an interior
point.  Hence a point of the cylinder moved part of the way towards a point of a segment from
the cylinder to the centre stays in the cylinder, and it is an interior point if the point moved
is one and the point of the segment is not the end of the segment in the cylinder.

* `Skein.RelKauffmanCylinder.convex_cyl`, `Skein.RelKauffmanCylinder.isClosed_cyl`,
  `Skein.RelKauffmanCylinder.ctr_mem_interior_cyl`,
  `Skein.RelKauffmanCylinder.regionBoundary_cyl`: the cylinder as a convex body.
* `Skein.RelKauffmanCylinder.endBlend_mem_cyl`: if a rectangle lies in the cylinder and meets
  its boundary exactly in its two ends, then so does every blend of it with the cones over its
  ends whose two blend zones do not overlap.
-/

open scoped Manifold ContDiff Topology

open Set

namespace Skein

namespace RelKauffmanCylinder

/-- The cylinder is convex. -/
theorem convex_cyl : Convex ℝ cyl := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨?_, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg ha hx2, mul_nonneg hb hy2]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg ha (sub_nonneg.2 hx3), mul_nonneg hb (sub_nonneg.2 hy3)]

/-- The cylinder is closed. -/
theorem isClosed_cyl : IsClosed cyl := by
  have h1 : IsClosed {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {p : EuclideanSpace ℝ (Fin 3) | 0 ≤ p 2} :=
    isClosed_le continuous_const (by fun_prop)
  have h3 : IsClosed {p : EuclideanSpace ℝ (Fin 3) | p 2 ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  exact h1.inter (h2.inter h3)

/-- The centre of the cylinder is an interior point. -/
theorem ctr_mem_interior_cyl : ctr ∈ interior cyl := by
  have h1 : IsOpen {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {p : EuclideanSpace ℝ (Fin 3) | 0 < p 2} :=
    isOpen_lt continuous_const (by fun_prop)
  have h3 : IsOpen {p : EuclideanSpace ℝ (Fin 3) | p 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  refine mem_interior.2 ⟨_, ?_, h1.inter (h2.inter h3), ?_⟩
  · rintro p ⟨hp1, hp2, hp3⟩
    exact ⟨le_of_lt hp1, le_of_lt hp2, le_of_lt hp3⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp [ctr]
    · simp [ctr]
    · simp [ctr]
      norm_num

/-- In Euclidean space, which has no boundary, the boundary of the cylinder as a region is its
frontier. -/
theorem regionBoundary_cyl :
    regionBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cyl = frontier cyl := by
  unfold regionBoundary
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty, union_empty]

/-- A point of the cylinder moved the fraction `μ` of the way towards the point at depth `s` on
the segment from a point of the cylinder to the centre stays in the cylinder; if the point moved
is an interior point and the depth is positive, the result is an interior point. -/
theorem add_smul_coneArc_sub_mem_cyl {x q : EuclideanSpace ℝ (Fin 3)} {μ s : ℝ} (hx : x ∈ cyl)
    (hq : q ∈ cyl) (hμ : μ ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    x + μ • (coneArc q s - x) ∈ cyl ∧
      (x ∈ interior cyl → 0 < s → x + μ • (coneArc q s - x) ∈ interior cyl) := by
  have hc : coneArc q s = s • ctr + (1 - s) • q := by
    unfold coneArc
    module
  have he : x + μ • (coneArc q s - x) = (1 - μ) • x + μ • coneArc q s := by
    module
  rw [he]
  constructor
  · refine convex_cyl hx ?_ (sub_nonneg.2 hμ.2) hμ.1 (by ring)
    rw [hc]
    exact convex_cyl (interior_subset ctr_mem_interior_cyl) hq hs.1 (sub_nonneg.2 hs.2) (by ring)
  · intro hxi hs0
    refine convex_cyl.interior hxi ?_ (sub_nonneg.2 hμ.2) hμ.1 (by ring)
    rw [hc]
    exact convex_cyl.combo_interior_closure_mem_interior ctr_mem_interior_cyl
      (subset_closure hq) hs0 (sub_nonneg.2 hs.2) (by ring)

/-- **The blend stays in the cylinder.**  If a rectangle lies in the cylinder and
meets its boundary exactly in its two ends, then so does every blend of it with the cones over
its ends, as soon as the two blend zones do not overlap (`ε X ≤ 1/2`, the profile vanishing from
`X` on): the blend is a convex combination of a point of the rectangle and a point of a segment
from an end to the centre. -/
theorem endBlend_mem_cyl {a : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {χ : ℝ → ℝ} {X ε τ : ℝ}
    (ha : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      a p ∈ cyl ∧ (a p ∈ regionBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cyl ↔ p.1 = 0 ∨ p.1 = 1))
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχ0 : ∀ x, X ≤ x → χ x = 0) (hε : 0 < ε)
    (hεX : ε * X ≤ 1 / 2) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      endBlend χ ε a τ p ∈ cyl ∧
        (endBlend χ ε a τ p ∈ regionBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cyl ↔
          p.1 = 0 ∨ p.1 = 1) := by
  rintro ⟨s, t⟩ hp
  obtain ⟨⟨hs0, hs1⟩, ht⟩ := hp
  have hA := ha (s, t) ⟨⟨hs0, hs1⟩, ht⟩
  rw [regionBoundary_cyl] at hA ⊢
  have hfr : ∀ y : EuclideanSpace ℝ (Fin 3), y ∈ interior cyl → y ∉ frontier cyl := by
    intro y hy hy'
    rw [isClosed_cyl.frontier_eq] at hy'
    exact hy'.2 hy
  -- an interior point of the rectangle is an interior point of the cylinder
  have hAint : 0 < s → s < 1 → a (s, t) ∈ interior cyl := by
    intro h0 h1
    by_contra hn
    have hf : a (s, t) ∈ frontier cyl := by
      rw [isClosed_cyl.frontier_eq]
      exact ⟨hA.1, hn⟩
    rcases hA.2.1 hf with h | h
    · exact h0.ne' h
    · exact h1.ne h
  have hμ : ∀ x, τ * χ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg hτ.1 (hχ x).1, mul_le_one₀ hτ.2 (hχ x).1 (hχ x).2⟩
  rcases le_or_gt s (1 / 2) with hs | hs
  · -- near the end `s = 0` the other profile vanishes
    have h0 : χ ((1 - s) / ε) = 0 := hχ0 _ (by
      rw [le_div_iff₀ hε]
      linarith)
    have hE : endBlend χ ε a τ (s, t) =
        a (s, t) + (τ * χ (s / ε)) • (coneArc (a (0, t)) s - a (s, t)) := by
      unfold endBlend
      simp only [h0, zero_smul, add_zero, smul_smul]
    have hq := (ha (0, t) ⟨⟨le_refl 0, zero_le_one⟩, ht⟩).1
    have key := add_smul_coneArc_sub_mem_cyl hA.1 hq (hμ (s / ε)) ⟨hs0, hs1⟩
    rw [hE]
    refine ⟨key.1, ⟨fun hf => ?_, fun h => ?_⟩⟩
    · by_contra hn
      rw [not_or] at hn
      have hs0' : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hn.1)
      exact hfr _ (key.2 (hAint hs0' (lt_of_le_of_ne hs1 hn.2)) hs0') hf
    · have hs' : s = 0 := by
        rcases h with h | h
        · exact h
        · exfalso
          change s = 1 at h
          linarith
      change s = 0 at hs'
      subst hs'
      have h1 : coneArc (a (0, t)) 0 = a (0, t) := by
        unfold coneArc
        module
      rw [h1, sub_self (a (0, t)), smul_zero, add_zero]
      exact hA.2.2 (Or.inl rfl)
  · -- near the end `s = 1` the other profile vanishes
    have h0 : χ (s / ε) = 0 := hχ0 _ (by
      rw [le_div_iff₀ hε]
      linarith)
    have hE : endBlend χ ε a τ (s, t) =
        a (s, t) + (τ * χ ((1 - s) / ε)) • (coneArc (a (1, t)) (1 - s) - a (s, t)) := by
      unfold endBlend
      simp only [h0, zero_smul, zero_add, smul_smul]
    have hq := (ha (1, t) ⟨⟨zero_le_one, le_refl 1⟩, ht⟩).1
    have key := add_smul_coneArc_sub_mem_cyl hA.1 hq (hμ ((1 - s) / ε))
      ⟨sub_nonneg.2 hs1, by linarith⟩
    rw [hE]
    refine ⟨key.1, ⟨fun hf => ?_, fun h => ?_⟩⟩
    · by_contra hn
      rw [not_or] at hn
      have hs1' : s < 1 := lt_of_le_of_ne hs1 hn.2
      exact hfr _ (key.2 (hAint (by linarith) hs1') (sub_pos.2 hs1')) hf
    · have hs' : s = 1 := by
        rcases h with h | h
        · exfalso
          change s = 0 at h
          linarith
        · exact h
      change s = 1 at hs'
      subst hs'
      have h1 : coneArc (a (1, t)) (1 - 1) = a (1, t) := by
        unfold coneArc
        module
      rw [h1, sub_self (a (1, t)), smul_zero, add_zero]
      exact hA.2.2 (Or.inr rfl)

end RelKauffmanCylinder

end Skein
