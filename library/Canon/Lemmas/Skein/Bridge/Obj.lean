/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonGridLink

/-!
# Stated tangles over a surface without boundary

When the surface `S` has no boundary, the thickened surface `S × ℝ` has none, so a boundary
tangle of `S × ℝ` has no component with end points: the end `a j (0, 0)` of a rectangle would be
a boundary point.  Hence every stated tangle is the tangle of a framed link of `S × ℝ`.

## Main statements

* `Skein.IsTangleParam.eq_zero_of_boundaryless`: a parametrised tangle has no rectangle.
* `Skein.StatedTangle.exists_ofLink_eq`: every stated tangle is the tangle of a framed link.
-/

open scoped ContDiff Manifold
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [BoundarylessManifold I S] {X : Set S}

/-- Over a surface without boundary a parametrised boundary tangle has no component with end
points. -/
theorem IsTangleParam.eq_zero_of_boundaryless {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a) : m = 0 := by
  by_contra hm
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩⟩
  have hb := (h.1.2.2.2.2.1 ⟨0, Nat.pos_of_ne_zero hm⟩ (0, 0) h0).2 (Or.inl rfl)
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
  exact hb

/-- **Over a surface without boundary every stated tangle is a framed link**: it is the tangle
of the framed link of the thickened surface with the same points. -/
theorem StatedTangle.exists_ofLink_eq [T2Space S] [IsManifold I ∞ S] (L : Type*)
    (K : StatedTangle I X L) :
    ∃ K₀ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), RibbonCurl.ofLink X L K₀ = K := by
  obtain ⟨⟨B, e⟩, n, m, c, a, σ, hP, hB, he⟩ := K
  obtain rfl := hP.eq_zero_of_boundaryless
  have hB' : B = bandSet c := hB.trans (bandSystemSet_fin_zero_right c a)
  have he' : e = fun _ => ∅ := he.trans (funext fun l => bandEnds_fin_zero a σ l)
  exact ⟨⟨B, n, c, hP.1.1, hB'⟩, Subtype.ext (Prod.ext rfl he'.symm)⟩

end Skein
