/-
A vector field which points outward on an oriented boundary.
-/
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.BordismPresentation.Generation.Morse.Existence
import Canon.Lemmas.Manifold.AscendingField
import Canon.Lemmas.Manifold.OutwardOfNegative

/-!
# Outward vector fields

A compact manifold with an oriented boundary has a smooth vector field which points outward on the
boundary and has finitely many zeros, all of them interior: one along which a Morse function with
its greatest value on the boundary increases.

## Main results

* `Manifold.Orientation.IsBoundary.exists_outwardField`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold.Orientation

/-- **Outward vector fields** with finitely many zeros, all of them interior. -/
theorem IsBoundary.exists_outwardField {m : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [IsManifold (𝓡 m) ∞ Y]
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    {oY : Orientation (𝓡 m) Y} {o : Orientation (𝓡∂ (m + 1)) X} {j : Y → X}
    (h : oY.IsBoundary j o) (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j) :
    ∃ ξ : ∀ x : X, TangentSpace (𝓡∂ (m + 1)) x,
      ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞
        (fun x => (⟨x, ξ x⟩ : TangentBundle (𝓡∂ (m + 1)) X)) ∧
      (∀ y, IsOutwardPointing (𝓡∂ (m + 1)) (j y) (ξ (j y))) ∧
      ∃ P : Set X, P.Finite ∧ (∀ p ∈ P, (𝓡∂ (m + 1)).IsInteriorPoint p) ∧ ∀ x ∉ P, ξ x ≠ 0 := by
  obtain ⟨c, hc, hci, hc0, hrev⟩ := h.exists_collar_reverses hj
  let W := bordismOfCollar hc hci hc0 h.2.2.1 hrev
  obtain ⟨f, hf, -⟩ := BordismPresentation.exists_isMorseFunctionOn W
  change X → ℝ at f
  have hfs : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f := hf.contMDiff
  obtain ⟨ξ, hξ, hpos⟩ := exists_ascendingField hfs
  have hcrit : ∀ x : X, ¬ IsCriticalPoint (𝓡∂ (m + 1)) f x → 0 < mvfderiv (𝓡∂ (m + 1)) f x (ξ x) :=
    fun x hx => hpos x fun h0 => hx
      ⟨hfs.mdifferentiableAt (by simp), ContinuousLinearMap.ext (DFunLike.congr_fun h0)⟩
  have hb : ∀ y, f (j y) = 1 := fun y => by
    obtain ⟨ε, hε, hout⟩ := hf.outCollar
    have h0 : (halfLineMk 0).1 0 = 0 := (BordismB.halfLine_coord_eq_zero_iff _).2 rfl
    have h1 := hout (halfLineMk 0, y) (h0.trans_lt hε)
    rw [h0, sub_zero] at h1
    exact (congrArg f (hc0 y)).symm.trans h1
  have hle : ∀ x, f x ≤ 1 := fun x => by
    by_cases hx : x ∈ (𝓡∂ (m + 1)).boundary X
    · obtain ⟨y, rfl⟩ := h.2.2.1.ge hx
      exact (hb y).le
    · exact (hf.mem_Ioo x hx).2.le
  refine ⟨ξ, hξ, fun y => ?_, {x | IsCriticalPoint (𝓡∂ (m + 1)) f x}, hf.finite_criticalPoints,
    fun p hp => hf.isInteriorPoint hp, fun x hx h0 => ?_⟩
  · have hy : (𝓡∂ (m + 1)).IsBoundaryPoint (j y) := h.2.2.1.le (mem_range_self y)
    have hd := hfs.mdifferentiableAt (x := j y) (by simp)
    have hpy := hcrit (j y) fun hcr =>
      ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hf.isInteriorPoint hcr) hy
    have hn : mvfderiv (𝓡∂ (m + 1)) (-f) (j y) (ξ (j y)) < 0 := by
      rw [mvfderiv_neg]
      exact neg_neg_of_pos hpy
    exact (isOutwardPointing_iff_mfderiv_neg hy hd.neg
      (fun x => neg_le_neg ((hle x).trans_eq (hb y).symm))
      (fun h0 => hn.ne (DFunLike.congr_fun h0 _)) _).2 hn
  · have := hcrit x hx
    rw [h0, map_zero] at this
    exact lt_irrefl _ this

end Manifold.Orientation

end
