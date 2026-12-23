import Canon.Bridge.Proofs.Export.Skein.ReturningArc.EndExchange
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.HeightWindow

/-!
# Shifting the ends of two standing strands

Over a half-plane chart at the boundary of a surface, a change of heights brings two strands which
stand in a slanted plane to the heights of the standard pictures of the state exchange relation.

## Main definitions and results

* `Published3.Links.Tangles.IsEndShift`: the change of heights.
* `Published3.Links.Tangles.exists_isEndShift`: it exists.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Skein (halfPlanePt)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {ψ : EuclideanHalfSpace 2 → F} {c ρ w : ℝ}

/-- The change of heights `f` brings the points of height `c - ρ b`, over the points `(a, b)` of the
chart near the boundary, to the height `c - 2 w`, and at the boundary to the height `c - 8 w b`.
It keeps the heights far from `c` and those over other components of the boundary. -/
structure IsEndShift (ψ : EuclideanHalfSpace 2 → F) (c ρ w : ℝ) (f : F × ℝ → ℝ) : Prop where
  contMDiff : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f
  deriv_pos : ∀ x z, 0 < deriv (fun t => f (x, t)) z
  apply_chart : ∀ a b s, 0 ≤ a → a ≤ 3 / 4 → |b| ≤ 1 / 4 → |s| ≤ 1 →
    f (ψ (halfPlanePt a b), c - ρ * b + w * s) =
      c - 2 * w + 2 * w * (Real.smoothTransition (1 - 4 * a) * (1 - 4 * b)) + w * s
  apply_far : ∀ x z, 7 / 8 * ρ ≤ |z - c| → f (x, z) = z
  apply_other : ∀ x ∈ (𝓡∂ 2).boundary F, connectedComponentIn ((𝓡∂ 2).boundary F) x ≠
    connectedComponentIn ((𝓡∂ 2).boundary F) (ψ (halfPlanePt 0 0)) → ∀ z, f (x, z) = z

/-- The shift in the coordinates of the chart. -/
def endShift (ρ w : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.smoothTransition (16 - 20 * v 0) * Real.smoothTransition (5 - 64 * v 1 ^ 2) *
    (ρ * v 1 - 2 * w + 2 * w * (Real.smoothTransition (1 - 4 * v 0) * (1 - 4 * v 1)))

theorem contDiff_endShift : ContDiff ℝ ∞ (endShift ρ w) := by
  unfold endShift
  have := Real.smoothTransition.contDiff (n := ⊤)
  fun_prop

theorem endShift_eq {v : EuclideanSpace ℝ (Fin 2)} (h0 : v 0 ≤ 3 / 4) (h1 : |v 1| ≤ 1 / 4) :
    endShift ρ w v =
      ρ * v 1 - 2 * w + 2 * w * (Real.smoothTransition (1 - 4 * v 0) * (1 - 4 * v 1)) := by
  have h2 := abs_le.1 h1
  rw [endShift, Real.smoothTransition.one_of_one_le (x := 16 - 20 * v 0) (by linarith),
    Real.smoothTransition.one_of_one_le (x := 5 - 64 * v 1 ^ 2) (by nlinarith)]
  ring

theorem endShift_eq_zero {v : EuclideanSpace ℝ (Fin 2)} (h : 4 / 5 ≤ v 0 ∨ 1 / 2 ≤ |v 1|) :
    endShift ρ w v = 0 := by
  rcases h with h | h
  · rw [endShift, Real.smoothTransition.zero_of_nonpos (x := 16 - 20 * v 0) (by linarith)]
    ring
  · have h1 : 1 / 4 ≤ v 1 ^ 2 := by
      rw [← sq_abs]
      nlinarith
    rw [endShift, Real.smoothTransition.zero_of_nonpos (x := 5 - 64 * v 1 ^ 2) (by linarith)]
    ring

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : Manifold.Orientation (𝓡∂ 2) F}

/-- **The change of heights exists.** -/
theorem exists_isEndShift (hψ : Canon.Skein.IsPositiveHalfPlaneChart o.toOther ψ) (hρ : 0 < ρ)
    (hw : 0 < w) (hwρ : w ≤ ρ / 24) : ∃ f, IsEndShift ψ c ρ w f := by
  set G : EuclideanHalfSpace 2 → ℝ := fun x => endShift ρ w x.1 with hG
  set K : Set (EuclideanHalfSpace 2) :=
    (fun q : ℝ × ℝ => halfPlanePt q.1 q.2) '' (Icc 0 1 ×ˢ Icc (-1) 1) with hK
  have hKc : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image Skein.continuous_halfPlanePt
  have hGs : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ G := contDiff_endShift.contMDiff.comp (𝓡∂ 2).contMDiff
  have h0 : ∀ x, x ∉ K → G x = 0 := fun x hx => by
    refine endShift_eq_zero ?_
    by_contra! h
    refine hx ⟨(x.1 0, x.1 1), ⟨⟨x.2, by linarith [h.1]⟩, ?_⟩, Export.halfPlanePt_coords x⟩
    exact abs_le.1 (by linarith [h.2])
  obtain ⟨A, hA⟩ := hKc.exists_bound_of_continuousOn hGs.continuous.continuousOn
  have hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ (extend ψ G 0) := Export.contMDiff_extend_chart hψ hGs hKc h0
  have hgψ : ∀ x, extend ψ G 0 (ψ x) = G x := fun x => hψ.1.injective.extend_apply _ _ x
  have hgA : ∀ y, |extend ψ G 0 y| ≤ max A 0 := fun y => by
    by_cases hy : y ∈ range ψ
    · obtain ⟨x, rfl⟩ := hy
      rw [hgψ]
      by_cases hx : x ∈ K
      · exact (hA x hx).trans (le_max_left _ _)
      · rw [h0 x hx, abs_zero]
        exact le_max_right _ _
    · rw [extend_apply' _ _ _ hy, Pi.zero_apply, abs_zero]
      exact le_max_right _ _
  obtain ⟨f, hf, hpos, h1, h2, h3⟩ := exists_heightShift hg hgA c (r := 5 / 8 * ρ) (R := 7 / 8 * ρ)
    (by positivity) (by linarith)
  refine ⟨f, hf, hpos, fun a b s ha ha' hb hs => ?_, h2, fun x hx hne z => h3 x z ?_⟩
  · have hv0 : (halfPlanePt a b).1 0 = a := max_eq_left ha
    have hv1 : (halfPlanePt a b).1 1 = b := rfl
    have e : extend ψ G 0 (ψ (halfPlanePt a b)) =
        ρ * b - 2 * w + 2 * w * (Real.smoothTransition (1 - 4 * a) * (1 - 4 * b)) := by
      rw [hgψ]
      refine (endShift_eq (by rwa [hv0]) (by rwa [hv1])).trans ?_
      rw [hv0, hv1]
    have hb' := abs_le.1 hb
    have hs' := abs_le.1 hs
    have ht0 := Real.smoothTransition.nonneg (1 - 4 * a)
    have ht1 := Real.smoothTransition.le_one (1 - 4 * a)
    rw [h1, e]
    · ring
    · have h4 : |c - ρ * b + w * s - c| ≤ ρ / 4 + w := by
        rw [abs_le]
        constructor <;> nlinarith
      have h5 : |extend ψ G 0 (ψ (halfPlanePt a b))| ≤ ρ / 4 + 2 * w := by
        have h6 : 0 ≤ Real.smoothTransition (1 - 4 * a) * (1 - 4 * b) :=
          mul_nonneg ht0 (by linarith)
        have h7 : Real.smoothTransition (1 - 4 * a) * (1 - 4 * b) ≤ 2 := by nlinarith
        rw [e, abs_le]
        constructor <;> nlinarith
      linarith
  · by_cases hxr : x ∈ range ψ
    · obtain ⟨y, rfl⟩ := hxr
      refine absurd ?_ hne
      have hy : y = halfPlanePt 0 (y.1 1) :=
        Skein.halfPlane_ext ((hψ.zero_of_isBoundaryPoint hx).trans (max_self 0).symm) rfl
      rw [hy]
      exact Export.connectedComponentIn_halfPlanePt hψ _ _
    · rw [extend_apply' _ _ _ hxr, Pi.zero_apply]

end Published3.Links.Tangles
