/-
Horizontal arcs over the boundary of a surface, read in end charts.
-/
import Canon.Lemmas.Skein.Relative.Rails.SubArc
import Canon.Lemmas.MixedLemmas.Skein.EndCharts

/-!
# Horizontal arcs in end charts

A link of a marked surface ends on arcs of the thickened surface which lie over the boundary, near
the marked points.  Here such arcs are described by the coordinates of end charts when they are
horizontal: each runs at one height.

## Main definitions

* `MixedLemmas.Skein.endArc`: horizontal arcs over the boundary.

## Main results

* `MixedLemmas.Skein.isFramedPoints_endArc`: horizontal arcs at different heights are framed points.
-/

open scoped Manifold ContDiff Topology
open Set Filter _root_.Skein Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {r k : ℕ}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

namespace IsEndCharts

/-- The coordinate along the boundary is smooth on the domain of an end chart. -/
theorem contMDiffOn_snd (hκ : IsEndCharts o B κ) (i : Fin r) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => (κ i x).1 1) (κ i).source := by
  have h : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun z : EuclideanHalfSpace 2 => z.1 1 :=
    (show ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 1 by fun_prop).contMDiff.comp
      (𝓡∂ 2).contMDiff
  exact h.comp_contMDiffOn (hκ.isSmoothChart i).1

/-- The coordinate along the boundary is smooth on the part of the thickened surface over the
domain of an end chart. -/
theorem contMDiffAt_coord (hκ : IsEndCharts o B κ) {i : Fin r} {p : F × ℝ}
    (hp : p.1 ∈ (κ i).source) :
    ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : F × ℝ => (κ i p.1).1 1) p :=
  ((hκ.contMDiffOn_snd i).contMDiffAt ((κ i).open_source.mem_nhds hp)).comp p contMDiffAt_fst

end IsEndCharts

/-- The **horizontal arcs** at the heights `H` over the boundary of the surface, one for each
member of the list `β` of charts, run through by the coordinates `θ` along the boundary. -/
def endArc (κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (β : Fin k → Fin r)
    (H : Fin k → ℝ) (θ : Fin k → ℝ → ℝ) (e : Fin k) (t : ℝ) : F × ℝ :=
  ((κ (β e)).symm (halfPoint 0 (θ e t)), H e)

/-- Horizontal arcs at different heights over each marked point are framed points. -/
theorem isFramedPoints_endArc [T2Space F] (hκ : IsEndCharts o B κ) {β : Fin k → Fin r}
    {H : Fin k → ℝ} (hH : ∀ e e', β e = β e' → H e = H e' → e = e') {θ : Fin k → ℝ → ℝ}
    (hθ : ∀ e, IsSubArcParam (θ e)) :
    IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (endArc κ β H θ) := by
  suffices h : IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (endArc κ β H fun _ t => t) from
    h.comp_univ hθ
  have hsm : ∀ e, ContMDiff 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (endArc κ β H (fun _ t => t) e) :=
    fun e => (hκ.contMDiff_symm_halfPoint (β e)).prodMk contMDiff_const
  refine ⟨fun e => (hsm e).contMDiffOn, fun e t ht h0 => ?_, fun e e' t _ t' _ h => ?_,
    fun e t _ => ?_⟩
  · have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (endArc κ β H (fun _ t => t) e)
        (Icc (-1) 1) t 0 := h0 ▸ ((hsm e t).mdifferentiableAt
          (by simp)).mdifferentiableWithinAt.hasMFDerivWithinAt
    have h2 := (hκ.contMDiffAt_coord (i := β e) (p := endArc κ β H (fun _ t => t) e t)
      (hκ.symm_mem _ _)).mdifferentiableAt (by simp)
    have h3 := (h2.hasMFDerivAt.comp_hasMFDerivWithinAt t h1).hasFDerivWithinAt
    have h4 : (fun p : F × ℝ => (κ (β e) p.1).1 1) ∘ endArc κ β H (fun _ t => t) e = id :=
      funext fun s => by simp [endArc, hκ.apply_symm, halfPoint_val_one]
    rw [h4] at h3
    have h5 : HasFDerivWithinAt (id : ℝ → ℝ) (0 : ℝ →L[ℝ] ℝ) (Icc (-1) 1) t :=
      h3.congr_fderiv (ContinuousLinearMap.comp_zero _)
    exact zero_ne_one ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) t ht).eq_deriv _
      h5.hasDerivWithinAt (hasDerivWithinAt_id t (Icc (-1 : ℝ) 1)))
  · obtain ⟨h1, h2⟩ := hκ.eq_of_symm_eq (congrArg Prod.fst h)
    exact ⟨hH e e' h1 (congrArg Prod.snd h), h2⟩
  · rw [regionBoundary_univ_eq_boundary, ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨hκ.isBoundaryPoint _ _, mem_univ _⟩

/-- The framed points over the marked points are framed points. -/
theorem isFramedPoints_fibreEnds [T2Space F] (hκ : IsEndCharts o B κ) (β : Fin k → Fin r) :
    IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (fibreEnds κ β) :=
  isFramedPoints_endArc hκ (H := fun e => (e : ℝ) + 1) (θ := fun _ t => t)
    (fun _ _ _ h => Fin.ext (Nat.cast_injective (add_right_cancel h))) fun _ => isSubArcParam_id

end MixedLemmas.Skein
