/-
The solutions whose flux is near a given number.
-/
import Canon.Lemmas.MonopoleFloer.Lines.StillCylinders
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLine
import Canon.Lemmas.SeibergWitten.VortexSurface.FluxCondition

/-!
# Regions of solutions with a given flux

We consider solutions on a cylinder for moving one-forms, and the flux of their curvature through
the velocity of the one-forms. The solutions for which this flux is near a given number are a
region. It moves smoothly with the one-forms, and it does not depend on the times when they rest.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.fluxBorder P s ξ φ R β`: the function that is not positive
  in the region.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.isCondition_fluxBorder`: the region moves smoothly.
* `FurtherProofs.MonopoleKnot.DataPath.fluxBorder_congr`: it depends on a piece of the path.
-/

open Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}

/-- The solutions whose flux is `φ`, up to `R`, are those where this function is not positive. The
small number `β` makes the border generic. -/
def fluxBorder (P : DataPath Y) (s : ℝ) (ξ : ℝ → Y → Fin 3 → ℝ) (φ R β : ℝ)
    (z : ℝ → MonopoleFloer.Field Y) : ℝ :=
  ((P.datum s).velocityFlux ξ z - φ) ^ 2 - R ^ 2 - β

/-- **The region of a family of lines** moves smoothly. -/
theorem isCondition_fluxBorder [MeasurableSpace Y] [BorelSpace Y] {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ}
    (hΞ : IsSmoothFunctionFamily fun x : ℝ × ℝ => Ξ x.1 x.2) {S : ℝ}
    (hS : ∀ u, (∀ t ≤ -S, Ξ u t = Ξ u (-S)) ∧ ∀ t ≥ S, Ξ u t = Ξ u S) {φ β : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hβ : ContDiff ℝ ∞ β) (R : ℝ) : (P.still s).theory.IsCondition fun u v =>
      fluxBorder P s (Ξ u) (φ u) R (β u) ((P.datum s).pathEquiv.symm v).2 := by
  borelize Y
  have h := ParametricManifoldIntegral.contMDiffOn_fderiv isOpen_univ
    (hΞ.contMDiffOn (s := univ ×ˢ univ))
  rw [univ_prod_univ, contMDiffOn_univ] at h
  have h1 (q : (ℝ × ℝ) × Y) : HasDerivAt (fun t => Ξ q.1.1 t q.2)
      (fderiv ℝ (fun z : ℝ × ℝ => Ξ z.1 z.2 q.2) q.1 (0, 1)) q.1.2 :=
    HasFDerivAt.comp_hasDerivAt (l := fun z : ℝ × ℝ => Ξ z.1 z.2 q.2) q.1.2
      (hΞ.differentiableAt q.2 q.1).hasFDerivAt
        ((hasDerivAt_const q.1.2 q.1.1).prodMk (hasDerivAt_id q.1.2))
  refine (isCondition_curvatureFlux (P := P.restPath s) (fun _ => rfl) (L := .rest le_rfl)
    (α := fun u t y => deriv (fun t => Ξ u t y) t)
    ((h.clm_apply (contMDiff_const (c := ((0, 1) : ℝ × ℝ)))).congr fun q => (h1 q).deriv)
    (R := S + 1) fun u t ht => funext fun y => ?_).comp
      (f := fun x : ℝ × ℝ => (x.2 - φ x.1) ^ 2 - R ^ 2 - β x.1) (by fun_prop)
  have h2 {c : Fin 3 → ℝ} (h : ∀ᶠ r in 𝓝 t, Ξ u r y = c) : deriv (fun t => Ξ u t y) t = 0 :=
    (Filter.EventuallyEq.deriv_eq h).trans (deriv_const _ _)
  rcases le_abs.1 ht with ht | ht
  · exact h2 ((lt_mem_nhds (by linarith : S < t)).mono fun r hr =>
      congrFun ((hS u).2 r (le_of_lt hr)) y)
  · exact h2 ((gt_mem_nhds (by linarith : t < -S)).mono fun r hr =>
      congrFun ((hS u).1 r (le_of_lt hr)) y)

/-- **The region reads the times** before the line rests. -/
theorem fluxBorder_congr {ξ : ℝ → Y → Fin 3 → ℝ} {S φ R β : ℝ} (hS : ∀ t ≥ S, ξ t = ξ S)
    {v w : ℝ → MonopoleFloer.Field Y} (h : ∀ t ≤ S, v t = w t) :
    fluxBorder P s ξ φ R β v = fluxBorder P s ξ φ R β w := by
  have h1 : (P.datum s).velocityFlux ξ v = (P.datum s).velocityFlux ξ w := by
    refine integral_congr_ae (.of_forall fun t => ?_)
    rcases le_or_gt t S with ht | ht
    · simp only [h t ht]
    · refine integral_congr_ae (.of_forall fun y => ?_)
      have h2 : deriv (fun t => ξ t y) t = 0 := (Filter.EventuallyEq.deriv_eq
        ((lt_mem_nhds ht).mono fun r hr => congrFun (hS r (le_of_lt hr)) y)).trans
          (deriv_const _ _)
      simp only [h2, zero_dotProduct]
  simp only [fluxBorder, h1]

end FurtherProofs.MonopoleKnot.DataPath
