import Canon.Other.Proofs.HigherCategory.Bordism.SmoothFamily
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Maps smooth along fibres coming from smooth maps
-/

namespace Canon.Bordism.IsSmoothAlongFibres

open scoped ContDiff
open Set

variable {E F Q P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [TopologicalSpace P]

/-- A smooth map of `E × Q` read with the second variable a continuous function of the parameter. -/
theorem of_contDiff_param {g : E × Q → F} (hg : ContDiff ℝ ∞ g) {φ : P → Q} (hφ : Continuous φ)
    (U : Set (E × P)) : IsSmoothAlongFibres (fun q : E × P ↦ g (q.1, φ q.2)) U := by
  refine ⟨fun q _ ↦ (hg.comp (contDiff_id.prodMk
    (contDiff_const (c := φ q.2)) : ContDiff ℝ ∞ fun e : E ↦ (e, φ q.2))).contDiffAt, fun i ↦ ?_⟩
  refine ((ContinuousMultilinearMap.continuous_precomp
    (fun _ : Fin i ↦ ContinuousLinearMap.inl ℝ E Q)).comp
      ((hg.continuous_iteratedFDeriv (m := i) (mod_cast le_top)).comp
        (continuous_fst.prodMk (hφ.comp continuous_snd)))).continuousOn.congr fun q _ ↦ ?_
  have h : (fun e ↦ g (e, φ q.2)) =
      (fun x ↦ g (x + (0, φ q.2))) ∘ ContinuousLinearMap.inl ℝ E Q := by
    funext e; simp
  dsimp only
  have hg' : ContDiff ℝ ∞ fun x ↦ g (x + ((0 : E), φ q.2)) :=
    hg.comp (contDiff_id.add (contDiff_const (c := ((0 : E), φ q.2))))
  rw [h, ContinuousLinearMap.iteratedFDeriv_comp_right _ hg' _ (i := i) (mod_cast le_top),
    iteratedFDeriv_comp_add_right']
  simp

/-- A map of the fibre alone is smooth along fibres where it is smooth. -/
theorem of_contDiffOn_fst {g : E → F} {U : Set E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) {W : Set (E × P)} (hW : ∀ q ∈ W, q.1 ∈ U) :
    IsSmoothAlongFibres (fun q : E × P ↦ g q.1) W := by
  refine ⟨fun q hq ↦ (hg q.1 (hW q hq)).contDiffAt (hU.mem_nhds (hW q hq)), fun i ↦ ?_⟩
  exact ((hg.continuousOn_iteratedFDerivWithin (m := i) (mod_cast le_top) hU.uniqueDiffOn).comp
    continuous_fst.continuousOn hW).congr fun q hq ↦
      (iteratedFDerivWithin_of_isOpen i hU (hW q hq)).symm

/-- A map that is jointly smooth on an open set of `E × Q` is smooth along `E`, continuously in
the second variable. -/
theorem of_contDiffOn_prod {g : E × Q → F} {U : Set (E × Q)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) : IsSmoothAlongFibres g U := by
  let V : Set ((E × Q) × Q) := {z | z.1 + (0, z.2) ∈ U}
  have hV : IsOpen V := hU.preimage (by fun_prop)
  have h : IsSmoothAlongFibres (fun z : (E × Q) × Q ↦ g (z.1 + (0, z.2))) V :=
    ⟨fun z hz ↦ ContDiffAt.comp z.1 (hg.contDiffAt (hU.mem_nhds hz))
      (contDiffAt_id.add (contDiffAt_const (c := ((0 : E), z.2)))), fun i ↦
    (((hg.continuousOn_iteratedFDerivWithin (m := i) (mod_cast le_top) hU.uniqueDiffOn).congr
      fun x hx ↦ (iteratedFDerivWithin_of_isOpen i hU hx).symm).comp
        (by fun_prop : Continuous fun z : (E × Q) × Q ↦ z.1 + (0, z.2)).continuousOn
          fun _ hz ↦ hz).congr fun z _ ↦ congrFun (iteratedFDeriv_comp_add_right' i
              ((0 : E), z.2)) z.1⟩
  simpa [V] using h.comp_right hV (ContinuousLinearMap.inl ℝ E Q)

end Canon.Bordism.IsSmoothAlongFibres
