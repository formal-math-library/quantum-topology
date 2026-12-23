/-
Lifting moves along coverings.
-/
import Canon.Lemmas.StableMappingClass.EarleEells.Move
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts of moves

A move over `ℝ × Q` which is the identity at time zero lifts along a smooth covering to a smooth
family of diffeomorphisms of the covering space, starting at the identity, which fixes the points
over points at rest.

## Main results

* `StableMappingClass.EarleEells.Move.exists_lift`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.EarleEells.Move

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace H Y] {π : Y → X}

/-- A continuous map into the source of a local diffeomorphism is smooth when its composite with
the local diffeomorphism is. -/
theorem contMDiff_of_comp_isLocalDiffeomorph {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace G Z] (hπ : IsLocalDiffeomorph I I ∞ π) {f : Z → Y} (hf : Continuous f)
    (h : ContMDiff J I ∞ (π ∘ f)) : ContMDiff J I ∞ f := by
  intro z
  set hz := hπ (f z)
  refine (hz.localInverse_contMDiffAt.comp z (h z)).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.preimage_mem_nhds
    (hz.localInverse.open_target.mem_nhds hz.localInverse_mem_target)] with w hw
  exact (hz.localInverse_left_inv hw).symm

omit [NormedSpace ℝ Q] in
/-- A continuous family of lifts of the paths of a family. -/
theorem exists_liftPaths (hc : IsCoveringMap π) {k : (ℝ × Q) × X → X} (hk : Continuous k)
    (h0 : ∀ q x, k ((0, q), x) = x) :
    ∃ L : (ℝ × Q) × Y → Y, Continuous L ∧
      (∀ u q y, π (L ((u, q), y)) = k ((Real.smoothTransition u, q), π y)) ∧
      ∀ u q y, u ≤ 0 → L ((u, q), y) = y := by
  let h : C(unitInterval × Q × Y, X) := ⟨fun a => k (((a.1 : ℝ), a.2.1), π a.2.2), hk.comp
    (((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd)).prodMk
      (hc.continuous.comp (continuous_snd.comp continuous_snd)))⟩
  let f : C(Q × Y, Y) := ⟨Prod.snd, continuous_snd⟩
  have hh : ∀ a, h (0, a) = π (f a) := fun a => h0 a.1 (π a.2)
  let τ : ℝ → unitInterval := fun u =>
    ⟨Real.smoothTransition u, Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hτ : Continuous τ := Real.smoothTransition.continuous.subtype_mk _
  refine ⟨fun w => hc.liftHomotopy h f hh (τ w.1.1, (w.1.2, w.2)),
    (ContinuousMap.continuous _).comp ((hτ.comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)),
    fun u q y => congrFun (hc.liftHomotopy_lifts h f hh) (τ u, (q, y)), fun u q y hu => ?_⟩
  have : τ u = 0 := Subtype.ext (Real.smoothTransition.zero_of_nonpos hu)
  change hc.liftHomotopy h f hh (τ u, (q, y)) = y
  rw [this]
  exact hc.liftHomotopy_zero h f hh (q, y)

/-- A move which is the identity at time zero lifts along a smooth covering. -/
theorem exists_lift (hc : IsCoveringMap π) (hπ : IsLocalDiffeomorph I I ∞ π)
    (K : Move I (ℝ × Q) X) (h0 : ∀ q x, K.toFun ((0, q), x) = x) :
    ∃ L L' : (ℝ × Q) × Y → Y, ContMDiff (𝓘(ℝ, ℝ × Q).prod I) I ∞ L ∧
      ContMDiff (𝓘(ℝ, ℝ × Q).prod I) I ∞ L' ∧ (∀ w y, L' (w, L (w, y)) = y) ∧
      (∀ w y, L (w, L' (w, y)) = y) ∧
      (∀ u q y, π (L ((u, q), y)) = K.toFun ((Real.smoothTransition u, q), π y)) ∧
      (∀ u q y, u ≤ 0 → L ((u, q), y) = y) ∧
      ∀ q y, (∀ s, K.toFun ((s, q), π y) = π y) → ∀ u, L ((u, q), y) = y := by
  obtain ⟨L, hL, hLπ, hL0⟩ := exists_liftPaths hc K.contMDiff_toFun.continuous h0
  obtain ⟨L', hL', hL'π, hL'0⟩ := exists_liftPaths hc K.contMDiff_invFun.continuous fun q x => by
    conv_lhs => rw [← h0 q x, K.left_inv]
  have hτ : ContMDiff (𝓘(ℝ, ℝ × Q).prod I) 𝓘(ℝ, ℝ × Q) ∞
      fun w : (ℝ × Q) × Y => (Real.smoothTransition w.1.1, w.1.2) :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff.comp
      contMDiff_fst
  have hsm : ∀ (k : (ℝ × Q) × X → X), ContMDiff (𝓘(ℝ, ℝ × Q).prod I) I ∞ k →
      ∀ (L : (ℝ × Q) × Y → Y), Continuous L →
      (∀ u q y, π (L ((u, q), y)) = k ((Real.smoothTransition u, q), π y)) →
      ContMDiff (𝓘(ℝ, ℝ × Q).prod I) I ∞ L := fun k hk L hL hLπ =>
    contMDiff_of_comp_isLocalDiffeomorph hπ hL <|
      (hk.comp (hτ.prodMk (hπ.contMDiff.comp contMDiff_snd))).congr
        fun w => hLπ w.1.1 w.1.2 w.2
  have hconst : ∀ (g : ℝ → Y) (y : Y), Continuous g → (∀ s, π (g s) = π y) → g 0 = y →
      ∀ u, g u = y := fun g y hg hgπ hg0 u =>
    congrFun (hc.eq_of_comp_eq hg continuous_const (funext hgπ) 0 hg0) u
  have hinv : ∀ (L L' : (ℝ × Q) × Y → Y), Continuous L → Continuous L' →
      ∀ (k k' : (ℝ × Q) × X → X), (∀ w x, k' (w, k (w, x)) = x) →
      (∀ u q y, π (L ((u, q), y)) = k ((Real.smoothTransition u, q), π y)) →
      (∀ u q y, π (L' ((u, q), y)) = k' ((Real.smoothTransition u, q), π y)) →
      (∀ u q y, u ≤ 0 → L ((u, q), y) = y) → (∀ u q y, u ≤ 0 → L' ((u, q), y) = y) →
      ∀ w y, L' (w, L (w, y)) = y := by
    intro L L' hL hL' k k' hkk h h' h0 h0' w y
    refine hconst (fun s => L' ((s, w.2), L ((s, w.2), y))) y (hL'.comp
      ((continuous_id.prodMk continuous_const).prodMk
        (hL.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)))) (fun s => ?_)
      (by simp [h0, h0']) w.1
    rw [h', h, hkk]
  refine ⟨L, L', hsm _ K.contMDiff_toFun L hL hLπ, hsm _ K.contMDiff_invFun L' hL' hL'π,
    hinv L L' hL hL' _ _ K.left_inv hLπ hL'π hL0 hL'0,
    hinv L' L hL' hL _ _ K.right_inv hL'π hLπ hL'0 hL0, hLπ, hL0, fun q y h u =>
      hconst (fun s => L ((s, q), y)) y
        (hL.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const))
        (fun s => (hLπ s q y).trans (h _)) (hL0 0 q y le_rfl) u⟩

end StableMappingClass.EarleEells.Move
