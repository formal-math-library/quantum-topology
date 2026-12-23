/-
Flat one-forms on an open set and the curvature of forms with values in the algebra of a Lie group.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Lemmas.StatementNotions.FlatOneForm.Coordinates

/-!
# Flat one-forms and the curvature form

A one-form on an open subset of a normed space, with values in the Lie algebra of a Lie group, is
flat exactly when it is smooth and its curvature form vanishes.

* `SharedLemmasB.curvatureForm_modelSpace`: the curvature form on a normed space.
* `SharedLemmasB.isFlatOneForm_iff_curvatureForm`: flatness by the curvature form.
-/

open scoped Manifold ContDiff
open Set LieGroup StatementNotions

namespace SharedLemmasB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (I G) in
/-- On a normed space the curvature form of `α` is `∂ᵥ α(w) - ∂_w α(v) + [α(v), α(w)]`. -/
theorem curvatureForm_modelSpace (α : F → F →L[ℝ] E) (x v w : F) :
    curvatureForm I 𝓘(ℝ, F) (G := G) α x v w =
      @id (GroupLieAlgebra I G) (fderiv ℝ α x v w - fderiv ℝ α x w v) +
        ⁅@id (GroupLieAlgebra I G) (α x v), @id (GroupLieAlgebra I G) (α x w)⁆ := by
  have h : formInChart I 𝓘(ℝ, F) (G := G) α x = fun y ↦
      ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F) (F := E) (0 : Fin 1) (α y) := by
    funext y
    ext u
    simp only [formInChart, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ, mfderiv_id]
    rfl
  have r0 : Fin.removeNth (0 : Fin 2) ![v, w] = ![w] := by
    funext j
    fin_cases j
    rfl
  have r1 : Fin.removeNth (1 : Fin 2) ![v, w] = ![v] := by
    funext j
    fin_cases j
    rfl
  have hd : extDeriv (fun y ↦ ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F) (F := E)
      (0 : Fin 1) (α y)) x ![v, w] = fderiv ℝ α x v w - fderiv ℝ α x w v := by
    have hL := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F) (F := E)
      (0 : Fin 1)).toContinuousLinearEquiv.comp_fderiv (f := α) (x := x)
    have hL' : fderiv ℝ (fun y ↦ ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F)
      (F := E) (0 : Fin 1) (α y)) x = _ := hL
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, r0, r1,
      hL']
    simp [sub_eq_add_neg]
  simp only [curvatureForm, h, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
    modelWithCornersSelf_coe, Set.range_id, extDerivWithin_univ, hd]
  rfl

/-- **A one-form on an open subset of a normed space, with values in the Lie algebra of a Lie
group, is flat exactly when it is smooth and its curvature form vanishes on the set.** -/
theorem isFlatOneForm_iff_curvatureForm [FiniteDimensional ℝ E] [CompleteSpace E] {p : F → Prop}
    (hp : IsOpen {z | p z}) (α : F → F →L[ℝ] E) :
    @IsFlatOneForm ℝ _ F (GroupLieAlgebra I G) _ _ _ _ p (fun z u => α z u) ↔
      ContDiffOn ℝ ∞ α {z | p z} ∧
        ∀ z, p z → ∀ v w : F, (curvatureForm I 𝓘(ℝ, F) α z v w : GroupLieAlgebra I G) = 0 := by
  let b := Module.finBasis ℝ E
  let C : Fin (Module.finrank ℝ E) → (F →L[ℝ] E) →L[ℝ] F →L[ℝ] ℝ := fun i =>
    ContinuousLinearMap.compL ℝ F E ℝ (LinearMap.toContinuousLinearMap (b.coord i))
  have hsum : ∀ y : E, ∑ i, b.coord i y • b i = y := fun y => b.sum_repr y
  have key : ContDiffOn ℝ ∞ α {z | p z} →
      (IsFlatOneForm ℝ (L := GroupLieAlgebra I G) (fun (z : {z // p z}) u => α z u) ↔
        ∀ z, p z → ∀ v w : F, curvatureForm I 𝓘(ℝ, F) (G := G) α z v w = 0) := by
    intro hα
    have hd : ∀ z, p z → ∀ i, fderiv ℝ (fun w => C i (α w)) z = (C i).comp (fderiv ℝ α z) :=
      fun z hz i => ((C i).hasFDerivAt.comp z (hasFDerivAt_of_contDiffOn hp hα hz)).fderiv
    rw [isFlatOneForm_iff (L := GroupLieAlgebra I G) hp (T := fun i => b i)
      (f := fun i w => C i (α w)) (fun i => (C i).contDiff.comp_contDiffOn hα)
      fun z u => (hsum (α z u)).symm]
    refine Subtype.forall.trans (forall₂_congr fun z hz => forall₂_congr fun v w => ?_)
    rw [curvatureForm_modelSpace]
    refine Eq.congr (congrArg (· + _) ?_) rfl
    simp only [hd z hz]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (hsum (fderiv ℝ α z v w - fderiv ℝ α z w v))
    rw [map_sub]
    rfl
  refine ⟨fun h => ?_, fun h => (key h.1).2 h.2⟩
  have hα : ContDiffOn ℝ ∞ α {z | p z} := by
    obtain ⟨-, m, T, f, hf, hΩ⟩ := h
    let T' : Fin m → E := T
    refine (ContDiffOn.sum (s := Finset.univ) (f := fun i z => (f i z).smulRight (T' i))
      fun i _ => ((ContinuousLinearMap.smulRightL ℝ F E).flip (T' i)).contDiff.comp_contDiffOn
        (hf i)).congr fun z hz => ?_
    ext u
    refine (hΩ ⟨z, hz⟩ u u).1.trans ?_
    rw [sum_apply]
    rfl
  exact ⟨hα, (key hα).1 h⟩

end SharedLemmasB
