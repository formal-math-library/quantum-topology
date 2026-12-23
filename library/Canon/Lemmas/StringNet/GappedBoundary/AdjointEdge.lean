/-
The resolutions of the edges that carry the adjoint of a loop.
-/
import Canon.Lemmas.StringNet.GappedBoundary.AdjointResolution
import Canon.Lemmas.StringNet.GappedBoundary.SpaceInner

/-!
# The resolutions of the adjoint of a loop

* `StringNet.dimRatio`: the square root of the ratio of the dimensions of two simple objects.
* `StringNet.sum_adjPair`, `StringNet.sum_boundaryAdjPair`: the morphisms that carry the adjoint of
  a loop, with these roots as factors, resolve the edges with the dual loop.
-/

universe v u v₂ u₂

noncomputable section

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.GappedBoundary
open DaggerCategory
open scoped ComplexOrder

/-- The square root of the ratio of the dimensions of two simple objects. -/
def dimRatio {D : Type*} [Category D] [Preadditive D] [Linear ℂ D]
    (tr : ∀ m : D, (m ⟶ m) →ₗ[ℂ] ℂ) (i j : SimpleClass D) : ℂ :=
  ((√(traceDim tr i) / √(traceDim tr j) : ℝ) : ℂ)

section Ratio

variable {D : Type*} [Category D] [Preadditive D] [Linear ℂ D] {tr : ∀ m : D, (m ⟶ m) →ₗ[ℂ] ℂ}
  (hpos : ∀ i : SimpleClass D, 0 < tr i.out (𝟙 i.out))

include hpos

/-- The dimension of a simple object, as a complex number. -/
theorem ofReal_traceDim (i : SimpleClass D) : (traceDim tr i : ℂ) = tr i.out (𝟙 i.out) :=
  Complex.ext rfl (Complex.pos_iff.1 (hpos i)).2

/-- The dimension of a simple object is positive. -/
theorem traceDim_pos (i : SimpleClass D) : 0 < traceDim tr i :=
  (Complex.pos_iff.1 (hpos i)).1

/-- The square of the square root of the ratio of the dimensions. -/
theorem dimRatio_mul_self (i j : SimpleClass D) :
    dimRatio tr i j * dimRatio tr i j = tr i.out (𝟙 _) / tr j.out (𝟙 _) := by
  rw [dimRatio, ← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (traceDim_pos hpos i).le,
    Real.mul_self_sqrt (traceDim_pos hpos j).le, Complex.ofReal_div, ofReal_traceDim hpos,
    ofReal_traceDim hpos]

/-- The ratio of the dimension of a simple object to itself. -/
theorem dimRatio_self (i : SimpleClass D) : dimRatio tr i i = 1 := by
  rw [dimRatio, div_self (Real.sqrt_pos.2 (traceDim_pos hpos i)).ne', Complex.ofReal_one]

end Ratio

/-- A multiple of a morphism before the inverse multiple of another. -/
theorem smul_comp_inv_smul {D : Type*} [Category D] [Preadditive D] [Linear ℂ D] {μ : ℂ}
    (hμ : μ ≠ 0) {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) : (μ • f) ≫ (μ⁻¹ • g) = f ≫ g := by
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hμ, one_smul]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C] [DaggerCategory C]

section Bulk

attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor
  IsFusion.toIsMultifusion

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Fintype (SimpleClass C)]
  {Λ : ModuleTrace ℂ C C} (hΛ : ∀ i : SimpleClass C, 0 < Λ.tr i.out (𝟙 i.out))
  (hr : IsRightTrace Λ) {μ : ℂ} (hμ : μ ≠ 0) (s : C)

include hΛ hr hμ

/-- The morphisms that carry the adjoint of a loop resolve the edge with the dual loop. -/
theorem sum_adjPair (q : EdgeSides) (y' : SimpleClass C) :
    ∑ y, ∑ i : Fin (edgeResolution ℂ s y y' q).length,
      (dimRatio Λ.tr y y' • adjPair μ q ((edgeResolution ℂ s y y' q).get i)).2 ≫
        (dimRatio Λ.tr y y' • adjPair μ q ((edgeResolution ℂ s y y' q).get i)).1 =
      𝟙 (pulled q (sᘁ : C) y'.out) := by
  simp only [Prod.smul_fst, Prod.smul_snd, Linear.smul_comp, Linear.comp_smul, smul_smul,
    dimRatio_mul_self hΛ]
  match q with
  | .away =>
    rw [Finset.sum_eq_single y']
    · refine (Finset.sum_congr rfl fun i _ => ?_).trans
        (show ∑ _ : Fin (edgeResolution ℂ s y' y' .away).length, 𝟙 y'.out = 𝟙 y'.out by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp [edgeResolution])
      obtain ⟨_, h₁, h₂⟩ := edgeResolution_away i
      rw [div_self (hΛ y').ne', one_smul]
      refine (congrArg₂ (fun f g => dagger f ≫ dagger g) h₂ h₁).trans ?_
      change dagger (𝟙 y'.out) ≫ dagger (𝟙 y'.out) = 𝟙 y'.out
      rw [dagger_id, Category.id_comp]
    · exact fun y _ hy => Finset.sum_eq_zero fun r _ =>
        absurd (edgeResolution_away r).1 hy.symm
    · simp
  | .left =>
    refine Eq.trans ?_ (sum_adjoint_resolution Λ.tr Λ.tr_comm hΛ y' ((sᘁ : C) ⊗ y'.out)
      (fun y => s ⊗ y.out) (fun y =>
        { toFun := rotInLeft
          map_add' := fun f g => by simp [rotInLeft]
          map_smul' := fun c f => by simp [rotInLeft] }) ?_ (fun y => rotOutLeft) ?_)
    · rfl
    · exact fun y f => exists_rotIn_eq (M := C) (s := s) (m := y.out) (m' := y'.out) f
    · intro y g h
      exact (congrArg (Λ.tr y.out) (rotIn_comp_rotOut (M := C) (s := s) (m := y.out) g h)).trans
        (Λ.tr_action s y.out (g ≫ h)).symm
  | .right =>
    refine Eq.trans ?_ (sum_adjoint_resolution Λ.tr Λ.tr_comm hΛ y' (y'.out ⊗ ((sᘁ : C)ᘁ : C))
      (fun y => y.out ⊗ (sᘁ : C)) (fun y =>
        { toFun := rotInRight
          map_add' := fun f g => by simp [rotInRight]
          map_smul' := fun c f => by simp [rotInRight] }) ?_ (fun y => rotOutRight) ?_)
    · exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => congrArg _
        (smul_comp_inv_smul hμ (rotOutRight _) (rotInRight _))
    · exact fun y f => exists_rotInRight_eq f
    · intro y g h
      exact (congrArg (Λ.tr y.out) (rotInRight_comp_rotOutRight g h)).trans
        (hr y.out (sᘁ : C) (g ≫ h)).symm
  | .both =>
    refine Eq.trans ?_ (sum_adjoint_resolution Λ.tr Λ.tr_comm hΛ y'
      ((sᘁ : C) ⊗ (y'.out ⊗ ((sᘁ : C)ᘁ : C))) (fun y => s ⊗ (y.out ⊗ (sᘁ : C))) (fun y =>
        { toFun := rotInBoth
          map_add' := fun f g => by simp [rotInBoth, rotInRight, rotInLeft]
          map_smul' := fun c f => by simp [rotInBoth, rotInRight, rotInLeft] }) ?_
      (fun y => rotOutBoth) ?_)
    · exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => congrArg _
        (smul_comp_inv_smul hμ (rotOutBoth _) (rotInBoth _))
    · exact fun y f => exists_rotInBoth_eq f
    · exact fun y g h => tr_rotInBoth_comp_rotOutBoth hr g h

end Bulk

section Boundary

variable {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M] [IsModuleCategory ℂ C M] [IsSemisimple M] [Fintype (SimpleClass M)]
  {Θ : ModuleTrace ℂ C M} (hΘ : ∀ i : SimpleClass M, 0 < Θ.tr i.out (𝟙 i.out)) (s : C)

include hΘ

omit [IsFusion ℂ C] [DaggerCategory C] in
/-- The morphisms that carry the adjoint of a loop resolve the boundary edge with the dual
loop. -/
theorem sum_boundaryAdjPair (b : Bool) (m' : SimpleClass M) :
    ∑ m, ∑ i : Fin (boundaryEdgeResolution ℂ s m m' b).length,
      (dimRatio Θ.tr m m' • boundaryAdjPair b ((boundaryEdgeResolution ℂ s m m' b).get i)).2 ≫
        (dimRatio Θ.tr m m' • boundaryAdjPair b ((boundaryEdgeResolution ℂ s m m' b).get i)).1 =
      𝟙 (boundaryPulled b (sᘁ : C) m'.out) := by
  simp only [Prod.smul_fst, Prod.smul_snd, Linear.smul_comp, Linear.comp_smul, smul_smul,
    dimRatio_mul_self hΘ]
  cases b
  · rw [Finset.sum_eq_single m']
    · refine (Finset.sum_congr rfl fun i _ => ?_).trans
        (show ∑ _ : Fin (boundaryEdgeResolution ℂ s m' m' false).length, 𝟙 m'.out = 𝟙 m'.out by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp [boundaryEdgeResolution])
      obtain ⟨_, h₁, h₂⟩ := boundaryEdgeResolution_away i
      rw [div_self (hΘ m').ne', one_smul]
      refine (congrArg₂ (fun f g => dagger f ≫ dagger g) h₂ h₁).trans ?_
      change dagger (𝟙 m'.out) ≫ dagger (𝟙 m'.out) = 𝟙 m'.out
      rw [dagger_id, Category.id_comp]
    · exact fun m _ hm => Finset.sum_eq_zero fun r _ =>
        absurd (boundaryEdgeResolution_away r).1 hm.symm
    · simp
  · refine Eq.trans ?_ (sum_adjoint_resolution Θ.tr Θ.tr_comm hΘ m' ((sᘁ : C) ⊙ₗ m'.out)
      (fun m => s ⊙ₗ m.out) (fun m =>
        { toFun := rotIn
          map_add' := fun f g => by
            simp [rotIn, ActionLinear.actionHomRight_add (k := ℂ)]
          map_smul' := fun c f => by simp [rotIn, ActionLinear.actionHomRight_smul] }) ?_
      (fun m => rotOut) ?_)
    · rfl
    · exact fun m f => exists_rotIn_eq f
    · intro m g h
      exact (congrArg (Θ.tr m.out) (rotIn_comp_rotOut g h)).trans
        (Θ.tr_action s m.out (g ≫ h)).symm

end Boundary

end StringNet
