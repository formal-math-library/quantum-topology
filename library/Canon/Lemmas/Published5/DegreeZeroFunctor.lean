/-
Vector spaces as graded vector spaces concentrated in degree zero.
-/
import Canon.GradedObject.ModuleCat
import Canon.Lemmas.CategoryTheory.GradedObjectSingle
import Mathlib.CategoryTheory.GradedObject.Braiding
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Vector spaces in degree zero

## Main definitions

* `Published5.inZero K`: the functor that puts a vector space in degree `0`, a braided monoidal
  functor to graded vector spaces.
* `Published5.evalZero K`: its right adjoint, the part of degree `0`.
-/

open CategoryTheory GradedObject.Monoidal

open scoped MonoidalCategory TensorProduct

universe u

noncomputable section

namespace Published5

variable (K : Type u) [Field K]

/-- The part of degree `0` of graded vector spaces. -/
def evalZero : GradedObject ℤ (ModuleCat.{u} K) ⥤ ModuleCat.{u} K :=
  GradedObject.eval 0

/-- The functor that puts a vector space in degree `0`. -/
def inZero : ModuleCat.{u} K ⥤ GradedObject ℤ (ModuleCat.{u} K) :=
  GradedObject.single₀ ℤ

/-- Taking the part of degree `0` is a lax monoidal functor. -/
instance laxMonoidalEvalZero : (evalZero K).LaxMonoidal where
  ε := (tensorUnit₀ (I := ℤ) (C := ModuleCat.{u} K)).inv
  μ V W := ιTensorObj V W 0 0 0 (add_zero 0)
  μ_natural_left {V V'} f W := by
    have h : ιTensorObj V W 0 0 0 (add_zero 0) ≫ tensorHom f (𝟙 W) 0 = _ :=
      ι_tensorHom f (𝟙 W) 0 0 0 (add_zero 0)
    refine Eq.trans ?_ h.symm
    rw [GradedObject.categoryOfGradedObjects_id, MonoidalCategory.tensorHom_id]
    rfl
  μ_natural_right {V V'} W f := by
    have h : ιTensorObj W V 0 0 0 (add_zero 0) ≫ tensorHom (𝟙 W) f 0 = _ :=
      ι_tensorHom (𝟙 W) f 0 0 0 (add_zero 0)
    refine Eq.trans ?_ h.symm
    rw [GradedObject.categoryOfGradedObjects_id, MonoidalCategory.id_tensorHom]
    rfl
  associativity V W U := by
    have h := ιTensorObj₃'_associator_hom V W U 0 0 0 0 (add_zero _)
    rw [ιTensorObj₃'_eq V W U 0 0 0 0 (add_zero _) 0 (add_zero 0),
      ιTensorObj₃_eq V W U 0 0 0 0 (add_zero _) 0 (add_zero 0), Category.assoc] at h
    exact h
  left_unitality V := by
    have h : (leftUnitor V).inv 0 ≫ (leftUnitor V).hom 0 = 𝟙 _ :=
      congrFun (leftUnitor V).inv_hom_id 0
    rw [leftUnitor_inv_apply, Category.assoc, Category.assoc, Iso.inv_comp_eq,
      Category.comp_id] at h
    exact h.symm
  right_unitality V := by
    have h : (rightUnitor V).inv 0 ≫ (rightUnitor V).hom 0 = 𝟙 _ :=
      congrFun (rightUnitor V).inv_hom_id 0
    rw [rightUnitor_inv_apply, Category.assoc, Category.assoc, Iso.inv_comp_eq,
      Category.comp_id] at h
    exact h.symm

/-- The functors that put a vector space in degree `0` and that take the part of degree `0` are
adjoint. -/
def adjunction : inZero K ⊣ evalZero K :=
  (GradedObject.nonempty_single_adj_eval (C := ModuleCat.{u} K) (0 : ℤ)).some

instance : IsIso (adjunction K).unit :=
  (adjunction K).isIso_unit_of_iso (GradedObject.singleCompEval _ 0)

variable {K}

/-- The parts of a vector space in degree `0` whose degree is not `0` are zero. -/
theorem subsingleton_inZero (X : ModuleCat.{u} K) (i : ℤ) (hi : i ≠ 0) :
    Subsingleton ((inZero K).obj X i) :=
  ModuleCat.subsingleton_of_isZero (GradedObject.isInitialSingleObjApply 0 X i hi).isZero

/-- The part of degree `0` of a tensor product of graded vector spaces, the first of which is
concentrated in degree `0`, is the tensor product of the parts of degree `0`. -/
theorem isIso_ιTensorObj {V : GradedObject ℤ (ModuleCat.{u} K)} (hV : ∀ i ≠ 0, Subsingleton (V i))
    (W : GradedObject ℤ (ModuleCat.{u} K)) : IsIso (ιTensorObj V W 0 0 0 (add_zero 0)) := by
  classical
  let p : tensorObj V W 0 ⟶ V 0 ⊗ W 0 := tensorObjDesc fun k l h =>
    if hk : k = 0 ∧ l = 0 then eqToHom (by rw [hk.1, hk.2]) else 0
  have hp : ιTensorObj V W 0 0 0 (add_zero 0) ≫ p = 𝟙 _ := by
    rw [ι_tensorObjDesc]
    simp
  refine ⟨p, hp, tensorObj_ext _ _ fun k l h => ?_⟩
  by_cases hk : k = 0
  · obtain rfl : l = 0 := by simpa [hk] using h
    subst hk
    rw [← Category.assoc, hp, Category.id_comp, Category.comp_id]
  · have := hV k hk
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    rw [Subsingleton.elim x 0, TensorProduct.zero_tmul, map_zero, map_zero]

/-- The tensor product of two graded vector spaces concentrated in degree `0` is concentrated in
degree `0`. -/
theorem subsingleton_tensorObj {V W : GradedObject ℤ (ModuleCat.{u} K)}
    (hV : ∀ i ≠ 0, Subsingleton (V i)) (hW : ∀ i ≠ 0, Subsingleton (W i)) (j : ℤ) (hj : j ≠ 0) :
    Subsingleton ((V ⊗ W) j) := by
  have h : 𝟙 (tensorObj V W j) = 0 := tensorObj_ext _ _ fun k l h => by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    by_cases hk : k = 0
    · have := hW l fun hl => hj (by rw [← h, hk, hl, add_zero])
      rw [Subsingleton.elim y 0, TensorProduct.tmul_zero, map_zero, map_zero]
    · have := hV k hk
      rw [Subsingleton.elim x 0, TensorProduct.zero_tmul, map_zero, map_zero]
  exact ModuleCat.subsingleton_of_isZero ((Limits.IsZero.iff_id_eq_zero _).2 h)

/-- A map of graded vector spaces concentrated in degree `0` is an isomorphism when its part of
degree `0` is. -/
theorem isIso_of_isIso_zero {V W : GradedObject ℤ (ModuleCat.{u} K)}
    (hV : ∀ i ≠ 0, Subsingleton (V i)) (hW : ∀ i ≠ 0, Subsingleton (W i)) (f : V ⟶ W)
    (hf : IsIso (f 0)) : IsIso f := by
  have : ∀ i, IsIso (f i) := fun i => by
    by_cases hi : i = 0
    · subst hi
      exact hf
    · have := hV i hi
      have := hW i hi
      exact ⟨0, ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _),
        ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩
  exact GradedObject.isIso_of_isIso_apply f

/-- Putting a vector space in degree `0` is an oplax monoidal functor. -/
instance oplaxMonoidalInZero : (inZero K).OplaxMonoidal :=
  (adjunction K).leftAdjointOplaxMonoidal

instance (X Y : ModuleCat.{u} K) : IsIso (Functor.OplaxMonoidal.δ (inZero K) X Y) := by
  refine isIso_of_isIso_zero (subsingleton_inZero _)
    (subsingleton_tensorObj (subsingleton_inZero X) (subsingleton_inZero Y)) _ ?_
  have h := (adjunction K).unit_app_tensor_comp_map_δ X Y
  have : IsIso (Functor.LaxMonoidal.μ (evalZero K) ((inZero K).obj X) ((inZero K).obj Y)) :=
    isIso_ιTensorObj (subsingleton_inZero X) _
  have h₁ : IsIso ((adjunction K).unit.app (X ⊗ Y) ≫ (evalZero K).map
      (Functor.OplaxMonoidal.δ (inZero K) X Y)) := by
    rw [h]
    infer_instance
  have h₂ := IsIso.of_isIso_comp_left ((adjunction K).unit.app (X ⊗ Y)) ((evalZero K).map
    (Functor.OplaxMonoidal.δ (inZero K) X Y))
  exact h₂

instance : IsIso (Functor.OplaxMonoidal.η (inZero K)) := by
  refine isIso_of_isIso_zero (subsingleton_inZero _) (subsingleton_inZero (𝟙_ _)) _ ?_
  have h := (adjunction K).unit_app_unit_comp_map_η
  have : IsIso (Functor.LaxMonoidal.ε (evalZero K)) :=
    inferInstanceAs (IsIso (tensorUnit₀ (I := ℤ) (C := ModuleCat.{u} K)).inv)
  have h₁ : IsIso ((adjunction K).unit.app (𝟙_ _) ≫ (evalZero K).map
      (Functor.OplaxMonoidal.η (inZero K))) := by
    rw [h]
    infer_instance
  have h₂ := IsIso.of_isIso_comp_left ((adjunction K).unit.app (𝟙_ _)) ((evalZero K).map
    (Functor.OplaxMonoidal.η (inZero K)))
  exact h₂

/-- Putting a vector space in degree `0` is a monoidal functor. -/
instance monoidalInZero : (inZero K).Monoidal :=
  .ofOplaxMonoidal (inZero K)

/-- Putting a vector space in degree `0` is a braided functor. -/
instance braidedInZero : (inZero K).Braided where
  braided X Y := by
    have h₁ : (inZero K).map (β_ X Y).hom ≫ Functor.OplaxMonoidal.δ (inZero K) Y X =
        Functor.OplaxMonoidal.δ (inZero K) X Y ≫
          (β_ ((inZero K).obj X) ((inZero K).obj Y)).hom := by
      refine ((adjunction K).homEquiv _ _).injective ?_
      have hμ : ιTensorObj ((inZero K).obj X) ((inZero K).obj Y) 0 0 0 (add_zero 0) ≫
          (braiding ((inZero K).obj X) ((inZero K).obj Y)).hom 0 =
            (β_ ((inZero K).obj X 0) ((inZero K).obj Y 0)).hom ≫
              ιTensorObj ((inZero K).obj Y) ((inZero K).obj X) 0 0 0 (add_zero 0) :=
        ι_tensorObjDesc (fun k l h => (β_ ((inZero K).obj X k) ((inZero K).obj Y l)).hom ≫
          ιTensorObj ((inZero K).obj Y) ((inZero K).obj X) l k 0 (by rw [add_comm, h])) 0 0 _
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, Functor.map_comp,
        Adjunction.unit_naturality_assoc, Adjunction.unit_app_tensor_comp_map_δ,
        Adjunction.unit_app_tensor_comp_map_δ_assoc, ← BraidedCategory.braiding_naturality_assoc]
      exact congrArg (((adjunction K).unit.app X ⊗ₘ (adjunction K).unit.app Y) ≫ ·) hμ.symm
    have h₂ : ∀ X Y, Functor.LaxMonoidal.μ (inZero K) X Y ≫ Functor.OplaxMonoidal.δ (inZero K) X Y =
        𝟙 _ := fun X Y => Functor.Monoidal.μ_δ (F := inZero K) X Y
    rw [← cancel_mono (Functor.OplaxMonoidal.δ (inZero K) Y X), Category.assoc, h₁, Category.assoc,
      h₂, Category.comp_id, reassoc_of% (h₂ X Y)]

end Published5
