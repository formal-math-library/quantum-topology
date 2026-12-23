/-
The central objects of degree one with trivial action in the centre of Vec_G^ω.
-/
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.FunctorExamples
import Canon.Lemmas.TensorCat.GroupTheoretical.RepEquivalence
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.CategoryTheory.Monoidal.Fusion.Tannakian.Symmetric
import Canon.TensorCat.DrinfeldCenter
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The trivial objects of the centre of `Vec_G^ω`

The central objects of degree `1` on which the group acts trivially are the multiples of the
unit object. They are equivalent to `Rep(1)` and every object centralizes them
(`TensorCat.VecG.isTannakian_centerTrivial`, `TensorCat.VecG.centralizer_centerTrivial`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

open DrinfeldCenter

variable {k : Type u} [Field k] {G : Type} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The central objects of degree `1` with trivial action of the group. -/
def centerTrivial (k : Type u) [Field k] {G : Type} [Group G] (ω : mulCocycles₃ G kˣ) :
    ObjectProperty (DrinfeldCenter (VecG k ω)) :=
  fun X => centerDegreeOne k ω X ∧ ∀ g, centerNormMat X g = 1

/-- The unit object has trivial action. -/
theorem centerNormMat_unit (g : G) :
    centerNormMat (𝟙_ (DrinfeldCenter (VecG k ω))) g = 1 := by
  refine Matrix.ext fun a b => ?_
  rw [centerNormMat, Matrix.smul_apply, smul_eq_mul]
  refine (congrArg (_ * ·) (congrArg (fun t => mat t (a, PUnit.unit) (PUnit.unit, b))
    (congrArg Iso.hom (halfBraiding_unit (single k ω g))))).trans ?_
  refine (congrArg (_ * ·) (mat_leftUnitor_hom_comp _ _ _ _)).trans ?_
  obtain ⟨⟩ := a
  obtain ⟨⟩ := b
  refine Eq.trans ?_ (Matrix.one_apply_eq _).symm
  refine (congrArg (_ * ·) (congrArg (_ * ·) (mat_rightUnitor_inv _ _ _))).trans ?_
  refine (congrArg (_ * ·) (congrArg (_ * ·) (if_pos rfl))).trans ?_
  change ((ω.1 1 1 g * ω.1 g 1 1 : kˣ) : k) *
    ((((ω.1 1 1 g)⁻¹ : kˣ) : k) * (((ω.1 g 1 1)⁻¹ : kˣ) : k)) = 1
  rw [← Units.val_mul, ← Units.val_mul, mul_mul_mul_comm, mul_inv_cancel, mul_inv_cancel,
    mul_one, Units.val_one]

/-- The central objects with trivial underlying degree form a monoidal class. -/
instance centerTrivial_isMonoidal : (centerTrivial k ω).IsMonoidal where
  prop_unit := ⟨fun _ => rfl, centerNormMat_unit⟩
  prop_tensor X Y hX hY := ⟨(centerDegreeOne k ω).prop_tensor hX.1 hY.1, fun g => by
    classical
    refine Matrix.ext fun ⟨a, b⟩ ⟨c, d⟩ => ?_
    refine (centerNormMat_tensor hX.1 hY.1 g a b c d).trans ?_
    rw [hX.2 g, hY.2 g]
    by_cases h1 : a = c
    · subst h1
      by_cases h2 : b = d
      · subst h2
        refine Eq.trans ?_ (Matrix.one_apply_eq _).symm
        exact (congrArg₂ (· * ·) (Matrix.one_apply_eq a) (Matrix.one_apply_eq b)).trans (mul_one 1)
      · refine Eq.trans ?_ (Matrix.one_apply_ne fun h => h2 (congrArg Prod.snd h)).symm
        exact (congrArg (_ * ·) (Matrix.one_apply_ne h2)).trans (mul_zero _)
    · refine Eq.trans ?_ (Matrix.one_apply_ne fun h => h1 (congrArg Prod.fst h)).symm
      exact (congrArg (· * _) (Matrix.one_apply_ne h1)).trans (zero_mul _)⟩

/-- Every object centralizes the trivial objects. -/
theorem centralizer_centerTrivial : centralizer (centerTrivial k ω) = ⊤ := by
  funext Y
  exact propext ⟨fun _ => trivial, fun _ X hX =>
    ((centralize_degreeOne_left_iff hX.1 Y).2 fun y => hX.2 _).symm⟩

/-- The trivial objects form a Tannakian category, equivalent to the representations of the
trivial group. -/
theorem isTannakian_centerTrivial : IsTannakian k (centerTrivial k ω).FullSubcategory := by
  classical
  let e : ULift.{u} G ≃* G := MulEquiv.ulift
  let E := centerTrivial k ω
  let D := centerDegreeOne k ω
  let Φ : E.FullSubcategory ⥤ D.FullSubcategory := D.lift E.ι fun X => X.property.1
  let _ : Φ.Monoidal := SubcategoryLift.monoidal D E.ι fun X => X.property.1
  let _ : Φ.Braided :=
    { braided := fun X Y => D.ι.map_injective (by
        change Functor.LaxMonoidal.μ E.ι X Y ≫ E.ι.map (β_ X Y).hom =
          (β_ (E.ι.obj X) (E.ι.obj Y)).hom ≫ Functor.LaxMonoidal.μ E.ι Y X
        exact Functor.Braided.braided X Y) }
  have : Φ.Additive := SubcategoryLift.additive D E.ι fun X => X.property.1
  have : Φ.Linear k := SubcategoryLift.linear (k := k) D E.ι fun X => X.property.1
  let f : PUnit.{u + 1} →* ULift.{u} G := 1
  let R : FDRep k (ULift.{u} G) ⥤ FDRep k PUnit.{u + 1} := Action.res _ f
  let _ : R.Braided := FunctorExamples.resBraided (FGModuleCat k) f
  have : R.Additive := ⟨fun {_ _ _ _} => rfl⟩
  have : R.Linear k := ⟨fun {_ _} _ _ => rfl⟩
  let C : D.FullSubcategory ⥤ FDRep k (ULift.{u} G) := centerRepFunctor e
  let F : E.FullSubcategory ⥤ FDRep k PUnit.{u + 1} := (Φ ⋙ C) ⋙ R
  let _ : F.Braided := (inferInstance : ((Φ ⋙ C) ⋙ R).Braided)
  have : F.Linear k := (inferInstance : ((Φ ⋙ C) ⋙ R).Linear k)
  have : F.Faithful := ⟨fun {X Y f₁ f₂} h => E.hom_ext (congrArg (·.hom)
    (C.map_injective (Action.Hom.ext (congrArg Action.Hom.hom h :)) : Φ.map f₁ = Φ.map f₂))⟩
  have hid : ∀ (X : E.FullSubcategory) (g : ULift.{u} G) v,
      (C.obj (Φ.obj X)).ρ g v = v := fun X g v => by
    change Matrix.vecMul v (centerNormMat X.obj (e g)⁻¹) = v
    rw [X.property.2]
    exact Matrix.vecMul_one v
  have : F.Full := ⟨fun {X Y} φ => by
    let ψ : C.obj (Φ.obj X) ⟶ C.obj (Φ.obj Y) := fdRepHomOfLinearMap φ.hom.hom.hom fun g v =>
      (congrArg φ.hom.hom.hom (hid X g v)).trans (hid Y g _).symm
    obtain ⟨a, ha⟩ := C.map_surjective ψ
    exact ⟨ObjectProperty.homMk a.hom, Action.Hom.ext (congrArg Action.Hom.hom ha :)⟩⟩
  have : F.EssSurj := ⟨fun V => by
    let b := Module.finBasis k V
    let N : G →* Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k := 1
    refine ⟨⟨centerOfMat N, centerDegreeOne_centerOfMat N,
      fun g => (centerNormMat_centerOfMat N g).trans rfl⟩, ⟨(fdRepIsoOfLinearEquiv b.equivFun
        (fun g x => ?_)).symm⟩⟩
    rw [Subsingleton.elim g 1, map_one, map_one]
    rfl⟩
  have : F.IsEquivalence := { }
  exact ⟨PUnit.{u + 1}, inferInstance, inferInstance, F.asEquivalence,
    (inferInstance : F.Braided), (inferInstance : F.Linear k)⟩

variable [Finite G]

/-- Direct summands of trivial objects are trivial. -/
theorem centerTrivial_retract {X X' : DrinfeldCenter (VecG k ω)} (r : Retract X' X)
    (h : centerTrivial k ω X) : centerTrivial k ω X' := by
  refine ⟨(centralize_degreeOne_iff X').1 fun Z hZ =>
    (((centralize_degreeOne_iff X).2 h.1 Z hZ).symm.of_retract r).symm, fun g => ?_⟩
  have h1 : mat ((forget (VecG k ω)).map r.i) * mat ((forget (VecG k ω)).map r.r) = 1 := by
    rw [← mat_comp, ← Functor.map_comp, r.retract, CategoryTheory.Functor.map_id, mat_id]
  calc centerNormMat X' g
      = centerNormMat X' g * (mat ((forget (VecG k ω)).map r.i) *
          mat ((forget (VecG k ω)).map r.r)) := by rw [h1, Matrix.mul_one]
    _ = mat ((forget (VecG k ω)).map r.i) * centerNormMat X g *
          mat ((forget (VecG k ω)).map r.r) := by
        rw [← Matrix.mul_assoc, mat_mul_centerNormMat]
    _ = 1 := by rw [h.2 g, Matrix.mul_one, h1]

/-- Direct sums of two trivial objects are trivial. -/
theorem centerTrivial_binaryBicone {X Y : DrinfeldCenter (VecG k ω)} (b : BinaryBicone X Y)
    (hb : b.IsBilimit) (hX : centerTrivial k ω X) (hY : centerTrivial k ω Y) :
    centerTrivial k ω b.pt := by
  refine ⟨(centralize_degreeOne_iff b.pt).1 fun Z hZ => (Centralize.of_isBilimit (b := b.toBicone)
    (b.toBiconeIsBilimit.symm hb) fun j => ?_).symm, fun g => ?_⟩
  · cases j
    · exact ((centralize_degreeOne_iff X).2 hX.1 Z hZ).symm
    · exact ((centralize_degreeOne_iff Y).2 hY.1 Z hZ).symm
  have h1 : mat ((forget (VecG k ω)).map b.fst) * mat ((forget (VecG k ω)).map b.inl) +
      mat ((forget (VecG k ω)).map b.snd) * mat ((forget (VecG k ω)).map b.inr) = 1 := by
    rw [← mat_comp, ← mat_comp, ← Functor.map_comp, ← Functor.map_comp, ← mat_add,
      ← forget_map_add, IsBilimit.binary_total hb, CategoryTheory.Functor.map_id, mat_id]
  calc centerNormMat b.pt g = centerNormMat b.pt g * 1 := (Matrix.mul_one _).symm
    _ = 1 := by
      rw [← h1, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mat_mul_centerNormMat,
        ← mat_mul_centerNormMat, hX.2 g, hY.2 g, Matrix.mul_one, Matrix.mul_one]

end VecG

end TensorCat
