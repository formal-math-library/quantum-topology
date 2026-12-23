import Canon.Lemmas.StatementNotions.WebsterWilliamson.ScalarExtensionEquivalence
import Mathlib.CategoryTheory.CatCommSq
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Extensions of scalars along maps of algebras

A map of algebras over `R` gives a functor between the extensions of scalars of a category that is
linear over `R`. It is faithful, if the first algebra is a field.

## Main definitions

* `WebsterWilliamson.ScalarExtension.extend C φ`: the functor.
* `WebsterWilliamson.ScalarExtension.baseChangeComp`: composites of extensions of functors that are
  linear over different rings.
-/

open CategoryTheory Idempotents TensorProduct

noncomputable section

namespace WebsterWilliamson.ScalarExtension

section

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [Category* C] [Preadditive C] [Linear R C]

theorem rTensor_map₂_comp (φ : A →ₐ[R] B) {X Y Z : C} (f : A ⊗[R] (X ⟶ Y)) (g : A ⊗[R] (Y ⟶ Z)) :
    φ.toLinearMap.rTensor _ (map₂ (.mul R A) (Linear.comp X Y Z) f g) =
      map₂ (.mul R B) (Linear.comp X Y Z) (φ.toLinearMap.rTensor _ f)
        (φ.toLinearMap.rTensor _ g) := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
  | tmul a f =>
    induction g using TensorProduct.induction_on with
    | zero => simp
    | add g g' hg hg' => simp only [map_add, hg, hg']
    | tmul b g => exact congrArg (· ⊗ₜ[R] (f ≫ g)) (map_mul φ a b)

variable (C) in
/-- The extension of scalars along a map of algebras. -/
@[implicit_reducible]
def extend (φ : A →ₐ[R] B) : ScalarExtension R A C ⥤ ScalarExtension R B C where
  obj X := (of R B C).obj X.obj
  map f := φ.toLinearMap.rTensor _ f
  map_id X := congrArg (· ⊗ₜ 𝟙 X.obj) (map_one φ)
  map_comp := rTensor_map₂_comp φ

instance (φ : A →ₐ[R] B) : (extend C φ).Additive where
  map_add := map_add _ _ _

theorem extend_id : extend C (AlgHom.id R A) = 𝟭 _ :=
  Functor.hext (fun _ ↦ rfl) fun X Y f ↦ heq_of_eq (LinearMap.rTensor_id_apply (X.obj ⟶ Y.obj) A f)

theorem extend_comp {B' : Type*} [CommRing B'] [Algebra R B'] (φ : A →ₐ[R] B) (ψ : B →ₐ[R] B') :
    extend C (ψ.comp φ) = extend C φ ⋙ extend C ψ :=
  Functor.hext (fun _ ↦ rfl) fun X Y f ↦
    heq_of_eq (LinearMap.rTensor_comp_apply (X.obj ⟶ Y.obj) ψ.toLinearMap φ.toLinearMap f)

end

/-- The extension of scalars from a field is faithful. -/
instance {R A B C : Type*} [CommRing R] [Field A] [CommRing B] [Nontrivial B] [Algebra R A]
    [Algebra R B] [Category* C] [Preadditive C] [Linear R C] (φ : A →ₐ[R] B) :
    (extend C φ).Faithful where
  map_injective {X Y} := by
    let := φ.toRingHom.toAlgebra
    have : IsScalarTower R A B := .of_algebraMap_eq' φ.comp_algebraMap.symm
    obtain ⟨r, hr⟩ := (Algebra.linearMap A B).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (algebraMap A B).injective)
    refine Function.LeftInverse.injective
      (g := (r.restrictScalars R).rTensor (X.obj ⟶ Y.obj)) fun f ↦ ?_
    have h : r.restrictScalars R ∘ₗ φ.toLinearMap = .id := LinearMap.ext fun a ↦ congr($hr a)
    refine (LinearMap.rTensor_comp_apply _ _ _ f).symm.trans ?_
    rw [h]
    exact LinearMap.rTensor_id_apply _ _ f

variable {R O K C D : Type*} [CommRing R] [CommRing O] [CommRing K] [Algebra R O] [Algebra R K]
  [Algebra O K] [IsScalarTower R O K] [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear R C] [Linear O D] {T : C ⥤ D} [T.Additive]
  (hT : ∀ {X Y : C} (r : R) (f : X ⟶ Y), T.map (r • f) = algebraMap R O r • T.map f)

theorem baseChange_map_homMk {X Y : ScalarExtension R K C} (a : K) (f : X.obj ⟶ Y.obj) :
    (baseChange K T hT).map (homMk a f : X ⟶ Y) = homMk a (T.map f) :=
  congrArg (homMk · (T.map f)) (mul_one a)

/-- The extension of a functor commutes with the extensions of scalars along a map of algebras. -/
abbrev extendSquare {K' : Type*} [CommRing K'] [Algebra R K'] [Algebra O K'] [IsScalarTower R O K']
    (φ : K →ₐ[O] K') : CatCommSq (baseChange K T hT) (extend C (φ.restrictScalars R)) (extend D φ)
      (baseChange K' T hT) where
  iso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {X Y} f ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    induction f using hom_induction with
    | homMk a f =>
      exact (congrArg (extend D φ).map (baseChange_map_homMk hT a f)).trans
        (baseChange_map_homMk hT (φ a) f).symm
    | add f g hf hg =>
      exact (Functor.map_add _).trans ((congrArg₂ (· + ·) hf hg).trans (Functor.map_add _).symm)

/-- The extensions of functors that are linear over different rings compose as the functors do. -/
def baseChangeComp {O' D' : Type*} [CommRing O'] [Algebra O O'] [Algebra R O'] [Algebra O' K]
    [IsScalarTower O O' K] [IsScalarTower R O' K] [Category* D'] [Preadditive D'] [Linear O' D']
    {U : D ⥤ D'} {V : C ⥤ D'} [U.Additive] [V.Additive]
    (hU : ∀ {X Y : D} (r : O) (f : X ⟶ Y), U.map (r • f) = algebraMap O O' r • U.map f)
    (hV : ∀ {X Y : C} (r : R) (f : X ⟶ Y), V.map (r • f) = algebraMap R O' r • V.map f)
    (c : T ⋙ U ≅ V) : baseChange K T hT ⋙ baseChange K U hU ≅ baseChange K V hV :=
  NatIso.ofComponents (fun X ↦ (of O' K D').mapIso (c.app X.obj)) fun {X Y} f ↦ by
    induction f using hom_induction with
    | homMk a f =>
      have h : (baseChange K T hT ⋙ baseChange K U hU).map (homMk a f : X ⟶ Y) =
          homMk a (U.map (T.map f)) :=
        (congrArg (baseChange K U hU).map (baseChange_map_homMk hT a f)).trans
          (baseChange_map_homMk hU a (T.map f))
      rw [h, baseChange_map_homMk]
      exact congrArg₂ homMk (mul_comm a 1) (c.hom.naturality f)
    | add f g hf hg =>
      rw [Functor.map_add, Functor.map_add, Preadditive.add_comp, hf, hg, Preadditive.comp_add]

end WebsterWilliamson.ScalarExtension
