import Canon.StatementNotions.WebsterWilliamson.ScalarExtensionShift
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.IsTensorProduct

/-!
# Extensions of scalars from different rings

Let `O` be an algebra over `R`, and `A` an algebra over `O`. A functor from a category that is
linear over `R` to one that is linear over `O` gives a functor between the extensions of scalars to
`A`. It is an equivalence between the idempotent completions, if the maps in the target are unique
combinations of values with coefficients in a basis of `O`, and every object is a direct summand of
a value up to a scalar that is invertible in `A`.

## Main results

* `WebsterWilliamson.ScalarExtension.baseChange`: the functor.
* `WebsterWilliamson.ScalarExtension.isEquivalence_baseChange`: the equivalence.
-/

open CategoryTheory Limits Idempotents TensorProduct

noncomputable section

namespace WebsterWilliamson

/-- A map of modules is a base change, if every element of the target is a unique combination of
values with coefficients in a basis. -/
theorem isBaseChange_of_basis {R O M N ι : Type*} [CommRing R] [CommRing O] [Algebra R O]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] [Module O N] [IsScalarTower R O N]
    [Fintype ι] (b : Module.Basis ι R O) (t : M →ₗ[R] N)
    (h : ∀ g : N, ∃! f : ι → M, ∑ i, b i • t (f i) = g) : IsBaseChange O t := by
  classical
  let e := (equivFinsuppOfBasisLeft b (N := M)).trans (Finsupp.linearEquivFunOnFinite R M ι)
  have he (f : ι → M) : e.symm f = ∑ i, b i ⊗ₜ f i := by
    refine (equivFinsuppOfBasisLeft_symm_apply b _).trans ?_
    rw [Finsupp.sum_fintype _ _ fun i ↦ tmul_zero _ _]
    rfl
  refine (Function.Bijective.of_comp_iff _ e.symm.bijective).1
    ((congrArg Function.Bijective (funext fun f ↦ ?_)).mpr
      ((Function.bijective_iff_existsUnique fun f ↦ ∑ i, b i • t (f i)).2 h))
  rw [Function.comp_apply, he, map_sum]
  rfl

section

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) [F.Full] [F.Faithful]

/-- A direct summand of a value of a fully faithful functor on an idempotent complete category is
isomorphic to a value. -/
instance [IsIdempotentComplete C] : F.essImage.IsStableUnderRetracts where
  of_retract {X Y} r := by
    rintro ⟨Z, ⟨e⟩⟩
    let s := r.trans (.ofIso e.symm)
    obtain ⟨p, hp⟩ := F.map_surjective (s.r ≫ s.i)
    obtain ⟨W, i, q, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split Z p
      (F.map_injective (by simp [hp]))
    have h := (F.map_comp i q).symm.trans ((congrArg F.map h₁).trans (F.map_id W))
    have h' := (F.map_comp q i).symm.trans ((congrArg F.map h₂).trans hp)
    refine ⟨W, ⟨⟨F.map i ≫ s.r, s.i ≫ F.map q, ?_, ?_⟩⟩⟩
    · rw [Category.assoc, ← Category.assoc s.r, ← h', Category.assoc, h, reassoc_of% h]
    · rw [Category.assoc, reassoc_of% h', s.retract_assoc, s.retract]

instance : ((functorExtension₂ C D).obj F).Faithful where
  map_injective e := Karoubi.hom_ext _ _ (F.map_injective congr(Karoubi.Hom.f $e))

instance : ((functorExtension₂ C D).obj F).Full where
  map_surjective {P Q} g := by
    obtain ⟨f, hf⟩ := F.map_surjective g.f
    refine ⟨⟨f, F.map_injective ?_⟩, Karoubi.hom_ext _ _ hf⟩
    rw [F.map_comp, F.map_comp, hf]
    exact g.comm

/-- The extension of a fully faithful functor to idempotent completions is an equivalence, if every
object is a direct summand of a value of the functor. -/
theorem isEquivalence_functorExtension₂ (h : ∀ Y : D, ∃ X : C, Nonempty (Retract Y (F.obj X))) :
    ((functorExtension₂ C D).obj F).IsEquivalence where
  essSurj := ⟨fun Q ↦ by
    obtain ⟨X, ⟨r⟩⟩ := h Q.X
    exact ((functorExtension₂ C D).obj F).essImage.prop_of_retract
      (Q.retract.trans (r.map (toKaroubi D))) ⟨(toKaroubi C).obj X,
        ⟨((functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app F).app X⟩⟩⟩

end

namespace ScalarExtension

variable {R O A C D : Type*} [CommRing R] [CommRing O] [CommRing A] [Algebra R O] [Algebra R A]
  [Algebra O A] [IsScalarTower R O A] [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear R C] [Linear O D] (T : C ⥤ D) [T.Additive]
  (hT : ∀ {X Y : C} (r : R) (f : X ⟶ Y), T.map (r • f) = algebraMap R O r • T.map f)

variable (A) in
/-- A functor between categories that are linear over different rings, after extensions of
scalars. -/
def baseChange : ScalarExtension R A C ⥤ ScalarExtension O A D :=
  lift (T ⋙ of O A D) fun _ _ r f ↦ by
    rw [Functor.comp_map, hT, of_map_smul, ← IsScalarTower.algebraMap_apply]
    rfl

instance : (baseChange A T hT).Additive :=
  inferInstanceAs (lift _ _).Additive

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι R O)
  (h : ∀ {X Y : C} (g : T.obj X ⟶ T.obj Y), ∃! f : ι → (X ⟶ Y), ∑ i, b i • T.map (f i) = g)

include h in
/-- The functor is bijective on maps. -/
theorem bijective_baseChange_map (X Y : ScalarExtension R A C) :
    Function.Bijective ((baseChange A T hT).map : (X ⟶ Y) → _) := by
  let := Module.compHom (T.obj X.obj ⟶ T.obj Y.obj) (algebraMap R O)
  have : IsScalarTower R O (T.obj X.obj ⟶ T.obj Y.obj) := ⟨fun r x g ↦ by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let t : (X.obj ⟶ Y.obj) →ₗ[R] (T.obj X.obj ⟶ T.obj Y.obj) :=
    { toFun := T.map
      map_add' _ _ := T.map_add
      map_smul' := hT }
  have h' := (isBaseChange_of_basis b t h).comp
    (TensorProduct.isBaseChange O (T.obj X.obj ⟶ T.obj Y.obj) A)
  refine (congrArg Function.Bijective (funext fun f ↦ ?_)).mp h'.equiv.bijective
  induction f using hom_induction with
  | homMk a f => exact h'.equiv_tmul a f
  | add f g hf hg =>
    rw [Functor.map_add, ← hf, ← hg]
    exact map_add h'.equiv f g

include h in
/-- The functor is an equivalence between idempotent completions. -/
theorem isEquivalence_baseChange {d : O} (hd : IsUnit (algebraMap O A d))
    (h' : ∀ Y : D, ∃ (X : C) (i : Y ⟶ T.obj X) (r : T.obj X ⟶ Y), i ≫ r = d • 𝟙 Y) :
    ((functorExtension₂ _ _).obj (baseChange A T hT)).IsEquivalence := by
  have := bijective_baseChange_map (A := A) T hT b h
  have : (baseChange A T hT).Faithful := ⟨fun {X Y} _ _ e ↦ (this X Y).1 e⟩
  have : (baseChange A T hT).Full := ⟨fun {X Y} ↦ (bijective_baseChange_map T hT b h X Y).2⟩
  refine isEquivalence_functorExtension₂ _ fun Y ↦ ?_
  obtain ⟨X, i, r, hir⟩ := h' Y.obj
  obtain ⟨a, ha⟩ := hd.exists_right_inv
  refine ⟨(of R A C).obj X, ⟨⟨(of O A D).map i, homMk a r, ?_⟩⟩⟩
  refine (homMk_comp_homMk 1 a i r).trans ?_
  rw [hir, one_mul]
  refine (TensorProduct.smul_tmul d a (𝟙 Y.obj)).symm.trans ?_
  rw [Algebra.smul_def, ha]
  rfl

end ScalarExtension

end WebsterWilliamson
