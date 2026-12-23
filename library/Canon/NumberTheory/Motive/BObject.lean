import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Central.Defs
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Simple
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.TensorProduct.Maps

universe v u w

open CategoryTheory IntermediateField Limits
open scoped TensorProduct

namespace CategoryTheory

section BObject

variable (L : Type w) [CommRing L] (B : Type w) [Ring B] [Algebra L B]
  (C : Type u) [Category.{v} C] [Preadditive C] [Linear L C]

structure IsAlgebraAction (X : Action C B) : Prop where
  map_add : ∀ a b : B, X.ρ (a + b) = X.ρ a + X.ρ b
  commutes : ∀ r : L, X.ρ (algebraMap L B r) = algebraMap L (End X.V) r

abbrev BObject : Type _ := ObjectProperty.FullSubcategory (IsAlgebraAction L B C)

namespace BObject

variable {L B C}

def act (X : BObject L B C) : B →ₐ[L] End X.obj.V where
  toFun := X.obj.ρ
  map_one' := X.obj.ρ.map_one
  map_mul' := X.obj.ρ.map_mul
  map_zero' := by simpa only [add_zero, left_eq_add] using X.property.map_add 0 0
  map_add' := X.property.map_add
  commutes' := X.property.commutes

variable (L B C) in
def forget : BObject L B C ⥤ C := ObjectProperty.ι _ ⋙ Action.forget C B

instance centerLinear : Linear (Subalgebra.center L B) (BObject L B C) where
  homModule X Y :=
    { smul z f := ObjectProperty.homMk
        { hom := X.act z ≫ f.hom.hom
          comm b := by
            have hz : X.obj.ρ b ≫ X.act z = X.act z ≫ X.obj.ρ b := by
              change X.act z * X.act b = X.act b * X.act z
              rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp z.2 b]
            rw [reassoc_of% hz, f.hom.comm b, Category.assoc] }
      one_smul f := by
        ext1; ext1
        change X.act ((1 : Subalgebra.center L B) : B) ≫ f.hom.hom = f.hom.hom
        rw [OneMemClass.coe_one, map_one, End.one_def, Category.id_comp]
      mul_smul z z' f := by
        ext1; ext1
        change X.act ((z * z' : Subalgebra.center L B) : B) ≫ f.hom.hom =
          X.act z ≫ X.act z' ≫ f.hom.hom
        rw [mul_comm z z', MulMemClass.coe_mul, map_mul, End.mul_def, Category.assoc]
      smul_zero z := by
        ext1; ext1
        exact comp_zero
      smul_add z f g := by
        ext1; ext1
        exact Preadditive.comp_add _ _ _ _ _ _
      add_smul z z' f := by
        ext1; ext1
        change X.act ((z + z' : Subalgebra.center L B) : B) ≫ f.hom.hom =
          X.act z ≫ f.hom.hom + X.act z' ≫ f.hom.hom
        rw [AddMemClass.coe_add, map_add, Preadditive.add_comp]
      zero_smul f := by
        ext1; ext1
        change X.act ((0 : Subalgebra.center L B) : B) ≫ f.hom.hom = 0
        rw [ZeroMemClass.coe_zero, map_zero, zero_comp] }
  smul_comp _ _ _ _ _ _ := by
    ext1; ext1
    exact Category.assoc _ _ _
  comp_smul X Y _ f z g := by
    ext1; ext1
    change f.hom.hom ≫ Y.act z ≫ g.hom.hom = X.act z ≫ f.hom.hom ≫ g.hom.hom
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ g.hom.hom) (f.hom.comm z).symm

def centerHomAction (X : BObject L B C) (Y : C) :
    Subalgebra.center L B →ₐ[L] Module.End L (Y ⟶ X.obj.V) where
  toFun f := Linear.rightComp L Y (X.act f)
  map_one' := by
    ext g
    simp only [OneMemClass.coe_one, map_one, End.one_def, Linear.rightComp_apply,
      Category.comp_id, Module.End.one_apply]
  map_mul' f f' := by
    ext g
    simp only [MulMemClass.coe_mul, map_mul, End.mul_def, Linear.rightComp_apply,
      Module.End.mul_apply, Category.assoc]
  map_zero' := by
    ext g
    simp only [ZeroMemClass.coe_zero, map_zero, Linear.rightComp_apply, comp_zero,
      LinearMap.zero_apply]
  map_add' f f' := by
    ext g
    simp only [AddMemClass.coe_add, map_add, Linear.rightComp_apply, LinearMap.add_apply]
    exact Preadditive.comp_add (C := C) _ _ _ _ _ _
  commutes' r := by
    ext g
    simp only [Algebra.algebraMap_eq_smul_one, SetLike.val_smul, OneMemClass.coe_one, map_smul,
      map_one, End.one_def, Linear.rightComp_apply, LinearMap.smul_apply, Module.End.one_apply]
    exact (Linear.comp_smul _ _ _ g r (𝟙 _)).trans (by rw [Category.comp_id])

variable (L) in
def centerEndHomAction (Y X : C) :
    Subalgebra.center L (End Y) →ₐ[L] Module.End L (Y ⟶ X) where
  toFun m := Linear.leftComp L X (m : End Y)
  map_one' := by
    ext g
    simp only [OneMemClass.coe_one, End.one_def, Linear.leftComp_apply, Category.id_comp,
      Module.End.one_apply]
  map_mul' m m' := by
    rw [mul_comm m m']
    ext g
    simp only [MulMemClass.coe_mul, End.mul_def, Linear.leftComp_apply, Category.assoc,
      Module.End.mul_apply]
  map_zero' := by
    ext g
    simp only [ZeroMemClass.coe_zero, Linear.leftComp_apply, zero_comp, LinearMap.zero_apply]
  map_add' m m' := by
    ext g
    simp only [AddMemClass.coe_add, Linear.leftComp_apply, LinearMap.add_apply]
    exact Preadditive.add_comp (C := C) _ _ _ _ _ _
  commutes' r := by
    ext g
    simp only [Algebra.algebraMap_eq_smul_one, SetLike.val_smul, OneMemClass.coe_one, End.one_def,
      Linear.leftComp_apply, LinearMap.smul_apply, Module.End.one_apply]
    exact (Linear.smul_comp _ _ _ r (𝟙 _) g).trans (by rw [Category.id_comp])

def factorAction (X : BObject L B C) (Y : C) :
    Subalgebra.center L B ⊗[L] Subalgebra.center L (End Y) →ₐ[L] Module.End L (Y ⟶ X.obj.V) :=
  Algebra.TensorProduct.lift (centerHomAction X Y) (centerEndHomAction L Y X.obj.V)
    fun f m => LinearMap.ext fun g => by
      simp only [centerHomAction, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, centerEndHomAction, Module.End.mul_apply, Linear.leftComp_apply,
        Linear.rightComp_apply, Category.assoc]

def factorIdeal (X : BObject L B C) (Y : C) :
    Ideal (Subalgebra.center L B ⊗[L] Subalgebra.center L (End Y)) :=
  RingHom.ker (factorAction X Y)

abbrev factor (X : BObject L B C) (Y : C) : Type _ :=
  (Subalgebra.center L B ⊗[L] Subalgebra.center L (End Y)) ⧸ factorIdeal X Y

end BObject

end BObject

def IsIsotypicObjectOfType {D : Type u} [Category.{v} D] [HasZeroMorphisms D] (X Y : D) :
    Prop :=
  ∀ (S : D) [Simple S] (f : S ⟶ X), f ≠ 0 → Nonempty (S ≅ Y)

section SemisimpleAutPair

variable (L : Type u) [Field L]

def IsSemisimpleAutPair : ObjectProperty (Action (ModuleCat.{u} L) (Multiplicative ℤ)) :=
  fun X => Module.Finite L X.V ∧ Module.End.IsSemisimple (X.ρ (.ofAdd 1)).hom

abbrev SemisimpleAutPair : Type (u + 1) := (IsSemisimpleAutPair L).FullSubcategory

namespace SemisimpleAutPair

variable {L}

def aut (X : SemisimpleAutPair L) : Module.End L X.obj.V := (X.obj.ρ (.ofAdd 1)).hom

def of (V : Type u) [AddCommGroup V] [Module L V] [Module.Finite L V] (γ : (Module.End L V)ˣ)
    (hγ : (γ : Module.End L V).IsSemisimple) : SemisimpleAutPair L :=
  ⟨⟨ModuleCat.of L V, (Units.coeHom _).comp
    (zpowersHom _ (Units.map (ModuleCat.endRingEquiv (ModuleCat.of L V)).symm.toMonoidHom γ))⟩,
    ‹_›, by
      simp only [RingHom.toMonoidHom_eq_coe, RingEquiv.toRingHom_eq_coe, MonoidHom.coe_comp,
        Function.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_ofNat, pow_one,
        Units.coeHom_apply, Units.coe_map, MonoidHom.coe_coe, RingHom.coe_coe]
      exact hγ⟩

variable (L) (B : Type u) [Ring B] [Algebra L B] in
abbrev BObject : Type (u + 1) := CategoryTheory.BObject L B (SemisimpleAutPair L)

variable {K : Type u} [Field K] [Algebra L K]

noncomputable def ofElement (a : Kˣ) (ha : IsIntegral L (a : K)) : SemisimpleAutPair L :=
  haveI := adjoin.finiteDimensional ha
  have h0 : AdjoinSimple.gen L (a : K) ≠ 0 := fun h => a.ne_zero (by
    simpa only [Units.ne_zero, algebraMap_apply, AdjoinSimple.coe_gen, ZeroMemClass.coe_zero]
      using congrArg (algebraMap L⟮(a : K)⟯ K) h)
  of L⟮(a : K)⟯ (Units.map (Algebra.lmul L L⟮(a : K)⟯).toMonoidHom (Units.mk0 _ h0))
    (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (minpoly.irreducible ha).squarefree
      (by
        show Polynomial.aeval (Algebra.lmul L L⟮(a : K)⟯ (AdjoinSimple.gen L (a : K))) _ = 0
        rw [Polynomial.aeval_algHom_apply, aeval_gen_minpoly, map_zero]))

variable {B : Type u} [Ring B] [Algebra L B]

/-- `X` is the `B`-object `X_a` of an element `a`, for a finite-dimensional central simple algebra
`B` over `L`: it is simple, and its underlying object is isotypic of type `Y_a`. This determines `X`
up to isomorphism because `B` is central: over a larger centre the conjugates of `a` over `L` would
share their objects.
See more: Kottwitz, Points on some Shimura varieties over finite fields, §3, p. 385. -/
@[nolint unusedArguments]
def IsBObjectOfElement [IsSimpleRing B] [Algebra.IsCentral L B] [FiniteDimensional L B] (a : Kˣ)
    (ha : IsIntegral L (a : K)) (X : BObject L B) : Prop :=
  Simple X ∧ IsIsotypicObjectOfType ((BObject.forget L B _).obj X) (ofElement a ha)

/-- The `B`-object `X_a` of an element `a`, for a finite-dimensional central simple algebra `B` over
`L`. The hypothesis `h`, that there is one, always holds.
See more: Kottwitz, Points on some Shimura varieties over finite fields, §3, p. 385. -/
noncomputable def bObjectOfElement [IsSimpleRing B] [Algebra.IsCentral L B]
    [FiniteDimensional L B] (a : Kˣ) (ha : IsIntegral L (a : K))
    (h : ∃ X : BObject L B, IsBObjectOfElement a ha X) : BObject L B :=
  h.choose

end SemisimpleAutPair

end SemisimpleAutPair

end CategoryTheory
