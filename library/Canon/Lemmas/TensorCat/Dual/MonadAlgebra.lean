/-
The algebras of a right exact linear monad on a finite linear abelian category form a finite
linear abelian category.
-/
import Canon.Lemmas.TensorCat.Finite.Morita
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Preadditive.EilenbergMoore

/-!
# Algebras of a right exact linear monad

Let `T` be a monad on a `k`-linear abelian category `M` whose functor is additive,
`k`-linear and right exact. Its category of algebras (Mathlib's `Monad.Algebra`, with the
preadditive structure `Monad.algebraPreadditive`) is then a `k`-linear abelian category, the
forgetful functor is exact, and the free functor sends projective objects to projective
objects. If `M` is a finite linear abelian category, so is the category of algebras.

* `TensorCat.MonadAlgebra.linear`: the `k`-linear structure on the category of algebras.
* `TensorCat.MonadAlgebra.abelian`: the abelian structure.
* `TensorCat.MonadAlgebra.isFiniteAbelian`: the category of algebras is a finite linear
  abelian category when `M` is.
* `TensorCat.IsFiniteAbelian.of_projective_detecting`: a linear abelian category with
  finite-dimensional morphism spaces and a projective object that detects zero objects is a
  finite linear abelian category.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

section Generator

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

/-- A `k`-linear abelian category with finite-dimensional morphism spaces and a projective
object that detects zero objects is a finite linear abelian category: it is equivalent to
the category of finitely generated modules over the finite-dimensional algebra of
endomorphisms of that object. -/
theorem IsFiniteAbelian.of_projective_detecting (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y))
    (Z : C) [Projective Z] (hdet : ∀ X : C, (∀ g : Z ⟶ X, g = 0) → IsZero X) :
    IsFiniteAbelian k C := by
  have hE : Module.Finite k (End Z) := hfin Z Z
  have hA : Module.Finite k (End Z)ᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End Z))
  have hN : IsNoetherianRing (End Z)ᵐᵒᵖ := IsNoetherianRing.of_finite k _
  have hW : ∀ W : C, Module.Finite k (Z ⟶ W) := fun W => hfin Z W
  have hid : Function.Bijective (AlgHom.id k (End Z)ᵐᵒᵖ) := Function.bijective_id
  let e := FiniteModules.moritaEquivalence k Z (AlgHom.id k (End Z)ᵐᵒᵖ) hid hdet
  have h1 : e.symm.functor.Additive :=
    FiniteModules.actionTensor_additive k Z (AlgHom.id k (End Z)ᵐᵒᵖ)
  have h2 : e.symm.functor.Linear k :=
    FiniteModules.actionTensor_linear k Z (AlgHom.id k (End Z)ᵐᵒᵖ)
  have h3 : IsFiniteAbelian k (FGModuleCat.{v} (End Z)ᵐᵒᵖ) :=
    FiniteModules.isFiniteAbelian k (End Z)ᵐᵒᵖ
  exact IsFiniteAbelian.of_equivalence k e.symm

end Generator

namespace MonadAlgebra

section Limits

variable {M : Type u} [Category.{v} M] [Abelian M] (T : Monad M)

/-- The category of algebras of a monad on an abelian category has finite limits. -/
theorem hasFiniteLimits : HasFiniteLimits T.Algebra :=
  ⟨fun _ _ _ => ⟨fun D => Monad.hasLimit_of_comp_forget_hasLimit D⟩⟩

/-- The category of algebras of a right exact monad on an abelian category has finite
colimits. -/
theorem hasFiniteColimits [PreservesFiniteColimits (T : M ⥤ M)] :
    HasFiniteColimits T.Algebra :=
  ⟨fun _ _ _ => ⟨fun D => Monad.forget_creates_colimits_of_monad_preserves D⟩⟩

/-- The forgetful functor from the algebras of a right exact monad preserves finite
colimits. -/
theorem preservesFiniteColimits_forget [PreservesFiniteColimits (T : M ⥤ M)] :
    PreservesFiniteColimits T.forget :=
  ⟨fun _ _ _ => ⟨inferInstance⟩⟩

omit [Abelian M] in
/-- A functor to the algebras of a right exact monad preserves finite colimits as soon as its
composite with the forgetful functor does: the forgetful functor creates finite colimits. -/
theorem preservesFiniteColimits_of_comp_forget [PreservesFiniteColimits (T : M ⥤ M)]
    {J : Type*} [Category J] (F : J ⥤ T.Algebra) [PreservesFiniteColimits (F ⋙ T.forget)] :
    PreservesFiniteColimits F :=
  ⟨fun _ _ _ => preservesColimitsOfShape_of_reflects_of_preserves F T.forget⟩

end Limits

section Abelian

variable {M : Type u} [Category.{v} M] [Abelian M] (T : Monad M)
  [Functor.Additive (T : M ⥤ M)] [PreservesFiniteColimits (T : M ⥤ M)]

/-- The category of algebras of an additive right exact monad on an abelian category is
abelian, with the preadditive structure `Monad.algebraPreadditive`. -/
@[reducible]
noncomputable def abelian : Abelian T.Algebra :=
  haveI := hasFiniteLimits T
  haveI := hasFiniteColimits T
  haveI := preservesFiniteColimits_forget T
  haveI : ∀ {X Y : T.Algebra} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) :=
    fun {X Y} f => by
      have e := Abelian.PreservesCoimageImageComparison.iso T.forget f
      have h : IsIso (T.forget.map (Abelian.coimageImageComparison f)) :=
        ((MorphismProperty.isomorphisms M).arrow_mk_iso_iff e).2
          (inferInstance : IsIso (Abelian.coimageImageComparison (T.forget.map f)))
      exact isIso_of_reflects_iso _ T.forget
  Abelian.ofCoimageImageComparisonIsIso

/-- The abelian structure of the category of algebras extends its preadditive structure. -/
theorem abelian_toPreadditive : (abelian T).toPreadditive = Monad.algebraPreadditive M T :=
  rfl

end Abelian

section Linear

variable (k : Type w) [Field k] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  (T : Monad M) [Functor.Additive (T : M ⥤ M)] [Functor.Linear k (T : M ⥤ M)]

/-- The category of algebras of a `k`-linear monad on a `k`-linear category is `k`-linear:
a scalar multiple of a morphism of algebras is a morphism of algebras. -/
@[reducible]
def linear : Linear k T.Algebra where
  homModule X Y :=
    { smul := fun c f =>
        { f := c • f.f
          h := by rw [Functor.map_smul, Linear.smul_comp, f.h, Linear.comp_smul] }
      one_smul := fun f => Monad.Algebra.Hom.ext (one_smul k f.f)
      mul_smul := fun c c' f => Monad.Algebra.Hom.ext (mul_smul c c' f.f)
      smul_zero := fun c => Monad.Algebra.Hom.ext (smul_zero c)
      smul_add := fun c f g => Monad.Algebra.Hom.ext (smul_add c f.f g.f)
      add_smul := fun c c' f => Monad.Algebra.Hom.ext (add_smul c c' f.f)
      zero_smul := fun f => Monad.Algebra.Hom.ext (zero_smul k f.f) }
  smul_comp _ _ _ c f g := Monad.Algebra.Hom.ext (Linear.smul_comp _ _ _ c f.f g.f)
  comp_smul _ _ _ f c g := Monad.Algebra.Hom.ext (Linear.comp_smul _ _ _ f.f c g.f)

attribute [local instance] linear

/-- The forgetful functor from the algebras of a linear monad is linear. -/
theorem forget_linear : T.forget.Linear k :=
  ⟨fun _ _ => rfl⟩

/-- A functor to the algebras of an additive monad is additive as soon as its composite with
the forgetful functor is. -/
theorem additive_of_comp_forget {J : Type*} [Category J] [Preadditive J] (F : J ⥤ T.Algebra)
    [(F ⋙ T.forget).Additive] : F.Additive :=
  ⟨fun {_ _ f g} => Monad.Algebra.Hom.ext ((F ⋙ T.forget).map_add (f := f) (g := g))⟩

/-- A functor to the algebras of a linear monad is linear as soon as its composite with the
forgetful functor is. -/
theorem linear_of_comp_forget {J : Type*} [Category J] [Preadditive J] [Linear k J]
    (F : J ⥤ T.Algebra) [(F ⋙ T.forget).Additive] [(F ⋙ T.forget).Linear k] : F.Linear k :=
  ⟨fun f c => Monad.Algebra.Hom.ext ((F ⋙ T.forget).map_smul c f)⟩

/-- The morphisms between two algebras form a finite-dimensional space when the morphisms
between the underlying objects do. -/
theorem finite_hom (X Y : T.Algebra) [Module.Finite k (X.A ⟶ Y.A)] :
    Module.Finite k (X ⟶ Y) := by
  let φ : (X ⟶ Y) →ₗ[k] (X.A ⟶ Y.A) :=
    { toFun := fun f => f.f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective φ fun f g h => Monad.Algebra.Hom.ext h

end Linear

section Finite

variable (k : Type w) [Field k] {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]
  (T : Monad M) [Functor.Additive (T : M ⥤ M)] [Functor.Linear k (T : M ⥤ M)]
  [PreservesFiniteColimits (T : M ⥤ M)]

attribute [local instance] linear abelian

/-- The free algebra on a projective object is projective, for a right exact monad on an
abelian category. -/
theorem projective_free (Z : M) [Projective Z] : Projective (T.free.obj Z) := by
  have := preservesFiniteColimits_forget T
  exact T.adj.map_projective Z inferInstance

omit [PreservesFiniteColimits (T : M ⥤ M)] in
/-- An algebra whose underlying object is a zero object is a zero object. -/
theorem isZero_of_isZero_forget {X : T.Algebra} (h : IsZero X.A) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  exact Monad.Algebra.Hom.ext (h.eq_of_src _ _)

omit [PreservesFiniteColimits (T : M ⥤ M)] in
/-- If `Z` detects the zero objects of `M`, the free algebra on `Z` detects the zero
algebras. -/
theorem isZero_of_forall_free_eq_zero (Z : M) (hdet : ∀ X : M, (∀ g : Z ⟶ X, g = 0) → IsZero X)
    (X : T.Algebra) (hX : ∀ g : T.free.obj Z ⟶ X, g = 0) : IsZero X := by
  refine isZero_of_isZero_forget T (hdet X.A fun g => ?_)
  have h := hX ((T.adj.homEquiv Z X).symm g)
  have h' : g = T.adj.homEquiv Z X ((T.adj.homEquiv Z X).symm g) :=
    (Equiv.apply_symm_apply _ _).symm
  rw [h', h, Adjunction.homEquiv_unit]
  exact comp_zero

/-- The algebras of an additive, `k`-linear, right exact monad on a finite linear abelian
category form a finite linear abelian category, for the `k`-linear structure
`MonadAlgebra.linear` on the preadditive category of algebras. -/
theorem isFiniteAbelian (hM : ∀ X Y : M, Module.Finite k (X ⟶ Y)) (Z : M) [Projective Z]
    (hdet : ∀ X : M, (∀ g : Z ⟶ X, g = 0) → IsZero X) : IsFiniteAbelian k T.Algebra :=
  haveI := projective_free T Z
  IsFiniteAbelian.of_projective_detecting k (fun X Y => haveI := hM X.A Y.A; finite_hom k T X Y)
    (T.free.obj Z) (isZero_of_forall_free_eq_zero T Z hdet)

end Finite

end MonadAlgebra

end TensorCat
