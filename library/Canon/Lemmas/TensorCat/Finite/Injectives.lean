/-
Finite linear abelian categories have enough injectives.
-/
import Canon.Lemmas.TensorCat.Finite.AdjointFunctor
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Enough injectives in a finite linear abelian category

Let `M` be a finite linear abelian category over a field `k` and let `P` be a projective
object of `M` that detects zero objects. The functor `X ↦ (P ⟶ X)` from `M` to
finite-dimensional vector spaces is exact and faithful, and by the adjoint functor theorem
it has a right adjoint `R`. Every finite-dimensional vector space is an injective object,
a right adjoint of a functor that preserves monomorphisms preserves injective objects, and
the unit of an adjunction with faithful left adjoint is a monomorphism. So every object
`X` embeds in the injective object `R (P ⟶ X)`:
`TensorCat.IsFiniteAbelian.enoughInjectives`.

* `FiniteModules.injective_of_field`: finite-dimensional vector spaces are injective.
* `FiniteModules.eq_zero_of_forall_comp_eq_zero`, `FiniteModules.faithful_homFunctorFG`:
  morphisms out of a projective object that detects zero objects detect morphisms.
* `FiniteModules.preservesMonomorphisms_homFunctorFG`.
-/

open CategoryTheory CategoryTheory.Limits

universe v u₂ u w

namespace TensorCat

namespace FiniteModules

section Field

variable (k : Type v) [Field k]

/-- Every finite-dimensional vector space is an injective object of the category of
finite-dimensional vector spaces: an injective linear map has a linear retraction. -/
theorem injective_of_field (V : FGModuleCat.{v} k) : Injective V := by
  refine ⟨fun {X Y} g f hf => ?_⟩
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective f.hom.hom
    (LinearMap.ker_eq_bot.2 (injective_of_mono f))
  refine ⟨FGModuleCat.ofHom (g.hom.hom ∘ₗ r), ?_⟩
  ext x
  exact congrArg g.hom.hom (LinearMap.congr_fun hr x)

end Field

section Faithful

variable (k : Type w) [Field k] {R : Type v} [Ring R] [Algebra k R]
variable {L : Type u₂} [Category.{v} L] [Abelian L] [Linear k L]
variable (Z : L) (a : R →ₐ[k] (End Z)ᵐᵒᵖ)

omit [Linear k L] in
/-- Let `Z` be a projective object that detects zero objects. A morphism `f` with
`g ≫ f = 0` for every morphism `g` out of `Z` is zero: its image receives no nonzero
morphism from `Z`. -/
theorem eq_zero_of_forall_comp_eq_zero [Projective Z]
    (hZ : ∀ X : L, (∀ g : Z ⟶ X, g = 0) → IsZero X) {X Y : L} (f : X ⟶ Y)
    (h : ∀ g : Z ⟶ X, g ≫ f = 0) : f = 0 := by
  have hI : IsZero (Abelian.image f) := hZ _ fun g => by
    rw [← cancel_mono (Abelian.image.ι f), zero_comp,
      ← Projective.factorThru_comp g (Abelian.factorThruImage f), Category.assoc,
      Abelian.image.fac]
    exact h _
  rw [← Abelian.image.fac f, hI.eq_of_tgt (Abelian.factorThruImage f) 0, zero_comp]

variable [∀ W : L, Module.Finite k (Z ⟶ W)]

/-- For a projective object `Z` that detects zero objects, the functor `W ↦ (Z ⟶ W)` to
finitely generated modules is faithful. -/
theorem faithful_homFunctorFG [Projective Z]
    (hZ : ∀ X : L, (∀ g : Z ⟶ X, g = 0) → IsZero X) : (homFunctorFG k Z a).Faithful := by
  refine ⟨fun {X Y} f f' h => ?_⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_comp_eq_zero Z hZ _ fun g => ?_
  have hg : g ≫ f = g ≫ f' :=
    congrArg (fun t : (homFunctorFG k Z a).obj X ⟶ (homFunctorFG k Z a).obj Y =>
      homObj.toHom k Z a (t.hom.hom (homObj.ofHom k Z a g))) h
  rw [Preadditive.comp_sub, hg, sub_self]

/-- The functor `W ↦ (Z ⟶ W)` to finitely generated modules preserves monomorphisms. -/
theorem preservesMonomorphisms_homFunctorFG : (homFunctorFG k Z a).PreservesMonomorphisms :=
  ⟨fun f _ => mono_of_injective _ fun g g' h =>
    (cancel_mono f).1 (show homObj.toHom k Z a g ≫ f = homObj.toHom k Z a g' ≫ f from h)⟩

end Faithful

end FiniteModules

section EnoughInjectives

open ModuleCat

variable (k : Type v) [Field k] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]

/-- A finite linear abelian category has enough injectives: every object embeds in an
injective object. -/
theorem IsFiniteAbelian.enoughInjectives [IsFiniteAbelian k M] : EnoughInjectives M := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst ha
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := M)
  obtain ⟨P, hP, hdet⟩ := exists_projective_detecting_isZero
    (IsLocallyFinite.hasFiniteLength (k := k) (C := M))
    (IsFiniteAbelian.finite_simples (k := k) (C := M))
  have hfin : ∀ X Y : M, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  have hW : ∀ W : M, Module.Finite k (P ⟶ W) := fun W => hfin P W
  let Θ : M ⥤ FGModuleCat.{v} k :=
    FiniteModules.homFunctorFG k P (Algebra.ofId k (End P)ᵐᵒᵖ)
  have : PreservesFiniteColimits Θ := FiniteModules.preservesFiniteColimits_homFunctorFG k P _
  have : Θ.IsLeftAdjoint :=
    IsFiniteAbelian.isLeftAdjoint_of_preservesFiniteColimits Θ
      fun X Y => FiniteModules.finite_hom k k X Y
  have : Θ.Faithful := FiniteModules.faithful_homFunctorFG k P _ hdet
  have : Θ.PreservesMonomorphisms := FiniteModules.preservesMonomorphisms_homFunctorFG k P _
  have hinj : ∀ V : FGModuleCat.{v} k, Injective V := FiniteModules.injective_of_field k
  exact ⟨fun X => ⟨
    { J := Θ.rightAdjoint.obj (Θ.obj X)
      injective := Injective.injective_of_adjoint (Adjunction.ofIsLeftAdjoint Θ) _
      f := (Adjunction.ofIsLeftAdjoint Θ).unit.app X
      mono := inferInstance }⟩⟩

end EnoughInjectives

end TensorCat
