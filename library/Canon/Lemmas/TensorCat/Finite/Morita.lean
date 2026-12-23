/-
A finite linear abelian category is equivalent to the category of finitely generated modules
over the endomorphism algebra of a projective generator.
-/
import Canon.Lemmas.TensorCat.Equivalence.Linear
import Canon.Lemmas.TensorCat.Finite.HomAdjunction
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.TensorCat.Basic
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Finite linear abelian categories are categories of modules

Let `C` be a `k`-linear abelian category with finite-dimensional morphism spaces, and let
`P` be a projective object of `C` that detects zero objects: an object `X` with no nonzero
morphism `P ⟶ X` is a zero object. Then the functor `X ↦ (P ⟶ X)` is an equivalence from
`C` to the category of finitely generated left modules over the finite-dimensional algebra
`(End P)ᵐᵒᵖ` (`TensorCat.FiniteModules.moritaEquivalence`). A finite linear abelian category
in the sense of `TensorCat.IsFiniteAbelian` has such an object, the direct sum of projective
objects mapping onto its simple objects, so it is equivalent to the category of finitely
generated modules over a finite-dimensional algebra
(`TensorCat.IsFiniteAbelian.exists_equivalence_fgModuleCat`).

The steps:

* `isIso_of_isIso_app_ring`: a natural transformation between right exact additive
  functors on finitely generated modules is an isomorphism when its component at the ring
  is one.
* `preservesFiniteColimits_homFunctorFG`: for a projective object `Z` the functor
  `W ↦ (Z ⟶ W)` to finitely generated modules is right exact.
* `isIso_unit_app`: the unit of the tensor–hom adjunction is then an isomorphism, when the
  algebra acts through a bijection onto the endomorphisms of `Z`.
* `isIso_of_isIso_map_homFunctorFG`: if moreover `Z` detects zero objects, the functor
  reflects isomorphisms; hence the counit is an isomorphism too (`isIso_counit_app`).
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe v u₂ u w

namespace TensorCat.FiniteModules

section NatIso

variable {R : Type v} [Ring R] [IsNoetherianRing R] {D : Type u₂} [Category.{v} D]
  [Preadditive D]

/-- A natural transformation between right exact additive functors on the finitely
generated modules over a Noetherian ring is an isomorphism as soon as its component at the
ring is an isomorphism. -/
theorem isIso_of_isIso_app_ring {G G' : FGModuleCat.{v} R ⥤ D} [G.Additive] [G'.Additive]
    [PreservesFiniteColimits G] [PreservesFiniteColimits G'] (θ : G ⟶ G')
    [IsIso (θ.app (FGModuleCat.of R R))] : IsIso θ := by
  have hφ : ∀ e : FGModuleCat.of R R ⟶ FGModuleCat.of R R,
      G'.map e ≫ inv (θ.app (FGModuleCat.of R R)) =
        inv (θ.app (FGModuleCat.of R R)) ≫ G.map e := by
    intro e
    rw [IsIso.comp_inv_eq, Category.assoc, θ.naturality, IsIso.inv_hom_id_assoc]
  obtain ⟨θ', hθ'⟩ := exists_natTrans_of_commute hφ
  refine ⟨θ', natTrans_ext_of_app_ring ?_, natTrans_ext_of_app_ring ?_⟩
  · rw [NatTrans.comp_app, hθ', IsIso.hom_inv_id]
    rfl
  · rw [NatTrans.comp_app, hθ', IsIso.inv_hom_id]
    rfl

end NatIso

section Exact

variable (k : Type w) [Field k] {R : Type v} [Ring R] [Algebra k R] [IsNoetherianRing R]
variable {L : Type u₂} [Category.{v} L] [Abelian L] [Linear k L]
variable (Z : L) (a : R →ₐ[k] (End Z)ᵐᵒᵖ) [∀ W : L, Module.Finite k (Z ⟶ W)]

/-- For a projective object `Z` of a linear abelian category with an action of an algebra
`R`, the functor `W ↦ (Z ⟶ W)` to finitely generated `R`-modules preserves finite
colimits. -/
theorem preservesFiniteColimits_homFunctorFG [Projective Z] :
    PreservesFiniteColimits (homFunctorFG k Z a) := by
  refine ((Functor.preservesFiniteColimits_tfae (homFunctorFG k Z a)).out 2 3).1 ?_
  intro X Y f
  refine preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f) ?_
  apply (CokernelCofork.isColimitMapCoconeEquiv _ (homFunctorFG k Z a)).2
  have w : (homFunctorFG k Z a).map f ≫ (homFunctorFG k Z a).map (cokernel.π f) = 0 := by
    rw [← Functor.map_comp, cokernel.condition, Functor.map_zero]
  have h : Nonempty (IsColimit (CokernelCofork.ofπ _ w)) := by
    refine nonempty_isColimit_of_surjective _ _ w ?_ ?_
    · intro g
      exact ⟨homObj.ofHom k Z a (Projective.factorThru (homObj.toHom k Z a g) (cokernel.π f)),
        Projective.factorThru_comp _ _⟩
    · intro g hg
      have hg' : homObj.toHom k Z a g ≫ cokernel.π f = 0 := hg
      let l : Z ⟶ Abelian.image f := kernel.lift (cokernel.π f) (homObj.toHom k Z a g) hg'
      refine ⟨homObj.ofHom k Z a (Projective.factorThru l (Abelian.factorThruImage f)), ?_⟩
      change Projective.factorThru l (Abelian.factorThruImage f) ≫ f = homObj.toHom k Z a g
      calc Projective.factorThru l (Abelian.factorThruImage f) ≫ f
          = (Projective.factorThru l (Abelian.factorThruImage f) ≫ Abelian.factorThruImage f) ≫
              Abelian.image.ι f := by rw [Category.assoc, Abelian.image.fac]
        _ = homObj.toHom k Z a g := by
            rw [Projective.factorThru_comp]
            exact kernel.lift_ι _ _ _
  exact h.some

end Exact

section Morita

variable (k : Type w) [Field k] {R : Type v} [Ring R] [Algebra k R] [IsNoetherianRing R]
variable {L : Type u₂} [Category.{v} L] [Abelian L] [Linear k L]
variable (Z : L) (a : R →ₐ[k] (End Z)ᵐᵒᵖ) [∀ W : L, Module.Finite k (Z ⟶ W)] [Projective Z]

/-- For a projective object `Z` on which the algebra `R` acts through a bijection onto the
endomorphisms of `Z`, the unit `X ⟶ (Z ⟶ X ⊗_R Z)` of the tensor–hom adjunction is an
isomorphism. -/
theorem isIso_unit (ha : Function.Bijective a) : IsIso (actionTensorAdjunction k Z a).unit := by
  have := preservesFiniteColimits_homFunctorFG k Z a
  have : PreservesFiniteColimits (actionTensor k Z a ⋙ homFunctorFG k Z a) :=
    comp_preservesFiniteColimits _ _
  have := isIso_unit_app_ring k Z a ha
  exact isIso_of_isIso_app_ring _

omit [IsNoetherianRing R] in
/-- Let `Z` be a projective object that detects zero objects. A morphism `f` that induces an
isomorphism on the modules of morphisms out of `Z` is an isomorphism. -/
theorem isIso_of_isIso_map_homFunctorFG (hZ : ∀ X : L, (∀ g : Z ⟶ X, g = 0) → IsZero X)
    {X Y : L} (f : X ⟶ Y) [IsIso ((homFunctorFG k Z a).map f)] : IsIso f := by
  have hb := bijective_of_isIso ((homFunctorFG k Z a).map f)
  have hinj : ∀ g g' : Z ⟶ X, g ≫ f = g' ≫ f → g = g' := fun g g' h =>
    hb.1 (a₁ := homObj.ofHom k Z a g) (a₂ := homObj.ofHom k Z a g') h
  have hsurj : ∀ g : Z ⟶ Y, ∃ g' : Z ⟶ X, g' ≫ f = g := fun g => by
    obtain ⟨g', hg'⟩ := hb.2 (homObj.ofHom k Z a g)
    exact ⟨homObj.toHom k Z a g', hg'⟩
  have hmono : Mono f := by
    apply Abelian.mono_of_kernel_ι_eq_zero
    refine (hZ _ fun g => ?_).eq_of_src _ _
    have h : g ≫ kernel.ι f = 0 := hinj _ _ (by rw [Category.assoc, kernel.condition,
      comp_zero, zero_comp])
    exact zero_of_comp_mono _ h
  have hepi : Epi f := by
    apply Abelian.epi_of_cokernel_π_eq_zero
    refine (hZ _ fun g => ?_).eq_of_tgt _ _
    obtain ⟨g', hg'⟩ := hsurj (Projective.factorThru g (cokernel.π f))
    rw [← Projective.factorThru_comp g (cokernel.π f), ← hg', Category.assoc,
      cokernel.condition, comp_zero]
  exact isIso_of_mono_of_epi f

/-- For a projective object `Z` that detects zero objects, on which the algebra `R` acts
through a bijection onto the endomorphisms of `Z`, the counit `(Z ⟶ X) ⊗_R Z ⟶ X` of the
tensor–hom adjunction is an isomorphism. -/
theorem isIso_counit_app (ha : Function.Bijective a)
    (hZ : ∀ X : L, (∀ g : Z ⟶ X, g = 0) → IsZero X) (X : L) :
    IsIso ((actionTensorAdjunction k Z a).counit.app X) := by
  have := isIso_unit k Z a ha
  have h := (actionTensorAdjunction k Z a).right_triangle_components X
  have h' : IsIso ((actionTensorAdjunction k Z a).unit.app ((homFunctorFG k Z a).obj X) ≫
      (homFunctorFG k Z a).map ((actionTensorAdjunction k Z a).counit.app X)) := by
    rw [h]
    exact IsIso.id _
  have : IsIso ((homFunctorFG k Z a).map ((actionTensorAdjunction k Z a).counit.app X)) :=
    IsIso.of_isIso_comp_left
      ((actionTensorAdjunction k Z a).unit.app ((homFunctorFG k Z a).obj X)) _
  exact isIso_of_isIso_map_homFunctorFG k Z a hZ _

/-- Morita's theorem for a projective generator. Let `Z` be a projective object of a
`k`-linear abelian category `L` with finite-dimensional morphism spaces out of `Z`, such
that an object with no nonzero morphism from `Z` is a zero object, and let a Noetherian
algebra `R` act on `Z` through a bijection onto the endomorphisms of `Z`. Then
`W ↦ (Z ⟶ W)` is an equivalence from `L` to the finitely generated left `R`-modules, with
inverse `X ↦ X ⊗_R Z`. -/
noncomputable def moritaEquivalence (ha : Function.Bijective a)
    (hZ : ∀ X : L, (∀ g : Z ⟶ X, g = 0) → IsZero X) : L ≌ FGModuleCat.{v} R :=
  haveI := isIso_unit k Z a ha
  haveI := fun X => isIso_counit_app k Z a ha hZ X
  (actionTensorAdjunction k Z a).toEquivalence.symm

/-- The functor of the Morita equivalence is `W ↦ (Z ⟶ W)`. -/
theorem moritaEquivalence_functor (ha : Function.Bijective a)
    (hZ : ∀ X : L, (∀ g : Z ⟶ X, g = 0) → IsZero X) :
    (moritaEquivalence k Z a ha hZ).functor = homFunctorFG k Z a :=
  rfl

/-- The inverse of the Morita equivalence is `X ↦ X ⊗_R Z`. -/
theorem moritaEquivalence_inverse (ha : Function.Bijective a)
    (hZ : ∀ X : L, (∀ g : Z ⟶ X, g = 0) → IsZero X) :
    (moritaEquivalence k Z a ha hZ).inverse = actionTensor k Z a :=
  rfl

end Morita

end TensorCat.FiniteModules

namespace TensorCat

section Generator

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A finite direct sum of projective objects is projective. -/
theorem projective_biproduct {n : ℕ} (g : Fin n → C) [HasBiproduct g]
    [∀ i, Projective (g i)] : Projective (⨁ g) :=
  ⟨fun f e _ => ⟨biproduct.desc fun i => Projective.factorThru (biproduct.ι g i ≫ f) e, by
    ext i
    simp⟩⟩

/-- In an abelian category with enough projectives, in which every object has finite length
and some finite list contains every simple object up to isomorphism, there is a projective
object `P` that detects zero objects: an object with no nonzero morphism from `P` is a zero
object. Such a `P` is the direct sum of projective objects mapping onto the simple objects
of the list. -/
theorem exists_projective_detecting_isZero [EnoughProjectives C]
    (hlen : ∀ X : C, HasFiniteLength X)
    (hsimp : ∃ (n : ℕ) (S : Fin n → C),
      (∀ i, Simple (S i)) ∧ ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) :
    ∃ P : C, Projective P ∧ ∀ X : C, (∀ g : P ⟶ X, g = 0) → IsZero X := by
  obtain ⟨n, S, hS, hall⟩ := hsimp
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  refine ⟨⨁ fun i => Projective.over (S i), projective_biproduct _, fun X hX => ?_⟩
  cases hlen X with
  | zero _ h => exact h
  | @step X' _ Z i p w hi hp hX' hZ =>
    exfalso
    obtain ⟨j, ⟨e⟩⟩ := hall Z hZ
    have hpepi : Epi p := epi_of_isColimit_cofork hp.some
    have h0 := hX (biproduct.π (fun i => Projective.over (S i)) j ≫
      Projective.factorThru (Projective.π (S j) ≫ e.inv) p)
    have h1 : biproduct.π (fun i => Projective.over (S i)) j ≫ Projective.π (S j) ≫ e.inv = 0 := by
      have := congrArg (fun t => t ≫ p) h0
      simpa using this
    have hepi : Epi (biproduct.π (fun i => Projective.over (S i)) j ≫ Projective.π (S j) ≫
        e.inv) := epi_comp _ _
    exact Simple.not_isZero Z (IsZero.of_epi_eq_zero _ h1)

end Generator

section Main

open ModuleCat

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

/-- A finite linear abelian category is equivalent to the category of finitely generated
left modules over a finite-dimensional algebra, by an additive linear functor: the functor
of morphisms out of a projective generator `P`, the algebra being the opposite of the
algebra of endomorphisms of `P`. -/
theorem IsFiniteAbelian.exists_equivalence_fgModuleCat [IsFiniteAbelian k C] :
    ∃ (A : Type v) (_ : Ring A) (_ : Algebra k A) (_ : Module.Finite k A)
      (e : C ≌ FGModuleCat.{v} A), e.functor.Additive ∧ e.functor.Linear k := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := C)
  obtain ⟨P, hP, hdet⟩ := exists_projective_detecting_isZero
    (IsLocallyFinite.hasFiniteLength (k := k) (C := C))
    (IsFiniteAbelian.finite_simples (k := k) (C := C))
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  have hE : Module.Finite k (End P) := hfin P P
  have hA : Module.Finite k (End P)ᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
  have hN : IsNoetherianRing (End P)ᵐᵒᵖ := IsNoetherianRing.of_finite k _
  have hW : ∀ W : C, Module.Finite k (P ⟶ W) := fun W => hfin P W
  have hid : Function.Bijective (AlgHom.id k (End P)ᵐᵒᵖ) := Function.bijective_id
  exact ⟨(End P)ᵐᵒᵖ, inferInstance, inferInstance, hA,
    FiniteModules.moritaEquivalence k P (AlgHom.id k (End P)ᵐᵒᵖ) hid hdet,
    FiniteModules.homFunctorFG_additive k P _, FiniteModules.homFunctorFG_linear k P _⟩

end Main

end TensorCat
