import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Homotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Complete

/-!
# Exponentials of diagrams of simplicial sets

Diagrams of simplicial sets form a cartesian closed category. Maps into an exponential form the
mapping space out of a product, and an exponential of an injectively fibrant diagram is
injectively fibrant.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits

universe u

namespace Canon

variable {J : Type} [SmallCategory J]

attribute [local instance] Functor.functorCategoryMonoidalClosed

/-- The exponential of diagrams of simplicial sets. -/
noncomputable abbrev diagramExp (W Z : J ⥤ SSet.{u}) : J ⥤ SSet.{u} := (ihom W).obj Z

/-- An exponential of an injectively fibrant diagram is injectively fibrant. -/
theorem isInjectivelyFibrant_diagramExp (W : J ⥤ SSet.{u}) {Z : J ⥤ SSet.{u}}
    (hZ : IsInjectivelyFibrant Z) : IsInjectivelyFibrant (diagramExp W Z) := by
  intro A B i hi hw u
  have hm : ∀ (P : SSet.{u}) {Q R : SSet.{u}} (k : Q ⟶ R) [Mono k], Mono (P ◁ k) :=
    fun P {Q R} k _ ↦ ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _
      (by simpa using w =≫ CartesianMonoidalCategory.fst _ _)
      ((cancel_mono k).1 (by simpa using w =≫ CartesianMonoidalCategory.snd _ _))⟩
  have : ∀ j, Mono ((W ◁ i).app j) := fun j ↦ hm (W.obj j) (i.app j)
  obtain ⟨v, hv⟩ := hZ (W ◁ i) (NatTrans.mono_of_mono_app _) (fun j ↦ (hw j).whiskerLeft _)
    (uncurry u)
  exact ⟨curry v, uncurry_injective (by rw [uncurry_natural_left, uncurry_curry, hv])⟩

namespace mapSpace

/-- The associativity of the product with a diagram and a simplicial set. -/
def tensorAssocIso (W X : J ⥤ SSet.{u}) (K : SSet.{u}) :
    (W ⊗ X) ⋙ tensorRight K ≅ W ⊗ (X ⋙ tensorRight K) :=
  NatIso.ofComponents (fun j ↦ α_ (W.obj j) (X.obj j) K) fun {i j} a ↦ by
    change (W.map a ⊗ₘ X.map a) ▷ K ≫ _ = _ ≫ (W.map a ⊗ₘ X.map a ▷ K)
    rw [← tensorHom_id, associator_naturality, tensorHom_id]

/-- Natural families into an exponential are those out of the product. -/
noncomputable def diagramExpEquiv (W X Z : J ⥤ SSet.{u}) (K : SSet.{u}) :
    (X ⋙ tensorRight K ⟶ diagramExp W Z) ≃ ((W ⊗ X) ⋙ tensorRight K ⟶ Z) where
  toFun φ := (tensorAssocIso W X K).hom ≫ uncurry φ
  invFun ψ := curry ((tensorAssocIso W X K).inv ≫ ψ)
  left_inv φ := by
    change curry ((tensorAssocIso W X K).inv ≫ (tensorAssocIso W X K).hom ≫ uncurry φ) = φ
    rw [Iso.inv_hom_id_assoc, curry_uncurry]
  right_inv ψ := by
    change (tensorAssocIso W X K).hom ≫ uncurry (curry ((tensorAssocIso W X K).inv ≫ ψ)) = ψ
    rw [uncurry_curry, Iso.hom_inv_id_assoc]

/-- The correspondence is natural in the simplicial set. -/
theorem diagramExpEquiv_comp (W X Z : J ⥤ SSet.{u}) {K L : SSet.{u}} (k : K ⟶ L)
    (φ : X ⋙ tensorRight L ⟶ diagramExp W Z) :
    diagramExpEquiv W X Z K (Functor.whiskerLeft X ((tensoringRight SSet.{u}).map k) ≫ φ) =
      Functor.whiskerLeft (W ⊗ X) ((tensoringRight SSet.{u}).map k) ≫
        diagramExpEquiv W X Z L φ := by
  refine (congrArg (_ ≫ ·) (uncurry_natural_left _ φ)).trans ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _))
  exact NatTrans.ext (funext fun j ↦ (associator_naturality_right _ _ _).symm)

/-- The correspondence is natural in the diagram. -/
theorem diagramExpEquiv_precomp {X X' : J ⥤ SSet.{u}} (f : X ⟶ X') (W Z : J ⥤ SSet.{u})
    {K : SSet.{u}} (φ : X' ⋙ tensorRight K ⟶ diagramExp W Z) :
    diagramExpEquiv W X Z K (Functor.whiskerRight f (tensorRight K) ≫ φ) =
      Functor.whiskerRight (W ◁ f) (tensorRight K) ≫ diagramExpEquiv W X' Z K φ := by
  refine (congrArg (_ ≫ ·) (uncurry_natural_left _ φ)).trans ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _))
  exact NatTrans.ext (funext fun j ↦ (associator_naturality_middle _ _ _).symm)

/-- The mapping space into an exponential is the mapping space out of the product. -/
noncomputable def diagramExpIso (W X Z : J ⥤ SSet.{u}) :
    mapSpace X (diagramExp W Z) ≅ mapSpace (W ⊗ X) Z :=
  NatIso.ofComponents (fun l ↦ (diagramExpEquiv W X Z (SSet.stdSimplex.obj l.unop)).toIso)
    fun {_ _} a ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
      diagramExpEquiv_comp W X Z (SSet.stdSimplex.map a.unop) φ

/-- The correspondence with the mapping space out of the product respects restriction. -/
theorem diagramExpIso_precomp {X X' : J ⥤ SSet.{u}} (f : X ⟶ X') (W Z : J ⥤ SSet.{u}) :
    precomp f (diagramExp W Z) ≫ (diagramExpIso W X Z).hom =
      (diagramExpIso W X' Z).hom ≫ precomp (W ◁ f) Z :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ diagramExpEquiv_precomp f W Z φ

/-- Restriction into an exponential is a weak equivalence exactly when restriction along the
product is one. -/
theorem isWeakEquivalence_precomp_diagramExp_iff {X X' : J ⥤ SSet.{u}} (f : X ⟶ X')
    (W Z : J ⥤ SSet.{u}) :
    IsWeakEquivalence (precomp f (diagramExp W Z)) ↔ IsWeakEquivalence (precomp (W ◁ f) Z) := by
  rw [← IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso (diagramExpIso W X Z).hom),
    diagramExpIso_precomp,
    IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso (diagramExpIso W X' Z).hom)]

end mapSpace

end Canon
