/-
A criterion for a pseudofunctor to be an equivalence of bicategories.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.Bicategory.Whitehead

/-!
# Pseudofunctors with a natural inverse

Let `Φ` and `Ξ` be pseudofunctors in opposite directions such that both composites are the identity
up to equivalences that are natural in 1- and 2-morphisms.  Then `Φ` is an equivalence of
bicategories.

* `Supplements.isEquivalence_of_naturalInverse`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace Supplements

/-- Every 2-morphism between composites with an equivalence is whiskered with it. -/
theorem exists_whiskerLeft_eq {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b c : B} {k : a ⟶ b}
    (hk : Bicategory.IsEquivalence k) {f g : b ⟶ c} (η : k ≫ f ⟶ k ≫ g) :
    ∃ θ : f ⟶ g, k ◁ θ = η := by
  obtain ⟨l, ⟨u⟩, ⟨v⟩⟩ := hk
  exact ((Bicategory.Equivalence.mkOfAdjointifyCounit u v).precompEquivalence
    c).functor.map_surjective η

/-- Every 1-morphism out of the source of an equivalence factors through it. -/
theorem exists_comp_iso {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b c : B} {k : a ⟶ b}
    (hk : Bicategory.IsEquivalence k) (t : a ⟶ c) : ∃ f : b ⟶ c, Nonempty (k ≫ f ≅ t) := by
  obtain ⟨l, ⟨u⟩, -⟩ := hk
  exact ⟨l ≫ t, ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso u.symm t ≪≫ λ_ t⟩⟩

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (Φ : C ⥤ᵖ D) (Ξ : D ⥤ᵖ C) {κ : ∀ c, Ξ.obj (Φ.obj c) ⟶ c}
  (hκ : ∀ c, Bicategory.IsEquivalence (κ c))
  (ν : ∀ {a b : C} (f : a ⟶ b), Ξ.map (Φ.map f) ≫ κ b ≅ κ a ≫ f)
  (hν : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g),
    Ξ.map₂ (Φ.map₂ η) ▷ κ b ≫ (ν g).hom = (ν f).hom ≫ κ a ◁ η)

include hκ hν in
/-- A pseudofunctor with a natural left inverse is faithful on 2-morphisms. -/
theorem map₂_injective_of_leftInverse {a b : C} {f g : a ⟶ b} {η θ : f ⟶ g}
    (h : Φ.map₂ η = Φ.map₂ θ) : η = θ :=
  SymBicatGeneral.whiskerLeft_injective_of_isEquivalence (hκ a) _ _
    ((cancel_epi (ν f).hom).1 ((hν η).symm.trans (h ▸ hν θ)))

include hκ hν in
/-- Every 2-morphism of images has the same value under the left inverse as an image. -/
theorem exists_map₂_map₂_eq {a b : C} {f g : a ⟶ b} (γ : Φ.map f ⟶ Φ.map g) :
    ∃ η : f ⟶ g, Ξ.map₂ (Φ.map₂ η) = Ξ.map₂ γ := by
  obtain ⟨η, hη⟩ := exists_whiskerLeft_eq (hκ a) ((ν f).inv ≫ Ξ.map₂ γ ▷ κ b ≫ (ν g).hom)
  refine ⟨η, ?_⟩
  obtain ⟨l, ⟨u⟩, ⟨v⟩⟩ := hκ b
  have : (postcomp (Ξ.obj (Φ.obj a)) (κ b)).Faithful :=
    ((Bicategory.Equivalence.mkOfAdjointifyCounit u v).postcompEquivalence
      _).isEquivalence_functor.faithful
  refine (postcomp (Ξ.obj (Φ.obj a)) (κ b)).map_injective ((cancel_mono (ν g).hom).1 ?_)
  refine (hν η).trans ?_
  rw [hη, Iso.hom_inv_id_assoc]
  rfl

variable {lam : ∀ T, Φ.obj (Ξ.obj T) ⟶ T} (hlam : ∀ T, Bicategory.IsEquivalence (lam T))
  (n : ∀ {S T : D} (t : S ⟶ T), Φ.map (Ξ.map t) ≫ lam T ≅ lam S ≫ t)
  (hn : ∀ {S T : D} {t t' : S ⟶ T} (γ : t ⟶ t'),
    Φ.map₂ (Ξ.map₂ γ) ▷ lam T ≫ (n t').hom = (n t).hom ≫ lam S ◁ γ)

include hκ hν hlam hn in
/-- **A pseudofunctor with a natural inverse is an equivalence of bicategories.** -/
theorem isEquivalence_of_naturalInverse : Φ.IsEquivalence := by
  refine Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor Φ
    (fun T => ⟨Ξ.obj T, lam T, hlam T⟩) fun a b => ?_
  have h₁ : (Φ.mapFunctor a b).Faithful :=
    ⟨fun h => map₂_injective_of_leftInverse Φ Ξ hκ ν hν h⟩
  have h₂ : (Φ.mapFunctor a b).Full := ⟨fun {f g} γ => by
    obtain ⟨η, hη⟩ := exists_map₂_map₂_eq Φ Ξ hκ ν hν γ
    exact ⟨η, map₂_injective_of_leftInverse Ξ Φ hlam n hn hη⟩⟩
  have h₃ : (Φ.mapFunctor a b).EssSurj := ⟨fun t => by
    obtain ⟨f, ⟨e⟩⟩ := exists_comp_iso (hκ a) (Ξ.map t ≫ κ b)
    obtain ⟨l, ⟨u⟩, ⟨v⟩⟩ := hκ b
    have : (postcomp (Ξ.obj (Φ.obj a)) (κ b)).IsEquivalence :=
      ((Bicategory.Equivalence.mkOfAdjointifyCounit u v).postcompEquivalence
        _).isEquivalence_functor
    let e' : Ξ.map (Φ.map f) ≅ Ξ.map t :=
      (postcomp (Ξ.obj (Φ.obj a)) (κ b)).preimageIso (ν f ≪≫ e)
    let e'' : lam (Φ.obj a) ≫ Φ.map f ≅ lam (Φ.obj a) ≫ t :=
      (n (Φ.map f)).symm ≪≫ whiskerRightIso (Φ.map₂Iso e') _ ≪≫ n t
    obtain ⟨l', ⟨u'⟩, ⟨v'⟩⟩ := hlam (Φ.obj a)
    have : (precomp (Φ.obj b) (lam (Φ.obj a))).IsEquivalence :=
      ((Bicategory.Equivalence.mkOfAdjointifyCounit u' v').precompEquivalence
        _).isEquivalence_functor
    exact ⟨f, ⟨(precomp (Φ.obj b) (lam (Φ.obj a))).preimageIso e''⟩⟩⟩
  exact { }

end Supplements
