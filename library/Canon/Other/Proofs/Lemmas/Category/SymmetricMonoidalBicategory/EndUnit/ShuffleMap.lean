import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Shuffle

/-!
# Shuffles are carried along isomorphisms of the factors

An isomorphism of powers that is built factor by factor from an isomorphism of two endomorphisms of
the unit carries shuffles to shuffles, as the braiding is natural.

## Main results

* `SymmetricMonoidalBicategory.IsShuffle.map`.
-/

namespace Canon.SymmetricMonoidalBicategory

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The braiding of a factor with itself is natural. -/
theorem endUnitBraiding_natural_self {f g : (unit : B) ⟶ unit} (u : f ⟶ g) :
    (endUnitBraiding f f).hom ≫ u ▷ f ≫ g ◁ u =
      (u ▷ f ≫ g ◁ u) ≫ (endUnitBraiding g g).hom := by
  rw [Category.assoc, endUnitBraiding_naturality_right g u,
    reassoc_of% endUnitBraiding_naturality_left u f, whisker_exchange]

/-- The braiding of two last factors commutes with isomorphisms of all the factors. -/
theorem braiding_last_conj {f g : (unit : B) ⟶ unit} {P Q : (unit : B) ⟶ unit} (p : P ⟶ Q)
    (u : f ⟶ g) :
    ((α_ P f f).hom ≫ P ◁ (endUnitBraiding f f).hom ≫ (α_ P f f).inv) ≫
        (p ▷ f ≫ Q ◁ u) ▷ f ≫ (Q ≫ g) ◁ u =
      ((p ▷ f ≫ Q ◁ u) ▷ f ≫ (Q ≫ g) ◁ u) ≫
        (α_ Q g g).hom ≫ Q ◁ (endUnitBraiding g g).hom ≫ (α_ Q g g).inv := by
  calc _ = 𝟙 _ ⊗≫ (P ◁ (endUnitBraiding f f).hom ≫ p ▷ (f ≫ f)) ⊗≫
        Q ◁ (u ▷ f ≫ g ◁ u) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ p ▷ (f ≫ f) ⊗≫ Q ◁ ((endUnitBraiding f f).hom ≫ u ▷ f ≫ g ◁ u) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [endUnitBraiding_natural_self]; bicategory

/-- A family of isomorphisms of powers built factor by factor carries shuffles to shuffles. -/
theorem IsShuffle.map {f g : (unit : B) ⟶ unit} (γ : ∀ n, endoPow f n ≅ endoPow g n) (u : f ≅ g)
    (hγ : ∀ n, γ (n + 1) = whiskerRightIso (γ n) f ≪≫ whiskerLeftIso (endoPow g n) u) {n : ℕ}
    {σ : endoPow f n ≅ endoPow f n} (h : IsShuffle f σ) :
    IsShuffle g ((γ n).symm ≪≫ σ ≪≫ γ n) := by
  induction h with
  | refl n => simpa using IsShuffle.refl (f := g) n
  | braid n =>
    have e : (powBraiding f n).hom ≫ (γ (n + 2)).hom =
        (γ (n + 2)).hom ≫ (powBraiding g n).hom := by
      rw [hγ, hγ]
      exact braiding_last_conj (γ n).hom u.hom
    convert IsShuffle.braid (f := g) n using 1
    exact Iso.ext (by simp [e])
  | symm _ ih => simpa [Iso.trans_assoc] using ih.symm
  | @trans n θ θ' _ _ ih ih' => simpa [Iso.trans_assoc] using ih.trans ih'
  | @succ n θ _ ih =>
    have e : (γ (n + 1)).symm ≪≫ whiskerRightIso θ f ≪≫ γ (n + 1) =
        whiskerRightIso ((γ n).symm ≪≫ θ ≪≫ γ n) g := by
      rw [hγ]
      ext
      change ((endoPow g n ◁ u.inv) ≫ (γ n).inv ▷ f) ≫ θ.hom ▷ f ≫
        (γ n).hom ▷ f ≫ endoPow g n ◁ u.hom = ((γ n).inv ≫ θ.hom ≫ (γ n).hom) ▷ g
      rw [Category.assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← whisker_exchange,
        Category.assoc, whiskerLeft_inv_hom_assoc]
    exact (congrArg (fun i => IsShuffle g i) e).mpr ih.succ

end Canon.SymmetricMonoidalBicategory
