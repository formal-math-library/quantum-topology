import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ClosedSentences
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Braiding

/-!
# Shuffles of the factors of a power of an endomorphism of the unit

A shuffle of the factors of a power is a composite of braidings of two neighbouring factors. The
braidings are those of the symmetric monoidal category of endomorphisms of the unit object.
-/

namespace Canon.SymmetricMonoidalBicategory

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The braiding of the two last factors of a power. -/
noncomputable def powBraiding (f : (unit : B) ⟶ unit) (n : ℕ) :
    endoPow f (n + 2) ≅ endoPow f (n + 2) :=
  α_ _ _ _ ≪≫ whiskerLeftIso (endoPow f n) (endUnitBraiding f f) ≪≫ (α_ _ _ _).symm

/-- A composite of braidings of neighbouring factors of a power. -/
inductive IsShuffle (f : (unit : B) ⟶ unit) :
    ∀ {n : ℕ}, (endoPow f n ≅ endoPow f n) → Prop
  /-- No braiding. -/
  | refl (n : ℕ) : IsShuffle f (Iso.refl (endoPow f n))
  /-- The braiding of the two last factors. -/
  | braid (n : ℕ) : IsShuffle f (powBraiding f n)
  /-- A shuffle undone. -/
  | symm {n : ℕ} {θ : endoPow f n ≅ endoPow f n} (h : IsShuffle f θ) : IsShuffle f θ.symm
  /-- One shuffle after another. -/
  | trans {n : ℕ} {θ θ' : endoPow f n ≅ endoPow f n} (h : IsShuffle f θ) (h' : IsShuffle f θ') :
      IsShuffle f (θ ≪≫ θ')
  /-- A shuffle with a further factor behind. -/
  | succ {n : ℕ} {θ : endoPow f n ≅ endoPow f n} (h : IsShuffle f θ) :
      IsShuffle f (n := n + 1) (whiskerRightIso θ f)

end Canon.SymmetricMonoidalBicategory
