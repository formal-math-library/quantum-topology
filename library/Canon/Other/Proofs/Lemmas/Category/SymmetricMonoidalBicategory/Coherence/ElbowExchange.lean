import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowLayers

/-!
# Elbows at the head commute with what follows them

The removal and the insertion of a pair at the head are natural in the factor that follows the
pair. These squares are the interchange moves of paths with elbow layers.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M] {a b : M}

/-- The square of the removal of a pair in the factor that follows it. -/
def evHeadNat (e : tensorObj a b ⟶ unit) {c c' : M} (h : c ⟶ c') :
    BicatSquare (evHead e c) (evHead e c') (tensorHom (𝟙 a) (tensorHom (𝟙 b) h)) h :=
  BicatSquare.paste (associatorInvNat (𝟙 a) (𝟙 b) h)
    (BicatSquare.paste
      (BicatSquare.tensor
        (whiskerRightIso (tensorId a b) e ≪≫ λ_ e ≪≫ (ρ_ e).symm : BicatSquare e e _ (𝟙 unit))
        (BicatSquare.id h))
      (leftUnitorNat h))

/-- The square of the insertion of a pair in the factor that follows it. -/
def coevHeadNat (e : unit ⟶ tensorObj a b) {c c' : M} (h : c ⟶ c') :
    BicatSquare (coevHead e c) (coevHead e c') h (tensorHom (𝟙 a) (tensorHom (𝟙 b) h)) :=
  BicatSquare.paste (leftUnitorNat h).mate
    (BicatSquare.paste
      (BicatSquare.tensor
        (λ_ e ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e (tensorId a b).symm : BicatSquare e e (𝟙 unit) _)
        (BicatSquare.id h))
      (associatorNat (𝟙 a) (𝟙 b) h))

end Canon.SymmetricMonoidalBicategoryData
