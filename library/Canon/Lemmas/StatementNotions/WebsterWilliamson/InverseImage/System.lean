import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImage.Scheme
import Canon.StatementNotions.WebsterWilliamson.Restriction

/-!
# Smooth inverse images of Weil sheaves

Let a map of quotient stacks be smooth. The inverse image of a sheaf on the lisse-étale site of the
target has the same sections on the smooth schemes over the source, as smooth schemes over the
target. So Weil sheaves have inverse images.

## Main definitions

* `WebsterWilliamson.Weil.inverseImage F hφ R`: the inverse image of Weil sheaves of `R`-modules.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.Weil

open QuotientStack LisseEtale

variable {k : Type} [Field k] {S T : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {φ : Map S T} (hφ : φ.IsSmooth) (R : Type) [CommRing R]

/-- The inverse image of sheaves on the lisse-étale site for a smooth map. -/
abbrev sheafInverseImage : Sheaf (lisseEtaleTopology T F) (ModuleCat.{0} R) ⥤
    Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) :=
  (lisseMap F hφ).sheafPushforwardContinuous _ _ _

instance : (sheafInverseImage F hφ R).Additive where

/-- The inverse image for a smooth map commutes with the inverse image under an automorphism
of `F`. -/
def inverseImageConj (σ : F ≃ₐ[k] F) :
    sheafInverseImage F hφ R ⋙ (conj σ).sheafPushforwardContinuous _ _ _ ≅
      (conj σ).sheafPushforwardContinuous _ _ (lisseEtaleTopology T F) ⋙
        sheafInverseImage F hφ R :=
  NatIso.ofComponents fun K ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents fun p ↦ Iso.refl _)

/-- The inverse image of Weil sheaves for a smooth map of quotient stacks. -/
def inverseImage [Fintype k] [Algebra.IsAlgebraic k F] : WeilSystem T F R ⥤ WeilSystem S F R :=
  mapSystem (sheafInverseImage F hφ R) (inverseImageConj F hφ R _)

end WebsterWilliamson.Weil
