import Canon.Lemmas.Links3.Proofs.TensorCat.RibbonTorsor

/-!
# The parity of weights as a change of ribbon structures

On the tilting modules of quantum `sl₂` the sign `(-1) ^ μ` on weight `μ` is a monoidal automorphism
of the identity functor with square `1`. So a ribbon structure retwisted by the parity is a case of
the official change of ribbon structures.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat Canon Canon.LusztigSpecialisation
open Canon.CartanDatum (typeA)

namespace Published3.Links.ParityRibbon

variable {k : Type} [Field k] [CharZero k] {ζ : kˣ}

/-- The parity of weights as an automorphism of the identity functor. -/
def parity : 𝟭 (tiltingModules (typeA 1) ζ).FullSubcategory ≅
    𝟭 (tiltingModules (typeA 1) ζ).FullSubcategory :=
  NatIso.ofComponents parityIso parityIso_naturality

/-- The parity has square `1`. -/
theorem parity_trans_parity : parity ≪≫ parity =
    Iso.refl (𝟭 (tiltingModules (typeA 1) ζ).FullSubcategory) := by
  ext X : 3
  exact (parityIso X).hom_inv_id

variable [(tiltingModules (typeA 1) ζ).IsMonoidal]

/-- The parity is monoidal. -/
theorem app_parity_tensor (X Y : (tiltingModules (typeA 1) ζ).FullSubcategory) :
    parity.hom.app (X ⊗ Y) = parity.hom.app X ⊗ₘ parity.hom.app Y :=
  parityIso_tensor X Y

/-- A ribbon structure on the tilting modules of quantum `sl₂`, retwisted by the parity, has the
twist of the official ribbon structure changed by the parity. -/
theorem twist_parityRibbon [IsClosedUnderRightDuals (tiltingModules (typeA 1) ζ)]
    [BraidedCategory (tiltingModules (typeA 1) ζ).FullSubcategory]
    (R : letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
      RibbonCategory (tiltingModules (typeA 1) ζ).FullSubcategory)
    (X : (tiltingModules (typeA 1) ζ).FullSubcategory) :
    letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
    (parityRibbon R).twist X =
      (ribbonStructureMul ⟨otherTwist (tiltingModules (typeA 1) ζ).FullSubcategory,
        isRibbon_otherTwist _⟩ parity app_parity_tensor parity_trans_parity).twistAut X :=
  letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
  twist_mulTwist R parityIso parityIso_naturality parityIso_tensor parityIso_rightDual X

end Published3.Links.ParityRibbon
