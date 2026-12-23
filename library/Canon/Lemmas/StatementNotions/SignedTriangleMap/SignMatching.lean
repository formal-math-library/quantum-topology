/-
The maps of chains that signs at the generators give.
-/
import Canon.FloerApplications.ContactIndependence.SignedSystem

/-!
# Maps of chains by signs at the generators

## Main results

* `StatementNotions.levelMap_sign_comp_self`: signs at the generators give an involution.
* `StatementNotions.levelMap_comp_signs`: signs at the generators multiply the coefficients.
-/

open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer

namespace StatementNotions

variable {G G' : Type*} {L : Set ℤ}

/-- The map `x ↦ ε x x` of chains. -/
theorem levelMap_sign_single (ε : G → ℤˣ) (p : G × L) (r : ℤ) :
    levelMap (signedPointCoefficient Eq fun x _ => ε x) L (.single p r) =
      .single p (r * (ε p.1 : ℤ)) := by
  refine (Finsupp.linearCombination_single _ _ _).trans ?_
  rw [finsum_eq_single _ p, Finsupp.smul_single, smul_eq_mul]
  · simp [signedPointCoefficient]
  · rintro ⟨y, j⟩ hne
    rw [Finsupp.single_eq_zero]
    exact if_neg fun h => hne (Prod.ext h.2.symm (Subtype.ext (sub_eq_zero.1 h.1).symm))

/-- One sign at all generators multiplies the chains. -/
theorem levelMap_sign_const (u : ℤˣ) :
    levelMap (signedPointCoefficient Eq fun _ _ : G => u) L = (u : ℤ) • LinearMap.id :=
  Finsupp.lhom_ext fun p r => by
    rw [levelMap_sign_single, LinearMap.smul_apply, LinearMap.id_apply, Finsupp.smul_single,
      smul_eq_mul, mul_comm]

/-- The map `x ↦ ε x x` of chains is its own inverse. -/
theorem levelMap_sign_comp_self (ε : G → ℤˣ) :
    levelMap (signedPointCoefficient Eq fun x _ => ε x) L ∘ₗ
      levelMap (signedPointCoefficient Eq fun x _ => ε x) L = LinearMap.id :=
  Finsupp.lhom_ext fun p r => by
    rw [LinearMap.comp_apply, levelMap_sign_single, levelMap_sign_single, mul_assoc,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one, LinearMap.id_apply]

/-- Signs at the generators on the two sides of a map multiply its coefficients. -/
theorem levelMap_comp_signs (ε : G → ℤˣ) (ε' : G' → ℤˣ) (F : G → G' → ℤ → ℤ) :
    levelMap (signedPointCoefficient Eq fun y _ => ε' y) L ∘ₗ levelMap F L ∘ₗ
        levelMap (signedPointCoefficient Eq fun x _ => ε x) L =
      levelMap (fun x y n => (ε x * ε' y : ℤˣ) * F x y n) L := by
  have hinv : Function.Involutive (levelMap (signedPointCoefficient Eq fun y _ => ε' y) L) :=
    LinearMap.congr_fun (levelMap_sign_comp_self ε')
  refine Finsupp.lhom_ext fun p r => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, levelMap_sign_single]
  change levelMap _ _ (Finsupp.linearCombination _ _ _) = Finsupp.linearCombination _ _ _
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul, mul_smul]
  refine congrArg (r • ·) ?_
  rw [← map_smul, smul_finsum]
  refine (AddEquiv.map_finsum (LinearEquiv.ofInvolutive _ hinv).toAddEquiv _).trans
    (finsum_congr fun q => ?_)
  refine (congrArg _ (Finsupp.smul_single _ _ _)).trans
    ((levelMap_sign_single ε' q _).trans (congrArg _ ?_))
  simp only [smul_eq_mul, Units.val_mul]
  ring

end StatementNotions
