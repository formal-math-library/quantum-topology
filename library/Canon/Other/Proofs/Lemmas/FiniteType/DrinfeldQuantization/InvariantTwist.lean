import Canon.Other.Proofs.Algebra.CompletedQuasiHopf
import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.QuasiHopf
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.CommutePlaceTwo
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.Linearisation

/-!
# Symmetric invariant twists

The symmetric invariant twists are cut out by linear conditions on the coefficients. They commute
with `exp (ℏt/2)`, so they preserve braided monoidal pairs with this braiding.

## Main results

* `Canon.FiniteType.IsSymmetricInvariant.isBraidedMonoidalPair_twistSeries`: preservation.
* `Canon.FiniteType.IsSymmetricInvariant.isTwist`,
  `Canon.FiniteType.IsSymmetricInvariant.twistComul`,
  `Canon.FiniteType.IsSymmetricInvariant.twistRMatrix`: such a twist keeps the quantum group data.
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower

universe u

/-- The coefficient conditions on a twist in degree `i`: invariant, symmetric and sent by both
counits to the coefficient of `1`. -/
structure IsSymmetricInvariant {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]
    (i : ℕ) (a : EnvelopingPower k g 2) : Prop where
  invariant : IsInvariant a
  symm : legMap ![some 1, some 0] a = a
  counit_left : legMap ![some (1 : Fin 2)] a = if i = 0 then 1 else 0
  counit_right : legMap ![some (0 : Fin 2)] a = if i = 0 then 1 else 0

namespace IsSymmetricInvariant

variable {k : Type u} [Field k] [CharZero k] {g : Type u} [LieRing g] [LieAlgebra k g]
  {t : g ⊗[k] g}

omit [CharZero k] in
theorem one : IsSymmetricInvariant (k := k) (g := g) 0 1 :=
  ⟨fun _ ↦ Commute.one_right _, map_one _, map_one _, map_one _⟩

omit [CharZero k] in
theorem zero {i : ℕ} (hi : i ≠ 0) : IsSymmetricInvariant (k := k) (g := g) i 0 :=
  ⟨fun _ ↦ Commute.zero_right _, map_zero _, by rw [map_zero, if_neg hi],
    by rw [map_zero, if_neg hi]⟩

theorem commute_halfExp (ht : IsQuasitriangularTensor t)
    {F : PowerSeries (EnvelopingPower k g 2)} (hF : IsInvariantSeries F) :
    Commute F (halfExp t) := by
  have : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  refine PowerSeries.ext fun N ↦ ?_
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [halfExp, PowerSeries.coeff_mk, Prod.fst_swap, Prod.snd_swap]
  exact (((commute_placeTwo_of_isInvariant ht (hF p.2)).pow_right p.1).smul_right _).eq

/-- A symmetric invariant twist carries a pair with the braiding `exp (ℏt/2)` to another one. -/
theorem isBraidedMonoidalPair_twistSeries (ht : IsQuasitriangularTensor t)
    {Φ : PowerSeries (EnvelopingPower k g 3)} (h : IsBraidedMonoidalPair Φ (halfExp t))
    {F : (PowerSeries (EnvelopingPower k g 2))ˣ}
    (hF : ∀ i, IsSymmetricInvariant i (PowerSeries.coeff i F.val)) :
    IsBraidedMonoidalPair (twistSeries F Φ) (halfExp t) := by
  refine BraidedPair.isBraidedMonoidalPair_twist h (fun i ↦ (hF i).invariant)
    (PowerSeries.ext fun i ↦ by rw [coeff_legMapSeries, (hF i).symm])
    (PowerSeries.ext fun i ↦ by
      rw [coeff_legMapSeries, (hF i).counit_left, PowerSeries.coeff_one])
    (PowerSeries.ext fun i ↦ by
      rw [coeff_legMapSeries, (hF i).counit_right, PowerSeries.coeff_one])
    (commute_halfExp ht fun i ↦ (hF i).invariant)

variable {F : (PowerSeries (EnvelopingPower k g 2))ˣ}

omit [CharZero k] in
/-- A symmetric invariant twist is normalised. -/
theorem isTwist (hF : ∀ i, IsSymmetricInvariant i (PowerSeries.coeff i F.val)) :
    HAdic.IsTwist (envelopingCounit k g) F := by
  have e : HAdic.counitLeg (envelopingCounit k g) 0 =
        legMap (k := k) (g := g) ![some (1 : Fin 2)] ∧
      HAdic.counitLeg (envelopingCounit k g) 1 = legMap (k := k) (g := g) ![some (0 : Fin 2)] := by
    constructor <;> refine BraidedPair.algHom_ext (n := 2) fun i x ↦ ?_ <;>
      refine (tensorPowerLift_single _ _ i _).trans ?_ <;>
      rw [legMap, lift_leg, legFibre_apply] <;>
      fin_cases i <;>
      simp [envelopingCounit, Fin.insertNth, Fin.succAboveCases] <;> rfl
  constructor  <;> refine PowerSeries.ext fun i ↦ ?_ <;>
    rw [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, PowerSeries.coeff_one]
  · rw [e.1]
    exact (hF i).counit_left
  · rw [e.2]
    exact (hF i).counit_right

omit [CharZero k] in
/-- Conjugation by an invariant twist fixes the coproduct. -/
theorem twistComul (hF : IsInvariantSeries F.val) :
    HAdic.twistComul (envelopingComul k g) F⁻¹ = envelopingComul k g := by
  refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x ↦ ?_)
  have hd : envelopingComul k g (UniversalEnvelopingAlgebra.ι k x) =
      PowerSeries.C (∑ i, leg (k := k) (i : Fin 2) x) := by
    simp [envelopingComul, constSeries, legFibre_apply, Finset.sum_filter, Fin.sum_univ_two]
  have hc : Commute (envelopingComul k g (UniversalEnvelopingAlgebra.ι k x)) F.val := by
    rw [hd]
    exact PowerSeries.ext fun i ↦ by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C]
      exact (hF i x).eq
  change F⁻¹.val * envelopingComul k g (UniversalEnvelopingAlgebra.ι k x) * F⁻¹⁻¹.val = _
  rw [inv_inv, mul_assoc, hc.eq, Units.inv_mul_cancel_left]
  rfl

/-- Twisting by a symmetric invariant twist fixes `exp (ℏt/2)`. -/
theorem twistRMatrix (ht : IsQuasitriangularTensor t)
    (hF : ∀ i, IsSymmetricInvariant i (PowerSeries.coeff i F.val)) :
    HAdic.twistRMatrix F⁻¹ (halfExp t) = halfExp t := by
  have hp : placeLegs (k := k) (A := UniversalEnvelopingAlgebra k g)
      ⟨![(1 : Fin 2), 0], by decide⟩ = legMap ![some 1, some 0] :=
    BraidedPair.algHom_ext (n := 2) fun i x ↦ by
      refine (tensorPowerLift_single _ _ i _).trans ?_
      rw [legMap, lift_leg, legFibre_apply]
      fin_cases i <;> simp [Finset.sum_filter, Fin.sum_univ_two] <;> rfl
  have hs : HAdic.flip F.val = F.val := PowerSeries.ext fun i ↦ by
    rw [HAdic.flip, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, hp]
    exact (hF i).symm
  have hi : HAdic.flip F⁻¹.val = F⁻¹.val := by
    have h : Units.map (HAdic.flip : _ →ₐ[k] _).toRingHom.toMonoidHom F = F := Units.ext hs
    conv_rhs => rw [← h]
    rfl
  rw [HAdic.twistRMatrix, hi, inv_inv, mul_assoc,
    (commute_halfExp ht fun i ↦ (hF i).invariant).symm.eq, Units.inv_mul_cancel_left]

end IsSymmetricInvariant

end Canon.FiniteType
