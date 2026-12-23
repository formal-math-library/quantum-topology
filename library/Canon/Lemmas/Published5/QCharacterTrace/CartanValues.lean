/-
The eigenvalues of the Cartan modes of positive degree on the ℓ-weight spaces.
-/
import Canon.Lemmas.Checks.QuantumAffine.Transfer.CartanSeries

/-!
# The eigenvalues of the Cartan modes on the ℓ-weight spaces

On the ℓ-weight space of the monomial `∏ Y_{i,a}^{u_{i,a}}` the operator `h_{i,n}`, `n > 0`, has
one generalised eigenvalue, `[n]_{q_i} / n * ∑_a u_{i,a} a ^ n`.

## Main definitions

* `Published5.QCharacterTrace.cartanValue`: these numbers.

## Main results

* `Published5.QCharacterTrace.lWeightSpace_le_hMode`: they are the eigenvalues.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter.Transfer _root_.QuantumAffine
open Checks.QuantumAffine (eigenPairs)
open StatementNotions.MeromorphicTensor (hMode phi_eq_k_mul_expCoeff)

namespace Published5.QCharacterTrace

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

open Classical in
variable (C q) in
/-- The number `[n]_{q_i} / n * ∑_a u_{i,a} a ^ n` of the monomial `∏ Y_{i,a}^{u_{i,a}}`. -/
noncomputable def cartanValue (i : I) : (I × ℂˣ →₀ ℤ) →+ ℕ → ℂ :=
  Finsupp.liftAddHom fun x => zmultiplesHom _ fun n =>
    if x.1 = i then (n : ℂ)⁻¹ * qInt (qPow C q i) n * (x.2 : ℂ) ^ n else 0

/-- The eigenvalue series of `φ^+_i` on a monomial is its constant term times an exponential. -/
theorem lWeightEigenvalue_one_eq (mon : I × ℂˣ →₀ ℤ) (i : I) (n : ℕ) :
    lWeightEigenvalue C q mon 1 i n = lWeightEigenvalue C q mon 1 i 0 * expCoeff
      (((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) • cartanValue C q i mon) n := by
  let κ : (PowerSeries ℂ)ˣ →* ℂˣ := Units.map (PowerSeries.constantCoeff (R := ℂ)).toMonoidHom
  have h : monomialSeries (qPow C q) i =
      (MonoidHom.toAdditive ((Units.map (PowerSeries.C (R := ℂ)).toMonoidHom).comp κ)).comp
        (monomialSeries (qPow C q) i) +
      expUnit.comp ((DistribSMul.toAddMonoidHom (ℕ → ℂ)
        ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))).comp (cartanValue C q i)) := by
    classical
    refine Finsupp.addHom_ext' fun x => AddMonoidHom.ext_int ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, Finsupp.singleAddHom_apply,
      monomialSeries_single, one_smul, cartanValue, Finsupp.liftAddHom_apply_single,
      zmultiplesHom_apply, DistribSMul.toAddMonoidHom_apply]
    by_cases hx : x.1 = i
    · subst hx
      have hκ : κ (variableSeries (qPow C q x.1) x.2) = qPow C q x.1 := Units.ext (by
        simp [κ, variableSeries])
      have hexp : expUnit (((qPow C q x.1 : ℂ) - ((qPow C q x.1)⁻¹ : ℂˣ)) • fun n : ℕ =>
          (n : ℂ)⁻¹ * qInt (qPow C q x.1) n * (x.2 : ℂ) ^ n) =
          Additive.ofMul (linearUnit (x.2 * (qPow C q x.1)⁻¹) *
            (linearUnit (x.2 * qPow C q x.1))⁻¹) := by
        have h := ofMul_linearUnit_div (C := C) (q := q) x.1 x.2 1
        rw [mul_one, mul_one] at h
        rw [← div_eq_mul_inv, ← inv_div, ofMul_inv, qPow, h, ← map_neg]
        refine congrArg expUnit (funext fun n => ?_)
        have hn := sub_inv_mul_qInt (q ^ C.d x.1) n
        rw [zpow_neg, zpow_natCast] at hn
        simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Units.val_mul, mul_pow]
        rw [mul_comm (n : ℂ)⁻¹, mul_assoc, ← mul_assoc, hn]
        push_cast
        ring
      simp only [if_true]
      rw [hexp]
      refine congrArg Additive.ofMul ?_
      change _ = Units.map _ (κ _) * _
      rw [toMul_ofMul, toMul_ofMul, hκ, variableSeries, mul_assoc]
      rfl
    · simp only [if_neg hx]
      exact (add_zero _).symm.trans (congrArg₂ _ (by simp) ((map_zero expUnit).symm.trans
        (congrArg expUnit (by ext; simp))))
  have h' := congrArg (fun f => PowerSeries.coeff n ((f mon).toMul : PowerSeries ℂ)) h
  refine Eq.trans (by simp [lWeightEigenvalue]) (h'.trans ?_)
  change PowerSeries.coeff n (PowerSeries.C _ * PowerSeries.mk (expCoeff _)) = _
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  simp [lWeightEigenvalue, κ]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]

/-- On the ℓ-weight space of a monomial `h_{i,n}`, `n > 0`, has the one generalised eigenvalue
`cartanValue C q i mon n`. -/
theorem lWeightSpace_le_hMode (hV : ∀ v : V, cHalf C q 1 • v = v) (hq : ¬ IsOfFinOrder q)
    (mon : I × ℂˣ →₀ ℤ) (i : I) {n : ℕ} (hn : n ≠ 0) :
    lWeightSpace C q V mon ≤ (Algebra.lsmul ℂ ℂ V (hMode C q 1 i n)).maxGenEigenspace
      (cartanValue C q i mon n) := by
  intro v hv
  set S := (Algebra.adjoin ℂ (Set.range (fun p : ℤˣ × I => freeK p.1 p.2) ∪
    Set.range fun p : I × {r : ℤ // r ≠ 0} => freeH p.1 p.2)).map
      ((Algebra.lsmul ℂ ℂ V).comp (mk C q))
  have hS : ∀ f ∈ S, ∀ g ∈ S, Commute f g := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact commute_lsmul_of_mem_adjoin hV ha hb
  set E := eigenPairs S hS v
  have hphi : ∀ (s : ℤˣ) (j : I) (m : ℕ), ((Algebra.lsmul ℂ ℂ V (phi C q s j ((s : ℤ) * m)),
      lWeightEigenvalue C q mon s j m) : End ℂ V × ℂ) ∈ E := fun s j m =>
    ⟨⟨_, freePhi_mem_adjoin s j _, rfl⟩, lWeightSpace_le_maxGenEigenspace s j m hv⟩
  set t : ℂ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) with ht
  have ht0 : t ≠ 0 := by
    simpa [ht] using sub_inv_ne_zero_of_not_isOfFinOrder
      (fun h => hq (h.of_pow (C.d_pos i).ne') : ¬ IsOfFinOrder (qPow C q i))
  obtain ⟨u, hu, hexp⟩ := Checks.QuantumAffine.exists_lWeightEigenvalue_eq (C := C) (q := q) mon i
  have hlog : ((Algebra.lsmul ℂ ℂ V (t • hMode C q 1 i n), t * cartanValue C q i mon n) :
      End ℂ V × ℂ) ∈ E := by
    refine mem_of_expCoeff_mem E (a := fun m => (Algebra.lsmul ℂ ℂ V (t • hMode C q 1 i m),
      t * cartanValue C q i mon m)) (fun m => ?_) n hn
    convert mul_mem (hphi (-1) i 0) (hphi 1 i m) using 1
    refine Prod.ext ?_ ?_
    · refine (map_expCoeff (AlgHom.fst ℂ (End ℂ V) ℂ) _ _).trans ?_
      dsimp only [Prod.fst_mul]
      have hk := k_mul_k_neg (C := C) (q := q) (-1) i
      rw [neg_neg] at hk
      rw [← map_mul, phi_eq_k_mul_expCoeff 1 i m, Nat.cast_zero, mul_zero, phi_zero, ← mul_assoc,
        hk, one_mul]
      refine Eq.trans ?_ (map_expCoeff (Algebra.lsmul ℂ ℂ V) _ _).symm
      simp [ht]
    · refine (map_expCoeff (AlgHom.snd ℂ (End ℂ V) ℂ) _ _).trans ?_
      dsimp only [Prod.snd_mul]
      rw [lWeightEigenvalue_one_eq, hexp, hu, expCoeff_zero, mul_one, ← mul_assoc, Units.inv_mul,
        one_mul]
      rfl
  convert (E.smul_mem hlog t⁻¹).2 using 2
  · simp [smul_smul, ht0]
  · simp [ht0]

end Published5.QCharacterTrace
