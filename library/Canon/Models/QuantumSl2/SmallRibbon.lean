import Canon.Models.QuantumSl2.SmallCasimir
import Canon.Lemmas.HenningsSmall.GaussSum
import Canon.Models.QuantumSl2.SmallWitness

/-!
# The coefficients of the ribbon element of `u_q(sl₂)`

The element `v = K⁻¹ u` of the Kassel R-matrix is `∑ κ_n q ^ ((n-1)(h-2n) - h²/2) F^n π_h E^n`
with `κ_0 = 1` and all `κ_n ≠ 0`. In particular its Cartan part is `q ^ (-h - h²/2)` and its top
coefficient is a nonzero multiple of a Gauss sum.
-/

noncomputable section

open UqSl2

namespace HenningsSmall

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} [NeZero ℓ] [IsSmallRoot q ℓ]

omit [NeZero ℓ] in
/-- `S (F ^ n)` is a nonzero multiple of `K ^ n F ^ n`. -/
theorem exists_antipode_F_pow (n : ℕ) :
    ∃ d : k, d ≠ 0 ∧ (n = 0 → d = 1) ∧
      HopfAlgebra.antipode k ((toSmall q ℓ (gen Gen.F)) ^ n) = d • ((toSmall q ℓ (gen Gen.K)) ^ n *
        (toSmall q ℓ (gen Gen.F)) ^ n) := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, fun _ => rfl, by simp⟩
  | succ n ih =>
    obtain ⟨d, hd, -, he⟩ := ih
    refine ⟨-(d * UqSl2.qp q ^ n),
      neg_ne_zero.2 (mul_ne_zero hd (pow_ne_zero _ (Units.ne_zero _))), fun h => by simp at h, ?_⟩
    rw [pow_succ, HopfAlgebra.antipode_mul_antidistrib, he, SmallDrinfeld.antipode_F,
      SmallDrinfeld.neg_mul_small, mul_smul_comm, mul_assoc, ← mul_assoc (toSmall q ℓ (gen Gen.F)),
      SmallR.F_mul_K_pow', smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, ← pow_succ',
      ← mul_assoc, ← pow_succ', small_neg_eq, smul_smul]
    ring_nf
    rw [← pow_succ, add_comm 1 n]

omit [NeZero ℓ] in
/-- `S (K ^ j) = K ^ (-j)`. -/
theorem antipode_K_pow (j : ℕ) : HopfAlgebra.antipode k ((toSmall q ℓ (gen Gen.K)) ^ j) =
    (toSmall q ℓ (gen Gen.Kinv)) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, HopfAlgebra.antipode_mul_antidistrib, ih, SmallDrinfeld.antipode_K, ← pow_succ']

/-- The coefficients of the ribbon element. -/
theorem exists_ribbonV_coeff (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) :
    ∃ κ : ℕ → k, κ 0 = 1 ∧ (∀ n < ℓ, κ n ≠ 0) ∧ ribbonV q ℓ = weightZeroElt q fun n h =>
      κ n * rootExp q (((n : ZMod ℓ) - 1) * (h - 2 * (n : ZMod ℓ)) - (2 : ZMod ℓ)⁻¹ * h * h) := by
  have hq := hζ.pow_eq_one
  have h2 := two_mul_inv (ℓ := ℓ) hodd
  choose d hd hd0 hde using exists_antipode_F_pow (q := q) (ℓ := ℓ)
  refine ⟨fun n => rCoeff q n * d n, by simp only [SmallR.rCoeff_zero, hd0 0 rfl, one_mul],
    fun n hn => mul_ne_zero ?_ (hd n), ?_⟩
  · have hF := Gaussian.qFact_ne_zero (SmallR.qm_isPrimitiveRoot (q := q) (ℓ := ℓ)) hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [SmallR.rCoeff_zero]; exact one_ne_zero
    · exact div_ne_zero (pow_ne_zero _ (SmallR.sub_inv_ne_zero (q := q) (ℓ := ℓ) (by omega))) hF
  have hu : drinfeldU q ℓ = ∑ n ∈ Finset.range ℓ, ∑ h : ZMod ℓ,
      (rCoeff q n * d n * rootExp q (-(2 : ZMod ℓ)⁻¹ * h * h)) •
        ((toSmall q ℓ (gen Gen.K)) ^ n * ((toSmall q ℓ (gen Gen.F)) ^ n * weightIdem q h *
          (toSmall q ℓ (gen Gen.E)) ^ n)) := by
    rw [SmallDrinfeld.drinfeldU_eq_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    refine Finset.sum_bij' (fun j _ => 2 * (j : ZMod ℓ)) (fun h _ => ((2 : ZMod ℓ)⁻¹ * h).val)
      (fun j _ => Finset.mem_univ _) (fun h _ => Finset.mem_range.mpr (ZMod.val_lt _))
      (fun j hj => ?_) (fun h _ => ?_) fun j _ => ?_
    · rw [← mul_assoc, mul_comm _ (2 : ZMod ℓ), h2, one_mul,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]
    · rw [ZMod.natCast_zmod_val, ← mul_assoc, h2, one_mul]
    · have hpi : (toSmall q ℓ (gen Gen.Kinv)) ^ j * weightIdem q (2 * (j : ZMod ℓ)) =
          rootExp q (-(2 : ZMod ℓ)⁻¹ * (2 * (j : ZMod ℓ)) * (2 * (j : ZMod ℓ))) •
            weightIdem q (2 * (j : ZMod ℓ)) := by
        conv_rhs =>
          rw [← one_mul (weightIdem q (2 * (j : ZMod ℓ))),
            ← SmallR.Kinv_pow_mul_K_pow (q := q) (ℓ := ℓ) j,
              mul_assoc ((toSmall q ℓ (gen Gen.Kinv)) ^ j), K_pow_mul_weightIdem hq,
            mul_smul_comm, smul_smul, ← rootExp_add hq]
        rw [show -(2 : ZMod ℓ)⁻¹ * (2 * (j : ZMod ℓ)) * (2 * (j : ZMod ℓ)) +
          (j : ZMod ℓ) * (2 * (j : ZMod ℓ)) = 0 by
            linear_combination (-2 * (j : ZMod ℓ) * (j : ZMod ℓ)) * h2, rootExp_zero, one_smul]
      rw [HopfAlgebra.antipode_mul_antidistrib,
        hde, antipode_K_pow, kProj_eq_weightIdem hq, smul_mul_assoc, smul_mul_assoc,
        mul_assoc, mul_assoc, ← mul_assoc ((toSmall q ℓ (gen Gen.Kinv)) ^ j), hpi, smul_mul_assoc,
          mul_smul_comm,
        mul_smul_comm, smul_smul, smul_smul]
      simp only [mul_assoc]
  rw [ribbonV, hu, weightZeroElt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hKi : ∀ m : SmallU q ℓ, ∀ x : ZMod ℓ, (toSmall q ℓ (gen Gen.K)) * m = rootExp q x • m →
      (toSmall q ℓ (gen Gen.Kinv)) * m = rootExp q (-x) • m := fun m x hm => by
    have e := congrArg (fun y => rootExp q (-x) • ((toSmall q ℓ (gen Gen.Kinv)) * y)) hm
    simp only [← mul_assoc, SmallR.Kinv_mul_K', one_mul, mul_smul_comm, smul_smul] at e
    rw [e, ← rootExp_add hq, neg_add_cancel, rootExp_zero, one_smul]
  have hKn : ∀ m : ℕ, (toSmall q ℓ (gen Gen.K)) ^ m * weightMon q n h n =
      rootExp q ((m : ZMod ℓ) * (h - 2 * (n : ZMod ℓ))) • weightMon q n h n := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_assoc, K_mul_weightMon hq, mul_smul_comm, ih, smul_smul, ← rootExp_add hq]
      congr 2; push_cast; ring
  rw [mul_smul_comm, show (toSmall q ℓ (gen Gen.F)) ^ n * weightIdem q h *
    (toSmall q ℓ (gen Gen.E)) ^ n = weightMon q n h n from rfl, hKn,
    mul_smul_comm, hKi _ _ (K_mul_weightMon hq n h n), smul_smul, smul_smul,
    mul_assoc (rCoeff q n * d n), ← rootExp_add hq, mul_assoc (rCoeff q n * d n),
    ← rootExp_add hq]
  congr 3
  ring

/-- The Cartan part of a product with an inverse. -/
theorem hcMul_zero_of_mul_eq_one (hζ : IsPrimitiveRoot (q : k) ℓ) {p p' : ℕ → ZMod ℓ → k}
    (hp : ∀ x, Commute (weightZeroElt q p) x)
    (h1 : weightZeroElt q p * weightZeroElt q p' = 1) (h : ZMod ℓ) : p 0 h * p' 0 h = 1 := by
  have e := congrArg (weightCoeff hζ 0 h 0) h1
  rw [weightZeroElt_mul hζ hp, weightCoeff_weightZeroElt hζ _ (NeZero.pos ℓ) (NeZero.pos ℓ),
    if_pos rfl] at e
  rw [show (1 : SmallU q ℓ) = ∑ g : ZMod ℓ, weightMon q 0 g 0 by
    simp [weightMon, sum_weightIdem hζ]] at e
  simpa [hcMul, weightCoeff_weightMon hζ (NeZero.pos ℓ) (NeZero.pos ℓ)] using e

/-- The Cartan part of the ribbon element is `q ^ (-h - h²/2)`, and of its inverse `q ^ (h +
  h²/2)`. -/
theorem exists_ribbonV_cartan (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ) :
    ∃ p p' : ℕ → ZMod ℓ → k, IsHarishChandra q p ∧ IsHarishChandra q p' ∧
      ribbonV q ℓ = weightZeroElt q p ∧ Ring.inverse (ribbonV q ℓ) = weightZeroElt q p' ∧
      (∀ h, p 0 h = rootExp q (-(h + (2 : ZMod ℓ)⁻¹ * h * h))) ∧
      ∀ h, p' 0 h = rootExp q (h + (2 : ZMod ℓ)⁻¹ * h * h) := by
  obtain ⟨κ, hκ0, -, hv⟩ := exists_ribbonV_coeff (q := q) (ℓ := ℓ) hζ hodd
  have hc : ∀ x, Commute (ribbonV q ℓ) x := fun x => ribbonV_commute x
  have hci : ∀ x, Commute (Ring.inverse (ribbonV q ℓ)) x := fun x => by
    obtain ⟨u, hu⟩ := ribbonV_isUnit (q := q) (ℓ := ℓ)
    rw [← hu, Ring.inverse_unit]
    exact Commute.units_inv_left (hu ▸ hc x)
  obtain ⟨p', hp', hi⟩ := exists_isHarishChandra hζ hodd hℓ hci
  have hp := IsHarishChandra.of_commute hζ hℓ (by rw [← hv]; exact (hc _).symm)
  have h0 : ∀ h : ZMod ℓ, κ 0 * rootExp q ((((0 : ℕ) : ZMod ℓ) - 1) *
      (h - 2 * ((0 : ℕ) : ZMod ℓ)) - (2 : ZMod ℓ)⁻¹ * h * h) =
        rootExp q (-(h + (2 : ZMod ℓ)⁻¹ * h * h)) := fun h => by
    rw [hκ0, one_mul, Nat.cast_zero]; congr 1; ring
  refine ⟨_, p', hp, hp', hv, hi, h0, fun h => ?_⟩
  have e := hcMul_zero_of_mul_eq_one hζ (p' := p') (fun x => hv ▸ hc x)
    (by rw [← hv, ← hi, Ring.mul_inverse_cancel _ ribbonV_isUnit]) h
  rw [h0, rootExp_neg hζ.pow_eq_one, inv_mul_eq_one₀ (rootExp_ne_zero _)] at e
  exact e.symm

/-- The top form does not vanish at the ribbon element. -/
theorem topForm_ribbonV_ne_zero (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ) :
    topForm q hζ (ribbonV q ℓ) ≠ 0 := by
  obtain ⟨κ, -, hκ, hv⟩ := exists_ribbonV_coeff (q := q) (ℓ := ℓ) hζ hodd
  have hq := hζ.pow_eq_one
  have hn : ((ℓ - 1 : ℕ) : ZMod ℓ) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [hv, topForm_weightZeroElt, Finset.sum_congr rfl fun h _ => show
      rootExp q h * (κ (ℓ - 1) * rootExp q ((((ℓ - 1 : ℕ) : ZMod ℓ) - 1) *
        (h - 2 * ((ℓ - 1 : ℕ) : ZMod ℓ)) - (2 : ZMod ℓ)⁻¹ * h * h)) =
      κ (ℓ - 1) * rootExp q (-1 * (2 : ZMod ℓ)⁻¹ * h * h + (-1) * h + (-4)) by
        rw [mul_left_comm, ← rootExp_add hq, hn]; congr 2; ring,
    ← Finset.mul_sum, sum_rootExp_square hq hodd (-1) (-1) (-4) (by ring)]
  exact mul_ne_zero (hκ _ (by omega))
    (mul_ne_zero (rootExp_ne_zero _) (gaussHalf_ne_zero hζ hodd).2)

end HenningsSmall
