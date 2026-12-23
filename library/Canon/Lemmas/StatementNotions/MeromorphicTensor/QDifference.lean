/-
Meromorphic functions with the expansion of a solution of a q-difference equation.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RationalProduct
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RationalValue
import Canon.Lemmas.QuantumGroup.GTL.Tensor.StepSolution

/-!
# Meromorphic solutions of q-difference equations

If `exp (∑ (κ ^ m - 1) L m u ^ m)` is rational and `‖κ‖ ≠ 1`, the series `exp (∑ L m u ^ m)` is the
expansion at `0` of a meromorphic function on the plane: near `0` it converges, and the equation
`F (κ u) = a u F u`, `a` the rational function, continues it.

## Main results

* `StatementNotions.MeromorphicTensor.exists_meromorphic_expCoeff`
-/

noncomputable section

open Filter Topology Finset
open QuantumGroup QuantumGroup.GTL

namespace StatementNotions.MeromorphicTensor

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℂ R]
  {L : ℕ → R} {κ : ℂ}

/-- The case of an expanding factor. -/
private theorem exists_meromorphic_of_one_lt (hκ : 1 < ‖κ‖)
    (hN : IsRationalExp fun m => (κ ^ m - 1) • L m) :
    ∃ F : ℂ → R, (∀ ζ, MeromorphicAt F ζ) ∧
      ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), HasSum (fun n => ζ ^ n • QuantumAffine.expCoeff L n) (F ζ) := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  let : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hκ)
  set N : ℕ → R := fun m => (κ ^ m - 1) • L m
  obtain ⟨C, ρ, hC, hρ, hb⟩ := hN.exists_norm_le
  obtain ⟨r₀, hr₀⟩ := hN.ratExpVal_eq_exp
  have hδ : 0 < ‖κ‖ - 1 := sub_pos.2 hκ
  -- the growth of the exponents
  set D : ℝ := C / (‖κ‖ - 1) + ‖L 0‖
  have hD : 0 ≤ D := by positivity
  have hL : ∀ m, ‖L m‖ ≤ D * ρ ^ m := fun m => by
    rcases m with _ | m
    · simpa [D] using div_nonneg hC hδ.le
    have h1 : ‖κ‖ - 1 ≤ ‖κ ^ (m + 1) - 1‖ := by
      have := norm_sub_norm_le (κ ^ (m + 1)) 1
      rw [norm_pow] at this
      have hone : ‖(1 : ℂ)‖ = 1 := norm_one
      have hpow : ‖κ‖ ≤ ‖κ‖ ^ (m + 1) := le_self_pow₀ hκ.le m.succ_ne_zero
      linarith
    have h2 : (‖κ‖ - 1) * ‖L (m + 1)‖ ≤ C * ρ ^ (m + 1) :=
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by
        rw [← norm_smul]; exact hb (m + 1))
    have h3 : ‖L (m + 1)‖ ≤ C / (‖κ‖ - 1) * ρ ^ (m + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith [norm_nonneg (L 0)]
  set E : ℂ → R := fun ζ => NormedSpace.exp (∑' m, ζ ^ (m + 1) • L (m + 1))
  set a : ℂ → R := fun ζ => ratExpVal N ζ⁻¹
  have hsmall : ∀ {c : ℝ}, ∀ᶠ ζ in 𝓝 (0 : ℂ), c * ‖ζ‖ < 1 := fun {c} =>
    (show Tendsto (fun ζ : ℂ => c * ‖ζ‖) (𝓝 0) (𝓝 0) by
      simpa using (tendsto_norm_zero (E := ℂ)).const_mul c).eventually_lt_const one_pos
  have hE : ∀ᶠ ζ in 𝓝 (0 : ℂ), HasSum (fun n => ζ ^ n • QuantumAffine.expCoeff L n) (E ζ) :=
    hsmall.mono fun ζ hζ => hasSum_exp hD (by linarith) hL hζ
  have hEan : AnalyticAt ℂ E 0 := by
    refine ⟨fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (QuantumAffine.expCoeff L n),
      hasFPowerSeriesAt_iff.2 ?_⟩
    filter_upwards [hE] with ζ hζ
    simpa [FormalMultilinearSeries.coeff] using hζ
  -- the equation near the origin
  have hsum : ∀ {e : ℕ → R} {B : ℝ}, (∀ m, ‖e m‖ ≤ B * ρ ^ m) → ∀ {ζ : ℂ}, ρ * ‖ζ‖ < 1 →
      Summable fun m => ζ ^ (m + 1) • e (m + 1) := fun {e B} he {ζ} hζ => by
    refine .of_norm_bounded ((summable_nat_add_iff 1).2
      ((summable_geometric_of_lt_one (by positivity) hζ).mul_left B)) fun m => ?_
    rw [norm_smul, norm_pow, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (he (m + 1)) (pow_nonneg (norm_nonneg ζ) (m + 1))]
  obtain ⟨r, hr, hr'⟩ : ∃ r > 0, ∀ ζ : ℂ, ‖ζ‖ < r → AnalyticAt ℂ E ζ ∧
      HasSum (fun n => ζ ^ n • QuantumAffine.expCoeff L n) (E ζ) ∧
      (ζ ≠ 0 → E (κ * ζ) = a ζ * E ζ) := by
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 ((hEan.eventually_analyticAt.and hE).and
      ((hsmall (c := ρ)).and (hsmall (c := r₀))))
    refine ⟨r, hr, fun ζ hζ => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h (by simpa using hζ)
    refine ⟨h1, h2, fun h0 => ?_⟩
    have hz : r₀ < ‖ζ⁻¹‖ := by
      rwa [norm_inv, ← one_div, lt_div_iff₀ (norm_pos_iff.2 h0)]
    simp only [a, hr₀ _ hz, inv_pow, inv_inv, E]
    rw [← NormedSpace.exp_add_of_commute (Commute.all _ _), ← (hsum hb h3).tsum_add (hsum hL h3)]
    refine congrArg _ (tsum_congr fun m => ?_)
    rw [mul_pow, ← smul_add, show N (m + 1) = (κ ^ (m + 1) - 1) • L (m + 1) from rfl, sub_smul,
      one_smul, sub_add_cancel, smul_smul, mul_comm]
  -- the continuation
  set G : ℕ → ℂ → R := fun n ζ =>
    (∏ k ∈ range n, a ((κ ^ (k + 1))⁻¹ * ζ)) * E ((κ ^ n)⁻¹ * ζ) with hG
  have hdiv : ∀ (n : ℕ) (ζ : ℂ), ‖(κ ^ (n + 1))⁻¹ * ζ‖ ≤ ‖(κ ^ n)⁻¹ * ζ‖ := fun n ζ => by
    simp only [norm_mul, norm_inv, norm_pow]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ hκ.le n.le_succ)) (norm_nonneg ζ)
  have hstep : ∀ {n m : ℕ} {ζ : ℂ}, ζ ≠ 0 → ‖(κ ^ n)⁻¹ * ζ‖ < r → n ≤ m → G m ζ = G n ζ := by
    intro n m ζ h0 hn hnm
    suffices ‖(κ ^ m)⁻¹ * ζ‖ < r ∧ G m ζ = G n ζ from this.2
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨hn, rfl⟩
    | succ m _ ih =>
      have hlt := (hdiv m ζ).trans_lt ih.1
      refine ⟨hlt, Eq.trans ?_ ih.2⟩
      have h := (hr' _ hlt).2.2 (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hκ0)) h0)
      rw [show κ * ((κ ^ (m + 1))⁻¹ * ζ) = (κ ^ m)⁻¹ * ζ by rw [pow_succ]; field_simp] at h
      simp only [hG, prod_range_succ, mul_assoc, h]
  have hex : ∀ ζ : ℂ, ∃ n : ℕ, ‖(κ ^ n)⁻¹ * ζ‖ < r := fun ζ => by
    have : Tendsto (fun n : ℕ => ‖(κ ^ n)⁻¹ * ζ‖) atTop (𝓝 0) := by
      simp only [norm_mul, norm_inv, norm_pow]
      simpa [inv_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ hκ)).mul_const ‖ζ‖
    exact (this.eventually_lt_const hr).exists
  choose ν hν using hex
  have hF : ∀ {n : ℕ} {ζ : ℂ}, ζ ≠ 0 → ‖(κ ^ n)⁻¹ * ζ‖ < r → G (ν ζ) ζ = G n ζ := fun {n ζ} h0 hn =>
    (hstep h0 (hν ζ) (le_max_left _ n)).symm.trans (hstep h0 hn (le_max_right _ _))
  have hev : ∀ (n : ℕ) (x : ℂ), ‖(κ ^ n)⁻¹ * x‖ < r →
      ∀ᶠ ζ in 𝓝[≠] x, G n ζ = G (ν ζ) ζ := fun n x hn => by
    have h1 : ∀ᶠ ζ in 𝓝 x, ‖(κ ^ n)⁻¹ * ζ‖ < r :=
      (show ContinuousAt (fun ζ : ℂ => ‖(κ ^ n)⁻¹ * ζ‖) x by fun_prop).eventually_lt_const hn
    filter_upwards [nhdsWithin_le_nhds h1,
      nhdsNE_le_cofinite x (Set.finite_singleton (0 : ℂ)).compl_mem_cofinite] with ζ hζ h0
    exact (hF h0 hζ).symm
  have h0 : ‖(κ ^ 0)⁻¹ * (0 : ℂ)‖ < r := by simpa using hr
  have hG0 : ∀ ζ, G 0 ζ = E ζ := fun ζ => by simp [hG]
  refine ⟨fun ζ => G (ν ζ) ζ, fun x => ?_, ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · exact (hEan.meromorphicAt.congr (.of_forall fun ζ => (hG0 ζ).symm)).congr (hev 0 0 h0)
    · refine MeromorphicAt.congr ?_ (hev (ν x) x (hν x))
      simp only [hG, ← smul_eq_mul (a := ∏ _ ∈ _, _)]
      refine (meromorphicAt_prod_range _ fun k _ => ?_).fun_smul ?_
      · refine (hN.meromorphicAt_ratExpVal _).comp_analyticAt
          (g := fun ζ => ((κ ^ (k + 1))⁻¹ * ζ)⁻¹) ((analyticAt_const.mul analyticAt_id).inv ?_)
        exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ hκ0)) hx
      · exact ((hr' _ (hν x)).1.comp_of_eq (f := fun ζ => (κ ^ ν x)⁻¹ * ζ) (by fun_prop)
          rfl).meromorphicAt
  · filter_upwards [hev 0 0 h0, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr)] with ζ hζ hlt
    rw [← hζ, hG0]
    exact (hr' ζ (by simpa using hlt)).2.1

/-- **The series `exp (∑ L m u ^ m)` is the expansion of a meromorphic function** when
`exp (∑ (κ ^ m - 1) L m u ^ m)` is rational for a factor `κ` off the unit circle. -/
theorem exists_meromorphic_expCoeff (hκ0 : κ ≠ 0) (hκ : ‖κ‖ ≠ 1)
    (hN : IsRationalExp fun m => (κ ^ m - 1) • L m) :
    ∃ F : ℂ → R, (∀ ζ, MeromorphicAt F ζ) ∧
      ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), HasSum (fun n => ζ ^ n • QuantumAffine.expCoeff L n) (F ζ) := by
  rcases hκ.lt_or_gt with h | h
  · refine exists_meromorphic_of_one_lt (κ := κ⁻¹) ?_
      ((hN.pow_mul (algebraMap ℂ R κ⁻¹)).neg.congr fun n => ?_)
    · rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.2 hκ0)).2 h
    · rw [Pi.neg_apply, ← map_pow, ← Algebra.smul_def, smul_smul, ← neg_smul, mul_sub, ← mul_pow,
        inv_mul_cancel₀ hκ0]
      congr 1
      ring
  · exact exists_meromorphic_of_one_lt h hN

/-- The same for commuting elements of an algebra that need not be commutative. -/
theorem exists_meromorphic_expCoeff_of_commute {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [FiniteDimensional ℂ A] {L : ℕ → A} (hL : ∀ m n, Commute (L m) (L n)) (hκ0 : κ ≠ 0)
    (hκ : ‖κ‖ ≠ 1) (hN : ∃ g : Polynomial ℂ, g ≠ 0 ∧ LinearRecurrence.IsGeneratingPoly g fun n =>
      QuantumAffine.expCoeff (fun m => (κ ^ m - 1) • L m) (n + 1)) :
    ∃ F : ℂ → A, (∀ ζ, MeromorphicAt F ζ) ∧
      ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), HasSum (fun n => ζ ^ n • QuantumAffine.expCoeff L n) (F ζ) := by
  set S := Algebra.adjoin ℂ (Set.range L)
  let : NormedCommRing S :=
    { (inferInstance : NormedRing S) with
      mul_comm := fun x y => Subtype.ext (Algebra.commute_of_mem_adjoin_of_forall_mem_commute y.2
        (by
          rintro _ ⟨n, rfl⟩
          refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute x.2 ?_).symm
          rintro _ ⟨m, rfl⟩
          exact hL n m)) }
  set L' : ℕ → S := fun m => ⟨L m, Algebra.subset_adjoin ⟨m, rfl⟩⟩
  obtain ⟨F, hF, hF0⟩ := exists_meromorphic_expCoeff (L := L') hκ0 hκ
    (isRationalExp_of_algHom S.val Subtype.val_injective (AlgHom.id ℂ A) (fun m => rfl) hN)
  set ι : S →L[ℂ] A := LinearMap.mkContinuous S.val.toLinearMap 1 fun x => by
    rw [one_mul]; exact le_rfl
  refine ⟨fun ζ => F ζ, fun ζ => ?_, hF0.mono fun ζ hζ => ?_⟩
  · obtain ⟨n, hn⟩ := hF ζ
    exact ⟨n, ((ι.analyticAt _).comp hn).congr (.of_forall fun z => by simp [ι])⟩
  · refine (hζ.map ι ι.continuous).congr_fun fun n => ?_
    have : S.val (QuantumAffine.expCoeff L' n) = QuantumAffine.expCoeff L n :=
      QuantumAffine.map_expCoeff S.val L' n
    simp [ι, ← this]

end StatementNotions.MeromorphicTensor
