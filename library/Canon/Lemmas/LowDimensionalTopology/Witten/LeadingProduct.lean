/-
The product over simple factors of the leading Verlinde coefficients and of the asymptotics.
-/
import Canon.Lemmas.RootSystem.WeylDenominatorNeZero
import Canon.Lemmas.WittenVolume.VerlindeAsymptotic.Leading
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The leading term of a product of Verlinde numbers

For finitely many simple factors the product of the Verlinde numbers at diagonal level `k` is
`A k ^ n + O(k ^ (n - 1))` with `A` the product of the leading coefficients.  The sum over the
tuples of dominant weights of the inverse powers of Weyl's dimensions factors over the simple
factors, and this writes `A` in Witten's form.

## Main results

* `LowDimensionalTopology.Witten.isBigO_prod_number_sub`: the asymptotic of the product.
* `LowDimensionalTopology.Witten.tsum_weights_eq`: the series over the tuples.
* `LowDimensionalTopology.Witten.prod_leadingCoeff_eq`: the coefficient in Witten's form.
-/

open QuantumGroup Finset Real Filter Asymptotics WittenVolume
open scoped ENNReal

noncomputable section

namespace LowDimensionalTopology.Witten

universe v

/-- A series over the functions on a finite product of a product of terms is the product of the
series. -/
theorem tsum_pi_prod {J : Type*} [Fintype J] : ∀ {α : J → Type v} (f : ∀ j, α j → ℝ≥0∞),
    ∑' x : ∀ j, α j, ∏ j, f j (x j) = ∏ j, ∑' a, f j a := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ {α : J → Type v} (f : ∀ j, α j → ℝ≥0∞),
    ∑' x : ∀ j, α j, ∏ j, f j (x j) = ∏ j, ∑' a, f j a) ?_ ?_ ?_ J
  · intro J J' _ e ih α f
    let : Fintype J := Fintype.ofEquiv J' e.symm
    rw [← (Equiv.piCongrLeft α e).tsum_eq, ← e.prod_comp fun j => ∑' a, f j a,
      ← ih fun i => f (e i)]
    refine tsum_congr fun x => ?_
    rw [← e.prod_comp]
    exact Finset.prod_congr rfl fun i _ => by rw [Equiv.piCongrLeft_apply_apply]
  · intro α f
    simp
  · intro J _ ih α f
    rw [← Equiv.piOptionEquivProd.symm.tsum_eq, ENNReal.tsum_prod', Fintype.prod_option,
      ← ih fun j => f (some j), ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun x => by rw [Fintype.prod_option]; rfl

variable {J : Type*} [Fintype J] {I : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  {C : ∀ j, CartanDatum (I j)} (hC : ∀ j, (C j).IsFiniteType)
  (hI : ∀ j, (C j).IsIndecomposable)

include hC hI in
/-- **The asymptotic of the product of the Verlinde numbers** at diagonal level. -/
theorem isBigO_prod_number_sub {g : ℕ} (hg : 2 ≤ g) :
    (fun k : ℕ => (∏ j, Verlinde.number (C j) k g) -
        (((∏ j, leadingCoeff (C j) g) *
          (k : ℝ) ^ ((g - 1) * ∑ j, (Fintype.card (I j) + 2 * (C j).positiveRoots.ncard)) : ℝ) : ℂ))
      =O[atTop] fun k : ℕ => (k : ℝ) ^
        ((((g - 1) * ∑ j, (Fintype.card (I j) + 2 * (C j).positiveRoots.ncard) : ℕ) : ℤ) - 1) := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simpa using isBigO_zero _ _
  | insert j s hj ih =>
    set nj := (g - 1) * (Fintype.card (I j) + 2 * (C j).positiveRoots.ncard)
    set ns := (g - 1) * ∑ j ∈ s, (Fintype.card (I j) + 2 * (C j).positiveRoots.ncard)
    set A := ∏ j ∈ s, leadingCoeff (C j) g
    set a := leadingCoeff (C j) g
    obtain ⟨c, hc⟩ := exists_norm_number_sub_le (hC j) (hI j) hg
    have hne : ∀ᶠ k : ℕ in atTop, (k : ℝ) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with k hk using Nat.cast_ne_zero.2 (by omega)
    have hnj : 1 ≤ nj := by
      have : 1 ≤ Fintype.card (I j) := Fintype.card_pos_iff.2 (hI j).1
      exact one_le_mul (by omega) (by omega)
    have hj' : (fun k : ℕ => Verlinde.number (C j) k g - ((a * (k : ℝ) ^ nj : ℝ) : ℂ)) =O[atTop]
        fun k : ℕ => (k : ℝ) ^ ((nj : ℤ) - 1) := by
      refine IsBigO.of_bound c ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      rw [← Nat.cast_one, ← Nat.cast_sub hnj, zpow_natCast,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (nj - 1))]
      exact hc k hk
    have hpow : ∀ (x : ℝ) (N : ℕ), (fun k : ℕ => ((x * (k : ℝ) ^ N : ℝ) : ℂ)) =O[atTop]
        fun k : ℕ => (k : ℝ) ^ (N : ℤ) := fun x N =>
      IsBigO.of_bound |x| (Eventually.of_forall fun k => by
        rw [Complex.norm_real, zpow_natCast, norm_mul, Real.norm_eq_abs x])
    have hle : ∀ N : ℕ, (fun k : ℕ => (k : ℝ) ^ ((N : ℤ) - 1)) =O[atTop]
        fun k : ℕ => (k : ℝ) ^ (N : ℤ) := fun N => by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact zpow_le_zpow_right₀ (Nat.one_le_cast.2 hk) (by omega)
    have hjb : (fun k : ℕ => Verlinde.number (C j) k g) =O[atTop]
        fun k : ℕ => (k : ℝ) ^ (nj : ℤ) :=
      ((hj'.trans (hle nj)).add (hpow a nj)).congr_left fun k => sub_add_cancel _ _
    have hn : (g - 1) * ∑ i ∈ insert j s, (Fintype.card (I i) + 2 * (C i).positiveRoots.ncard) =
        nj + ns := by rw [Finset.sum_insert hj, mul_add]
    rw [hn]
    simp only [Finset.prod_insert hj]
    have h1 : (fun k : ℕ => Verlinde.number (C j) k g *
        ((∏ i ∈ s, Verlinde.number (C i) k g) - ((A * (k : ℝ) ^ ns : ℝ) : ℂ)))
        =O[atTop] fun k : ℕ => (k : ℝ) ^ (((nj + ns : ℕ) : ℤ) - 1) := by
      refine (hjb.mul ih).congr' EventuallyEq.rfl ?_
      filter_upwards [hne] with k hk
      rw [← zpow_add₀ hk]
      congr 1
      push_cast
      ring
    have h2 : (fun k : ℕ => (Verlinde.number (C j) k g - ((a * (k : ℝ) ^ nj : ℝ) : ℂ)) *
        ((A * (k : ℝ) ^ ns : ℝ) : ℂ)) =O[atTop] fun k : ℕ =>
            (k : ℝ) ^ (((nj + ns : ℕ) : ℤ) - 1) := by
      refine (hj'.mul (hpow A ns)).congr' EventuallyEq.rfl ?_
      filter_upwards [hne] with k hk
      rw [← zpow_add₀ hk]
      congr 1
      push_cast
      ring
    refine (h1.add h2).congr_left fun k => ?_
    simp only [A, a]
    push_cast
    ring

omit [Fintype J] [∀ j, DecidableEq (I j)] in
include hI in
/-- The values of a shifted dominant weight at the positive roots, in the form with long roots of
square length `2`, have positive product. -/
theorem prod_form_add_rho_pos (j : J) (n : I j → ℕ) :
    0 < ∏ β ∈ (hC j).finite_positiveRoots.toFinset,
      2 * ((C j).form β ((fun i => (n i : ℤ)) + (C j).rho) : ℝ) /
        ((C j).rootNorm (C j).highestRoot : ℝ) :=
  Finset.prod_pos fun β hβ => by
    rw [← rootValue_shiftedPoint_natCoord (fun i => Int.natCast_nonneg (n i)),
      show natCoord (fun i => (n i : ℤ)) = n from funext fun i => Int.toNat_natCast _]
    exact rootValue_shiftedPoint_pos (hC j) (hI j) n ((hC j).finite_positiveRoots.mem_toFinset.1 hβ)

include hI in
/-- **The series over the tuples of dominant weights** of the inverse powers of Weyl's dimensions
is the product of the limit series of the factors times the powers of their values at `ρ`. -/
theorem tsum_weights_eq {p : ℕ} (hp : 1 ≤ p) :
    ∑' x : (Σ j, I j) → ℕ, (ENNReal.ofReal (∏ j,
        (∏ β ∈ (hC j).finite_positiveRoots.toFinset,
            ((C j).form β ((fun i => (x ⟨j, i⟩ : ℤ)) + (C j).rho) : ℝ)) /
          ∏ β ∈ (hC j).finite_positiveRoots.toFinset,
            ((C j).form β (C j).rho : ℝ)))⁻¹ ^ (2 * p) =
      ENNReal.ofReal (∏ j, (∏ β ∈ (hC j).finite_positiveRoots.toFinset,
        2 * ((C j).form β (C j).rho : ℝ) / ((C j).rootNorm (C j).highestRoot : ℝ)) ^ (2 * p) *
          ∑' n, limitTerm (C j) p n) := by
  have hnonneg : ∀ j n, 0 ≤ limitTerm (C j) p n := fun j n => by
    rw [limitTerm, finprod_mem_eq_finite_toFinset_prod _ (hC j).finite_positiveRoots]
    exact Finset.prod_nonneg fun β _ => inv_nonneg.2 ((even_two_mul p).pow_nonneg _)
  set V := fun j => ∏ β ∈ (hC j).finite_positiveRoots.toFinset,
    2 * ((C j).form β (C j).rho : ℝ) / ((C j).rootNorm (C j).highestRoot : ℝ) with hV
  have hV0 : ∀ j, 0 < V j := fun j => by
    have h := prod_form_add_rho_pos hC hI j 0
    simpa [hV, show (fun _ : I j => (0 : ℤ)) + (C j).rho = (C j).rho from zero_add _] using h
  calc _ = ∑' y : ∀ j, I j → ℕ, ∏ j, ENNReal.ofReal (V j ^ (2 * p) * limitTerm (C j) p (y j)) := by
        rw [← (Equiv.piCurry fun j (_ : I j) => ℕ).symm.tsum_eq]
        refine tsum_congr fun y => ?_
        have hy : ∀ j, (fun i => ((Equiv.piCurry fun j (_ : I j) => ℕ).symm y ⟨j, i⟩ : ℤ)) =
            fun i => (y j i : ℤ) := fun j => rfl
        simp only [hy]
        have hq : ∀ j, (∏ β ∈ (hC j).finite_positiveRoots.toFinset,
              ((C j).form β ((fun i => (y j i : ℤ)) + (C j).rho) : ℝ)) /
              ∏ β ∈ (hC j).finite_positiveRoots.toFinset, ((C j).form β (C j).rho : ℝ) =
            (∏ β ∈ (hC j).finite_positiveRoots.toFinset,
              2 * ((C j).form β ((fun i => (y j i : ℤ)) + (C j).rho) : ℝ) /
                ((C j).rootNorm (C j).highestRoot : ℝ)) / V j := fun j => by
          have h0 : (2 : ℝ) ^ (hC j).finite_positiveRoots.toFinset.card /
              ((C j).rootNorm (C j).highestRoot : ℝ) ^
                (hC j).finite_positiveRoots.toFinset.card ≠ 0 :=
            div_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (Int.cast_ne_zero.2
              ((C j).rootNorm_pos_of_mem_roots ((hC j).isGreatest_highestRoot (hI j)).1).ne'))
          simp only [hV, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const]
          rw [mul_div_right_comm _ _ (_ ^ _), mul_div_right_comm _ _ (_ ^ _),
            mul_div_mul_left _ _ h0]
        have hpos : 0 < ∏ j, (∏ β ∈ (hC j).finite_positiveRoots.toFinset,
              ((C j).form β ((fun i => (y j i : ℤ)) + (C j).rho) : ℝ)) /
              ∏ β ∈ (hC j).finite_positiveRoots.toFinset, ((C j).form β (C j).rho : ℝ) :=
          Finset.prod_pos fun j _ => hq j ▸ div_pos (prod_form_add_rho_pos hC hI j _) (hV0 j)
        rw [← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_pow (inv_nonneg.2 hpos.le),
          ← ENNReal.ofReal_prod_of_nonneg fun j _ => mul_nonneg
            (pow_nonneg (hV0 j).le _) (hnonneg j _),
          ← Finset.prod_inv_distrib, ← Finset.prod_pow]
        refine congrArg ENNReal.ofReal (Finset.prod_congr rfl fun j _ => ?_)
        rw [hq, inv_div, div_pow, limitTerm,
          finprod_mem_eq_finite_toFinset_prod _ (hC j).finite_positiveRoots, div_eq_mul_inv,
          ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
        refine congrArg _ (Finset.prod_congr rfl fun β _ => ?_)
        rw [← rootValue_shiftedPoint_natCoord (fun i => Int.natCast_nonneg (y j i)),
          show natCoord (fun i => (y j i : ℤ)) = y j from funext fun i => Int.toNat_natCast _]
    _ = _ := by
        rw [tsum_pi_prod fun j n => ENNReal.ofReal (V j ^ (2 * p) * limitTerm (C j) p n),
          ENNReal.ofReal_prod_of_nonneg fun j _ =>
            mul_nonneg (pow_nonneg (hV0 j).le _) (tsum_nonneg (hnonneg j))]
        exact Finset.prod_congr rfl fun j _ => by
          rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
            (fun n => mul_nonneg (pow_nonneg (hV0 j).le _) (hnonneg j n))
            ((summable_limitTerm (hC j) (hI j) hp).mul_left _)]

include hI in
/-- **The product of the leading coefficients in Witten's form**: the special vertices times the
volumes to the power `2 g - 2` over `(2 π) ^ (2 n)` times the series. -/
theorem prod_leadingCoeff_eq {g : ℕ} (hg : 2 ≤ g) :
    (∏ j, ((1 + Set.ncard {i | (C j).highestRoot i = 1} : ℕ) : ℝ)) *
        (∏ j, (2 * π) ^ (Fintype.card (I j) + (C j).positiveRoots.ncard) *
            √(((C j).cartan.det : ℝ) * ∏ i, ((C j).rootNorm (C j).highestRoot : ℝ) /
              (2 * ((C j).d i : ℝ))) /
          ∏ β ∈ (hC j).finite_positiveRoots.toFinset,
            (2 * ((C j).form β (C j).rho : ℝ) / ((C j).rootNorm (C j).highestRoot : ℝ))) ^
          (2 * g - 2) *
        ((2 * π) ^ (2 * ((g - 1) *
          ∑ j, (Fintype.card (I j) + 2 * (C j).positiveRoots.ncard))))⁻¹ *
        ∏ j, (∏ β ∈ (hC j).finite_positiveRoots.toFinset,
          2 * ((C j).form β (C j).rho : ℝ) / ((C j).rootNorm (C j).highestRoot : ℝ)) ^
            (2 * g - 2) * ∑' n, limitTerm (C j) (g - 1) n =
      ∏ j, leadingCoeff (C j) g := by
  obtain ⟨p, rfl⟩ : ∃ p, g = p + 1 := ⟨g - 1, by omega⟩
  rw [show 2 * (p + 1) - 2 = 2 * p by omega, Nat.add_sub_cancel, ← Finset.prod_pow,
    Finset.mul_sum, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hι : 0 < ((C j).cartan.det : ℝ) * ∏ i, ((C j).rootNorm (C j).highestRoot : ℝ) /
      (2 * ((C j).d i : ℝ)) :=
    mul_pos (Int.cast_pos.2 (hC j).det_cartan_pos) (Finset.prod_pos fun i _ => div_pos
      (Int.cast_pos.2 ((C j).rootNorm_pos_of_mem_roots ((hC j).isGreatest_highestRoot (hI j)).1))
      (mul_pos two_pos (Nat.cast_pos.2 ((C j).d_pos i))))
  have hV : 0 < ∏ β ∈ (hC j).finite_positiveRoots.toFinset,
      2 * ((C j).form β (C j).rho : ℝ) / ((C j).rootNorm (C j).highestRoot : ℝ) := by
    have h := prod_form_add_rho_pos hC hI j 0
    simpa [show (fun _ : I j => (0 : ℤ)) + (C j).rho = (C j).rho from zero_add _] using h
  rw [leadingCoeff, Nat.add_sub_cancel, div_pow]
  set V := ∏ β ∈ (hC j).finite_positiveRoots.toFinset,
    2 * ((C j).form β (C j).rho : ℝ) / ((C j).rootNorm (C j).highestRoot : ℝ)
  rw [mul_pow, pow_mul (√_), Real.sq_sqrt hι.le, ← pow_mul, ← pow_mul]
  set N := (C j).positiveRoots.ncard
  set r := Fintype.card (I j)
  have hexp : (2 * π) ^ ((r + N) * (2 * p)) * (2 * π) ^ (2 * p * N) =
      (2 * π) ^ (2 * (p * (r + 2 * N))) := by
    rw [← pow_add]
    congr 1
    ring
  push_cast
  field_simp
  rw [← hexp]
  ring

end LowDimensionalTopology.Witten

end
