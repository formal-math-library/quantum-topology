/-
The coefficients of the all-order expansion of the coloured Jones polynomials near `q = 1`.

Lemma-level file: no notion of the library is defined here.
-/
import Canon.Lemmas.Analysis.AsymptoticSchwarz
import Canon.Lemmas.MelvinMorton.AllOrderExpansion
import Canon.Lemmas.MelvinMorton.RationalExpansion
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The strong asymptotic expansion of the coloured Jones polynomials of a braid word

Rozansky's rationality of the state sum says that, for each colour `N`, the coloured Jones
polynomial is congruent to `∑ n < E, (q - 1) ^ n * R n (q ^ N) / Δ (q ^ N) ^ (2 * n + 1)` modulo
`(q - 1) ^ E`.  At `q = exp (θ / N)` this gives the Taylor expansions at `θ = 0`; with the
uniform expansion of the state sum in powers of `1 / N` and Schwarz's lemma they identify the
coefficients of that expansion and improve its error to a power of `θ / N`.

## Main results

* `MelvinMorton.exists_numerators_sub_one_pow_dvd`
* `MelvinMorton.exists_rationalExpansion_normalized_of_isClosure`
-/

open scoped Manifold
open Finset

namespace MelvinMorton

/-- A ring homomorphism after the evaluation of Laurent polynomials is an evaluation. -/
theorem map_eval₂_eq {A B S : Type*} [CommRing A] [CommRing B] [CommRing S] (g : B →+* S)
    (f : A →+* B) (u : Bˣ) (p : LaurentPolynomial A) :
    g (LaurentPolynomial.eval₂ f u p) =
      LaurentPolynomial.eval₂ (g.comp f) (Units.map (g : B →* S) u) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
    simp only [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, RingHom.comp_apply]
    rw [← map_zpow]
    rfl

/-- A Laurent polynomial whose expansion at `q = 1` is divisible by `X ^ E` is divisible by
`(T - 1) ^ E`. -/
theorem exists_eq_sub_one_pow_mul_of_X_pow_dvd_expandAtOne (Z : LaurentPolynomial ℤ) (E : ℕ)
    (h : (PowerSeries.X : PowerSeries ℤ) ^ E ∣ expandAtOne Z) :
    ∃ c : LaurentPolynomial ℤ, Z = (LaurentPolynomial.T 1 - 1) ^ E * c := by
  obtain ⟨a, P, hP⟩ := LaurentPolynomial.exists_T_pow Z
  have h1 : ((Polynomial.taylor 1 P : Polynomial ℤ) : PowerSeries ℤ) =
      expandAtOne (Polynomial.toLaurent P) := by
    rw [expandAtOne, LaurentPolynomial.eval₂_toLaurent, Polynomial.taylor_apply, Polynomial.comp,
      ← Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.hom_eval₂, coe_onePlusX]
    congr 1
    · ext x
      simp
    · simp [add_comm]
  have h2 : (Polynomial.X : Polynomial ℤ) ^ E ∣ Polynomial.taylor 1 P := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [← Polynomial.coeff_coe, h1, hP, map_mul]
    exact PowerSeries.X_pow_dvd_iff.mp (h.mul_right _) d hd
  obtain ⟨G, hG⟩ := h2
  have hP' : P = (Polynomial.X - Polynomial.C 1) ^ E * Polynomial.taylor (-1) G := by
    have h3 := congrArg (Polynomial.taylor (-1)) hG
    rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero, Polynomial.taylor_mul,
      Polynomial.taylor_pow, Polynomial.taylor_X] at h3
    rw [h3, map_neg, ← sub_eq_add_neg]
  refine ⟨Polynomial.toLaurent (Polynomial.taylor (-1) G) * LaurentPolynomial.T (-(a : ℤ)), ?_⟩
  have hZ : Z = Polynomial.toLaurent P * LaurentPolynomial.T (-(a : ℤ)) := by
    rw [hP, mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
      mul_one]
  rw [hZ, hP', map_mul, map_pow, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C, map_one,
    mul_assoc]

/-- **Rationality in every colour.** For a braid word whose permutation is a single cycle there
are Laurent polynomials `R n` with `R 0 = 1` such that for every colour `N` and every `M` the
state sum at `t = T ^ N`, `Q = T`, times the power `2 * M + 1` of the Alexander polynomial at
`T ^ N`, is congruent to `∑ n ≤ M, (T - 1) ^ n * R n * Δ ^ (2 * (M - n))`, at `T ^ N`, modulo
`(T - 1) ^ (M + 1)`. -/
theorem exists_numerators_sub_one_pow_dvd {m : ℕ} (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) (hw : (Braid.strandPerm w).IsCycleOn Set.univ) :
    ∃ R : ℕ → LaurentPolynomial ℤ, R 0 = 1 ∧ ∀ N M : ℕ, 1 ≤ N → ∃ c : LaurentPolynomial ℤ,
      normalisedStateSum (Burau.tUnit ^ N) Burau.tUnit (w.reverse.map ColoredJones.toCrossing)
            (⟨0, hm⟩ : Fin m) (N - 1) *
          LaurentPolynomial.eval₂ LaurentPolynomial.C (Burau.tUnit ^ N)
            (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) ^ (2 * M + 1) -
        ∑ n ∈ range (M + 1), (LaurentPolynomial.T 1 - 1) ^ n *
          LaurentPolynomial.eval₂ LaurentPolynomial.C (Burau.tUnit ^ N) (R n) *
          LaurentPolynomial.eval₂ LaurentPolynomial.C (Burau.tUnit ^ N)
            (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) ^ (2 * (M - n)) =
        (LaurentPolynomial.T 1 - 1) ^ (M + 1) * c := by
  set Δ := Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w)) with hΔdef
  set cs := w.reverse.map ColoredJones.toCrossing with hcs
  set o : Fin m := ⟨0, hm⟩
  have hcyc : (wordPerm cs).IsCycleOn Set.univ := by
    rw [hcs, ColoredJones.wordPerm_map_toCrossing, ColoredJones.strandPerm_reverse]
    exact hw.inv
  have hΔ : Δ = LaurentPolynomial.T (((Fintype.card (Fin m) : ℤ) - 1 - exponentSum cs) / 2) *
      (1 - cutMatrix Burau.tUnit cs o).det := by
    rw [hΔdef, hcs, Burau.alexander_eq, Burau.det_one_sub_cutMatrix,
      Burau.toAdd_exponentSum_mk_eq_wordExponent, Nat.cast_pred hm,
      ColoredJones.exponentSum_map_toCrossing, ColoredJones.wordExponent_reverse,
      Fintype.card_fin]
  obtain ⟨R, hR0, hR⟩ := exists_coeffTendsto_normalisedStateSum cs hcyc o
  rw [← hΔ] at hR
  refine ⟨R, hR0, fun N M hN => ?_⟩
  have hΔ1 : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 Δ = 1 :=
    Burau.eval₂_one_alexander_of_isCycleOn _ (by
      have h1 := hw.inv
      rwa [Braid.strandPerm_eq_toPerm_inv, inv_inv] at h1)
  have hu : IsUnit (expandAtPow (N : ℤ) Δ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, expandAtPow, map_eval₂_eq]
    have e1 : (PowerSeries.constantCoeff.comp (PowerSeries.C (R := ℤ))) = RingHom.id ℤ :=
      RingHom.ext_int _ _
    have e2 : Units.map ((PowerSeries.constantCoeff : PowerSeries ℤ →+* ℤ) :
        PowerSeries ℤ →* ℤ) (onePlusX ^ (N : ℤ)) = 1 :=
      Units.ext (constantCoeff_onePlusX_zpow _)
    rw [e1, e2, hΔ1]
    exact isUnit_one
  obtain ⟨u, hu⟩ := hu.exists_right_inv
  have hlim := hR (N : ℤ) u hu
  set G : ℕ → PowerSeries ℤ := fun n => expandAtPow (N : ℤ) (R n) * u ^ (2 * n + 1) with hG
  set A := normalisedStateSum (onePlusX ^ N) onePlusX cs o (N - 1) with hA
  have hAeq : A = diagonalHom (PowerSeries.mk G) := by
    refine CoeffTendsto.unique (coeffTendsto_of_eq (N - 1) fun M' hM' => ?_) hlim
    rw [zpow_natCast]
    exact normalisedStateSum_eq_of_le onePlusX N hN cs hcyc o M' hM'
  have hdvd : (PowerSeries.X : PowerSeries ℤ) ^ (M + 1) ∣
      A - ∑ n ∈ range (M + 1), PowerSeries.X ^ n * G n := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, sub_eq_zero, hAeq]
    exact (coeff_eq_coeff_diagonalHom_of_X_pow_dvd (by rw [sub_self]; exact dvd_zero _) hk).symm
  -- the same at the level of Laurent polynomials
  have e : Units.map ((expandAtOne : LaurentPolynomial ℤ →+* PowerSeries ℤ) :
      LaurentPolynomial ℤ →* PowerSeries ℤ) Burau.tUnit = onePlusX := by
    refine Units.ext ?_
    rw [Units.coe_map, Burau.tUnit_val, coe_onePlusX]
    exact expandAtOne_T_one
  have ht : ∀ p : LaurentPolynomial ℤ, expandAtOne (LaurentPolynomial.eval₂ LaurentPolynomial.C
      (Burau.tUnit ^ N) p) = expandAtPow (N : ℤ) p := by
    intro p
    rw [map_eval₂_eq, expandAtPow, zpow_natCast, map_pow, e,
      RingHom.ext_int (expandAtOne.comp LaurentPolynomial.C) (PowerSeries.C (R := ℤ))]
  have hp : expandAtOne (normalisedStateSum (Burau.tUnit ^ N) Burau.tUnit cs o (N - 1)) = A := by
    rw [map_normalisedStateSum, map_pow, e, hA]
  refine exists_eq_sub_one_pow_mul_of_X_pow_dvd_expandAtOne _ _ ?_
  simp only [map_sub, map_sum, map_mul, map_pow, map_one, ht, hp, expandAtOne_T_one,
    add_sub_cancel_left]
  set D := expandAtPow (N : ℤ) Δ with hD
  have key : A * D ^ (2 * M + 1) -
      ∑ n ∈ range (M + 1), PowerSeries.X ^ n * expandAtPow (N : ℤ) (R n) * D ^ (2 * (M - n)) =
      (A - ∑ n ∈ range (M + 1), PowerSeries.X ^ n * G n) * D ^ (2 * M + 1) := by
    rw [sub_mul, sum_mul]
    congr 1
    refine sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    have h2 : u ^ (2 * n + 1) * D ^ (2 * n + 1) = 1 := by rw [← mul_pow, mul_comm, hu, one_pow]
    rw [hG, show 2 * M + 1 = 2 * (M - n) + (2 * n + 1) by omega, pow_add]
    linear_combination
      -(PowerSeries.X ^ n * expandAtPow (N : ℤ) (R n) * D ^ (2 * (M - n))) * h2
  rw [key]
  exact hdvd.mul_right _

/-- An entire function that is at most `C * ‖y‖ ^ E` near `0` is `y ^ E` times an entire
function. -/
theorem exists_differentiable_eq_pow_mul_of_norm_le {g : ℂ → ℂ} (hg : Differentiable ℂ g) {C : ℝ}
    {E : ℕ} (h : ∀ y, ‖y‖ ≤ 1 → ‖g y‖ ≤ C * ‖y‖ ^ E) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ y, g y = y ^ E * q y := by
  induction E generalizing g with
  | zero => exact ⟨g, hg, fun y => by rw [pow_zero, one_mul]⟩
  | succ E ih =>
    have h0 : g 0 = 0 := norm_le_zero_iff.mp ((h 0 (by simp)).trans (by simp))
    have hd : Differentiable ℂ (dslope g 0) := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hg.differentiableOn)
    have heq : ∀ y, g y = y * dslope g 0 y := fun y => by
      have h1 := sub_smul_dslope g 0 y
      rwa [sub_zero, smul_eq_mul, h0, sub_zero, eq_comm] at h1
    have hne : ∀ y : ℂ, y ≠ 0 → ‖y‖ ≤ 1 → ‖dslope g 0 y‖ ≤ C * ‖y‖ ^ E := by
      intro y hy hy1
      have h1 := h y hy1
      rw [heq y, norm_mul, pow_succ', mul_left_comm] at h1
      exact le_of_mul_le_mul_left h1 (norm_pos_iff.mpr hy)
    obtain ⟨q, hq, hqe⟩ := ih hd fun y hy1 => by
      rcases eq_or_ne y 0 with rfl | hy
      · refine le_of_tendsto_of_tendsto (b := nhdsWithin (0 : ℂ) {0}ᶜ)
          ((hd.continuous.norm.tendsto 0).mono_left nhdsWithin_le_nhds)
          (((continuous_const.mul (continuous_norm.pow E)).tendsto 0).mono_left
            nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds 0 one_pos)] with y hy hy1
        exact hne y hy (mem_closedBall_zero_iff.mp hy1)
      · exact hne y hy hy1
    exact ⟨q, hq, fun y => by rw [heq y, hqe y, pow_succ']; ring⟩

/-- The powers of `exp y - 1` agree with their formal expansions to every order. -/
theorem exists_exp_sub_one_pow_eq (n E : ℕ) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ y : ℂ, (Complex.exp y - 1) ^ n =
      ∑ j ∈ range E, ((PowerSeries.coeff j ((PowerSeries.exp ℚ - 1) ^ n) : ℚ) : ℂ) * y ^ j +
        y ^ E * h y := by
  rcases Nat.eq_zero_or_pos E with rfl | hE
  · exact ⟨fun y => (Complex.exp y - 1) ^ n, by fun_prop, fun y => by simp⟩
  obtain ⟨r, hr, hre⟩ := exists_differentiable_eq_pow_mul_of_norm_le
    (g := fun y => Complex.exp y - ∑ m ∈ range E, y ^ m / (m.factorial : ℂ)) (by fun_prop)
    (C := (E.succ : ℝ) * (E.factorial * E : ℝ)⁻¹) (E := E)
    (fun y hy => (Complex.exp_bound hy hE).trans_eq (mul_comm _ _))
  set p : Polynomial ℚ := PowerSeries.trunc E (PowerSeries.exp ℚ - 1) with hp
  have hpy : ∀ y : ℂ, Complex.exp y - 1 = Polynomial.aeval y p + y ^ E * r y := by
    intro y
    rw [← hre y, hp, Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range]
    have e : ∀ m : ℕ, algebraMap ℚ ℂ (PowerSeries.coeff m (PowerSeries.exp ℚ - 1)) * y ^ m =
        y ^ m / (m.factorial : ℂ) - if m = 0 then 1 else 0 := by
      intro m
      rw [map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one, Algebra.algebraMap_self_apply,
        map_sub, map_div₀, map_one, map_natCast]
      split_ifs with h
      · subst h
        simp
      · simp only [map_zero, sub_zero]
        ring
    rw [sum_congr rfl fun m _ => e m, sum_sub_distrib, sum_ite_eq', if_pos (mem_range.mpr hE)]
    ring
  obtain ⟨s, hs⟩ : (Polynomial.X : Polynomial ℚ) ^ E ∣
      p ^ n - PowerSeries.trunc E ((PowerSeries.exp ℚ - 1) ^ n) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, sub_eq_zero, ← PowerSeries.trunc_trunc_pow, hp,
      ← Polynomial.coe_pow, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe]
  refine ⟨fun y => r y * (∑ i ∈ range n, (Complex.exp y - 1) ^ i *
      (Polynomial.aeval y p : ℂ) ^ (n - 1 - i)) + Polynomial.aeval y s,
    (hr.mul (Differentiable.fun_sum fun i _ => ((Complex.differentiable_exp.sub_const 1).pow i).mul
      ((Polynomial.differentiable_aeval p).pow _))).add (Polynomial.differentiable_aeval s),
    fun y => ?_⟩
  have h1 := geom_sum₂_mul (Complex.exp y - 1) (Polynomial.aeval y p) n
  have h2 := congrArg (Polynomial.aeval y) hs
  have hT : Polynomial.aeval y (PowerSeries.trunc E ((PowerSeries.exp ℚ - 1) ^ n)) =
      ∑ j ∈ range E, ((PowerSeries.coeff j ((PowerSeries.exp ℚ - 1) ^ n) : ℚ) : ℂ) * y ^ j := by
    rw [Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range]
    simp only [eq_ratCast]
  simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X, hT] at h2
  have h3 : Complex.exp y - 1 - Polynomial.aeval y p = y ^ E * r y := by rw [hpy y]; ring
  rw [h3] at h1
  linear_combination -h1 + h2

/-- The formal expansion of `(exp X - 1) ^ n` starts in degree `n`. -/
theorem coeff_exp_sub_one_pow_eq_zero {j n : ℕ} (h : j < n) :
    PowerSeries.coeff j ((PowerSeries.exp ℚ - 1) ^ n) = 0 :=
  PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (by simp)) n) j h

/-- The value of a Laurent polynomial at an exponential depends differentiably on the exponent. -/
theorem differentiable_eval₂_expU {A : Type*} [CommRing A] (f : A →+* ℂ) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (p : LaurentPolynomial A) :
    Differentiable ℂ fun θ => LaurentPolynomial.eval₂ f (expU (g θ)) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | C_mul_T n a =>
    simp only [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
      Units.val_zpow_eq_zpow_val, val_expU, ← Complex.exp_int_mul]
    fun_prop

/-- The cast to rational coefficients does not change the values in `ℂ`. -/
theorem eval₂_mapRingHom_ratCast (u : ℂˣ) (p : LaurentPolynomial ℤ) :
    LaurentPolynomial.eval₂ (Rat.castHom ℂ) u
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) p) =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, LaurentPolynomial.mapRingHom_intCast_T, map_mul, map_mul,
      LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C]
    congr 1
    rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.mapRingHom_single,
      LaurentPolynomial.single_eq_C, LaurentPolynomial.eval₂_C]
    exact Rat.cast_intCast a

/-- **The strong asymptotic expansion for a braid word whose closure is a knot.** There are
Laurent polynomials `P k` with rational coefficients, `P 0 = 1`, and `ε > 0` such that for
`‖θ‖ < ε` the Alexander polynomial `Δ` of the braid is not zero at `exp θ` and the value at
`q = exp (θ / N)` of the coloured Jones polynomial `J_N` differs from
`∑ k ≤ M, P k / Δ ^ (2 * k + 1) * (θ / N) ^ k`, at `exp θ`, by at most a constant times
`(‖θ‖ / N) ^ (M + 1)`. -/
theorem exists_rationalExpansion_normalized_of_isClosure {m : ℕ}
    (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    ∃ P : ℕ → LaurentPolynomial ℚ, P 0 = 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      (∀ θ : ℂ, ‖θ‖ < ε → LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (expU θ)
        (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) ≠ 0) ∧
      ∀ M : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ θ : ℂ, ‖θ‖ < ε → ∀ N : ℕ, 1 ≤ N →
        ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp (θ / (4 * N))) (Complex.exp_ne_zero (θ / (4 * N))))
              (ColoredJones.normalized N m w) -
            ∑ k ∈ range (M + 1),
              LaurentPolynomial.eval₂ (Rat.castHom ℂ) (expU θ) (P k) /
                LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (expU θ)
                  (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) ^ (2 * k + 1) *
                (θ / N) ^ k‖ ≤
          C * (‖θ‖ / N) ^ (M + 1) := by
  obtain ⟨hm, hcyc, -⟩ := ColoredJones.normalized_eq_of_isClosure 1 le_rfl w K h
  have hw : (Braid.strandPerm w).IsCycleOn Set.univ := by
    rw [ColoredJones.wordPerm_map_toCrossing, ColoredJones.strandPerm_reverse] at hcyc
    exact Equiv.Perm.isCycleOn_inv.mp hcyc
  obtain ⟨R, hR0, hR⟩ := exists_numerators_sub_one_pow_dvd hm w hw
  obtain ⟨ε₁, hε₁, hΔne, -, -⟩ := exists_tendstoUniformlyOn_normalized_of_isClosure w K h
  obtain ⟨ε₂, hε₂, a, ha⟩ := exists_asymptoticExpansion_normalized_of_isClosure w K h
  set Δ := Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))
  set φ : LaurentPolynomial ℤ →+* LaurentPolynomial ℚ :=
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
  set b : ℕ → ℕ → ℚ := fun j n => PowerSeries.coeff j ((PowerSeries.exp ℚ - 1) ^ n) with hb
  set P : ℕ → LaurentPolynomial ℚ := fun j => ∑ n ∈ range (j + 1),
    LaurentPolynomial.C (b j n) * φ Δ ^ (2 * (j - n)) * φ (R n) with hP
  have hP0 : P 0 = 1 := by
    simp [hP, hb, hR0]
  set ε := min ε₁ ε₂ with hε
  have hε0 : 0 < ε := lt_min hε₁ hε₂
  set d : ℂ → ℂ := fun θ => LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (expU θ) Δ with hd
  have hdne : ∀ θ ∈ Metric.ball (0 : ℂ) ε, d θ ≠ 0 := fun θ hθ =>
    hΔne θ ((mem_ball_zero_iff.mp hθ).trans_le (min_le_left _ _))
  set f : ℕ → ℂ → ℂ := fun N θ => LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
    (Units.mk0 (Complex.exp (θ / (4 * N))) (Complex.exp_ne_zero (θ / (4 * N))))
    (ColoredJones.normalized N m w) with hf
  set Rf : ℕ → ℂ → ℂ := fun k θ =>
    LaurentPolynomial.eval₂ (Rat.castHom ℂ) (expU θ) (P k) / d θ ^ (2 * k + 1) with hRf
  have hfc : ∀ N, ContinuousOn (f N) (Metric.ball 0 ε) := fun N =>
    (differentiable_eval₂_expU _ (differentiable_id.div_const _) _).continuous.continuousOn
  have hRfd : ∀ k, DifferentiableOn ℂ (Rf k) (Metric.ball 0 ε) := fun k =>
    (differentiable_eval₂_expU _ differentiable_id _).differentiableOn.div
      ((differentiable_eval₂_expU _ differentiable_id _).pow _).differentiableOn
      fun θ hθ => pow_ne_zero _ (hdne θ hθ)
  have hunif : ∀ M : ℕ, ∃ C : ℝ, ∀ θ ∈ Metric.ball (0 : ℂ) ε, ∀ N : ℕ, 1 ≤ N →
      ‖f N θ - ∑ k ∈ range (M + 1), a θ k * ((N : ℂ)⁻¹) ^ k‖ ≤ C * ((N : ℝ)⁻¹) ^ (M + 1) := by
    intro M
    obtain ⟨C, -, hC⟩ := ha M
    exact ⟨C, fun θ hθ => hC θ ((mem_ball_zero_iff.mp hθ).trans_le (min_le_right _ _))⟩
  obtain ⟨φ₁, hφ₁, hφ₁e⟩ : ∃ φ₁ : ℂ → ℂ, Differentiable ℂ φ₁ ∧
      ∀ y, Complex.exp y - 1 = y * φ₁ y := by
    obtain ⟨q, hq, hqe⟩ := exists_differentiable_eq_pow_mul_of_norm_le
      (g := fun y => Complex.exp y - 1) (by fun_prop) (C := 2) (E := 1)
      (fun y hy => (Complex.norm_exp_sub_one_le hy).trans_eq (by rw [pow_one]))
    exact ⟨q, hq, fun y => by rw [hqe y, pow_one]⟩
  -- the Taylor expansions at `0`
  have hdvd : ∀ M N : ℕ, 1 ≤ N → ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (Metric.ball 0 ε) ∧
      ∀ θ ∈ Metric.ball (0 : ℂ) ε,
        f N θ - ∑ k ∈ range (M + 1), Rf k θ * (θ / N) ^ k = θ ^ (M + 1) * q θ := by
    intro M N hN
    obtain ⟨c, hc⟩ := hR N M hN
    choose e he hee using fun n => exists_exp_sub_one_pow_eq n (M + 1)
    set G : ℕ → ℂ → ℂ := fun n θ =>
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (expU θ) (R n) / d θ ^ (2 * n + 1) with hG
    set cv : ℂ → ℂ := fun θ => LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (expU (θ / N)) c
    refine ⟨fun θ => ((N : ℂ)⁻¹) ^ (M + 1) * (∑ n ∈ range (M + 1), G n θ * e n (θ / N) +
      φ₁ (θ / N) ^ (M + 1) * (cv θ / d θ ^ (2 * M + 1))), ?_, fun θ hθ => ?_⟩
    · refine DifferentiableOn.const_mul (DifferentiableOn.add ?_ ?_) _
      · refine DifferentiableOn.fun_sum fun n _ => DifferentiableOn.mul ?_ ?_
        · exact (differentiable_eval₂_expU _ differentiable_id _).differentiableOn.div
            ((differentiable_eval₂_expU _ differentiable_id _).pow _).differentiableOn
            fun θ hθ => pow_ne_zero _ (hdne θ hθ)
        · exact ((he n).comp (differentiable_id.div_const _)).differentiableOn
      · refine ((hφ₁.comp (differentiable_id.div_const _)).pow _).differentiableOn.mul ?_
        exact (differentiable_eval₂_expU _ (differentiable_id.div_const _) _).differentiableOn.div
          ((differentiable_eval₂_expU _ differentiable_id _).pow _).differentiableOn
          fun θ hθ => pow_ne_zero _ (hdne θ hθ)
    have hd0 := hdne θ hθ
    set ψ : LaurentPolynomial ℤ →+* ℂ :=
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (expU (θ / N)) with hψ
    have hψt : Units.map ((ψ : LaurentPolynomial ℤ →+* ℂ) : LaurentPolynomial ℤ →* ℂ)
        Burau.tUnit = expU (θ / N) := by
      refine Units.ext ?_
      rw [Units.coe_map, Burau.tUnit_val]
      exact (LaurentPolynomial.eval₂_T _ _ _).trans (by rw [zpow_one])
    have hQN : expU (θ / N) ^ N = expU θ := by
      rw [div_eq_mul_inv]
      exact expU_mul_inv_natCast_pow θ (by omega)
    have hψev : ∀ p : LaurentPolynomial ℤ,
        ψ (LaurentPolynomial.eval₂ LaurentPolynomial.C (Burau.tUnit ^ N) p) =
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (expU θ) p := by
      intro p
      rw [map_eval₂_eq, map_pow, hψt, hQN, RingHom.ext_int (ψ.comp _) (Int.castRingHom ℂ)]
    have hψT : ψ (LaurentPolynomial.T 1 - 1) = Complex.exp (θ / N) - 1 := by
      rw [map_sub, map_one, hψ, LaurentPolynomial.eval₂_T, zpow_one, val_expU]
    have h1 := congrArg ψ hc
    rw [map_sub, map_mul, map_pow, map_normalisedStateSum, map_pow, hψt, hQN,
      ← eval₂_normalized_of_isClosure N hN w K h hm θ, map_sum, map_mul, map_pow, hψT] at h1
    simp only [map_mul, map_pow, hψev, hψT] at h1
    change f N θ * d θ ^ (2 * M + 1) - _ = _ at h1
    have h2 : f N θ - ∑ n ∈ range (M + 1), (Complex.exp (θ / N) - 1) ^ n * G n θ =
        (Complex.exp (θ / N) - 1) ^ (M + 1) * (cv θ / d θ ^ (2 * M + 1)) := by
      rw [← mul_div_assoc, eq_div_iff (pow_ne_zero _ hd0), sub_mul, sum_mul]
      refine Eq.trans ?_ h1
      congr 1
      refine sum_congr rfl fun n hn => ?_
      rw [mem_range] at hn
      simp only [hG]
      rw [show 2 * M + 1 = 2 * n + 1 + 2 * (M - n) by omega, pow_add (d θ) (2 * n + 1), ← mul_assoc,
        mul_assoc ((Complex.exp (θ / N) - 1) ^ n), div_mul_cancel₀ _ (pow_ne_zero _ hd0)]
    have h3 : ∑ n ∈ range (M + 1), (Complex.exp (θ / N) - 1) ^ n * G n θ =
        ∑ k ∈ range (M + 1), Rf k θ * (θ / N) ^ k +
          (θ / N) ^ (M + 1) * ∑ n ∈ range (M + 1), G n θ * e n (θ / N) := by
      simp only [hee, add_mul, sum_add_distrib, sum_mul, mul_sum]
      congr 1
      · rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        rw [← sum_subset (range_mono (by omega : j + 1 ≤ M + 1)) fun n _ hn => by
          rw [coeff_exp_sub_one_pow_eq_zero (by rw [mem_range] at hn; omega),
            Rat.cast_zero, zero_mul, zero_mul]]
        simp only [hRf, hP, map_sum, sum_div, sum_mul]
        refine sum_congr rfl fun n hn => ?_
        rw [mem_range] at hn
        simp only [map_mul, map_pow, LaurentPolynomial.eval₂_C, hb, φ, eval₂_mapRingHom_ratCast, hG,
          eq_ratCast]
        rw [show 2 * j + 1 = 2 * n + 1 + 2 * (j - n) by omega, pow_add (d θ) (2 * n + 1)]
        field_simp
        simp only [hd]
      · exact sum_congr rfl fun n _ => by ring
    rw [← sub_add_cancel (f N θ) (∑ n ∈ range (M + 1), (Complex.exp (θ / N) - 1) ^ n * G n θ), h2,
      h3, hφ₁e, div_eq_mul_inv θ, mul_pow, mul_pow]
    ring_nf
  refine ⟨P, hP0, ε / 2, by linarith, fun θ hθ => hdne θ (mem_ball_zero_iff.mpr (by linarith)),
    fun M => ?_⟩
  obtain ⟨C, hC, hCb⟩ := exists_forall_norm_sub_sum_le_norm_div_pow (a := fun k θ => a θ k)
    hfc hRfd hunif hdvd (half_pos hε0) (half_lt_self hε0) M
  exact ⟨C, hC, fun θ hθ => hCb θ (mem_ball_zero_iff.mpr hθ)⟩

end MelvinMorton
