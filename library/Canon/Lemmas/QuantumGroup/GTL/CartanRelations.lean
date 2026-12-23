/-
The relations between the loop Cartan elements and the loop currents.
-/
import Canon.Lemmas.QuantumGroup.GTL.LogCoeff
import Canon.Lemmas.QuantumGroup.GTL.LoopCartan
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Loop Cartan elements and loop currents

The monodromy moves past a loop current by the factor `(q z - 1) / (z - q)`, with a shift.  Its
expansions give the commutation relations of their coefficients and of the coefficients of their
logarithms with the currents.
-/

noncomputable section

open Filter Topology Finset
open scoped Real

namespace QuantumGroup.GTL

open Yangian

/-- A power series with sum zero off the origin has zero coefficients. -/
theorem coeff_eq_zero_of_hasSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {c : ℕ → E}
    (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), HasSum (fun n => w ^ n • c n) 0) (n : ℕ) : c n = 0 := by
  classical
  set p : FormalMultilinearSeries ℂ ℂ E := fun n =>
    ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (c n)
  have hp : ∀ n, p.coeff n = c n := fun n => by simp [p, FormalMultilinearSeries.coeff]
  set f : ℂ → E := fun w => if w = 0 then c 0 else 0 with hf
  rw [eventually_nhdsWithin_iff] at h
  have hps : HasFPowerSeriesAt f p 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [h] with w hw
    simp only [zero_add, hp]
    rcases eq_or_ne w 0 with rfl | hne
    · convert hasSum_single (f := fun n => (0 : ℂ) ^ n • c n) 0 (fun n hn => by simp [zero_pow hn])
        using 1
      simp [f]
    · simpa [f, hne] using hw hne
  have h0 : c 0 = 0 := by
    have hc : Tendsto f (𝓝[≠] 0) (𝓝 (c 0)) := by
      simpa [f] using hps.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique hc (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
      fun w hw => by simp [f, show w ≠ 0 from hw]))
  have hz : p = 0 := hps.eq_zero_of_eventually (Eventually.of_forall fun w => by
    by_cases hw : w = 0 <;> simp [f, hw, h0])
  rw [← hp n, hz]
  simp [FormalMultilinearSeries.coeff]

/-- Small numbers are values of `exp (2πi·)` high up. -/
theorem eventually_exists_cycExp_eq (R : ℝ) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∃ u : ℂ, cycExp u = w ∧ R < u.im := by
  have hball : ∀ᶠ w in 𝓝 (0 : ℂ), ‖w‖ < Real.exp (-(2 * π) * R) :=
    (continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).eventually_lt_const (Real.exp_pos _)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hball] with w (hw : w ≠ 0) hlt
  refine ⟨Complex.log w / (2 * π * Complex.I), ?_, ?_⟩
  · rw [cycExp, mul_div_cancel₀ _ (by simp [Real.pi_ne_zero]), Complex.exp_log hw]
  · have him : (Complex.log w / (2 * π * Complex.I)).im = -Real.log ‖w‖ / (2 * π) := by
      rw [← Complex.log_re, div_mul_eq_div_div, Complex.div_I,
        show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring]
      simp only [Complex.neg_im, Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
      ring
    rw [him, lt_div_iff₀ (by positivity)]
    have := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hw)).2 hlt
    linarith

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [FiniteDimensional ℂ A] [CompleteSpace A] {ρ : Yangian C ħ →ₐ[ℂ] A}
  {P : I → Finset ℂ} {K : ℕ}

/-- **The monodromy moves past a loop current.** -/
theorem IsPoleBound.sCartan_mul_loopX (h : IsPoleBound ρ P K)
    (hP : ∀ i, Complex.IsNonCongruent (P i : Set ℂ)) (c : Bool → I → ℂ) (ε : Bool) (i j : I)
    (l : ℤ) {u : ℂ} (hu : u ∈ perSet (P i))
    (hup : ∀ p ∈ P j, u - p ∈ perSet {sgn ε * shift C ħ i j}) :
    (sCartan ρ P K i u : A) * (cycExp u • loopX ρ P K c ε j l -
        cycExp (sgn ε * shift C ħ i j) • loopX ρ P K c ε j (l + 1)) =
      ((cycExp (sgn ε * shift C ħ i j) * cycExp u) • loopX ρ P K c ε j l -
        loopX ρ P K c ε j (l + 1)) * (sCartan ρ P K i u : A) := by
  set Q := cycExp (sgn ε * shift C ħ i j) with hQ
  set z := cycExp u with hz
  have hc : ∀ (x : ℂ), ∀ p ∈ P j, AnalyticAt ℂ (current ρ P K ε j x) p := fun x p hp =>
    h.analyticAt_current (hP j) ε x hp
  have hlin : ∀ (a b : ℂ) (p : ℂ), AnalyticAt ℂ (fun v => a - b * cycExp v) p := fun a b p =>
    analyticAt_const.sub (analyticAt_const.mul (analyticAt_cycExp p))
  have hcomb : ∀ a b : ℂ,
      applyFun ρ P K ε j
          (fun v => (((a - b * cycExp v) • current ρ P K ε j l v : cartan ρ) : A)) =
        a • applyFun ρ P K ε j (fun v => (current ρ P K ε j l v : A)) -
          b • applyFun ρ P K ε j (fun v => (current ρ P K ε j ((l : ℂ) + 1) v : A)) := by
    intro a b
    rw [← applyFun_smul (fun p hp => analyticAt_incl (hc _ p hp)),
      ← applyFun_smul (fun p hp => analyticAt_incl (hc _ p hp)),
      ← applyFun_sub (fun p hp => (analyticAt_incl (hc _ p hp)).fun_const_smul)
        (fun p hp => (analyticAt_incl (hc _ p hp)).fun_const_smul)]
    refine congrArg _ (funext fun v => ?_)
    simp only [current, add_mul, one_mul, cycExp_add, SetLike.val_smul, smul_smul]
    module
  have key := h.sCartan_mul_applyFun ε i j hu hup
    (F := fun v => (z - Q * cycExp v) • current ρ P K ε j l v)
    (fun p hp => (hlin z Q p).smul (hc _ p hp))
  rw [hcomb z Q] at key
  have hr : applyFun ρ P K ε j (fun v => ((monodromy (mobius (sgn ε * shift C ħ i j)) (u - v) •
      (z - Q * cycExp v) • current ρ P K ε j l v : cartan ρ) : A)) =
      applyFun ρ P K ε j
        (fun v => (((Q * z - 1 * cycExp v) • current ρ P K ε j l v : cartan ρ) : A)) := by
    refine applyFun_congr fun p hp => ?_
    filter_upwards [(show ContinuousAt (fun v : ℂ => u - v) p by fun_prop).eventually_mem
      ((isOpen_perSet _).mem_nhds (hup p hp))] with v hv
    rw [monodromy_mobius _ hv, ← hQ, smul_smul]
    congr 2
    have hv0 : cycExp v ≠ 0 := cycExp_ne_zero v
    have hzv : cycExp (u - v) = z / cycExp v := by
      rw [sub_eq_add_neg, cycExp_add, cycExp_neg, ← hz, div_eq_mul_inv]
    have hne : z - Q * cycExp v ≠ 0 := by
      rw [sub_ne_zero, hz, hQ, ← cycExp_add]
      intro e
      have : cycExp (u - (sgn ε * shift C ħ i j + v)) = 1 := by
        rw [sub_eq_add_neg, cycExp_add, cycExp_neg, e, mul_inv_cancel₀ (cycExp_ne_zero _)]
      obtain ⟨n, hn⟩ := cycExp_eq_one_iff.1 this
      exact hv _ (Finset.mem_singleton_self _) n (by linear_combination hn)
    rw [hzv]
    field_simp
  rw [hr, hcomb (Q * z) 1, one_smul] at key
  simp only [loopX, Int.cast_add, Int.cast_one, smul_smul]
  linear_combination (norm := skip) (c ε j * ħ) • key
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul]
  match_scalars <;> ring

omit [FiniteDimensional ℂ A] [CompleteSpace A] in
/-- An exchange with a series, coefficientwise. -/
theorem coeff_exchange {S : ℕ → A} {x y : A} {Q : ℂ}
    (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∃ s, HasSum (fun n => w ^ n • S n) s ∧
      s * (x - (Q * w) • y) = (Q • x - w • y) * s) :
    S 0 * x = Q • (x * S 0) ∧
      ∀ n, S (n + 1) * x - Q • (S n * y) = Q • (x * S (n + 1)) - y * S n := by
  set c : ℕ → A := fun n => S n * x - Q • (x * S n) -
    if n = 0 then 0 else Q • (S (n - 1) * y) - y * S (n - 1) with hc
  have hc0 : ∀ n, c n = 0 := coeff_eq_zero_of_hasSum (by
    filter_upwards [h] with w ⟨s, hs, he⟩
    have h1 : HasSum (fun n => w ^ n • (S n * x - Q • (x * S n))) (s * x - Q • (x * s)) :=
      ((hs.mul_right x).sub ((hs.mul_left x).const_smul Q)).congr_fun fun n => by
        simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_comm Q]
    have h2 : HasSum (fun n => w ^ n • (if n = 0 then 0 else Q • (S (n - 1) * y) - y * S (n - 1)))
        (w • (Q • (s * y) - y * s)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [sum_range_one, if_true, smul_zero, sub_zero]
      refine ((((hs.mul_right y).const_smul Q).sub (hs.mul_left y)).const_smul w).congr_fun
        fun n => ?_
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, smul_mul_assoc, mul_smul_comm,
        smul_sub, smul_smul, pow_succ]
      congr 2 <;> ring
    have h3 : s * x - Q • (x * s) - w • (Q • (s * y) - y * s) = 0 := by
      simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm] at he
      linear_combination (norm := module) he
    have := h1.sub h2
    rw [h3] at this
    simpa only [c, smul_sub] using this)
  refine ⟨by simpa [c, sub_eq_zero] using hc0 0, fun n => ?_⟩
  have := hc0 (n + 1)
  simp only [c, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at this
  linear_combination (norm := module) this

variable (ρ P K) in
/-- The statement that `loopPsi` gives the expansions of the monodromies. -/
def HasPsiExpansion : Prop :=
  ∀ i, ∃ R : ℝ, ∀ u : ℂ,
    (u.im < -R → HasSum (fun n => (cycExp u)⁻¹ ^ n • loopPsi ρ P K true i n)
      (sCartan ρ P K i u)) ∧
    (R < u.im → HasSum (fun n => cycExp u ^ n • loopPsi ρ P K false i n) (sCartan ρ P K i u))

/-- **The loop Cartan elements move past the currents.** -/
theorem IsPoleBound.loopPsi_exchange (h : IsPoleBound ρ P K)
    (hP : ∀ i, Complex.IsNonCongruent (P i : Set ℂ)) (hψ : HasPsiExpansion ρ P K)
    (c : Bool → I → ℂ) (s ε : Bool) (i j : I) (l : ℤ) :
    let Q := cycExp (sgn s * (sgn ε * shift C ħ i j))
    let X := fun n : ℤ => loopX ρ P K c ε j (if s then n else -n)
    (loopPsi ρ P K s i 0 : A) * X l = Q • (X l * (loopPsi ρ P K s i 0 : A)) ∧
      ∀ n, (loopPsi ρ P K s i (n + 1) : A) * X l -
          Q • ((loopPsi ρ P K s i n : A) * X (l + 1)) =
        Q • (X l * (loopPsi ρ P K s i (n + 1) : A)) -
          X (l + 1) * (loopPsi ρ P K s i n : A) := by
  intro Q X
  obtain ⟨R, hR⟩ := hψ i
  set b := sgn ε * shift C ħ i j with hb
  obtain ⟨M, hM⟩ : ∃ M : ℝ, R ≤ M ∧ (∀ p ∈ P i, |p.im| ≤ M) ∧
      ∀ p ∈ P j, |p.im| + |b.im| ≤ M := by
    refine ⟨max R (max (∑ p ∈ P i, |p.im|) (∑ p ∈ P j, (|p.im| + |b.im|))), le_max_left _ _,
      fun p hp => le_max_of_le_right (le_max_of_le_left
        (single_le_sum (f := fun p : ℂ => |p.im|) (fun p _ => abs_nonneg _) hp)),
      fun p hp => le_max_of_le_right (le_max_of_le_right
        (single_le_sum (f := fun p : ℂ => |p.im| + |b.im|) (fun p _ => by positivity) hp))⟩
  have hper : ∀ u : ℂ, M < |u.im| → u ∈ perSet (P i) ∧ ∀ p ∈ P j, u - p ∈ perSet {b} := by
    intro u hu
    refine ⟨fun p hp n e => absurd hu (not_lt.2 ?_), fun p hp q hq n e => ?_⟩
    · simpa [e] using hM.2.1 p hp
    · rw [Finset.mem_singleton] at hq
      subst hq
      have him : u.im = b.im + p.im := by
        have := congrArg Complex.im e
        simp at this
        linarith
      exact absurd hu (not_lt.2 (him ▸ (abs_add_le _ _).trans (by
        rw [add_comm]; exact hM.2.2 p hp)))
  refine coeff_exchange (A := A) (S := fun n => (loopPsi ρ P K s i n : A)) ?_
  filter_upwards [eventually_exists_cycExp_eq M, self_mem_nhdsWithin] with w ⟨u, hu, hum⟩
    (hw : w ≠ 0)
  cases s
  · obtain ⟨h1, h2⟩ := hper u (lt_of_lt_of_le hum (le_abs_self _))
    refine ⟨(sCartan ρ P K i u : A), ?_, ?_⟩
    · have := ((incl ρ).hasSum ((hR u).2 (lt_of_le_of_lt hM.1 hum)))
      simpa [hu] using this
    · have key := h.sCartan_mul_loopX hP c ε i j (-(l + 1)) h1 h2
      rw [hu, show -(l + 1) + 1 = -l by ring] at key
      have hQ : Q = (cycExp b)⁻¹ := by
        simp only [Q, ← hb]
        rw [show sgn false * b = -b by simp [sgn], cycExp_neg]
      rw [← hb] at key
      simp only [X, hQ, if_false, Bool.false_eq_true]
      have hb0 : cycExp b ≠ 0 := cycExp_ne_zero b
      linear_combination (norm := skip) (-(cycExp b)⁻¹) • key
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul]
      match_scalars <;> field_simp <;> ring
  · have hum' : (-u).im < -M := by simpa using hum
    obtain ⟨h1, h2⟩ := hper (-u) (lt_of_lt_of_le hum (by
      rw [Complex.neg_im, abs_neg]
      exact le_abs_self _))
    refine ⟨(sCartan ρ P K i (-u) : A), ?_, ?_⟩
    · have := ((incl ρ).hasSum ((hR (-u)).1 (lt_of_lt_of_le hum' (neg_le_neg hM.1))))
      simpa [hu, cycExp_neg] using this
    · have key := h.sCartan_mul_loopX hP c ε i j l h1 h2
      rw [cycExp_neg, hu] at key
      have hQ : Q = cycExp b := by simp [Q, sgn, hb]
      rw [← hb] at key
      simp only [X, hQ, if_true]
      linear_combination (norm := skip) w • key
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul]
      match_scalars <;> field_simp <;> ring

/-- The coefficients of the logarithm of the normalised loop Cartan series. -/
theorem logCoeff_loopPsi_commutator (h : IsPoleBound ρ P K)
    (hP : ∀ i, Complex.IsNonCongruent (P i : Set ℂ)) (hψ : HasPsiExpansion ρ P K)
    (c : Bool → I → ℂ) (s ε : Bool) (i j : I) (n : ℕ) (l : ℤ) :
    let Q := cycExp (sgn s * (sgn ε * shift C ħ i j))
    let L : A := ((logCoeff (fun m => loopPsi ρ P K (!s) i 0 * loopPsi ρ P K s i m) n :
      cartan ρ) : A)
    (n : ℂ) • (L * loopX ρ P K c ε j l - loopX ρ P K c ε j l * L) =
      (Q ^ n - (Q ^ n)⁻¹) • loopX ρ P K c ε j (if s then l + n else l - n) := by
  intro Q L
  have hinv : loopPsi ρ P K (!s) i 0 * loopPsi ρ P K s i 0 = 1 := by
    rw [loopPsi, loopPsi, if_pos rfl, if_pos rfl, ← cexp_add, ← add_smul,
      show sgn (!s) * (π * Complex.I) + sgn s * (π * Complex.I) = 0 by cases s <;> simp [sgn],
      zero_smul, NormedSpace.exp_zero]
  set T := fun m => loopPsi ρ P K (!s) i 0 * loopPsi ρ P K s i m
  set X := fun m : ℤ => loopX ρ P K c ε j (if s then m else -m)
  have hL : ∀ m : ℕ, (m : ℂ) • (loopPsi ρ P K s i m : A) =
      ∑ k ∈ range (m + 1), (k : ℂ) •
        (((logCoeff T k : cartan ρ) : A) * (loopPsi ρ P K s i (m - k) : A)) := by
    intro m
    have e : ∀ k, loopPsi ρ P K s i 0 * T k = loopPsi ρ P K s i k := fun k => by
      simp only [T]
      rw [← mul_assoc, mul_comm (loopPsi ρ P K s i 0), hinv, one_mul]
    have := congrArg (fun x : cartan ρ => ((loopPsi ρ P K s i 0 * x : cartan ρ) : A))
      (logCoeff_spec (S := T) (by simpa [T] using hinv) m)
    simp only [mul_smul_comm, mul_sum, mul_left_comm (loopPsi ρ P K s i 0) (logCoeff T _), e] at this
    simpa using this
  have hu : IsUnit (loopPsi ρ P K s i 0 : A) :=
    ((IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hinv) : IsUnit (loopPsi ρ P K s i 0)).map
      (cartan ρ).val)
  have key := commutator_of_exchange (S := fun m => (loopPsi ρ P K s i m : A))
    (L := fun m => ((logCoeff T m : cartan ρ) : A)) (X := X) (cycExp_ne_zero _)
    (fun l => (h.loopPsi_exchange hP hψ c s ε i j l).1)
    (fun n l => (h.loopPsi_exchange hP hψ c s ε i j l).2 n) hL hu n (if s then l else -l)
  cases s
  · simpa [X, L, T, Q, sub_eq_add_neg, add_comm] using key
  · simpa [X, L, T, Q] using key

end QuantumGroup.GTL
