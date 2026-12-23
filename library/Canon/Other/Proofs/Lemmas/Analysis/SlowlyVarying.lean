import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Slowly varying sequences and exponential polynomials

A sequence is slowly varying when, up to a fixed power of `r`, its `N`th difference is
`O (r ^ (-N))`. Modulo such sequences times phases in a finite set `G`, an exponential polynomial
tending to zero has no phase outside `G`: the operator `f ↦ f (· + 1) - q f` iterated kills the
phase `q` and keeps the leading coefficient of every other one.

## Main definitions

* `Canon.IsSlowlyVarying`

## Main results

* `Canon.IsSlowlyVarying.natCast_mul`, `Canon.isSlowlyVarying_of_negligible`
* `Canon.eq_zero_of_tendsto_sub_slowlyVarying`
-/

open Filter Asymptotics Polynomial
open scoped Topology fwdDiff

namespace Canon

/-- A sequence is slowly varying when there is `D` such that for every `N` its `N`th difference
times `r ^ N` is `O (r ^ D)`. -/
def IsSlowlyVarying (u : ℕ → ℂ) : Prop :=
  ∃ D : ℕ, ∀ N : ℕ, (fun r : ℕ => (r : ℂ) ^ N * Δ_[1]^[N] u r) =O[atTop] fun r => (r : ℝ) ^ D

theorem isBigO_natCast_pow_of_le {D E : ℕ} (h : D ≤ E) :
    (fun r : ℕ => (r : ℝ) ^ D) =O[atTop] fun r : ℕ => (r : ℝ) ^ E := by
  refine .of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  rw [one_mul, norm_pow, norm_pow, Real.norm_natCast]
  exact pow_le_pow_right₀ (by exact_mod_cast hr) h

namespace IsSlowlyVarying

variable {u v : ℕ → ℂ}

theorem add (hu : IsSlowlyVarying u) (hv : IsSlowlyVarying v) : IsSlowlyVarying (u + v) := by
  obtain ⟨D, hD⟩ := hu
  obtain ⟨E, hE⟩ := hv
  refine ⟨max D E, fun N => ?_⟩
  refine (((hD N).trans (isBigO_natCast_pow_of_le (le_max_left _ _))).add
    ((hE N).trans (isBigO_natCast_pow_of_le (le_max_right _ _)))).congr_left fun r => ?_
  rw [fwdDiff_iter_add, Pi.add_apply, mul_add]

theorem const_smul (c : ℂ) (hu : IsSlowlyVarying u) : IsSlowlyVarying (c • u) := by
  obtain ⟨D, hD⟩ := hu
  refine ⟨D, fun N => ((hD N).const_mul_left c).congr_left fun r => ?_⟩
  rw [fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem zero : IsSlowlyVarying 0 :=
  ⟨0, fun N => by
    have : Δ_[1]^[N] (0 : ℕ → ℂ) = 0 := by
      induction N with
      | zero => rfl
      | succ N ih => rw [Function.iterate_succ', Function.comp_apply, ih]; exact fwdDiff_const _ _
    simp only [this, Pi.zero_apply, mul_zero]
    exact isBigO_zero _ _⟩

theorem sum {ι : Type*} {s : Finset ι} {u : ι → ℕ → ℂ} (h : ∀ i ∈ s, IsSlowlyVarying (u i)) :
    IsSlowlyVarying (∑ i ∈ s, u i) :=
  Finset.sum_induction u IsSlowlyVarying (fun _ _ => add) zero h

theorem shift (hu : IsSlowlyVarying u) : IsSlowlyVarying fun r => u (r + 1) := by
  obtain ⟨D, hD⟩ := hu
  refine ⟨D, fun N => ?_⟩
  have hle : (fun r : ℕ => (r : ℂ) ^ N * Δ_[1]^[N] u (r + 1)) =O[atTop]
      fun r : ℕ => ((r + 1 : ℕ) : ℂ) ^ N * Δ_[1]^[N] u (r + 1) := by
    refine .of_bound 1 (.of_forall fun r => ?_)
    rw [one_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    gcongr
    exact Nat.le_succ r
  have hpow : (fun r : ℕ => ((r + 1 : ℕ) : ℝ) ^ D) =O[atTop] fun r : ℕ => (r : ℝ) ^ D := by
    refine IsBigO.pow (.of_bound 2 ?_) D
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [Real.norm_natCast, Real.norm_natCast]
    exact_mod_cast show r + 1 ≤ 2 * r by omega
  refine ((hle.trans ((hD N).comp_tendsto (tendsto_add_atTop_nat 1))).trans hpow).congr_left
    fun r => ?_
  rw [fwdDiff_iter_comp_add]

/-- The product with the index is slowly varying. -/
theorem natCast_mul (hu : IsSlowlyVarying u) : IsSlowlyVarying fun r => (r : ℂ) * u r := by
  have key (N : ℕ) : Δ_[1]^[N + 1] (fun r : ℕ => (r : ℂ) * u r) =
      fun r : ℕ => (r : ℂ) * Δ_[1]^[N + 1] u r + (N + 1) * Δ_[1]^[N] u (r + 1) := by
    induction N with
    | zero =>
      funext r
      simp [fwdDiff]
      ring
    | succ N ih =>
      funext r
      rw [Function.iterate_succ' _ (N + 1), Function.comp_apply, ih, Function.comp_apply,
        Function.iterate_succ' _ N, Function.comp_apply]
      simp only [fwdDiff]
      push_cast
      ring
  obtain ⟨D, hD⟩ := hu
  obtain ⟨E, hE⟩ := IsSlowlyVarying.shift ⟨D, hD⟩
  refine ⟨max D E + 1, fun N => ?_⟩
  have hr : (fun r : ℕ => (r : ℂ)) =O[atTop] fun r : ℕ => (r : ℝ) :=
    .of_bound 1 (.of_forall fun r => by simp)
  have h1 : ∀ M : ℕ, (fun r : ℕ => (r : ℂ) * ((r : ℂ) ^ M * Δ_[1]^[M] u r)) =O[atTop]
      fun r : ℕ => (r : ℝ) ^ (max D E + 1) := fun M =>
    (hr.mul ((hD M).trans (isBigO_natCast_pow_of_le (le_max_left D E)))).congr_right
      fun r => (pow_succ' _ _).symm
  cases N with
  | zero => exact (h1 0).congr_left fun r => by simp
  | succ N =>
    refine ((h1 (N + 1)).add ((hr.mul ((hE N).trans (isBigO_natCast_pow_of_le
      (le_max_right D E)))).congr_right (fun r => (pow_succ' _ _).symm) |>.const_mul_left
        ((N : ℂ) + 1))).congr_left fun r => ?_
    rw [key N, fwdDiff_iter_comp_add]
    ring

theorem natCast_pow_mul (hu : IsSlowlyVarying u) :
    ∀ K : ℕ, IsSlowlyVarying fun r => (r : ℂ) ^ K * u r
  | 0 => by simpa using hu
  | K + 1 => by
    have := (hu.natCast_pow_mul K).natCast_mul
    simpa only [pow_succ', mul_assoc] using this

/-- Some difference of a slowly varying sequence tends to zero. -/
theorem exists_tendsto_fwdDiff_iter (hu : IsSlowlyVarying u) :
    ∃ N : ℕ, Tendsto (Δ_[1]^[N] u) atTop (𝓝 0) := by
  obtain ⟨D, hD⟩ := hu
  obtain ⟨C, hC⟩ := (hD (D + 1)).bound
  refine ⟨D + 1, squeeze_zero_norm' ?_
    (tendsto_natCast_atTop_atTop.const_div_atTop C)⟩
  filter_upwards [hC, eventually_gt_atTop 0] with r hr h0
  have h0' : (0 : ℝ) < r := by exact_mod_cast h0
  rw [norm_mul, norm_pow, Complex.norm_natCast, norm_pow, Real.norm_natCast, pow_succ,
    mul_assoc] at hr
  rw [le_div_iff₀ h0', mul_comm]
  refine le_of_mul_le_mul_left ?_ (pow_pos h0' D)
  linarith [hr]

end IsSlowlyVarying

/-- A sequence decreasing faster than every power is slowly varying. -/
theorem isSlowlyVarying_of_negligible {u : ℕ → ℂ}
    (hu : ∀ K : ℕ, (fun r : ℕ => (r : ℂ) ^ K * u r) =O[atTop] fun _ => (1 : ℝ)) :
    IsSlowlyVarying u := by
  refine ⟨0, fun N => ?_⟩
  have : ∀ N K : ℕ, (fun r : ℕ => (r : ℂ) ^ K * Δ_[1]^[N] u r) =O[atTop] fun _ => (1 : ℝ) := by
    intro N
    induction N with
    | zero => exact hu
    | succ N ih =>
      intro K
      have h1 : (fun r : ℕ => (r : ℂ) ^ K * Δ_[1]^[N] u (r + 1)) =O[atTop]
          fun r : ℕ => ((r + 1 : ℕ) : ℂ) ^ K * Δ_[1]^[N] u (r + 1) := by
        refine .of_bound 1 (.of_forall fun r => ?_)
        rw [one_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
          Complex.norm_natCast]
        gcongr
        exact Nat.le_succ r
      refine ((h1.trans ((ih K).comp_tendsto (tendsto_add_atTop_nat 1))).sub
        (ih K)).congr_left fun r => ?_
      rw [Function.iterate_succ', Function.comp_apply, fwdDiff, mul_sub]
  simpa using this N N

/-- The operator `f ↦ z f (· + 1) - q f`; it corresponds to `f ↦ f (· + 1) - q f` on `z ^ r f`. -/
def phaseStep (z q : ℂ) : Module.End ℂ (ℕ → ℂ) where
  toFun f r := z * f (r + 1) - q * f r
  map_add' f g := by funext r; simp only [Pi.add_apply]; ring
  map_smul' c f := by funext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem phaseStep_apply (z q : ℂ) (f : ℕ → ℂ) (r : ℕ) :
    phaseStep z q f r = z * f (r + 1) - q * f r :=
  rfl

theorem phaseStep_self_pow (q : ℂ) (f : ℕ → ℂ) :
    ∀ N : ℕ, (phaseStep q q ^ N) f = q ^ N • Δ_[1]^[N] f
  | 0 => by simp
  | N + 1 => by
    funext r
    rw [pow_succ' (phaseStep q q), Module.End.mul_apply, phaseStep_self_pow q f N,
      Function.iterate_succ', Function.comp_apply]
    simp only [phaseStep_apply, Pi.smul_apply, smul_eq_mul, fwdDiff]
    ring

theorem phaseStep_pow_phase (z q : ℂ) (f : ℕ → ℂ) :
    ∀ N : ℕ, (phaseStep 1 q ^ N) (fun r => z ^ r * f r) =
      fun r => z ^ r * (phaseStep z q ^ N) f r
  | 0 => by simp
  | N + 1 => by
    funext r
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      phaseStep_pow_phase z q f N]
    simp only [phaseStep_apply]
    ring

theorem tendsto_phaseStep_pow (q : ℂ) {f : ℕ → ℂ} (hf : Tendsto f atTop (𝓝 0)) :
    ∀ N : ℕ, Tendsto ((phaseStep 1 q ^ N) f) atTop (𝓝 0)
  | 0 => by simpa using hf
  | N + 1 => by
    rw [pow_succ', Module.End.mul_apply]
    have h := tendsto_phaseStep_pow q hf N
    have := (h.comp (tendsto_add_atTop_nat 1)).sub (h.const_mul q)
    rw [mul_zero, sub_zero] at this
    exact this.congr fun r => by simp [phaseStep_apply]

theorem IsSlowlyVarying.phaseStep_pow (z q : ℂ) {u : ℕ → ℂ} (hu : IsSlowlyVarying u) :
    ∀ N : ℕ, IsSlowlyVarying ((phaseStep z q ^ N) u)
  | 0 => by simpa using hu
  | N + 1 => by
    rw [pow_succ', Module.End.mul_apply]
    have h := hu.phaseStep_pow z q N
    have := (h.shift.const_smul z).add (h.const_smul (-q))
    convert this using 1
    funext r
    simp [phaseStep_apply]
    ring

/-- On polynomial sequences the operator of another phase is a polynomial map without kernel. -/
theorem exists_phaseStep_pow_eval {z q : ℂ} (hzq : z ≠ q) (P : ℂ[X]) :
    ∀ N : ℕ, ∃ Q : ℂ[X], (Q = 0 → P = 0) ∧
      (phaseStep z q ^ N) (fun r : ℕ => P.eval (r : ℂ)) = fun r : ℕ => Q.eval (r : ℂ)
  | 0 => ⟨P, id, by simp⟩
  | N + 1 => by
    obtain ⟨Q, hQ, h⟩ := exists_phaseStep_pow_eval hzq P N
    refine ⟨C z * taylor 1 Q - C q * Q, fun h0 => hQ ?_, ?_⟩
    · by_contra hne
      have := congrArg (coeff · Q.natDegree) h0
      simp only [coeff_sub, coeff_C_mul, coeff_taylor_natDegree, coeff_natDegree,
        coeff_zero] at this
      rw [← sub_mul, mul_eq_zero, sub_eq_zero, leadingCoeff_eq_zero] at this
      exact this.elim hzq hne
    · funext r
      rw [pow_succ', Module.End.mul_apply, h]
      simp [phaseStep_apply, taylor_eval]

theorem exists_tendsto_sub_killed {ι : Type*} (s G : Finset ι) (z : ι → ℂ) (w : ℂ)
    (P : ι → ℂ[X]) (S : ι → ℕ → ℂ) (hS : ∀ i ∈ G, IsSlowlyVarying (S i))
    (N : ℕ) (h : Tendsto (fun r : ℕ => ∑ i ∈ s, z i ^ r * (P i).eval (r : ℂ) -
      ∑ i ∈ G, z i ^ r * S i r) atTop (𝓝 0)) :
    ∃ (Q : ι → ℂ[X]) (T : ι → ℕ → ℂ), (∀ i, z i ≠ w → Q i = 0 → P i = 0) ∧
      (∀ i ∈ G, IsSlowlyVarying (T i)) ∧
      (∀ i, z i = w → T i = w ^ N • Δ_[1]^[N] (S i) ∧
        (fun r : ℕ => (Q i).eval (r : ℂ)) = w ^ N • Δ_[1]^[N] (fun r : ℕ => (P i).eval (r : ℂ))) ∧
      Tendsto (fun r : ℕ => ∑ i ∈ s, z i ^ r * (Q i).eval (r : ℂ) -
        ∑ i ∈ G, z i ^ r * T i r) atTop (𝓝 0) := by
  have hQ : ∀ i, ∃ Q : ℂ[X], (z i ≠ w → Q = 0 → P i = 0) ∧
      (phaseStep (z i) w ^ N) (fun r : ℕ => (P i).eval (r : ℂ)) = fun r : ℕ => Q.eval (r : ℂ) := by
    intro i
    by_cases hi : z i = w
    · refine ⟨C (w ^ N) * ((fun R : ℂ[X] => taylor 1 R - R)^[N] (P i)), fun h => absurd hi h, ?_⟩
      rw [hi, phaseStep_self_pow]
      have : ∀ M : ℕ, Δ_[1]^[M] (fun r : ℕ => (P i).eval (r : ℂ)) =
          fun r : ℕ => ((fun R : ℂ[X] => taylor 1 R - R)^[M] (P i)).eval (r : ℂ) := by
        intro M
        induction M with
        | zero => rfl
        | succ M ih =>
          funext r
          rw [Function.iterate_succ', Function.comp_apply, ih, Function.iterate_succ',
            Function.comp_apply]
          simp [fwdDiff, taylor_eval]
      funext r
      simp [this]
    · obtain ⟨Q, h1, h2⟩ := exists_phaseStep_pow_eval hi (P i) N
      exact ⟨Q, fun _ => h1, h2⟩
  choose Q hQ0 hQe using hQ
  refine ⟨Q, fun i => (phaseStep (z i) w ^ N) (S i), hQ0,
    fun i hi => (hS i hi).phaseStep_pow _ _ N,
    fun i hi => ⟨by simp only [hi, phaseStep_self_pow], by rw [← hQe, hi, phaseStep_self_pow]⟩, ?_⟩
  refine (tendsto_phaseStep_pow w h N).congr fun r => ?_
  have e : (fun r : ℕ => ∑ i ∈ s, z i ^ r * (P i).eval (r : ℂ) - ∑ i ∈ G, z i ^ r * S i r) =
      ∑ i ∈ s, (fun r : ℕ => z i ^ r * (P i).eval (r : ℂ)) -
        ∑ i ∈ G, fun r : ℕ => z i ^ r * S i r := by
    funext r
    simp [Finset.sum_apply]
  rw [e, map_sub, map_sum, map_sum]
  simp [Finset.sum_apply, phaseStep_pow_phase, hQe]

/-- An exponential polynomial tending to zero has zero coefficients. -/
theorem eq_zero_of_tendsto_sum_phase {ι : Type*} [DecidableEq ι] {s : Finset ι} {z : ι → ℂ}
    (hz : Set.InjOn z s) (hz1 : ∀ i ∈ s, ‖z i‖ = 1) {P : ι → ℂ[X]}
    (h : Tendsto (fun r : ℕ => ∑ i ∈ s, z i ^ r * (P i).eval (r : ℂ)) atTop (𝓝 0)) :
    ∀ i ∈ s, P i = 0 := by
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨Q, T, hQ, -, hQa, hlim⟩ := exists_tendsto_sub_killed (insert a s) ∅ z (z a) P
      (fun _ => 0) (by simp) ((P a).natDegree + 1) (by simpa using h)
    have ha0 : ∀ r : ℕ, (Q a).eval (r : ℂ) = 0 := fun r => by
      have hd : Δ_[1]^[(P a).natDegree + 1] (fun r : ℕ => (P a).eval (r : ℂ)) r = 0 := by
        have := congrFun (fwdDiff_iter_eq_zero_of_degree_lt (P := P a)
          (Nat.lt_succ_self _)) (r : ℂ)
        rw [fwdDiff_iter_eq_sum_shift] at this ⊢
        simpa using this
      rw [congrFun (hQa a rfl).2 r, Pi.smul_apply, hd, smul_zero]
    have hs : ∀ i ∈ s, P i = 0 := fun i hi => hQ i
      (fun e => ha ((hz (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) e) ▸ hi))
      (ih (hz.mono fun _ => Finset.mem_insert_of_mem) (fun j hj =>
        hz1 j (Finset.mem_insert_of_mem hj))
        (by simpa [Finset.sum_insert ha, ha0] using hlim) i hi)
    refine Finset.forall_mem_insert _ _ _ |>.2 ⟨?_, hs⟩
    have hlim' : Tendsto (fun r : ℕ => ‖(P a).eval (r : ℂ)‖) atTop (𝓝 0) := by
      refine (tendsto_zero_iff_norm_tendsto_zero.1 h).congr fun r => ?_
      rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun i hi => by simp [hs i hi]), add_zero,
        norm_mul, norm_pow, hz1 a (Finset.mem_insert_self a s), one_pow, one_mul]
    by_contra hne
    rcases Nat.eq_zero_or_pos (P a).natDegree with hd | hd
    · rw [eq_C_of_natDegree_eq_zero hd] at hlim' hne
      simp only [eval_C] at hlim'
      exact hne (by rw [norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds hlim'), C_0])
    · exact not_tendsto_nhds_of_tendsto_atTop ((P a).tendsto_norm_atTop
        (natDegree_pos_iff_degree_pos.1 hd)
        (by simpa using tendsto_natCast_atTop_atTop (R := ℝ))) 0 hlim'

/-- If an exponential polynomial differs from a combination of slowly varying sequences with
phases in `G` by a sequence tending to zero, its coefficients outside `G` vanish. -/
theorem eq_zero_of_tendsto_sub_slowlyVarying {ι : Type*} [DecidableEq ι] {s G : Finset ι}
    {z : ι → ℂ} (hz : Set.InjOn z (s ∪ G)) (hz1 : ∀ i ∈ s, ‖z i‖ = 1)
    (hG1 : ∀ i ∈ G, ‖z i‖ = 1) {P : ι → ℂ[X]} {S : ι → ℕ → ℂ}
    (hS : ∀ i ∈ G, IsSlowlyVarying (S i))
    (h : Tendsto (fun r : ℕ => ∑ i ∈ s, z i ^ r * (P i).eval (r : ℂ) -
      ∑ i ∈ G, z i ^ r * S i r) atTop (𝓝 0)) :
    ∀ i ∈ s, i ∉ G → P i = 0 := by
  induction G using Finset.induction_on generalizing P S with
  | empty =>
    exact fun i hi _ => eq_zero_of_tendsto_sum_phase (by simpa using hz) hz1
      (by simpa using h) i hi
  | insert a G ha ih =>
    obtain ⟨N, hN⟩ := (hS a (Finset.mem_insert_self a G)).exists_tendsto_fwdDiff_iter
    obtain ⟨Q, T, hQ, hT, hTa, hlim⟩ :=
      exists_tendsto_sub_killed s (insert a G) z (z a) P S hS N h
    intro i hi hiG
    rw [Finset.mem_insert, not_or] at hiG
    refine hQ i (fun e => hiG.1 (hz (by simp [hi]) (by simp) e)) ?_
    refine ih (hz.mono fun x => by simp only [Finset.coe_insert,
        Set.mem_union, Set.mem_insert_iff]; tauto) (fun j hj => hG1 j (Finset.mem_insert_of_mem hj))
      (S := T) (fun j hj => hT j (Finset.mem_insert_of_mem hj)) ?_ i hi hiG.2
    have hTa' : Tendsto (fun r : ℕ => z a ^ r * T a r) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun r => le_of_eq ?_)
        (tendsto_zero_iff_norm_tendsto_zero.1 hN)
      rw [(hTa a rfl).1, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_pow, norm_pow,
        hG1 a (Finset.mem_insert_self a G), one_pow, one_pow, one_mul, one_mul]
    refine (by simpa using hlim.add hTa' : Tendsto _ atTop (𝓝 (0 : ℂ))).congr fun r => ?_
    rw [Finset.sum_insert ha]
    ring

end Canon
