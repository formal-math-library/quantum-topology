import Canon.Lemmas.Topology.ContinuousLog
import Canon.Lemmas.Topology.PuncturedPlaneLoop
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The change of a continuous logarithm along a curve

A curve `γ : [0, 1] → ℂ` without zeros has a continuous logarithm `ℓ`, unique up to an additive
constant, so the change `ℓ 1 - ℓ 0` only depends on `γ`.  For a closed curve it is `2 π i` times
an integer, the number of turns of the curve around the origin.

## Main definitions and results

* `Complex.logChange γ`: the change of a continuous logarithm of `γ`.
* `Complex.logChange_eq`: it can be computed from any continuous logarithm.
* `Complex.logChange_mul`, `Complex.logChange_prod`, `Complex.logChange_const`,
  `Complex.logChange_exp`, `Complex.logChange_of_mem_slitPlane`,
  `Complex.logChange_eq_zero_of_norm_sub_lt`: rules of computation.
* `Complex.logChange_diag`, `Complex.logChange_boundary`: for a function without zeros on the
  square, the change along the diagonal is the sum of the changes along the left and the top
  edge, and so is the sum of the changes along the bottom and the right edge.
* `Complex.logTurns γ`: the number of turns of a closed curve around the origin.
-/

open scoped Real

namespace Complex

/-- The change `ℓ 1 - ℓ 0` of a continuous logarithm `ℓ` of the curve `γ` along the unit
interval.  The value is `0` if `γ` has no continuous logarithm. -/
noncomputable def logChange (γ : unitInterval → ℂ) : ℂ :=
  open Classical in
  if h : ∃ ℓ : unitInterval → ℂ, Continuous ℓ ∧ ∀ s, Complex.exp (ℓ s) = γ s
  then h.choose 1 - h.choose 0 else 0

/-- The change of the logarithm can be computed from any continuous logarithm of the curve. -/
theorem logChange_eq {γ ℓ : unitInterval → ℂ} (hℓ : Continuous ℓ)
    (h : ∀ s, Complex.exp (ℓ s) = γ s) : logChange γ = ℓ 1 - ℓ 0 := by
  have hex : ∃ ℓ : unitInterval → ℂ, Continuous ℓ ∧ ∀ s, Complex.exp (ℓ s) = γ s := ⟨ℓ, hℓ, h⟩
  unfold logChange
  rw [dif_pos hex]
  obtain ⟨hc, hexp⟩ := hex.choose_spec
  have hint : ∀ s, ∃ n : ℤ, hex.choose s - ℓ s = n * (2 * π * Complex.I) := by
    intro s
    rw [← Complex.exp_eq_one_iff, Complex.exp_sub, hexp s, h s, div_self]
    rw [← h s]
    exact Complex.exp_ne_zero _
  have hconst : hex.choose 0 - ℓ 0 = hex.choose 1 - ℓ 1 :=
    eq_of_continuous_of_forall_exists_int_mul (g := fun s => hex.choose s - ℓ s) (hc.sub hℓ)
      hint 0 1
  linear_combination -hconst

/-- A continuous curve without zeros has a continuous logarithm. -/
theorem exists_continuous_log_of_ne_zero {γ : unitInterval → ℂ} (hγ : Continuous γ)
    (h0 : ∀ s, γ s ≠ 0) : ∃ ℓ : unitInterval → ℂ, Continuous ℓ ∧ ∀ s, Complex.exp (ℓ s) = γ s := by
  obtain ⟨ℓ, hℓ, hexp, -⟩ := exists_continuous_log_path hγ h0 (Complex.exp_log (h0 0))
  exact ⟨ℓ, hℓ, hexp⟩

/-- The change of the logarithm along the exponential of a continuous function `f` is
`f 1 - f 0`. -/
theorem logChange_exp {f : unitInterval → ℂ} (hf : Continuous f) :
    logChange (fun s => Complex.exp (f s)) = f 1 - f 0 :=
  logChange_eq hf fun _ => rfl

/-- The logarithm does not change along a constant curve. -/
theorem logChange_const {c : ℂ} (hc : c ≠ 0) : logChange (fun _ => c) = 0 := by
  rw [logChange_eq (ℓ := fun _ => Complex.log c) continuous_const fun _ => Complex.exp_log hc,
    sub_self]

/-- The change of the logarithm along a product of curves is the sum of the changes. -/
theorem logChange_mul {γ γ' : unitInterval → ℂ} (hγ : Continuous γ) (h0 : ∀ s, γ s ≠ 0)
    (hγ' : Continuous γ') (h0' : ∀ s, γ' s ≠ 0) :
    logChange (fun s => γ s * γ' s) = logChange γ + logChange γ' := by
  obtain ⟨ℓ, hℓ, hexp⟩ := exists_continuous_log_of_ne_zero hγ h0
  obtain ⟨ℓ', hℓ', hexp'⟩ := exists_continuous_log_of_ne_zero hγ' h0'
  rw [logChange_eq hℓ hexp, logChange_eq hℓ' hexp',
    logChange_eq (ℓ := fun s => ℓ s + ℓ' s) (hℓ.add hℓ')
      fun s => by rw [Complex.exp_add, hexp s, hexp' s]]
  ring

/-- The change of the logarithm along a finite product of curves is the sum of the changes. -/
theorem logChange_prod {ι : Type*} (s : Finset ι) (γ : ι → unitInterval → ℂ)
    (hγ : ∀ i ∈ s, Continuous (γ i)) (h0 : ∀ i ∈ s, ∀ t, γ i t ≠ 0) :
    logChange (fun t => ∏ i ∈ s, γ i t) = ∑ i ∈ s, logChange (γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using logChange_const one_ne_zero
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Continuous (γ i) := fun i hi => hγ i (Finset.mem_insert_of_mem hi)
    have hs0 : ∀ i ∈ s, ∀ t, γ i t ≠ 0 := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [logChange_mul (hγ a (Finset.mem_insert_self a s)) (h0 a (Finset.mem_insert_self a s))
      (continuous_finsetProd s hs) fun t => Finset.prod_ne_zero_iff.2 fun i hi => hs0 i hi t,
      ih hs hs0]

/-- Along a curve in the plane slit along the negative real axis, the change of the logarithm
is the difference of the principal values of the logarithm at the two ends. -/
theorem logChange_of_mem_slitPlane {γ : unitInterval → ℂ} (hγ : Continuous γ)
    (h : ∀ s, γ s ∈ Complex.slitPlane) :
    logChange γ = Complex.log (γ 1) - Complex.log (γ 0) :=
  logChange_eq (ℓ := fun s => Complex.log (γ s)) (hγ.clog h)
    fun s => Complex.exp_log (Complex.slitPlane_ne_zero (h s))

/-- Multiplying a curve by a constant does not affect the change of the logarithm. -/
theorem logChange_const_mul {c : ℂ} (hc : c ≠ 0) {γ : unitInterval → ℂ} (hγ : Continuous γ)
    (h0 : ∀ s, γ s ≠ 0) : logChange (fun s => c * γ s) = logChange γ := by
  rw [logChange_mul continuous_const (fun _ => hc) hγ h0, logChange_const hc, zero_add]

/-- The logarithm changes by `2 π i` along one counterclockwise turn of the unit circle. -/
theorem logChange_exp_two_pi :
    logChange (fun s : unitInterval => Complex.exp (2 * π * Complex.I * s)) =
      2 * π * Complex.I := by
  rw [logChange_exp (f := fun s : unitInterval => 2 * π * Complex.I * s) (by fun_prop)]
  simp

/-- Along a closed curve that stays in an open disc not containing the origin the logarithm
does not change. -/
theorem logChange_eq_zero_of_norm_sub_lt {γ : unitInterval → ℂ} (hγ : Continuous γ) {A : ℂ}
    (h : ∀ s, ‖γ s - A‖ < ‖A‖) (hloop : γ 0 = γ 1) : logChange γ = 0 := by
  have hA : A ≠ 0 := by
    rintro rfl
    have h1 := h 0
    rw [norm_zero] at h1
    exact absurd h1 (not_lt.2 (norm_nonneg _))
  have hre : ∀ s, γ s / A ∈ Complex.slitPlane := by
    intro s
    rw [Complex.mem_slitPlane_iff]
    left
    have h1 : γ s / A = 1 + (γ s - A) / A := by
      field_simp
      ring
    have h2 : ‖(γ s - A) / A‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 hA)]
      exact h s
    have h3 := abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm ((γ s - A) / A)) h2)
    rw [h1, Complex.add_re, Complex.one_re]
    linarith [h3.1]
  have hc : Continuous fun s => γ s / A := hγ.div_const A
  have e : γ = fun s => A * (γ s / A) := by
    funext s
    field_simp
  rw [e, logChange_const_mul hA hc fun s => Complex.slitPlane_ne_zero (hre s),
    logChange_of_mem_slitPlane hc hre]
  show Complex.log (γ 1 / A) - Complex.log (γ 0 / A) = 0
  rw [hloop, sub_self]

/-- Along a closed curve without zeros the logarithm changes by an integer multiple of
`2 π i`. -/
theorem exists_int_logChange {γ : unitInterval → ℂ} (hγ : Continuous γ) (h0 : ∀ s, γ s ≠ 0)
    (hloop : γ 0 = γ 1) : ∃ n : ℤ, logChange γ = n * (2 * π * Complex.I) := by
  obtain ⟨ℓ, hℓ, hexp⟩ := exists_continuous_log_of_ne_zero hγ h0
  have h1 : Complex.exp (ℓ 1) = Complex.exp (ℓ 0) := by rw [hexp, hexp, hloop]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  exact ⟨n, by rw [logChange_eq hℓ hexp, hn]; ring⟩

/-- A continuous function without zeros on the square has a continuous logarithm. -/
theorem exists_continuous_log_square {G : unitInterval × unitInterval → ℂ} (hG : Continuous G)
    (h0 : ∀ p, G p ≠ 0) :
    ∃ L : unitInterval × unitInterval → ℂ, Continuous L ∧ ∀ p, Complex.exp (L p) = G p := by
  obtain ⟨u, hu, hexp⟩ := exists_continuous_log_of_ne_zero
    (γ := fun a => G (0, a)) (hG.comp (continuous_const.prodMk continuous_id)) fun a => h0 _
  obtain ⟨L, hL, hLexp, -⟩ := exists_continuous_log_homotopy hG h0 hu hexp
  exact ⟨L, hL, hLexp⟩

/-- For a continuous function `G` without zeros on the square, the change of the logarithm along
the diagonal is the sum of the changes along the left edge and along the top edge. -/
theorem logChange_diag {G : unitInterval × unitInterval → ℂ} (hG : Continuous G)
    (h0 : ∀ p, G p ≠ 0) :
    logChange (fun s => G (s, s)) =
      logChange (fun u => G (0, u)) + logChange (fun s => G (s, 1)) := by
  obtain ⟨L, hL, hexp⟩ := exists_continuous_log_square hG h0
  rw [logChange_eq (ℓ := fun s => L (s, s)) (hL.comp (continuous_id.prodMk continuous_id))
      fun s => hexp _,
    logChange_eq (ℓ := fun u => L (0, u)) (hL.comp (continuous_const.prodMk continuous_id))
      fun s => hexp _,
    logChange_eq (ℓ := fun s => L (s, 1)) (hL.comp (continuous_id.prodMk continuous_const))
      fun s => hexp _]
  ring

/-- For a continuous function `G` without zeros on the square, the changes of the logarithm
along the bottom edge and then the right edge add up to the same as those along the left edge
and then the top edge. -/
theorem logChange_boundary {G : unitInterval × unitInterval → ℂ} (hG : Continuous G)
    (h0 : ∀ p, G p ≠ 0) :
    logChange (fun s => G (s, 0)) + logChange (fun u => G (1, u)) =
      logChange (fun u => G (0, u)) + logChange (fun s => G (s, 1)) := by
  obtain ⟨L, hL, hexp⟩ := exists_continuous_log_square hG h0
  rw [logChange_eq (ℓ := fun s => L (s, 0)) (hL.comp (continuous_id.prodMk continuous_const))
      fun s => hexp _,
    logChange_eq (ℓ := fun u => L (1, u)) (hL.comp (continuous_const.prodMk continuous_id))
      fun s => hexp _,
    logChange_eq (ℓ := fun u => L (0, u)) (hL.comp (continuous_const.prodMk continuous_id))
      fun s => hexp _,
    logChange_eq (ℓ := fun s => L (s, 1)) (hL.comp (continuous_id.prodMk continuous_const))
      fun s => hexp _]
  ring

/-- The number of turns around the origin of a closed curve `γ` without zeros: the integer `n`
such that a continuous logarithm of `γ` changes by `2 π i n` along the curve.  The value is `0`
if there is no such integer. -/
noncomputable def logTurns (γ : unitInterval → ℂ) : ℤ :=
  open Classical in
  if h : ∃ n : ℤ, logChange γ = n * (2 * π * Complex.I) then h.choose else 0

/-- The number of turns is the integer `n` for which the logarithm changes by `2 π i n`. -/
theorem logTurns_eq {γ : unitInterval → ℂ} {n : ℤ} (h : logChange γ = n * (2 * π * Complex.I)) :
    logTurns γ = n := by
  have hex : ∃ n : ℤ, logChange γ = n * (2 * π * Complex.I) := ⟨n, h⟩
  unfold logTurns
  rw [dif_pos hex]
  have h1 : (n : ℂ) * (2 * π * Complex.I) = hex.choose * (2 * π * Complex.I) :=
    h.symm.trans hex.choose_spec
  have h2 := mul_right_cancel₀ Complex.two_pi_I_ne_zero h1
  exact_mod_cast h2.symm

end Complex
