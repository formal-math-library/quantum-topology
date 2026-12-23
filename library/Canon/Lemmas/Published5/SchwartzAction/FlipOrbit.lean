import Canon.Lemmas.Published5.SchwartzAction.Dilogarithm
import Canon.Lemmas.Published5.SchwartzAction.GeneratorFunction
import Canon.Lemmas.StateIntegral.UnitLine
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The quantum dilogarithm of a generator on vectors with an extended orbit

For a small parameter the quantum dilogarithm of a generator and its inverse map vectors whose orbit
extends to a large tube to such vectors.

## Main results

* `Published5.SchwartzAction.IsTubeOrbit.exists_calculus`: functions of a generator that grow no
  faster than a power of the exponential.
* `Published5.SchwartzAction.IsTubeOrbit.dilogarithm`,
  `Published5.SchwartzAction.IsTubeOrbit.dilogarithm_star`: the quantum dilogarithm and its inverse.
-/

open Complex FurtherTheory FurtherTheory.WeylOrbit
open scoped BoundedContinuousFunction Real

noncomputable section

namespace UnitaryGroup.IsValue

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H →L[ℂ] H} {hU : UnitaryGroup U} {p : ℝ → ℂ} {x y : H}

/-- The value of the reciprocal function gives back the vector. -/
theorem inv (h : hU.IsValue p⁻¹ x y) (hp : ∀ t, p t ≠ 0) {g : ℝ →ᵇ ℂ}
    (hg : ∀ t, g t = gaussian 0 t * p t) : hU.IsValue p y x := by
  obtain ⟨g', hg', h⟩ := h
  refine ⟨g, hg, ?_⟩
  rw [← sub_eq_zero]
  refine hU.eq_zero_of_calculus_eq_zero (g := gaussian 0) (fun t => exp_ne_zero _) ?_
  have h1 : gaussian 0 * gaussian 0 = g * g' := BoundedContinuousFunction.ext fun t => by
    simp only [BoundedContinuousFunction.mul_apply, hg, hg', Pi.inv_apply]
    field_simp [hp t]
  rw [map_sub, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← _root_.map_mul, ← _root_.map_mul, h1,
    mul_comm (gaussian 0), _root_.map_mul, _root_.map_mul, mul_apply_eq_comp, mul_apply_eq_comp, h,
    sub_self]

end UnitaryGroup.IsValue

namespace Published5.SchwartzAction

/-- Complex conjugation inverts the quantum dilogarithm in its strip. -/
theorem conj_fockGoncharovPhi_conj {ħ : ℝ} (hħ : 0 < ħ) {z : ℂ} (hz : |z.im| < π * (1 + ħ)) :
    (starRingEnd ℂ) (fockGoncharovPhi ħ ((starRingEnd ℂ) z)) = (fockGoncharovPhi ħ z)⁻¹ := by
  have hb := Real.sqrt_pos.2 hħ
  have h : |(z / (2 * π * √ħ)).im| < (√ħ + (√ħ)⁻¹) / 2 := by
    have := phiHalfWidth_sqrt hħ
    rw [StateIntegral.phiHalfWidth] at this
    rw [this, abs_im_div hħ]
    gcongr
  have e : (starRingEnd ℂ) z / (2 * π * √ħ) = (starRingEnd ℂ) (z / (2 * π * √ħ)) := by
    simp [map_ofNat]
  rw [fockGoncharovPhi, fockGoncharovPhi, e, StateIntegral.faddeevPhi_conj_strip hb h, inv_inv,
    conj_conj, inv_inv]

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {W : (ι → ℝ) → H →L[ℂ] H} {M : ι → ι → ℝ} {k : ι → ℝ} {β r : ℝ} {x : H}
  {F : (ι → ℂ) → H}

/-- The power `(1 + exp A) ^ N` of a generator on a vector with an extended orbit. -/
theorem IsTubeOrbit.one_add_exp_pow
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hU : UnitaryGroup fun t : ℝ => W (t • k)) (hβ : 0 < β) (hk : ∀ i, |k i| ≤ β) (hr : 0 < r)
    (N : ℕ) (hF : IsTubeOrbit W (r + (N + 1) * β) x F) :
    ∃ (y : H) (G : (ι → ℂ) → H), IsTubeOrbit W r y G ∧
      ∀ v ∈ tube ι r,
        hU.IsValue (fun t => (1 + cexp (t + commutatorForm M k v)) ^ N) (F v) (G v) := by
  set u : ℕ → ι → ℂ := fun j i => -(I * j) * k i with hu
  have hut : ∀ j ∈ Finset.range (N + 1), u j ∈ tube ι ((N + 1) * β) := fun j hj i => by
    have h1 : (u j i).im = -(j * k i) := by simp [hu]
    rw [h1, abs_neg, abs_mul, Nat.abs_cast]
    have h2 : (j : ℝ) < N + 1 := by exact_mod_cast Finset.mem_range.1 hj
    calc (j : ℝ) * |k i| ≤ j * β := by gcongr; exact hk i
      _ < (N + 1) * β := by gcongr
  set G : (ι → ℂ) → H := fun v => ∑ j ∈ Finset.range (N + 1),
    (N.choose j : ℂ) • cexp (-complexForm M v (u j) * I) • F (v + u j) with hG
  refine ⟨_, G, IsTubeOrbit.sum _ fun j hj =>
    (hF.apply hW hr.le (by positivity) (hut j hj)).smul _, fun v hv => ?_⟩
  have hFv := (show IsTubeOrbit W ((N + 1) * β + r) x F by rwa [add_comm]).apply hW
    (by positivity) hr hv
  have key : ∀ j ∈ Finset.range (N + 1), hU.IsValue
      (((N.choose j : ℂ) * cexp (j * commutatorForm M k v)) •
        fun t : ℝ => cexp (I * (-(I * j)) * t))
      (F v) ((N.choose j : ℂ) • cexp (-complexForm M v (u j) * I) • F (v + u j)) := fun j hj => by
    have h1 := hFv.isValue (by positivity) hU (hut j hj)
    have h2 := h1.smul ((N.choose j : ℂ) * cexp (j * commutatorForm M k v))
    convert h2 using 1
    rw [mul_smul, smul_smul (cexp _), ← Complex.exp_add, add_comm v]
    simp only [hu]
    rw [complexForm_mul_left, complexForm_mul_right, commutatorForm]
    congr 3
    linear_combination (j : ℂ) * ((complexForm M v fun i => k i) -
      complexForm M (fun i => k i) v) * I_mul_I
  convert UnitaryGroup.IsValue.sum _ key using 1
  ext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, ← Complex.exp_nat_mul, mul_comm, mul_assoc, ← Complex.exp_add]
  congr 2
  linear_combination (j : ℂ) * t * I_mul_I

/-- A function of a generator that extends to a strip, where it grows no faster than a power of
`1 + exp z`, maps a vector whose orbit extends to a tube to such a vector, and moves past the
exponentials of the generators with a shift of its argument. -/
theorem IsTubeOrbit.exists_calculus {φ : ℂ → ℂ} {g : ℝ →ᵇ ℂ} (hg : ∀ t : ℝ, φ t = g t) {N : ℕ}
    {Y : ℝ} (hY : Y ≤ π / 2) {f : ℂ → ℝ →ᵇ ℂ} (hf : DifferentiableOn ℂ f {w | |w.im| < Y})
    (hf' : ∀ w : ℂ, |w.im| < Y → ∀ x : ℝ, f w x = φ (x + w) / (1 + cexp (x + w)) ^ N)
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hU : UnitaryGroup fun t : ℝ => W (t • k)) (hβ : 0 < β) (hk : ∀ i, |k i| ≤ β) (hr : 0 < r)
    (hM : ∀ v ∈ tube ι r, |(commutatorForm M k v).im| < Y)
    (hF : IsTubeOrbit W (r + (N + 1) * β) x F) :
    ∃ G : (ι → ℂ) → H, IsTubeOrbit W r (hU.calculus g x) G ∧
      ∀ v ∈ tube ι r, hU.IsValue (fun t => φ (t + commutatorForm M k v)) (F v) (G v) := by
  obtain ⟨y, G, hG, hGv⟩ := hF.one_add_exp_pow hW hU hβ hk hr N
  have hY0 : |(0 : ℂ).im| < Y := by
    rw [zero_im, abs_zero]
    exact (abs_nonneg _).trans_lt (hM 0 fun i => by simpa using hr)
  have hne : ∀ z : ℂ, |z.im| < Y → (1 + cexp z) ^ N ≠ 0 := fun z hz =>
    pow_ne_zero _ (norm_pos_iff.1 ((Real.exp_pos _).trans_le
      (exp_max_le_norm_one_add_exp (hz.le.trans hY))))
  have hval : ∀ w : ℂ, |w.im| < Y → ∀ t : ℝ,
      f w t * (1 + cexp (t + w)) ^ N = φ (t + w) := fun w hw t => by
    rw [hf' w hw, div_mul_cancel₀ _ (hne _ (by simpa using hw))]
  have h0 : W 0 = 1 := by simpa using hU.map_zero
  have hx : hU.calculus (f 0) y = hU.calculus g x := by
    have h1 := (hGv 0 fun i => by simpa using hr).bounded_comp (f 0)
    have hc : commutatorForm M k 0 = 0 := by simp [commutatorForm, complexForm]
    rw [hF.apply_zero h0, hG.apply_zero h0, hc] at h1
    refine h1.unique ?_
    convert UnitaryGroup.IsValue.of_bounded (hU := hU) g x using 1
    ext t
    rw [Pi.mul_apply, hval 0 hY0, add_zero, hg]
  have h1 := hG.calculus hW hU hf (fun c t => by
    rw [hf' _ (by simpa using hY0), hf' 0 hY0, ofReal_add, add_zero]) hM
  rw [hx] at h1
  refine ⟨_, h1, fun v hv => ?_⟩
  convert (hGv v hv).bounded_comp (f (commutatorForm M k v)) using 1
  ext t
  rw [Pi.mul_apply, hval _ (hM v hv)]

/-- **The quantum dilogarithm of a generator** maps a vector whose orbit extends to a tube to such a
vector, and moves past the exponentials of the generators with a shift of its argument. -/
theorem IsTubeOrbit.dilogarithm {ħ : ℝ} (hħ : 0 < ħ)
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hU : UnitaryGroup fun t : ℝ => W (t • k)) (hβ : 0 < β) (hk : ∀ i, |k i| ≤ β) (hr : 0 < r)
    {N : ℕ} (hN : 4 * ħ * N ≤ 1)
    (hM : ∀ v ∈ tube ι r, |(commutatorForm M k v).im| < 2 * π * ħ * N)
    (hF : IsTubeOrbit W (r + (N + 1) * β) x F) :
    ∃ G : (ι → ℂ) → H, IsTubeOrbit W r (hU.calculus (fockGoncharovPhiLine ħ) x) G ∧
      ∀ v ∈ tube ι r,
        hU.IsValue (fun t => fockGoncharovPhi ħ (t + commutatorForm M k v)) (F v) (G v) := by
  have hY : 2 * π * ħ * N ≤ π / 2 := by nlinarith [Real.pi_pos]
  obtain ⟨f, hf, hf'⟩ := exists_dilogarithm_family hħ hY le_rfl
  exact hF.exists_calculus (fockGoncharovPhi_ofReal hħ) hY hf hf' hW hU hβ hk hr hM

/-- **The inverse of the quantum dilogarithm of a generator** maps a vector whose orbit extends to a
tube to such a vector, and moves past the exponentials of the generators with a shift of its
argument. -/
theorem IsTubeOrbit.dilogarithm_star {ħ : ℝ} (hħ : 0 < ħ)
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hU : UnitaryGroup fun t : ℝ => W (t • k)) (hβ : 0 < β) (hk : ∀ i, |k i| ≤ β) (hr : 0 < r)
    {N : ℕ} (hN : 4 * ħ * N ≤ 1)
    (hM : ∀ v ∈ tube ι r, |(commutatorForm M k v).im| < 2 * π * ħ * N)
    (hF : IsTubeOrbit W (r + (N + 1) * β) x F) :
    ∃ G : (ι → ℂ) → H, IsTubeOrbit W r (hU.calculus (star (fockGoncharovPhiLine ħ)) x) G ∧
      ∀ v ∈ tube ι r,
        hU.IsValue (fun t => fockGoncharovPhi ħ (t + commutatorForm M k v)) (G v) (F v) := by
  have hπ := Real.pi_pos
  have hY : 2 * π * ħ * N ≤ π / 2 := by nlinarith
  have hY' : 2 * π * ħ * N < π * (1 + ħ) := by nlinarith [mul_pos hπ hħ]
  have hne : ∀ z : ℂ, |z.im| < 2 * π * ħ * N → fockGoncharovPhi ħ z ≠ 0 := fun z hz => by
    refine inv_ne_zero (StateIntegral.faddeevPhi_ne_zero' (Real.sqrt_pos.2 hħ) ?_)
    rw [abs_im_div hħ, phiHalfWidth_sqrt hħ]
    gcongr
    exact hz.trans hY'
  obtain ⟨f, hf, hf'⟩ := exists_dilogarithm_family hħ hY le_rfl
  have hconj : ∀ z : ℂ, |z.im| < 2 * π * ħ * N →
      (starRingEnd ℂ) (fockGoncharovPhi ħ ((starRingEnd ℂ) z)) = (fockGoncharovPhi ħ)⁻¹ z :=
    fun z hz => conj_fockGoncharovPhi_conj hħ (hz.trans hY')
  have hd : DifferentiableOn ℂ (star ∘ f ∘ starRingEnd ℂ) {w | |w.im| < 2 * π * ħ * N} :=
    fun w hw => by
    have h1 := (hf.differentiableAt ((isOpen_lt (continuous_abs.comp continuous_im)
      continuous_const).mem_nhds (show (starRingEnd ℂ) w ∈ {w : ℂ | |w.im| < 2 * π * ħ * N} by
        simpa using hw))).star_conj
    rw [conj_conj] at h1
    exact h1.differentiableWithinAt
  obtain ⟨G, hG, hGv⟩ := hF.exists_calculus (φ := (fockGoncharovPhi ħ)⁻¹)
    (g := star (fockGoncharovPhiLine ħ)) (fun t => by
      rw [Pi.inv_apply, ← conj_fockGoncharovPhi_conj hħ (by rw [ofReal_im, abs_zero]; positivity),
        conj_ofReal, fockGoncharovPhi_ofReal hħ]
      rfl) hY hd (fun w hw t => by
      rw [Function.comp_apply, Function.comp_apply, BoundedContinuousFunction.star_apply,
        hf' _ (by simpa using hw), ← hconj _ (by simpa using hw)]
      simp [← exp_conj]) hW hU hβ hk hr hM
  refine ⟨G, hG, fun v hv => ?_⟩
  have h0 : IsTubeOrbit W (r + (N + 1) * β) (0 : H) 0 :=
    ⟨differentiableOn_const 0, fun v => (map_zero (W v)).symm⟩
  obtain ⟨_, -, h1⟩ := h0.dilogarithm hħ hW hU hβ hk hr hN hM
  obtain ⟨g, hg, -⟩ := h1 v hv
  exact UnitaryGroup.IsValue.inv (hGv v hv) (fun t => hne _ (by simpa using hM v hv)) hg

end Published5.SchwartzAction
