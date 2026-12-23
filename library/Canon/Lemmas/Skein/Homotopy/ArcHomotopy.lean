/-
A regular homotopy between two immersed arcs of three-space.
-/
import Canon.Lemmas.Skein.Homotopy.GenericNodes
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# A regular homotopy between two arcs

Two immersed arcs of `ℝ³` which agree off a window are joined by a homotopy through immersed arcs
which is stationary off a slightly larger window (`Skein.Homotopy.exists_regular_homotopy`).
The homotopy is the straight-line homotopy plus `τ (1 - τ) κ(s) v`, where `κ` is the parameter
cut off to the larger window and `v` is a generic small vector: on the window the velocity of the
perturbed homotopy vanishes only if `v` lies in the image of a map from the plane to space.

## Main definitions and results

* `Skein.Homotopy.plateau`: a smooth function which is `1` on a closed window and `0` off a larger
  open window.
* `Skein.Homotopy.exists_regular_homotopy`: the regular homotopy.
-/

open Set Filter Topology MeasureTheory

open scoped ContDiff

noncomputable section

namespace Skein.Homotopy

/-! ### The plateau -/

/-- A smooth function with values in `[0, 1]` which is `1` on the closed window of radius `ρ₂`
about `m` and `0` off the open window of radius `ρ₃`. -/
def plateau (m ρ₂ ρ₃ s : ℝ) : ℝ :=
  Real.smoothTransition ((ρ₃ ^ 2 - (s - m) ^ 2) / (ρ₃ ^ 2 - ρ₂ ^ 2))

/-- The plateau is smooth. -/
theorem contDiff_plateau (m ρ₂ ρ₃ : ℝ) : ContDiff ℝ ∞ (plateau m ρ₂ ρ₃) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).div_const _)

/-- The plateau is at most one. -/
theorem plateau_le_one (m ρ₂ ρ₃ s : ℝ) : plateau m ρ₂ ρ₃ s ≤ 1 :=
  Real.smoothTransition.le_one _

/-- On the closed window of radius `ρ₂` the plateau is one. -/
theorem plateau_eq_one {m ρ₂ ρ₃ s : ℝ} (h0 : 0 ≤ ρ₂) (h : ρ₂ < ρ₃) (hs : |s - m| ≤ ρ₂) :
    plateau m ρ₂ ρ₃ s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : 0 < ρ₃ ^ 2 - ρ₂ ^ 2 := by nlinarith
  have h2 : (s - m) ^ 2 ≤ ρ₂ ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hs).1]) (abs_le.1 hs).2
  rw [le_div_iff₀ h1]
  linarith

/-- Off the open window of radius `ρ₃` the plateau is zero. -/
theorem plateau_eq_zero {m ρ₂ ρ₃ s : ℝ} (h0 : 0 ≤ ρ₂) (h : ρ₂ < ρ₃) (hs : ρ₃ ≤ |s - m|) :
    plateau m ρ₂ ρ₃ s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : 0 < ρ₃ ^ 2 - ρ₂ ^ 2 := by nlinarith
  have h2 : ρ₃ ^ 2 ≤ (s - m) ^ 2 := by
    rw [← sq_abs (s - m)]
    exact pow_le_pow_left₀ (by linarith) hs 2
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le

/-- On the closed window of radius `ρ₂` the derivative of the plateau vanishes. -/
theorem deriv_plateau_of_le {m ρ₂ ρ₃ s : ℝ} (h0 : 0 ≤ ρ₂) (h : ρ₂ < ρ₃) (hs : |s - m| ≤ ρ₂) :
    deriv (plateau m ρ₂ ρ₃) s = 0 := by
  refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
  rw [plateau_eq_one h0 h hs]
  exact plateau_le_one _ _ _ _

/-! ### The homotopy -/

/-- **A regular homotopy between two immersed arcs.**  Let `α` and `β` be smooth arcs of `ℝ³`
which are immersed on the window of radius `r` about `m` and agree off the window of radius `ρ`.
Then for every `ρ₂ > ρ` and `ρ₄ < r` there is a family `Γ τ` of smooth arcs, with velocities
`D τ`, continuous in `τ` and the parameter together, which is `α` at `τ = 0` and `β` at `τ = 1`,
is `α` off the window of radius `ρ₂` at all times, and is immersed on the closed window of radius
`ρ₄` at all times between `0` and `1`. -/
theorem exists_regular_homotopy {m ρ ρ₂ ρ₄ r : ℝ} (hρ : 0 < ρ) (hρ₂ : ρ < ρ₂) (hρ₄ : ρ₄ < r)
    {α β : ℝ → EuclideanSpace ℝ (Fin 3)} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hα' : ∀ s, |s - m| < r → deriv α s ≠ 0) (hβ' : ∀ s, |s - m| < r → deriv β s ≠ 0)
    (hαβ : ∀ s, ρ ≤ |s - m| → β s = α s) :
    ∃ Γ D : ℝ → ℝ → EuclideanSpace ℝ (Fin 3), (Continuous fun z : ℝ × ℝ => Γ z.1 z.2) ∧
      (Continuous fun z : ℝ × ℝ => D z.1 z.2) ∧ (∀ τ, ContDiff ℝ ∞ (Γ τ)) ∧
      (∀ τ s, HasDerivAt (Γ τ) (D τ s) s) ∧ (∀ τ s, ρ₂ ≤ |s - m| → Γ τ s = α s) ∧
      (∀ s, Γ 0 s = α s) ∧ (∀ s, Γ 1 s = β s) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, |s - m| ≤ ρ₄ → D τ s ≠ 0 := by
  set ρ₁ : ℝ := (ρ + ρ₂) / 2 with hρ₁
  have h2 : ρ < ρ₁ := by rw [hρ₁]; linarith
  have h3 : ρ₁ < ρ₂ := by rw [hρ₁]; linarith
  have h10 : 0 ≤ ρ₁ := by linarith
  set χ : ℝ → ℝ := plateau m ρ₁ ρ₂ with hχ
  have hχs : ContDiff ℝ ∞ χ := contDiff_plateau m ρ₁ ρ₂
  set κ : ℝ → ℝ := fun s => χ s * (s - m) with hκ
  set dκ : ℝ → ℝ := fun s => deriv χ s * (s - m) + χ s with hdκ
  have hκs : ContDiff ℝ ∞ κ := hχs.mul (contDiff_id.sub contDiff_const)
  have hκd : ∀ s, HasDerivAt κ (dκ s) s := by
    intro s
    have h1 := (hχs.differentiable (by simp) s).hasDerivAt
    have h4 : HasDerivAt (fun s : ℝ => s - m) 1 s := (hasDerivAt_id s).sub_const m
    have h5 := h1.mul h4
    rw [mul_one] at h5
    exact h5
  have hdκc : Continuous dκ :=
    ((hχs.continuous_deriv (by simp)).mul (continuous_id.sub continuous_const)).add hχs.continuous
  have hdκ1 : ∀ s, |s - m| ≤ ρ₁ → dκ s = 1 := by
    intro s hs
    simp only [hdκ, hχ, deriv_plateau_of_le h10 h3 hs, plateau_eq_one h10 h3 hs, zero_mul,
      zero_add]
  have hκ0 : ∀ s, ρ₂ ≤ |s - m| → κ s = 0 := by
    intro s hs
    simp only [hκ, hχ, plateau_eq_zero h10 h3 hs, zero_mul]
  have hdαs : ContDiff ℝ ∞ (deriv α) := (contDiff_infty_iff_deriv.1 hα).2
  have hdβs : ContDiff ℝ ∞ (deriv β) := (contDiff_infty_iff_deriv.1 hβ).2
  -- off the window of radius `ρ` the two arcs have the same velocity
  have hdαβ : ∀ s, ρ < |s - m| → deriv β s = deriv α s := by
    intro s hs
    have hopen : IsOpen {s' : ℝ | ρ < |s' - m|} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
    have h1 : β =ᶠ[𝓝 s] α := by
      filter_upwards [hopen.mem_nhds hs] with s' hs'
      exact hαβ s' (le_of_lt hs')
    exact h1.deriv_eq
  -- the generic condition: on the window the velocity of the perturbed homotopy does not vanish
  have hΩ : IsOpen {x : ℝ × ℝ | |x.1 - m| < ρ₁ ∧ 0 < x.2 ∧ x.2 < 1} :=
    (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
  have ga := Generic.ae_ne_zero_of_affine (volume : Measure (EuclideanSpace ℝ (Fin 3))) hΩ
    (B := fun x : ℝ × ℝ => deriv α x.1 + x.2 • (deriv β x.1 - deriv α x.1))
    (G := fun z : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) => (z.2.2 * (1 - z.2.2)) • z.1)
    (((hdαs.comp contDiff_fst).add (contDiff_snd.smul
      ((hdβs.comp contDiff_fst).sub (hdαs.comp contDiff_fst)))).of_le
        (WithTop.coe_le_coe.2 le_top)).contDiffOn
    (((contDiff_snd.comp contDiff_snd).mul
      (contDiff_const.sub (contDiff_snd.comp contDiff_snd))).smul contDiff_fst)
    (fun x => ⟨fun a b => smul_add _ _ _, fun c a => smul_comm _ _ _⟩)
    (fun x hx y => ⟨(x.2 * (1 - x.2))⁻¹ • y, by
      have h1 : x.2 * (1 - x.2) ≠ 0 := mul_ne_zero hx.2.1.ne' (sub_pos.2 hx.2.2).ne'
      simp only [smul_smul, mul_inv_cancel₀ h1, one_smul]⟩)
    (by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
      norm_num)
  -- the open condition: off the window the perturbation of the velocity is small
  have hA : IsCompact (({s : ℝ | ρ₁ ≤ |s - m|} ∩ Icc (m - ρ₄) (m + ρ₄)) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc.inter_left (isClosed_le continuous_const
      (continuous_id.sub continuous_const).abs)).prod isCompact_Icc
  have hF : Continuous fun z : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) =>
      deriv α z.2.1 + (z.2.2 * (1 - z.2.2) * dκ z.2.1) • z.1 := by
    have h1 : Continuous fun z : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) => deriv α z.2.1 :=
      hdαs.continuous.comp (continuous_fst.comp continuous_snd)
    have h4 : Continuous fun z : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) => z.2.2 :=
      continuous_snd.comp continuous_snd
    have h5 : Continuous fun z : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) => dκ z.2.1 :=
      hdκc.comp (continuous_fst.comp continuous_snd)
    exact h1.add (((h4.mul (continuous_const.sub h4)).mul h5).smul continuous_fst)
  have nb : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)),
      ∀ x ∈ ({s : ℝ | ρ₁ ≤ |s - m|} ∩ Icc (m - ρ₄) (m + ρ₄)) ×ˢ Icc (0 : ℝ) 1,
        deriv α x.1 + (x.2 * (1 - x.2) * dκ x.1) • v ≠ 0 := by
    refine hA.eventually_forall_of_forall_eventually fun x hx => ?_
    refine hF.continuousAt.eventually_ne ?_
    simp only [smul_zero, add_zero]
    refine hα' x.1 ?_
    have h1 := hx.1.2
    exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) hρ₄
  obtain ⟨V, hVn, hVo, h0V⟩ := mem_nhds_iff.1 nb
  obtain ⟨v, hva, hvV⟩ := (Measure.dense_of_ae ga).exists_mem_open hVo ⟨0, h0V⟩
  have hvb := hVn hvV
  -- the homotopy
  refine ⟨fun τ s => α s + τ • (β s - α s) + (τ * (1 - τ) * κ s) • v,
    fun τ s => deriv α s + τ • (deriv β s - deriv α s) + (τ * (1 - τ) * dκ s) • v,
    ?_, ?_, fun τ => ?_, fun τ s => ?_, fun τ s hs => ?_, fun s => ?_, fun s => ?_,
    fun τ hτ s hs => ?_⟩
  · have h1 : Continuous fun z : ℝ × ℝ => α z.2 := hα.continuous.comp continuous_snd
    have h4 : Continuous fun z : ℝ × ℝ => β z.2 := hβ.continuous.comp continuous_snd
    have h5 : Continuous fun z : ℝ × ℝ => κ z.2 := hκs.continuous.comp continuous_snd
    exact (h1.add (continuous_fst.smul (h4.sub h1))).add
      (((continuous_fst.mul (continuous_const.sub continuous_fst)).mul h5).smul continuous_const)
  · have h1 : Continuous fun z : ℝ × ℝ => deriv α z.2 := hdαs.continuous.comp continuous_snd
    have h4 : Continuous fun z : ℝ × ℝ => deriv β z.2 := hdβs.continuous.comp continuous_snd
    have h5 : Continuous fun z : ℝ × ℝ => dκ z.2 := hdκc.comp continuous_snd
    exact (h1.add (continuous_fst.smul (h4.sub h1))).add
      (((continuous_fst.mul (continuous_const.sub continuous_fst)).mul h5).smul continuous_const)
  · exact (hα.add ((hβ.sub hα).const_smul τ)).add
      ((contDiff_const.mul hκs).smul contDiff_const)
  · have h1 := (hα.differentiable (by simp) s).hasDerivAt
    have h4 := (hβ.differentiable (by simp) s).hasDerivAt
    exact (h1.add ((h4.sub h1).const_smul τ)).add
      (((hκd s).const_mul (τ * (1 - τ))).smul_const v)
  · simp only [hαβ s (hρ₂.le.trans hs), sub_self, smul_zero, add_zero, hκ0 s hs, mul_zero,
      zero_smul]
  · simp
  · simp
  · have hsr : |s - m| < r := lt_of_le_of_lt hs hρ₄
    simp only
    rcases eq_or_lt_of_le hτ.1 with h0 | h0
    · rw [← h0]
      simpa using hα' s hsr
    rcases eq_or_lt_of_le hτ.2 with h1 | h1
    · rw [h1]
      simpa using hβ' s hsr
    by_cases hs1 : |s - m| < ρ₁
    · have h4 := hva (s, τ) ⟨hs1, h0, h1⟩
      rw [hdκ1 s hs1.le, mul_one]
      exact h4
    · have hs1' : ρ₁ ≤ |s - m| := not_lt.1 hs1
      rw [hdαβ s (lt_of_lt_of_le h2 hs1'), sub_self, smul_zero, add_zero]
      have h4 := abs_le.1 hs
      exact hvb (s, τ) ⟨⟨hs1', ⟨by linarith [h4.1], by linarith [h4.2]⟩⟩, hτ⟩

end Skein.Homotopy
