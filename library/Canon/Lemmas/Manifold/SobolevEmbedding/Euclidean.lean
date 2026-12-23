/-
Approximation and the Sobolev inequality for square integrable functions with weak partial
derivatives and compact support.
-/
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Canon.Lemmas.Analysis.DiracSystem.Friedrichs

/-!
# The Sobolev inequality for weak derivatives

Let `E` be a finite-dimensional space with a Haar measure, `w` a real function with compact
support, square integrable and with square integrable weak derivatives `g j` along the vectors of
a basis.  The mollifications of `w` are smooth, have their support in a fixed compact set and
converge to `w` in square mean, their derivatives to the `g j`.  If the dimension is three, `w`
is therefore of class `L⁶`, by the inequality of Gagliardo, Nirenberg and Sobolev and the lemma of
Fatou.

## Main results

* `Manifold.SobolevEmbedding.fderiv_mollify_eq_mollify`: mollification commutes with weak
  derivatives.
* `Manifold.SobolevEmbedding.exists_seq_contDiff_tendsto`: the approximation.
* `Manifold.SobolevEmbedding.exists_eLpNorm_six_le`: the inequality in dimension three.
-/

open MeasureTheory Filter Metric Module
open scoped ContDiff Topology ENNReal NNReal

noncomputable section

namespace Manifold.SobolevEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The derivative of a mollification is the mollification of the weak derivative. -/
theorem fderiv_mollify_eq_mollify {w g : E → ℝ} (hw : LocallyIntegrable w μ) {v : E}
    (h : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, fderiv ℝ ψ x v * w x ∂μ = -∫ x, ψ x * g x ∂μ)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    fderiv ℝ (DiracSystem.mollify μ ε w) x v = DiracSystem.mollify μ ε g x := by
  set ρ : E → ℝ := DiracSystem.mollifier μ ε
  have hρ : ContDiff ℝ ∞ ρ := DiracSystem.contDiff_mollifier ε
  have hψ : ContDiff ℝ ∞ fun s => ρ (x - s) := hρ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport fun s => ρ (x - s) :=
    (DiracSystem.hasCompactSupport_mollifier hε).comp_homeomorph (Homeomorph.subLeft x)
  have hd : ∀ s, fderiv ℝ (fun s => ρ (x - s)) s v = -fderiv ℝ ρ (x - s) v := fun s => by
    have := (((hρ.differentiable (by simp)) (x - s)).hasFDerivAt.comp s
      ((hasFDerivAt_id s).const_sub x)).fderiv
    simp only [Function.comp_def] at this
    simp [this]
  have h0 := h _ hψ hψc
  simp only [hd, neg_mul, integral_neg, neg_inj] at h0
  rw [DiracSystem.fderiv_mollify_apply hε hw, DiracSystem.mollify_apply]
  simp only [smul_eq_mul]
  rw [← integral_sub_left_eq_self (fun t => fderiv ℝ ρ t v * w (x - t)) μ x,
    ← integral_sub_left_eq_self (fun t => ρ t * g (x - t)) μ x]
  simpa only [sub_sub_cancel] using h0

/-- The mollifications of a square integrable function converge to it in square mean. -/
theorem tendsto_eLpNorm_mollify_sub {w : E → ℝ} (hw : MemLp w 2 μ) :
    Tendsto (fun n : ℕ => eLpNorm (DiracSystem.mollify μ (1 / (n + 1)) w - w) 2 μ) atTop
      (𝓝 0) := by
  have hε : Tendsto (fun n : ℕ => (1 / (n + 1) : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp only [Set.mem_Ioi]; positivity⟩
  have h := ((DiracSystem.tendsto_integral_norm_sq_mollify_sub hw).comp hε).sqrt
  rw [Real.sqrt_zero] at h
  have h' := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at h'
  refine h'.congr fun n => ?_
  have hm : MemLp (DiracSystem.mollify μ (1 / (n + 1)) w - w) 2 μ :=
    (DiracSystem.memLp_mollify (by positivity) hw).1.sub hw
  rw [hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow,
    Function.comp_apply, Pi.sub_apply]

/-- A square integrable function with support in a compact set and square integrable weak
derivatives along a family of vectors is approximated, with its derivatives, by smooth functions
with support in the unit thickening of that set. -/
theorem exists_seq_contDiff_tendsto {κ : Type*} (v : κ → E) {K : Set E}
    {w : E → ℝ} (hw : MemLp w 2 μ) (hw0 : ∀ x ∉ K, w x = 0) {g : κ → E → ℝ}
    (hg : ∀ j, MemLp (g j) 2 μ)
    (h : ∀ j, ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, fderiv ℝ ψ x (v j) * w x ∂μ = -∫ x, ψ x * g j x ∂μ) :
    ∃ u : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (u n) ∧ ∀ x ∉ cthickening 1 K, u n x = 0) ∧
      Tendsto (fun n => eLpNorm (u n - w) 2 μ) atTop (𝓝 0) ∧
      ∀ j, Tendsto (fun n => eLpNorm ((fun x => fderiv ℝ (u n) x (v j)) - g j) 2 μ) atTop
        (𝓝 0) := by
  refine ⟨fun n => DiracSystem.mollify μ (1 / (n + 1)) w, fun n =>
    ⟨DiracSystem.contDiff_mollify (by positivity) (hw.locallyIntegrable one_le_two),
      fun x hx => DiracSystem.mollify_eq_zero (by positivity) fun y hy => hw0 y fun hyK => hx ?_⟩,
    tendsto_eLpNorm_mollify_sub hw, fun j => ?_⟩
  · refine mem_cthickening_of_dist_le x y 1 K hyK ?_
    rw [dist_eq_norm]
    exact hy.le.trans ((div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  · refine (tendsto_eLpNorm_mollify_sub (hg j)).congr fun n => ?_
    congr 1
    funext x
    simp only [Pi.sub_apply,
      fderiv_mollify_eq_mollify (hw.locallyIntegrable one_le_two) (h j) (by positivity : (0 : ℝ) < 1 / (n + 1))]

variable (μ) in
/-- **The Sobolev inequality in dimension three.**  A square integrable function with compact
support and square integrable weak derivatives along a basis is of class `L⁶`, with norm bounded
by those of the derivatives. -/
theorem exists_eLpNorm_six_le {κ : Type*} [Fintype κ] (hE : finrank ℝ E = 3)
    (v : Basis κ ℝ E) :
    ∃ C : ℝ≥0, ∀ (K : Set E), IsCompact K → ∀ w : E → ℝ, MemLp w 2 μ → (∀ x ∉ K, w x = 0) →
      ∀ g : κ → E → ℝ, (∀ j, MemLp (g j) 2 μ) →
      (∀ j, ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ x, fderiv ℝ ψ x (v j) * w x ∂μ = -∫ x, ψ x * g j x ∂μ) →
      MemLp w 6 μ ∧ eLpNorm w 6 μ ≤ C * ∑ j, eLpNorm (g j) 2 μ := by
  obtain ⟨C₁, hC₁, hop⟩ := v.exists_opNorm_le (F := ℝ)
  set C₂ : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ μ (2 : ℝ≥0)
  refine ⟨C₂ * C₁.toNNReal, fun K hK w hw hw0 g hg h => ?_⟩
  obtain ⟨u, hu, hu2, hdu⟩ := exists_seq_contDiff_tendsto (fun j => v j) hw hw0 hg h
  obtain ⟨φ, hφ, hφt⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (fun n => (hu n).1.continuous.aestronglyMeasurable) hw.1 hu2).exists_seq_tendsto_ae
  have hus : ∀ n, HasCompactSupport (u n) := fun n =>
    HasCompactSupport.intro hK.cthickening (hu n).2
  have hd : ∀ n j, Continuous fun x => fderiv ℝ (u n) x (v j) := fun n j =>
    ((hu n).1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hbound : ∀ n, eLpNorm (u n) 6 μ ≤ (C₂ * C₁.toNNReal : ℝ≥0) *
      ∑ j, eLpNorm (fun x => fderiv ℝ (u n) x (v j)) 2 μ := by
    intro n
    have h6 := eLpNorm_le_eLpNorm_fderiv_of_eq (F := ℝ) μ (p := 2) (p' := 6)
      ((hu n).1.of_le (by simp)) (hus n) one_le_two (by omega)
      (by rw [hE]; norm_num)
    have hS : eLpNorm (fderiv ℝ (u n)) 2 μ ≤ (C₁.toNNReal : ℝ≥0∞) *
        ∑ j, eLpNorm (fun x => fderiv ℝ (u n) x (v j)) 2 μ := by
      calc eLpNorm (fderiv ℝ (u n)) 2 μ
          ≤ ENNReal.ofReal C₁ * eLpNorm (fun x => ∑ j, ‖fderiv ℝ (u n) x (v j)‖) 2 μ := by
            refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2
            rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _)]
            exact hop (Finset.sum_nonneg fun j _ => norm_nonneg _) fun j =>
              Finset.single_le_sum (f := fun j => ‖fderiv ℝ (u n) x (v j)‖)
                (fun j _ => norm_nonneg _) (Finset.mem_univ j)
        _ ≤ _ := by
            refine mul_le_mul' le_rfl ?_
            calc eLpNorm (fun x => ∑ j, ‖fderiv ℝ (u n) x (v j)‖) 2 μ
                = eLpNorm (∑ j, fun x => ‖fderiv ℝ (u n) x (v j)‖) 2 μ := by
                  congr 1; funext x; simp
              _ ≤ ∑ j, eLpNorm (fun x => ‖fderiv ℝ (u n) x (v j)‖) 2 μ :=
                  eLpNorm_sum_le (fun j _ => (hd n j).norm.aestronglyMeasurable) (by norm_num)
              _ = _ := by simp only [eLpNorm_norm]
    calc eLpNorm (u n) 6 μ ≤ C₂ * eLpNorm (fderiv ℝ (u n)) 2 μ := by simpa [C₂] using h6
      _ ≤ _ := by rw [ENNReal.coe_mul, mul_assoc]; exact mul_le_mul' le_rfl hS
  have hlim : Tendsto (fun n => ((C₂ * C₁.toNNReal : ℝ≥0) : ℝ≥0∞) *
      ∑ j, (eLpNorm ((fun x => fderiv ℝ (u n) x (v j)) - g j) 2 μ + eLpNorm (g j) 2 μ)) atTop
      (𝓝 (((C₂ * C₁.toNNReal : ℝ≥0) : ℝ≥0∞) * ∑ j, eLpNorm (g j) 2 μ)) := by
    refine ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun j _ => ?_)
      (Or.inr ENNReal.coe_ne_top)
    simpa using (hdu j).add (tendsto_const_nhds (x := eLpNorm (g j) 2 μ))
  have htri : ∀ n j, eLpNorm (fun x => fderiv ℝ (u n) x (v j)) 2 μ ≤
      eLpNorm ((fun x => fderiv ℝ (u n) x (v j)) - g j) 2 μ + eLpNorm (g j) 2 μ := fun n j => by
    refine le_of_eq_of_le ?_
      (eLpNorm_add_le ((hd n j).aestronglyMeasurable.sub (hg j).1) (hg j).1 one_le_two)
    rw [sub_add_cancel]
  have hle : eLpNorm w 6 μ ≤ ((C₂ * C₁.toNNReal : ℝ≥0) : ℝ≥0∞) * ∑ j, eLpNorm (g j) 2 μ := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun n => (hu (φ n)).1.continuous.aestronglyMeasurable) w hφt).trans ?_
    refine (liminf_le_liminf (Eventually.of_forall fun n => (hbound (φ n)).trans
      (mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => htri (φ n) j)))).trans ?_
    exact ((hlim.comp hφ.tendsto_atTop).liminf_eq).le
  refine ⟨⟨hw.1, hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_)⟩, hle⟩
  exact ENNReal.sum_lt_top.2 fun j _ => (hg j).eLpNorm_lt_top

end Manifold.SobolevEmbedding
