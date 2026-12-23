/-
The turn defects of smooth families of frames and fields, and pointwise families of operators.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Coefficients
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily
import Canon.Lemmas.SeibergWitten.TurnDefect.Turn

/-!
# Turn defects of families

For frames and fields which depend smoothly on a time, the turn defect depends continuously on the
time and the point.  Operators which act by a continuous field of linear maps on the values of a
fixed map to `Lp` depend continuously on the parameters of the field.

## Main results

* `SeibergWitten.continuous_turnDefect_family`: continuity of the defects.
* `SeibergWitten.continuous_of_coeFn_apply`: continuity of pointwise operators.
-/

open MeasureTheory Set Module Quaternion Manifold Manifold.SobolevEmbedding Filter
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

/-- **Pointwise operators depend continuously on the field.** -/
theorem continuous_of_coeFn_apply {Y M X F G : Type*} [TopologicalSpace Y] [TopologicalSpace M]
    [CompactSpace M] [MeasurableSpace M] {μ : Measure M} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (ι : X →L[ℝ] Lp F p μ) (D : Y → X →L[ℝ] Lp G p μ)
    {g : Y × M → F →L[ℝ] G} (hg : Continuous g)
    (hD : ∀ y a, D y a =ᵐ[μ] fun x => g (y, x) (ι a x)) : Continuous D := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / 2 / (‖ι‖ + 1)
  have hδ : 0 < δ := by positivity
  have hδε : δ * ‖ι‖ ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (half_pos hε).le
  have hnear : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ (univ : Set M), ‖g (y, x) - g (y₀, x)‖ < δ := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have hn : Continuous fun q : Y × M => ‖g q - g (y₀, q.2)‖ :=
      (continuous_norm (E := F →L[ℝ] G)).comp
        (hg.sub (hg.comp (continuous_const.prodMk continuous_snd)))
    refine (hn.tendsto (y₀, x)).eventually_lt_const ?_
    rw [sub_self]
    exact (norm_zero (E := F →L[ℝ] G)).trans_lt hδ
  filter_upwards [hnear] with y hy
  rw [dist_zero_right, norm_norm]
  refine ((D y - D y₀).opNorm_le_bound (half_pos hε).le fun a => ?_).trans_lt (half_lt_self hε)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hδε (norm_nonneg a))
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ι.le_opNorm a) hδ.le)
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (D y a) (D y₀ a), hD y a, hD y₀ a] with x h1 h2 h3
  rw [sub_apply, h1, Pi.sub_apply, h2, h3, ← sub_apply]
  exact (g (y, x) - g (y₀, x)).le_of_opNorm_le (hy x trivial).le _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : ℝ → Fin 3 → (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ) (he' : ∀ t, IsLocalFrameOn I E ∞ (e' t) univ)

include he in
/-- The parts of order zero of a smooth family of frames form a continuous family. -/
theorem continuous_formBase_family
    (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (e' p.1) p.2 i j) :
    Continuous fun p : ℝ × M => formBase (he' p.1) p.2 := by
  refine continuous_toContinuousLinearMap fun v => ?_
  have hc := fun i j k => (contMDiff_structureFunction_family he he' hA i j k).continuous
  simp only [formBase_apply, frameDivergence]
  fun_prop

include he in
/-- **The defects of smooth families of frames and fields depend continuously on the time and the
point.** -/
theorem continuous_turnDefect_family
    (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (e' p.1) p.2 i j) {Q : ℝ → M → Fin 3 → ℝ}
    (hQ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × M => Q p.1 p.2) :
    Continuous fun p : ℝ × M => turnDefect (he' p.1) (Q p.1) p.2 := by
  have hB := continuous_formBase_family he he' hA
  have hK : Continuous fun p : ℝ × M => formTurn (Q p.1 p.2) :=
    formTurn.continuous.comp hQ.continuous
  have hK' : ∀ i, Continuous fun p : ℝ × M => formTurn (frameDeriv (e' p.1) i (Q p.1) p.2) :=
    fun i => formTurn.continuous.comp (contMDiff_frameDeriv_family' he hA i hQ).continuous
  show Continuous fun p : ℝ × M => (-(1 / 2) : ℝ) •
    (formTurn (Q p.1 p.2) ∘L (∑ i, (tripleClifford i).toContinuousLinearMap ∘L
        formTurn (frameDeriv (e' p.1) i (Q p.1) p.2)) +
      formTurn (Q p.1 p.2) ∘L formBase (he' p.1) p.2 ∘L formTurn (Q p.1 p.2) +
      formBase (he' p.1) p.2)
  exact (((hK.clm_comp (continuous_finsetSum _ fun i _ =>
    continuous_const.clm_comp (hK' i))).add (hK.clm_comp (hB.clm_comp hK))).add hB).const_smul
      (-(1 / 2) : ℝ)

end SeibergWitten

end
