/-
Functions that are bounded in the mean have weakly convergent subsequences.
-/
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Weakly convergent subsequences

Functions on a compact set whose integrals are bounded are bounded linear functionals on the
continuous functions, so a subsequence converges weakly. The limit is a measure with values in the
same vector space: a function times a positive measure.

* `MeasureTheory.exists_subseq_tendsto_setIntegral`
-/

open CompactlySupported Filter MeasureTheory Set Topology

namespace MeasureTheory

variable {X E : Type*} [TopologicalSpace X] [SecondCountableTopology X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Functions that are bounded in the mean on a compact space have a subsequence whose integrals
against continuous functions converge. -/
theorem exists_subseq_tendsto_integral [CompactSpace X] {μ : Measure X} {t : ℕ → X → E}
    (ht : ∀ n, Integrable (t n) μ) {K : ℝ} (hK : ∀ n, ∫ x, ‖t n x‖ ∂μ ≤ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ F : C(X, E →L[ℝ] ℝ),
      ∃ l, Tendsto (fun n => ∫ x, F x (t (φ n) x) ∂μ) atTop (𝓝 l) := by
  have hint (n : ℕ) (F : C(X, E →L[ℝ] ℝ)) : Integrable (fun x => F x (t n x)) μ := by
    refine ((ht n).norm.const_mul ‖F‖).mono' ?_ (.of_forall fun x =>
      (F x).le_of_opNorm_le (F.norm_coe_le_norm x) _)
    exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (F.continuous.aestronglyMeasurable.prodMk (ht n).aestronglyMeasurable)
  have hbound (n : ℕ) (F : C(X, E →L[ℝ] ℝ)) : ‖∫ x, F x (t n x) ∂μ‖ ≤ K * ‖F‖ := by
    refine (norm_integral_le_of_norm_le ((ht n).norm.const_mul ‖F‖) (.of_forall fun x =>
      (F x).le_of_opNorm_le (F.norm_coe_le_norm x) _)).trans ?_
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK n) (norm_nonneg F)
  let ℓ (n : ℕ) : StrongDual ℝ C(X, E →L[ℝ] ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun F : C(X, E →L[ℝ] ℝ) => ∫ x, F x (t n x) ∂μ
        map_add' := fun F G => integral_add (hint n F) (hint n G)
        map_smul' := fun c F => integral_const_mul c _ } K (hbound n)
  have hK₀ : 0 ≤ K := (integral_nonneg fun _ => norm_nonneg _).trans (hK 0)
  obtain ⟨L, -, φ, hφ, hL⟩ := WeakDual.isSeqCompact_closedBall ℝ C(X, E →L[ℝ] ℝ) 0 K
    (x := fun n => StrongDual.toWeakDual (ℓ n)) fun n => mem_closedBall_zero_iff.2
      (LinearMap.mkContinuous_norm_le _ hK₀ (hbound n))
  exact ⟨φ, hφ, fun F => ⟨L F, ((WeakDual.eval_continuous (𝕜 := ℝ) F).tendsto L).comp hL⟩⟩

omit [SecondCountableTopology X] in
/-- Linear functionals on the continuous functions that are bounded in the mean have densities. -/
theorem exists_integral_mul_eq [CompactSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    [ν.WeaklyRegular] {L : C(X, ℝ) →ₗ[ℝ] ℝ} {C : ℝ} (hL : ∀ f, |L f| ≤ C * ∫ x, |f x| ∂ν) :
    ∃ h : X → ℝ, StronglyMeasurable h ∧ Integrable h ν ∧ ∀ f, L f = ∫ x, f x * h x ∂ν := by
  let e : C(X, ℝ) →ₗ[ℝ] Lp ℝ 2 ν := (ContinuousMap.toLp 2 ν ℝ).toLinearMap
  have he (f : C(X, ℝ)) : (e f : X → ℝ) =ᵐ[ν] f := ContinuousMap.coeFn_toLp ν f
  have hbound : ∃ B, ∀ f : C(X, ℝ), ‖L f‖ ≤ B * ‖e f‖ := by
    refine ⟨|C| * ‖e 1‖, fun f => (hL f).trans ?_⟩
    have h₁ : ∫ x, |f x| ∂ν = inner ℝ (e 1) (e |f|) := by
      refine Eq.trans ?_ (ContinuousMap.inner_toLp ν 1 |f|).symm
      simp
    have h₂ : ‖e |f|‖ ≤ ‖e f‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [he |f|, he f] with x h₃ h₄
      simp [h₃, h₄]
    rw [h₁, mul_assoc]
    refine mul_le_mul (le_abs_self C) ((real_inner_le_norm _ _).trans ?_) ?_ (abs_nonneg C)
    · exact mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)
    · rw [← h₁]
      exact integral_nonneg fun x => abs_nonneg _
  have hd : DenseRange e := ContinuousMap.toLp_denseRange ℝ ν ℝ ENNReal.ofNat_ne_top
  let G : Lp ℝ 2 ν := (InnerProductSpace.toDual ℝ (Lp ℝ 2 ν)).symm (L.extendOfNorm e)
  have hG (f : C(X, ℝ)) : L f = inner ℝ G (e f) := by
    rw [InnerProductSpace.toDual_symm_apply, LinearMap.extendOfNorm_eq hd hbound]
  refine ⟨G, Lp.stronglyMeasurable G, (Lp.memLp G).integrable one_le_two, fun f => ?_⟩
  rw [hG, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [he f] with x hx
  rw [hx]
  rfl

/-- Functions that are bounded in the mean on a compact space have a subsequence that converges
weakly to a measure with values in the same vector space. -/
theorem exists_subseq_tendsto_integral_density [CompactSpace X] {μ : Measure X} {t : ℕ → X → E}
    (ht : ∀ n, Integrable (t n) μ) {K : ℝ} (hK : ∀ n, ∫ x, ‖t n x‖ ∂μ ≤ K) :
    ∃ (φ : ℕ → ℕ) (ρ : Measure X) (ω : X → E), StrictMono φ ∧ IsFiniteMeasure ρ ∧
      StronglyMeasurable ω ∧ Integrable ω ρ ∧ ∀ F : C(X, E →L[ℝ] ℝ),
        Tendsto (fun n => ∫ x, F x (t (φ n) x) ∂μ) atTop (𝓝 (∫ x, F x (ω x) ∂ρ)) := by
  have hn (n : ℕ) (x : X) : ‖(t n x, ‖t n x‖)‖ = ‖t n x‖ := by simp [Prod.norm_def]
  have ht' (n : ℕ) : Integrable (fun x => (t n x, ‖t n x‖)) μ := (ht n).prodMk (ht n).norm
  obtain ⟨φ, hφ, hF⟩ := exists_subseq_tendsto_integral ht' (K := K) (by simpa only [hn] using hK)
  have hint (c : E × ℝ →L[ℝ] ℝ) (f : C(X, ℝ)) (n : ℕ) :
      Integrable (fun x => f x * c (t (φ n) x, ‖t (φ n) x‖)) μ :=
    (c.integrable_comp (ht' (φ n))).bdd_mul f.continuous.aestronglyMeasurable
      (.of_forall f.norm_coe_le_norm)
  have hℓ (c : E × ℝ →L[ℝ] ℝ) : ∃ ℓ : C(X, ℝ) →ₗ[ℝ] ℝ, ∀ f,
      Tendsto (fun n => ∫ x, f x * c (t (φ n) x, ‖t (φ n) x‖) ∂μ) atTop (𝓝 (ℓ f)) := by
    have h₁ (f : C(X, ℝ)) := hF ⟨fun x => f x • c, by fun_prop⟩
    choose ℓ hℓ using h₁
    refine ⟨⟨⟨ℓ, fun f g => ?_⟩, fun a f => ?_⟩, hℓ⟩
    · refine tendsto_nhds_unique (hℓ (f + g)) (((hℓ f).add (hℓ g)).congr fun n => ?_)
      refine (integral_add (hint c f n) (hint c g n)).symm.trans (integral_congr_ae ?_)
      exact .of_forall fun x => (add_mul _ _ _).symm
    · refine tendsto_nhds_unique (hℓ (a • f)) (((hℓ f).const_mul a).congr fun n => ?_)
      refine (integral_const_mul a _).symm.trans (integral_congr_ae ?_)
      exact .of_forall fun x => (mul_assoc _ _ _).symm
  choose ℓ hℓ using hℓ
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun f => ℓ (.snd ℝ E ℝ) f.toContinuousMap
      map_add' := fun f g => map_add _ f.toContinuousMap g.toContinuousMap
      map_smul' := fun a f => map_smul _ a f.toContinuousMap } fun f hf =>
        ge_of_tendsto' (hℓ _ _) fun n => integral_nonneg fun x =>
          mul_nonneg (hf x) (show 0 ≤ ‖t (φ n) x‖ from norm_nonneg _)
  set ρ := RealRMK.rieszMeasure Λ
  have : IsFiniteMeasure ρ := ⟨isCompact_univ.measure_lt_top⟩
  have hρ (f : C(X, ℝ)) : ∫ x, f x ∂ρ = ℓ (.snd ℝ E ℝ) f :=
    RealRMK.integral_rieszMeasure Λ ⟨f, .of_compactSpace _⟩
  have hb (c : E →L[ℝ] ℝ) (f : C(X, ℝ)) :
      |ℓ (c.comp (.fst ℝ E ℝ)) f| ≤ ‖c‖ * ∫ x, |f x| ∂ρ := by
    have h₁ := (hℓ (.snd ℝ E ℝ) |f|).const_mul ‖c‖
    rw [← hρ] at h₁
    refine le_of_tendsto_of_tendsto' (hℓ _ f).abs h₁ fun n => ?_
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hint (.snd ℝ E ℝ) |f| n).const_mul ‖c‖)
      (.of_forall fun x => ?_)
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (c.le_opNorm _) (norm_nonneg (f x))
  let b := Module.finBasis ℝ E
  choose h hh hhi hh' using fun i => exists_integral_mul_eq (hb (b.coord i).toContinuousLinearMap)
  have hω : StronglyMeasurable fun x => ∑ i, h i x • b i :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ => (hh i).smul_const (b i)
  refine ⟨φ, ρ, fun x => ∑ i, h i x • b i, hφ, this, hω, integrable_finsetSum _ fun i _ =>
    (hhi i).smul_const (b i), fun F => ?_⟩
  let g (i) : C(X, ℝ) := ⟨fun x => F x (b i), by fun_prop⟩
  have h₁ : ∫ x, F x (∑ i, h i x • b i) ∂ρ = ∑ i, ∫ x, g i x * h i x ∂ρ := by
    rw [← integral_finsetSum _ fun i _ => (hhi i).bdd_mul (g i).continuous.aestronglyMeasurable
      (.of_forall (g i).norm_coe_le_norm)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [g, mul_comm]
  have h₂ (n : ℕ) : ∫ x, F x (t (φ n) x) ∂μ =
      ∑ i, ∫ x, g i x * (b.coord i).toContinuousLinearMap (t (φ n) x) ∂μ := by
    have h₃ (i) : Integrable (fun x => g i x * (b.coord i).toContinuousLinearMap (t (φ n) x)) μ :=
      hint ((b.coord i).toContinuousLinearMap.comp (.fst ℝ E ℝ)) (g i) n
    rw [← integral_finsetSum _ fun i _ => h₃ i]
    refine integral_congr_ae (.of_forall fun x => ?_)
    refine (congrArg (F x) (b.sum_repr (t (φ n) x)).symm).trans ((map_sum _ _ _).trans ?_)
    exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (mul_comm _ _)
  simp only [h₁, h₂]
  refine tendsto_finsetSum _ fun i _ => ?_
  have h₃ := hℓ ((b.coord i).toContinuousLinearMap.comp (.fst ℝ E ℝ)) (g i)
  rwa [hh'] at h₃

/-- Functions that are bounded in the mean on a compact set have a subsequence that converges weakly
to a measure with values in the same vector space. -/
theorem exists_subseq_tendsto_setIntegral {μ : Measure X} {Q : Set X} (hQ : IsCompact Q)
    {t : ℕ → X → E} (ht : ∀ n, IntegrableOn (t n) Q μ) {K : ℝ}
    (hK : ∀ n, ∫ x in Q, ‖t n x‖ ∂μ ≤ K) :
    ∃ (φ : ℕ → ℕ) (ρ : Measure X) (ω : X → E), StrictMono φ ∧ IsFiniteMeasure ρ ∧
      StronglyMeasurable ω ∧ Integrable ω ρ ∧ ∀ F : X → E →L[ℝ] ℝ, Continuous F →
        Tendsto (fun n => ∫ x in Q, F x (t (φ n) x) ∂μ) atTop (𝓝 (∫ x, F x (ω x) ∂ρ)) := by
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ
  obtain ⟨φ, ρ, ω, hφ, hρ, hω, hωi, hF⟩ := exists_subseq_tendsto_integral_density
    (fun n => (integrableOn_iff_comap_subtypeVal hQ.measurableSet).1 (ht n)) (K := K) fun n => by
      simpa only [Function.comp_apply,
        integral_subtype_comap hQ.measurableSet fun x => ‖t n x‖] using hK n
  have hQm := MeasurableEmbedding.subtype_coe hQ.measurableSet
  set ω' : X → E := Function.extend Subtype.val ω 0
  have hωe (x : Q) : ω' x = ω x := Subtype.val_injective.extend_apply _ _ _
  refine ⟨φ, ρ.map Subtype.val, ω', hφ, inferInstance,
    hQm.stronglyMeasurable_extend hω stronglyMeasurable_zero, ?_, fun F hF' => ?_⟩
  · rw [hQm.integrable_map_iff]
    exact hωi.congr (.of_forall fun x => (hωe x).symm)
  · rw [hQm.integral_map]
    simp only [hωe]
    refine (hF ⟨fun x => F x, by fun_prop⟩).congr fun n => ?_
    exact integral_subtype_comap hQ.measurableSet fun x => F x (t (φ n) x)

end MeasureTheory
