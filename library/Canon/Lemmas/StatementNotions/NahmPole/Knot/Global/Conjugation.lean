/-
The weighted iterated-edge spaces as edge spaces, by the exponential of a logarithmic weight.
-/
import Canon.Gauge.NahmPole.Knot.WeightedSpaces
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.Gauge.NahmPole.Operator
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.LogWeight
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Conjugation by a logarithmic weight

For `f` standing for `(μ - ν) log ρ` multiplication by `exp (-f)` is an equivalence of the
iterated-edge spaces of weights `(μ, ν)` with the edge spaces of weight `ν`, as `ρ^(μ-ν) exp (-f)`
is bounded both ways and so is `y df`.  It carries the linearisation to `exp (-f) L exp f`, so
the Fredholm property of the latter is that of the linearisation.

## Main results

* `KapustinWitten.Atlas.IsWeightedForm.exp_smul`: weighted jets times an exponential.
* `KapustinWitten.exists_equiv_iteratedSobolev`, `KapustinWitten.exists_equiv_iteratedLebesgue`:
  the equivalences.
* `KapustinWitten.exists_iterated_of_shifted`: the Fredholm property passes.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff Bundle ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}

/-- The shift of a pair of jets as a combination of fixed maps. -/
def shiftPair (θ : Fin 4 → ℝ) : OneJet 𝔸 × OneJet 𝔸 →L[ℝ] OneJet 𝔸 × OneJet 𝔸 :=
  ContinuousLinearMap.id ℝ _ + ∑ μ, θ μ •
    ((0 : OneJet 𝔸 →L[ℝ] Fin 4 → 𝔸).prod ((ContinuousLinearMap.single ℝ
      (fun _ : Fin 4 => Fin 4 → 𝔸) μ).comp (ContinuousLinearMap.fst ℝ _ _))).prodMap
    ((0 : OneJet 𝔸 →L[ℝ] Fin 4 → 𝔸).prod ((ContinuousLinearMap.single ℝ
      (fun _ : Fin 4 => Fin 4 → 𝔸) μ).comp (ContinuousLinearMap.fst ℝ _ _)))

theorem shiftPair_apply (θ : Fin 4 → ℝ) (p : OneJet 𝔸 × OneJet 𝔸) :
    shiftPair θ p = (shiftJet θ p.1, shiftJet θ p.2) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    (funext μ; simp [shiftPair, shiftJet, Prod.fst_sum, Prod.snd_sum, Pi.single_apply, ← Pi.add_def,
      funext_iff])

omit [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] in
theorem chartGrad_neg (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (f : W → ℝ)
    (z : Coord) : chartGrad φ (fun x => -f x) z = fun μ => -chartGrad φ f z μ := by
  funext μ
  simp [chartGrad, Function.comp_def, fderiv_fun_neg]

omit [IsManifold (𝓡∂ 4) ∞ W] in
theorem IsInteriorSmooth.neg {f : W → ℝ} (hf : IsInteriorSmooth f) :
    IsInteriorSmooth fun x => -f x := fun φ hφ => (hf φ hφ).neg

namespace Atlas

variable {𝒰 : Atlas P o} {lam : ℝ}

/-- With integrable pairings the values times a test function are integrable. -/
theorem IsPairable.integrableOn_smul {j : Fin 𝒰.size → Coord → OneJet 𝔸}
    (h : 𝒰.IsPairable lam j) (c : Fin 𝒰.size) {η : Coord → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ 𝒰.region c) (l : Fin 4) :
    IntegrableOn (fun z => η z • (unweight lam (z 3) (j c z)).1 l) (𝒰.region c) := by
  set η₂ : Coord → ℝ := fun z => z 0 * η z
  have hη₂ : ContDiff ℝ ∞ η₂ := (contDiff_apply ℝ ℝ (0 : Fin 4)).mul hη
  obtain ⟨p, -⟩ := h c η₂ hη₂ hηc.mul_left ((tsupport_mul_subset_right).trans hηs) 0 l
  obtain ⟨q, -⟩ := h c η hη hηc hηs 0 l
  obtain ⟨M, hM⟩ := hηc.isCompact.exists_bound_of_continuousOn
    (continuous_apply (A := fun _ : Fin 4 => ℝ) 0).continuousOn
  have hq : IntegrableOn (fun z => z 0 • fderiv ℝ η z (Pi.single 0 1) •
      (unweight lam (z 3) (j c z)).1 l) (𝒰.region c) := by
    refine (q.norm.const_mul M).mono'
      ((continuous_apply (A := fun _ : Fin 4 => ℝ) 0).aestronglyMeasurable.smul
        q.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport η
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg _)
    · simp [fderiv_of_notMem_tsupport ℝ hz]
  refine (p.sub hq).congr (Eventually.of_forall fun z => ?_)
  have hd : fderiv ℝ η₂ z (Pi.single 0 1) = z 0 * fderiv ℝ η z (Pi.single 0 1) + η z := by
    rw [show fderiv ℝ η₂ z = _ from
      ((hasFDerivAt_apply (0 : Fin 4) z).mul (hη.differentiable (by simp) z).hasFDerivAt).fderiv]
    simp
  simp only [Pi.sub_apply, hd, add_smul, mul_smul]
  abel

/-- Weighted values times a function of the manifold are weighted values. -/
theorem IsWeightedValue.fun_smul {v : Fin 𝒰.size → Coord → Target 𝔸}
    (h : 𝒰.IsWeightedValue lam v) (η : W → ℝ) :
    𝒰.IsWeightedValue lam fun c z => η (param (𝒰.chart c) z) • v c z := by
  refine ⟨fun c => (h.1 c).mono fun z hz => (equationValues G).smul_mem _ hz, fun c d => ?_⟩
  filter_upwards [h.2 c d, ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzc hd
  obtain ⟨a, b, b'⟩ := hz hd
  rw [𝒰.param_change (show z ∈ 𝒰.overlap c d from ⟨hzc, hd⟩)]
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, carry_smul,
    smul_comm _ (η (param (𝒰.chart c) z)), ← Finset.smul_sum, a, b, b', implies_true, and_self]

/-- **Weighted jets times the exponential of a function smooth on the interior.** -/
theorem IsWeightedForm.exp_smul {j : Fin 𝒰.size → Coord → OneJet 𝔸}
    (h : 𝒰.IsWeightedForm lam j) (hi : 𝒰.IsPairable lam j) {f : W → ℝ}
    (hf : IsInteriorSmooth f) :
    𝒰.IsWeightedForm lam (fun c z => Real.exp (f (param (𝒰.chart c) z)) •
        shiftJet (fun μ => z 3 * chartGrad (𝒰.chart c) f z μ) (j c z)) ∧
      𝒰.IsPairable lam fun c z => Real.exp (f (param (𝒰.chart c) z)) •
        shiftJet (fun μ => z 3 * chartGrad (𝒰.chart c) f z μ) (j c z) := by
  set j' : Fin 𝒰.size → Coord → OneJet 𝔸 := fun c z => Real.exp (f (param (𝒰.chart c) z)) •
    shiftJet (fun μ => z 3 * chartGrad (𝒰.chart c) f z μ) (j c z)
  have hR : ∀ c, 𝒰.region c ⊆ domain (𝒰.chart c) ∩ {z | 0 < z 3} := fun c z hz => ⟨hz.1.1, hz.2⟩
  have key : ∀ c, ∀ χ : Coord → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ 𝒰.region c → ∀ μ l,
      (IntegrableOn (fun z => fderiv ℝ χ z (Pi.single μ 1) • (unweight lam (z 3) (j' c z)).1 l)
          (𝒰.region c) ∧
        IntegrableOn (fun z => χ z • (unweight lam (z 3) (j' c z)).2 μ l) (𝒰.region c)) ∧
      ∫ z in 𝒰.region c, fderiv ℝ χ z (Pi.single μ 1) • (unweight lam (z 3) (j' c z)).1 l =
        -∫ z in 𝒰.region c, χ z • (unweight lam (z 3) (j' c z)).2 μ l := by
    intro c χ h1 h2 h3 μ l
    have hO := 𝒰.isOpen_region c
    set p : Coord → ℝ := fun z => Real.exp (f (param (𝒰.chart c) z))
    set θ : Coord → ℝ := fun z => chartGrad (𝒰.chart c) f z μ
    have hfc : ContDiffOn ℝ ∞ (f ∘ param (𝒰.chart c)) (𝒰.region c) :=
      (hf _ (𝒰.isOrientedChart c).1).mono (hR c)
    have hpc : ContDiffOn ℝ ∞ p (𝒰.region c) := hfc.exp
    have hθc : ContDiffOn ℝ ∞ θ (𝒰.region c) :=
      (hf.contDiffOn_chartGrad (𝒰.isOrientedChart c).1 μ).mono (hR c)
    set χ' : Coord → ℝ := fun z => χ z • p z
    set η : Coord → ℝ := fun z => χ z • (p z * θ z)
    have hχ' : ContDiff ℝ ∞ χ' := DiracSystem.contDiff_smul_of_contDiffOn hO h1 h3 hpc
    have hη : ContDiff ℝ ∞ η := DiracSystem.contDiff_smul_of_contDiffOn hO h1 h3 (hpc.mul hθc)
    have hsχ' : tsupport χ' ⊆ 𝒰.region c := (tsupport_smul_subset_left _ _).trans h3
    have hsη : tsupport η ⊆ 𝒰.region c := (tsupport_smul_subset_left _ _).trans h3
    obtain ⟨p₀, p₁⟩ := hi c χ' hχ' h2.smul_right hsχ' μ l
    have q := hi.integrableOn_smul c hη h2.smul_right hsη l
    have e₀ : ∀ z ∈ 𝒰.region c,
        fderiv ℝ χ z (Pi.single μ 1) • (unweight lam (z 3) (j' c z)).1 l =
          fderiv ℝ χ' z (Pi.single μ 1) • (unweight lam (z 3) (j c z)).1 l -
            η z • (unweight lam (z 3) (j c z)).1 l := by
      intro z hz
      have hd : HasFDerivAt (f ∘ param (𝒰.chart c)) _ z :=
        ((hfc.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      have hχd : fderiv ℝ χ' z (Pi.single μ 1) =
          fderiv ℝ χ z (Pi.single μ 1) * p z + η z := by
        rw [show fderiv ℝ χ' z = _ from
          ((h1.differentiable (by simp) z).hasFDerivAt.mul hd.exp).fderiv]
        simp [η, θ, p, chartGrad]
        ring
      simp only [j']
      rw [unweight_smul, unweight_shiftJet lam hz.2]
      simp only [shiftJet, Prod.smul_fst, Pi.smul_apply, hχd, smul_smul, ← sub_smul,
        add_sub_cancel_right, p]
    have e₁ : ∀ z ∈ 𝒰.region c, χ z • (unweight lam (z 3) (j' c z)).2 μ l =
        χ' z • (unweight lam (z 3) (j c z)).2 μ l + η z • (unweight lam (z 3) (j c z)).1 l := by
      intro z hz
      simp only [j']
      rw [unweight_smul, unweight_shiftJet lam hz.2]
      simp only [shiftJet, Prod.smul_snd, Pi.smul_apply, smul_add, smul_smul, χ', η, θ, p,
        smul_eq_mul]
    have m := hO.measurableSet
    refine ⟨⟨(p₀.sub q).congr ((ae_restrict_iff' m).2 (Eventually.of_forall fun z hz =>
      (e₀ z hz).symm)), (p₁.add q).congr ((ae_restrict_iff' m).2 (Eventually.of_forall fun z hz =>
      (e₁ z hz).symm))⟩, ?_⟩
    rw [setIntegral_congr_fun m e₀, setIntegral_congr_fun m e₁, integral_sub p₀ q,
      integral_add p₁ q, h.2.1 c χ' hχ' h2.smul_right hsχ' μ l, neg_add, sub_eq_add_neg]
  refine ⟨⟨fun c => ?_, fun c χ h1 h2 h3 μ l => (key c χ h1 h2 h3 μ l).2, fun c d => ?_⟩,
    fun c χ h1 h2 h3 μ l => (key c χ h1 h2 h3 μ l).1⟩
  · exact (h.1 c).mono fun z hz => ⟨fun l => Submodule.smul_mem _ _ (hz.1 l),
      fun μ l => Submodule.smul_mem _ _ (add_mem (hz.2 μ l) (Submodule.smul_mem _ _ (hz.1 l)))⟩
  · filter_upwards [h.2.2 c d, ae_restrict_mem (𝒰.isOpen_region c).measurableSet]
      with z hz hzc hd μ
    simp only [j', 𝒰.param_change (show z ∈ 𝒰.overlap c d from ⟨hzc, hd⟩), shiftJet,
      Prod.smul_fst, Pi.smul_apply]
    rw [smul_comm, hz hd μ]
    simp only [Finset.smul_sum, carry_smul, smul_smul]
    exact Finset.sum_congr rfl fun x _ => by ring_nf

end Atlas

/-- Continuity on a measurable set of coordinates gives measurability there. -/
theorem aestronglyMeasurable_restrict_coord {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] {R : Set Coord} {g : Coord → X}
    (hg : ContinuousOn g R) (hR : MeasurableSet R) :
    AEStronglyMeasurable g (volume.restrict R) :=
  hg.aestronglyMeasurable hR

/-- Bounded measurable fields of maps, inverse to each other and respecting two spaces of families
of square integrable classes, give an equivalence of these spaces. -/
theorem exists_equiv_of_field {ι : Type*} {μ : ι → Measure Coord} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Submodule ℝ ((c : ι) → Lp V 2 (μ c))) (q : Submodule ℝ ((c : ι) → Lp E 2 (μ c)))
    {Λ : ι → Coord → V →L[ℝ] E} {Λ' : ι → Coord → E →L[ℝ] V}
    (hΛ : ∀ c, AEStronglyMeasurable (Λ c) (μ c)) (hΛ' : ∀ c, AEStronglyMeasurable (Λ' c) (μ c))
    (hC : ∀ c, ∃ C, ∀ᵐ z ∂μ c, ‖Λ c z‖ ≤ C) (hC' : ∀ c, ∃ C, ∀ᵐ z ∂μ c, ‖Λ' c z‖ ≤ C)
    (hinv : ∀ c, ∀ᵐ z ∂μ c, (∀ v, Λ' c z (Λ c z v) = v) ∧ ∀ w, Λ c z (Λ' c z w) = w)
    (hp : ∀ F ∈ p, ∀ U : (c : ι) → Lp E 2 (μ c),
      (∀ c, U c =ᵐ[μ c] fun z => Λ c z (F c z)) → U ∈ q)
    (hq : ∀ U ∈ q, ∀ F : (c : ι) → Lp V 2 (μ c),
      (∀ c, F c =ᵐ[μ c] fun z => Λ' c z (U c z)) → F ∈ p) :
    ∃ e : p ≃L[ℝ] q, ∀ F c, (e F).1 c =ᵐ[μ c] fun z => Λ c z (F.1 c z) := by
  choose C hC using hC
  choose C' hC' using hC'
  choose T hT using fun c => exists_clm_Lp_of_bound (hΛ c) (hC c)
  choose T' hT' using fun c => exists_clm_Lp_of_bound (hΛ' c) (hC' c)
  set S := ContinuousLinearMap.pi fun c => (T c).comp (ContinuousLinearMap.proj (R := ℝ) c)
  set S' := ContinuousLinearMap.pi fun c => (T' c).comp (ContinuousLinearMap.proj (R := ℝ) c)
  have hS : ∀ F c, S F c =ᵐ[μ c] fun z => Λ c z (F c z) := fun F c => hT c (F c)
  have hS' : ∀ F c, S' F c =ᵐ[μ c] fun z => Λ' c z (F c z) := fun F c => hT' c (F c)
  have h₁ : ∀ F : p, S F.1 ∈ q := fun F => hp _ F.2 _ (hS F.1)
  have h₂ : ∀ U : q, S' U.1 ∈ p := fun U => hq _ U.2 _ (hS' U.1)
  have l : ∀ F : p, S' (S F.1) = F.1 := fun F => funext fun c => Lp.ext <| by
    filter_upwards [hS' (S F.1) c, hS F.1 c, hinv c] with z h h' hz
    rw [h, h', hz.1]
  have r : ∀ U : q, S (S' U.1) = U.1 := fun U => funext fun c => Lp.ext <| by
    filter_upwards [hS (S' U.1) c, hS' U.1 c, hinv c] with z h h' hz
    rw [h, h', hz.2]
  exact ⟨ContinuousLinearEquiv.equivOfInverse ((S.comp p.subtypeL).codRestrict q h₁)
    ((S'.comp q.subtypeL).codRestrict p h₂) (fun F => Subtype.ext (l F))
    (fun U => Subtype.ext (r U)), fun F c => hS F.1 c⟩

variable {𝒰 : Atlas P o} {k : ℕ} {K : Fin k → Set W} {ρ f : W → ℝ}
  {mu nu : ℝ}

/-- The factor `exp (-f) ρ^(μ-ν)` is bounded both ways over a region, and so is `y df`. -/
theorem exists_bound_conjugation (hρ : IsKnotDistance K ρ) (hf : IsLogWeight ρ (mu - nu) f)
    (𝒰 : Atlas P o) (c : Fin 𝒰.size) :
    ∃ M, ∀ z ∈ 𝒰.region c,
      (0 < 𝒰.radialPower ρ (mu - nu) c z ∧
        Real.exp (-f (param (𝒰.chart c) z)) * 𝒰.radialPower ρ (mu - nu) c z ≤ M ∧
        (Real.exp (-f (param (𝒰.chart c) z)) * 𝒰.radialPower ρ (mu - nu) c z)⁻¹ ≤ M) ∧
      ∀ μ, |z 3 * chartGrad (𝒰.chart c) f z μ| ≤ M := by
  have hφ := (𝒰.isOrientedChart c).1
  set Q := coords (𝒰.chart c) '' closure (𝒰.core c)
  have hQ : IsCompact Q := (𝒰.isCompact_closure_core c).image_of_continuousOn
    ((contMDiffOn_coords hφ).continuousOn.mono (𝒰.closure_core_subset c))
  have hQd : Q ∩ {z | 0 ≤ z 3} ⊆ domain (𝒰.chart c) := inter_subset_left.trans
    (image_subset_iff.2 fun x hx => coords_mem_domain (𝒰.closure_core_subset c hx))
  obtain ⟨B, hB⟩ := hf.exists_bound _ hφ Q hQ hQd
  obtain ⟨C, hC⟩ := hf.exists_sub_log
  refine ⟨max B (Real.exp C), fun z hz => ?_⟩
  have hr := hρ.pos_of_mem_domain hφ hz.1.1 hz.2
  have he : Real.exp (-f (param (𝒰.chart c) z)) * 𝒰.radialPower ρ (mu - nu) c z =
      Real.exp (-(f (param (𝒰.chart c) z) -
        (mu - nu) * Real.log (ρ (param (𝒰.chart c) z)))) := by
    rw [Atlas.radialPower, Real.rpow_def_of_pos hr, ← Real.exp_add]
    ring_nf
  have hb := abs_le.1 (hC _ hφ z hz.1.1 hz.2)
  refine ⟨⟨Real.rpow_pos_of_pos hr _, ?_, ?_⟩, fun μ => ?_⟩
  · rw [he]
    exact (Real.exp_le_exp.2 (by linarith [hb.1])).trans (le_max_right _ _)
  · rw [he, ← Real.exp_neg, neg_neg]
    exact (Real.exp_le_exp.2 hb.2).trans (le_max_right _ _)
  · rw [abs_mul, abs_of_pos (show (0 : ℝ) < z 3 from hz.2)]
    exact (hB z ⟨param (𝒰.chart c) z, subset_closure hz.1.2, coords_param hz.1.1⟩ hz.2 μ).trans
      (le_max_left _ _)

/-- The factor `exp (-f) ρ^(μ-ν)` is continuous and nonzero on a region, and it, its inverse and
`y df` are bounded there. -/
theorem exists_factor_conjugation (hρ : IsKnotDistance K ρ) (hf : IsLogWeight ρ (mu - nu) f)
    (𝒰 : Atlas P o) (c : Fin 𝒰.size) :
    ∃ M, (ContinuousOn (fun z => Real.exp (-f (param (𝒰.chart c) z)) *
        𝒰.radialPower ρ (mu - nu) c z) (𝒰.region c) ∧
      ∀ μ, ContinuousOn (fun z => z 3 * chartGrad (𝒰.chart c) f z μ) (𝒰.region c)) ∧
      ∀ z ∈ 𝒰.region c, ∃ s, s = Real.exp (-f (param (𝒰.chart c) z)) *
          𝒰.radialPower ρ (mu - nu) c z ∧ s ≠ 0 ∧ |s| ≤ M ∧ |s⁻¹| ≤ M ∧
          s⁻¹ * 𝒰.radialPower ρ (mu - nu) c z = Real.exp (f (param (𝒰.chart c) z)) ∧
          ∀ μ, |z 3 * chartGrad (𝒰.chart c) f z μ| ≤ M := by
  have hφ := (𝒰.isOrientedChart c).1
  have hR : 𝒰.region c ⊆ domain (𝒰.chart c) ∩ {z | 0 < z 3} := fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨M, hM⟩ := exists_bound_conjugation hρ hf 𝒰 c
  refine ⟨M, ⟨((Real.continuous_exp.comp_continuousOn
    (((hf.isInteriorSmooth _ hφ).continuousOn.mono hR).neg))).mul
    ((hρ.1.comp_continuousOn ((contMDiffOn_param hφ).continuousOn.mono fun z hz => hz.1.1))
      |>.rpow_const fun z hz => Or.inl (hρ.pos_of_mem_domain hφ hz.1.1 hz.2).ne'),
    fun μ => (continuous_apply (3 : Fin 4)).continuousOn.mul
      ((hf.isInteriorSmooth.contDiffOn_chartGrad hφ μ).continuousOn.mono hR)⟩,
    fun z hz => ⟨_, rfl, ?_⟩⟩
  obtain ⟨⟨hr, hs, hs'⟩, hθ⟩ := hM z hz
  have hs0 := mul_pos (Real.exp_pos (-f (param (𝒰.chart c) z))) hr
  refine ⟨hs0.ne', by rwa [abs_of_pos hs0], by rwa [abs_of_pos (inv_pos.2 hs0)], ?_, hθ⟩
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one, ← Real.exp_neg, neg_neg]

variable [CompleteSpace 𝔸]

/-- **The iterated-edge spaces are edge spaces**: multiplication by `exp (-f)`, on the recorded
classes by `exp (-f) ρ^(μ-ν)` and the shift by `-y df`. -/
theorem exists_equiv_iteratedSobolev (hρ : IsKnotDistance K ρ) (hf : IsLogWeight ρ (mu - nu) f)
    (𝒰 : Atlas P o) :
    ∃ e : IteratedEdgeSobolev 𝒰 hρ mu nu ≃L[ℝ] EdgeSobolev 𝒰 nu,
      ∀ F c, ∀ᵐ z ∂volume.restrict (𝒰.region c), (e F).rep c z =
        Real.exp (-f (param (𝒰.chart c) z)) •
          (shiftJet (fun μ => -(z 3 * chartGrad (𝒰.chart c) f z μ)) (F.rep c z).1,
            shiftJet (fun μ => -(z 3 * chartGrad (𝒰.chart c) f z μ)) (F.rep c z).2) := by
  choose M hc hM using exists_factor_conjugation hρ hf 𝒰
  set s := fun c z => Real.exp (-f (param (𝒰.chart c) z)) * 𝒰.radialPower ρ (mu - nu) c z with hs
  set θ := fun c z μ => z 3 * chartGrad (𝒰.chart c) f z μ with hθ
  have hM' : ∀ c, ∀ z ∈ 𝒰.region c, s c z ≠ 0 ∧ |s c z| ≤ M c ∧ |(s c z)⁻¹| ≤ M c ∧
      (s c z)⁻¹ * 𝒰.radialPower ρ (mu - nu) c z = Real.exp (f (param (𝒰.chart c) z)) ∧
      ∀ μ, |θ c z μ| ≤ M c := fun c z hz => by
    obtain ⟨_, rfl, h⟩ := hM c z hz
    exact h
  have m : ∀ c, MeasurableSet (𝒰.region c) := fun c => (𝒰.isOpen_region c).measurableSet
  have hmeas : ∀ (c) (p : Coord → ℝ) (sgn : ℝ), ContinuousOn p (𝒰.region c) →
      AEStronglyMeasurable (fun z => p z • shiftPair (𝔸 := 𝔸) fun μ => sgn * θ c z μ)
        (volume.restrict (𝒰.region c)) := fun c p sgn hp =>
    aestronglyMeasurable_restrict_coord (hp.smul (continuousOn_const.add
      (continuousOn_finsetSum _ fun μ _ =>
        ((continuousOn_const.mul ((hc c).2 μ)).smul continuousOn_const)))) (m c)
  have hbound : ∀ (c) (p : Coord → ℝ) (sgn : ℝ), |sgn| = 1 → (∀ z ∈ 𝒰.region c, |p z| ≤ M c) →
      ∃ C, ∀ᵐ z ∂volume.restrict (𝒰.region c),
        ‖p z • shiftPair (𝔸 := 𝔸) fun μ => sgn * θ c z μ‖ ≤ C := by
    refine fun c p sgn hsgn hp => ⟨|M c| * (1 + |M c|), (ae_restrict_iff' (m c)).2
      (Eventually.of_forall fun z hz => ?_)⟩
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul ((hp z hz).trans (le_abs_self _))
      (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_) (norm_nonneg _)
      (abs_nonneg _)
    have hθb : ∀ μ, |sgn * θ c z μ| ≤ |M c| := fun μ => by
      rw [abs_mul, hsgn, one_mul]
      exact ((hM' c z hz).2.2.2.2 μ).trans (le_abs_self _)
    rw [shiftPair_apply]
    exact norm_prod_le_iff.2
      ⟨(norm_shiftJet_le hθb _).trans (mul_le_mul_of_nonneg_left (norm_fst_le q) (by positivity)),
        (norm_shiftJet_le hθb _).trans (mul_le_mul_of_nonneg_left (norm_snd_le q) (by positivity))⟩
  have hneg : ∀ c z, (fun μ => z 3 * chartGrad (𝒰.chart c) (fun x => -f x) z μ) =
      fun μ => -1 * θ c z μ := fun c z => by
    funext μ
    simp [chartGrad_neg, hθ]
  refine Exists.imp (fun e he F c => ?main) (exists_equiv_of_field
    (iteratedEdgeSobolevSubmodule 𝒰 hρ mu nu) (edgeSobolevSubmodule 𝒰 nu)
    (Λ := fun c z => s c z • shiftPair (𝔸 := 𝔸) fun μ => -1 * θ c z μ)
    (Λ' := fun c z => (s c z)⁻¹ • shiftPair (𝔸 := 𝔸) fun μ => 1 * θ c z μ)
    (fun c => hmeas c _ _ (hc c).1)
    (fun c => hmeas c _ _ ((hc c).1.inv₀ fun z hz => (hM' c z hz).1))
    (fun c => hbound c _ _ (by simp) fun z hz => (hM' c z hz).2.1)
    (fun c => hbound c _ _ (by simp) fun z hz => (hM' c z hz).2.2.1)
    (fun c => (ae_restrict_iff' (m c)).2 (Eventually.of_forall fun z hz => by
      constructor <;> intro v <;>
        simp [shiftPair_apply, shiftJet, smul_smul, (hM' c z hz).1, Prod.ext_iff, funext_iff,
          mul_left_comm _ (θ c z _)]))
    ?hp ?hq)
  case main =>
    filter_upwards [he F c] with z hz
    refine hz.trans ?_
    simp only [smul_apply, shiftPair_apply, IteratedEdgeSobolev.rep, Prod.smul_fst, Prod.smul_snd,
      shiftJet_smul, smul_smul, Prod.smul_mk, neg_one_mul, hs, hθ]
  case hp =>
    rintro F ⟨v, hv, a₁, a₂⟩ U hU
    have hm := fun c => (Lp.memLp (F c)).ae_eq (hv c)
    have b₁ : 𝒰.IsPairable nu fun c z => 𝒰.radialPower ρ (mu - nu) c z • (v c z).1 :=
      Atlas.isPairable_radialPower hρ _ fun c =>
        (ContinuousLinearMap.fst ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (hm c)
    have b₂ : 𝒰.IsPairable nu fun c z => 𝒰.radialPower ρ (mu - nu) c z • (v c z).2 :=
      Atlas.isPairable_radialPower hρ _ fun c =>
        (ContinuousLinearMap.snd ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (hm c)
    refine ⟨fun c z => s c z • shiftPair (fun μ => -1 * θ c z μ) (v c z), fun c => ?_, ?_, ?_⟩
    · filter_upwards [hU c, hv c] with z hz hz'
      rw [hz, smul_apply, hz']
    · have h := (a₁.exp_smul b₁ hf.isInteriorSmooth.neg).1
      simpa only [shiftPair_apply, Prod.smul_fst, hneg, shiftJet_smul, smul_smul, hs] using h
    · have h := (a₂.exp_smul b₂ hf.isInteriorSmooth.neg).1
      simpa only [shiftPair_apply, Prod.smul_snd, hneg, shiftJet_smul, smul_smul, hs] using h
  case hq =>
    rintro u ⟨j, hj, a₁, a₂⟩ U hU
    have hm := fun c => (Lp.memLp (u c)).ae_eq (hj c)
    have hp₁ : 𝒰.IsPairable nu fun c z => (j c z).1 := fun c χ p q q' κ l =>
      Atlas.integrableOn_pairing c
        ((ContinuousLinearMap.fst ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (hm c)) p q q' κ l
    have hp₂ : 𝒰.IsPairable nu fun c z => (j c z).2 := fun c χ p q q' κ l =>
      Atlas.integrableOn_pairing c
        ((ContinuousLinearMap.snd ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (hm c)) p q q' κ l
    obtain ⟨A₁, -⟩ := a₁.exp_smul hp₁ hf.isInteriorSmooth
    obtain ⟨A₂, -⟩ := a₂.exp_smul hp₂ hf.isInteriorSmooth
    refine ⟨fun c z => (s c z)⁻¹ • shiftPair (fun μ => 1 * θ c z μ) (j c z), fun c => ?_, ?_, ?_⟩
    · filter_upwards [hU c, hj c] with z hz hz'
      rw [hz, smul_apply, hz']
    · have e₁ : ∀ c, (fun z => Real.exp (f (param (𝒰.chart c) z)) •
          shiftJet (fun μ => z 3 * chartGrad (𝒰.chart c) f z μ) (j c z).1)
          =ᵐ[volume.restrict (𝒰.region c)] fun z => 𝒰.radialPower ρ (mu - nu) c z •
            ((s c z)⁻¹ • shiftPair (fun μ => 1 * θ c z μ) (j c z)).1 := fun c => by
        filter_upwards [ae_restrict_mem (m c)] with z hz
        simp only [shiftPair_apply, Prod.smul_fst, smul_smul, one_mul, hθ,
          mul_comm (𝒰.radialPower ρ (mu - nu) c z), (hM' c z hz).2.2.2.1]
      exact A₁.congr e₁
    · have e₂ : ∀ c, (fun z => Real.exp (f (param (𝒰.chart c) z)) •
          shiftJet (fun μ => z 3 * chartGrad (𝒰.chart c) f z μ) (j c z).2)
          =ᵐ[volume.restrict (𝒰.region c)] fun z => 𝒰.radialPower ρ (mu - nu) c z •
            ((s c z)⁻¹ • shiftPair (fun μ => 1 * θ c z μ) (j c z)).2 := fun c => by
        filter_upwards [ae_restrict_mem (m c)] with z hz
        simp only [shiftPair_apply, Prod.smul_snd, smul_smul, one_mul, hθ,
          mul_comm (𝒰.radialPower ρ (mu - nu) c z), (hM' c z hz).2.2.2.1]
      exact A₂.congr e₂

omit [CompleteSpace 𝔸] in
/-- **The weighted spaces of values agree** by multiplication by `exp (-f)`. -/
theorem exists_equiv_iteratedLebesgue (hρ : IsKnotDistance K ρ) (hf : IsLogWeight ρ (mu - nu) f)
    (𝒰 : Atlas P o) :
    ∃ e : IteratedEdgeLebesgue 𝒰 hρ (mu - 1) (nu - 1) ≃L[ℝ] EdgeLebesgue 𝒰 (nu - 1),
      ∀ v c, ∀ᵐ z ∂volume.restrict (𝒰.region c),
        (e v).rep c z = Real.exp (-f (param (𝒰.chart c) z)) • v.rep c z := by
  choose M hc hM using exists_factor_conjugation hρ hf 𝒰
  set s := fun c z => Real.exp (-f (param (𝒰.chart c) z)) * 𝒰.radialPower ρ (mu - nu) c z with hs
  have hM' : ∀ c, ∀ z ∈ 𝒰.region c, s c z ≠ 0 ∧ |s c z| ≤ M c ∧ |(s c z)⁻¹| ≤ M c ∧
      (s c z)⁻¹ * 𝒰.radialPower ρ (mu - nu) c z = Real.exp (f (param (𝒰.chart c) z)) :=
    fun c z hz => by
    obtain ⟨_, rfl, h₀, h₁, h₂, h₃, -⟩ := hM c z hz
    exact ⟨h₀, h₁, h₂, h₃⟩
  have m : ∀ c, MeasurableSet (𝒰.region c) := fun c => (𝒰.isOpen_region c).measurableSet
  have hα : mu - 1 - (nu - 1) = mu - nu := by ring
  have hbound : ∀ (c) (p : Coord → ℝ), (∀ z ∈ 𝒰.region c, |p z| ≤ M c) →
      ∃ C, ∀ᵐ z ∂volume.restrict (𝒰.region c),
        ‖p z • ContinuousLinearMap.id ℝ (Target 𝔸)‖ ≤ C := fun c p hp =>
    ⟨|M c| * 1, (ae_restrict_iff' (m c)).2 (Eventually.of_forall fun z hz => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((hp z hz).trans (le_abs_self _)) ContinuousLinearMap.norm_id_le
        (norm_nonneg _) (abs_nonneg _))⟩
  refine Exists.imp (fun e he v c => ?main) (exists_equiv_of_field
    (iteratedEdgeLebesgueSubmodule 𝒰 ρ (mu - 1) (nu - 1)) (edgeLebesgueSubmodule 𝒰 (nu - 1))
    (Λ := fun c z => s c z • ContinuousLinearMap.id ℝ (Target 𝔸))
    (Λ' := fun c z => (s c z)⁻¹ • ContinuousLinearMap.id ℝ (Target 𝔸))
    (fun c => aestronglyMeasurable_restrict_coord ((hc c).1.smul continuousOn_const) (m c))
    (fun c => aestronglyMeasurable_restrict_coord
      (((hc c).1.inv₀ fun z hz => (hM' c z hz).1).smul continuousOn_const) (m c))
    (fun c => hbound c _ fun z hz => (hM' c z hz).2.1)
    (fun c => hbound c _ fun z hz => (hM' c z hz).2.2.1)
    (fun c => (ae_restrict_iff' (m c)).2 (Eventually.of_forall fun z hz => by
      constructor <;> intro v <;> simp [smul_smul, (hM' c z hz).1]))
    ?hp ?hq)
  case main =>
    filter_upwards [he v c] with z hz
    refine hz.trans ?_
    simp only [smul_apply, ContinuousLinearMap.id_apply, IteratedEdgeLebesgue.rep, smul_smul,
      hα, hs]
  case hp =>
    rintro F ⟨v, hv, a⟩ U hU
    refine ⟨fun c z => s c z • v c z, fun c => ?_, ?_⟩
    · filter_upwards [hU c, hv c] with z hz hz'
      rw [hz, smul_apply, ContinuousLinearMap.id_apply, hz']
    · simpa only [hα, smul_smul, hs] using a.fun_smul fun x => Real.exp (-f x)
  case hq =>
    rintro u ⟨v, hv, a⟩ U hU
    refine ⟨fun c z => (s c z)⁻¹ • v c z, fun c => ?_, ?_⟩
    · filter_upwards [hU c, hv c] with z hz hz'
      rw [hz, smul_apply, ContinuousLinearMap.id_apply, hz']
    · refine (a.fun_smul fun x => Real.exp (f x)).congr fun c => ?_
      filter_upwards [ae_restrict_mem (m c)] with z hz
      simp only [hα, smul_smul, mul_comm (𝒰.radialPower ρ (mu - nu) c z), (hM' c z hz).2.2.2]

/-- **The Fredholm property passes to the iterated-edge spaces.** -/
theorem exists_iterated_of_shifted (hρ : IsKnotDistance K ρ)
    (hf : IsLogWeight ρ (mu - nu) f)
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)} {F : Fields P}
    {T : EdgeSobolev 𝒰 nu →L[ℝ] EdgeLebesgue 𝒰 (nu - 1)}
    (hT : IsShiftedLinearisationOn g F f T) (hF : T.IsFredholm) :
    ∃ T' : IteratedEdgeSobolev 𝒰 hρ mu nu →L[ℝ] IteratedEdgeLebesgue 𝒰 hρ (mu - 1) (nu - 1),
      IsIteratedLinearisationOn g F T' ∧ T'.IsFredholm := by
  obtain ⟨e, he⟩ := exists_equiv_iteratedSobolev hρ hf 𝒰
  obtain ⟨e', he'⟩ := exists_equiv_iteratedLebesgue hρ hf 𝒰
  refine ⟨_, fun u c => ?_, (FloerAnalysis.isFredholm_equiv_comp hF e e'.symm).1⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  filter_upwards [he' (e'.symm (T (e u))) c, hT (e u) c, he u c,
    ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z h h' hu hz
  rw [e'.apply_symm_apply, h'] at h
  have hne : Real.exp (-f (param (𝒰.chart c) z)) ≠ 0 := (Real.exp_pos _).ne'
  refine smul_right_injective _ hne ?_
  refine h.symm.trans ?_
  have hu' : ∀ j : OneJet 𝔸, shiftJet (chartGrad (𝒰.chart c) f z)
      (unweight nu (z 3) (shiftJet (fun μ => -(z 3 * chartGrad (𝒰.chart c) f z μ)) j)) =
      unweight nu (z 3) j := fun j => by
    rw [show (fun μ => -(z 3 * chartGrad (𝒰.chart c) f z μ)) =
        fun μ => z 3 * (-chartGrad (𝒰.chart c) f z μ) by funext μ; ring,
      unweight_shiftJet nu hz.2, shiftJet_neg_shiftJet]
  simp only [hu, Prod.smul_fst, Prod.smul_snd, unweight_smul, shiftJet_smul, hu']
  rw [show linearization g F (𝒰.chart c) (𝒰.triv c) z = jetLinearization _ _ _ _ from rfl,
    ← Prod.smul_mk, linearization_smul, smul_comm]

end KapustinWitten

end
