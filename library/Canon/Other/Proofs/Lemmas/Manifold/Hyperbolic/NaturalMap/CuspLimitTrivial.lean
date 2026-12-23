import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.Barycentre
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.CuspPlane
import Canon.Other.Proofs.Lemmas.MeasureTheory.LatticeAverage
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The cusp with trivial image

When the translations of a cusp map to the identity, the coupling seen from the cusp is invariant
under a lattice of the plane. Its average over a period is then the limit of the measures of the
points deep in the cusp, uniformly in the base.

## Main results

* `Canon.UpperHalfSpace3.IsBoundaryCoupling.exists_tendsto_targetMeasure_of_trivial`
* `Canon.UpperHalfSpace3.IsBoundaryCoupling.exists_tendsto_of_trivial`: the barycentres converge.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal MatrixGroups

namespace Canon.UpperHalfSpace3

/-- The plane kernel changes by a factor near one over a distance small against the height. -/
theorem planeKernel_le (q : UpperHalfSpace3) (z u : ℂ) {D : ℝ} (hu : ‖u‖ ≤ D) :
    planeKernel q z ≤
      (1 + D / q.height + (D / q.height) ^ 2) ^ 2 * planeKernel q (z + u) := by
  have ht := q.height_pos
  set t := q.height
  set s := D / t with hs
  have hD : D = s * t := by rw [hs, div_mul_cancel₀ _ ht.ne']
  have hs0 : 0 ≤ s := div_nonneg ((norm_nonneg u).trans hu) ht.le
  set w := z - q.base
  have hN : 0 < ‖w‖ ^ 2 + t ^ 2 := by positivity
  have hN' : 0 < ‖w + u‖ ^ 2 + t ^ 2 := by positivity
  have key : ‖w + u‖ ^ 2 + t ^ 2 ≤ (1 + s + s ^ 2) * (‖w‖ ^ 2 + t ^ 2) := by
    have h1 : ‖w + u‖ ≤ ‖w‖ + s * t := (norm_add_le _ _).trans (by linarith)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2,
      mul_nonneg hs0 (sq_nonneg (‖w‖ - t)), mul_nonneg (sq_nonneg s) (sq_nonneg ‖w‖)]
  rw [planeKernel, planeKernel, show z + u - q.base = w + u by simp only [w]; ring,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [← mul_div_assoc, div_le_div_iff₀ hN hN']
  nlinarith

/-- The plane kernel is positive. -/
theorem planeKernel_pos (q : UpperHalfSpace3) (z : ℂ) : 0 < planeKernel q z :=
  pow_pos (div_pos q.height_pos
    (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (pow_pos q.height_pos 2))) 2

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {φ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {P : Measure (IdealSphere × IdealSphere)}

/-- When two independent translations of a cusp have trivial image, the measures of the points
tend, as the height in the cusp grows, to an atomless probability measure. -/
theorem IsBoundaryCoupling.exists_tendsto_targetMeasure_of_trivial (hP : IsBoundaryCoupling φ P)
    (hat : ∀ x, NullSingletonClass (targetMeasure P x))
    [hprob : ∀ x, IsProbabilityMeasure (targetMeasure P x)] (g : SL(2, ℂ)) {a b : ℂ}
    (hab : LinearIndependent ℝ ![a, b]) (α β : Γ)
    (hα : ∀ x : UpperHalfSpace3, (g⁻¹ • α.1 x).base = (g⁻¹ • x).base + a ∧
      (g⁻¹ • α.1 x).height = (g⁻¹ • x).height)
    (hβ : ∀ x : UpperHalfSpace3, (g⁻¹ • β.1 x).base = (g⁻¹ • x).base + b ∧
      (g⁻¹ • β.1 x).height = (g⁻¹ • x).height)
    (h1 : φ α = 1) (h2 : φ β = 1) :
    ∃ σ₀ : ProbabilityMeasure IdealSphere, NullSingletonClass (σ₀ : Measure IdealSphere) ∧
      Tendsto (β := ProbabilityMeasure IdealSphere) (fun x => ⟨targetMeasure P x, hprob x⟩)
        (comap (fun x : UpperHalfSpace3 => (g⁻¹ • x).height) atTop) (𝓝 σ₀) := by
  let B : Module.Basis (Fin 2) ℝ ℂ := basisOfLinearIndependentOfCardEqFinrank hab
    (by rw [Complex.finrank_real_complex, Fintype.card_fin])
  have hB : ⇑B = ![a, b] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  set Q := ZSpan.fundamentalDomain B
  have hQb : Bornology.IsBounded Q := ZSpan.fundamentalDomain_isBounded B
  have hQm : MeasurableSet Q := ZSpan.fundamentalDomain_measurableSet B
  obtain ⟨D, hD⟩ := hQb.exists_norm_le
  set G := toIsometryEquiv g⁻¹
  have hG : ∀ x, G x = g⁻¹ • x := fun x => toIsometryEquiv_apply _ _
  set A := volume Q
  have hA : A ≠ 0 := ZSpan.measure_fundamentalDomain_ne_zero B
  have hA' : A ≠ ⊤ := hQb.measure_lt_top.ne
  let K : UpperHalfSpace3 → ℂ → ℝ≥0∞ := fun x z => ENNReal.ofReal (planeKernel (G x) z)
  have hK : ∀ x, Measurable (K x) := fun x =>
    (continuous_planeKernel _).measurable.ennreal_ofReal
  have hI : ∀ x, ∫⁻ z, K x z ≠ 0 := fun x h => by
    obtain ⟨z, hz⟩ := ((lintegral_eq_zero_iff (hK x)).1 h).exists
    exact (planeKernel_pos (G x) z).not_ge (ENNReal.ofReal_eq_zero.1 hz)
  let s : UpperHalfSpace3 → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ((1 + D / (G x).height + (D / (G x).height) ^ 2) ^ 2)
  have hshift : ∀ x z, ∀ u ∈ Q, K x z ≤ s x * K x (z + u) ∧ K x (z + u) ≤ s x * K x z := by
    intro x z u hu
    have h := planeKernel_le (G x) (z + u) (-u) (D := D) (by rw [norm_neg]; exact hD u hu)
    rw [add_neg_cancel_right] at h
    have h' := planeKernel_le (G x) z u (hD u hu)
    constructor <;> simp only [K, s] <;> rw [← ENNReal.ofReal_mul (sq_nonneg _)] <;>
      exact ENNReal.ofReal_le_ofReal (by assumption)
  -- the plane measures weighted by a function of the target
  let ν : (IdealSphere → ℝ≥0∞) → Measure ℂ := fun f =>
    ((cuspMeasure G P).withDensity fun z => f z.2).map Prod.fst
  have hν : ∀ {f : IdealSphere → ℝ≥0∞}, Measurable f → ∀ i, (ν f).map (B i + ·) = ν f := by
    intro f hf i
    obtain ⟨γ, hγ, hγ1⟩ : ∃ γ : Γ, (∀ y, (G (γ.1 y)).base = (G y).base + B i ∧
        (G (γ.1 y)).height = (G y).height) ∧ φ γ = 1 := by
      fin_cases i
      · exact ⟨α, fun y => by simp only [hG, hB]; exact hα y, h1⟩
      · exact ⟨β, fun y => by simp only [hG, hB]; exact hβ y, h2⟩
    have hm := hP.map_translate_cuspMeasure (G := G) hγ
    simp only [hγ1, one_smul] at hm
    refine Measure.ext fun S hS => ?_
    have hS' : MeasurableSet (Prod.fst ⁻¹' S : Set (ℂ × IdealSphere)) := measurable_fst hS
    simp only [ν]
    rw [Measure.map_apply (measurable_const_add _) hS,
      Measure.map_apply measurable_fst (measurable_const_add _ hS),
      Measure.map_apply measurable_fst hS, withDensity_apply _ hS',
      withDensity_apply _ (measurable_fst (measurable_const_add _ hS))]
    conv_rhs => rw [← hm]
    rw [setLIntegral_map (f := fun z : ℂ × IdealSphere => f z.2) hS' (hf.comp measurable_snd)
      ((measurable_fst.add_const _).prodMk measurable_snd)]
    simp only [preimage_preimage, add_comm (B i)]
  -- integrals of the measures of the points, squeezed to the mass of a period
  have hbd : ∀ {f : IdealSphere → ℝ≥0∞}, Measurable f → ∀ x,
      (∫⁻ η, f η ∂targetMeasure P x) * A ≤ s x * (ν f Q * ∫⁻ z, K x z) ∧
      ν f Q * (∫⁻ z, K x z) ≤ s x * ((∫⁻ η, f η ∂targetMeasure P x) * A) := by
    intro f hf x
    have ha : ∫⁻ η, f η ∂targetMeasure P x = ∫⁻ z, K x z ∂ν f := by
      rw [hP.lintegral_targetMeasure_eq G x hf, lintegral_map (hK x) measurable_fst,
        lintegral_withDensity_eq_lintegral_mul (cuspMeasure G P)
          (f := fun z : ℂ × IdealSphere => f z.2) (hf.comp measurable_snd)
          (g := fun z => K x z.1) ((hK x).comp measurable_fst)]
      exact lintegral_congr fun z => mul_comm _ _
    have ha' : (∫⁻ η, f η ∂targetMeasure P x) * A =
        ∫⁻ z, (∫⁻ _u in Q, K x z) ∂ν f := by
      simp only [setLIntegral_const]
      rw [ha, lintegral_mul_const _ (hK x)]
    rw [ha', ← lintegral_setLIntegral_add B (hν hf) (hK x)]
    have hs : s x ≠ ⊤ := ENNReal.ofReal_ne_top
    constructor <;> rw [← lintegral_const_mul' _ _ hs] <;> refine lintegral_mono fun z => ?_ <;>
      rw [← lintegral_const_mul' _ _ hs] <;> refine setLIntegral_mono' hQm fun u hu => ?_
    exacts [(hshift x z u hu).1, (hshift x z u hu).2]
  set M := ν 1 Q
  have hone : ∀ x, A ≤ s x * (M * ∫⁻ z, K x z) ∧ M * (∫⁻ z, K x z) ≤ s x * A := fun x => by
    have h := hbd (f := 1) measurable_one x
    simpa using h
  have hM : M ≠ 0 := fun h => hA (by simpa [h] using (hone default).1)
  have hM' : M ≠ ⊤ := fun h => by
    have := (hone default).2
    rw [h, ENNReal.top_mul (hI default), top_le_iff] at this
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA' this
  set σ₀ := M⁻¹ • ((cuspMeasure G P).restrict (Q ×ˢ univ)).map Prod.snd
  have h0 : ∀ {f : IdealSphere → ℝ≥0∞}, Measurable f → ∫⁻ η, f η ∂σ₀ = M⁻¹ * ν f Q := by
    intro f hf
    rw [lintegral_smul_measure, lintegral_map hf measurable_snd, Measure.map_apply measurable_fst
      hQm, withDensity_apply _ (measurable_fst hQm), smul_eq_mul, ← prod_univ]
  have hle : ∀ {f : IdealSphere → ℝ≥0∞}, Measurable f → ∀ x,
      ∫⁻ η, f η ∂targetMeasure P x ≤ s x * s x * ∫⁻ η, f η ∂σ₀ ∧
      ∫⁻ η, f η ∂σ₀ ≤ s x * s x * ∫⁻ η, f η ∂targetMeasure P x := by
    intro f hf x
    obtain ⟨hu, hl⟩ := hbd hf x
    rw [h0 hf]
    set a := ∫⁻ η, f η ∂targetMeasure P x
    set I := ∫⁻ z, K x z
    have e : ν f Q * I = M⁻¹ * ν f Q * (M * I) := by
      rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel hM hM', one_mul]
    constructor <;> rw [← ENNReal.mul_le_mul_iff_left hA hA']
    · refine hu.trans ?_
      calc s x * (ν f Q * I) = s x * (M⁻¹ * ν f Q) * (M * I) := by rw [e]; ring
        _ ≤ s x * (M⁻¹ * ν f Q) * (s x * A) := mul_le_mul_right (hone x).2 _
        _ = s x * s x * (M⁻¹ * ν f Q) * A := by ring
    · refine (mul_le_mul_right (hone x).1 (M⁻¹ * ν f Q)).trans ?_
      rw [mul_left_comm, ← e, mul_assoc (s x) (s x), mul_assoc (s x), mul_assoc (s x)]
      exact mul_le_mul_right hl _
  have hσ : IsProbabilityMeasure σ₀ := ⟨by
    have h := h0 (f := 1) measurable_one
    rw [show ν 1 Q = M from rfl, ENNReal.inv_mul_cancel hM hM'] at h
    simpa using h⟩
  refine ⟨⟨σ₀, hσ⟩, ⟨fun η => ?_⟩, ?_⟩
  · have := hat default
    have h := (hle (measurable_one.indicator (measurableSet_singleton η)) default).2
    rw [lintegral_indicator_one (measurableSet_singleton η),
      lintegral_indicator_one (measurableSet_singleton η),
      measure_singleton (μ := targetMeasure P default), mul_zero] at h
    exact nonpos_iff_eq_zero.1 h
  refine ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.2 fun f => ?_
  have hf : Measurable fun η => (f η : ℝ≥0∞) :=
    (ENNReal.continuous_coe.comp f.continuous).measurable
  have hs : Tendsto (fun x => s x * s x)
      (comap (fun x : UpperHalfSpace3 => (g⁻¹ • x).height) atTop) (𝓝 1) := by
    have h : Tendsto (fun x : UpperHalfSpace3 => D / (G x).height)
        (comap (fun x : UpperHalfSpace3 => (g⁻¹ • x).height) atTop) (𝓝 0) := by
      simp only [hG]; exact tendsto_const_nhds.div_atTop tendsto_comap
    have h' := ENNReal.tendsto_ofReal
      ((((tendsto_const_nhds (x := (1 : ℝ))).add h).add (h.pow 2)).pow 2)
    simpa [s] using ENNReal.Tendsto.mul h' (by simp) h' (by simp)
  have hl := ENNReal.Tendsto.mul_const (b := ∫⁻ η, f η ∂σ₀)
    (tendsto_inv_iff.2 hs) (Or.inl (by simp))
  have hu := ENNReal.Tendsto.mul_const (b := ∫⁻ η, f η ∂σ₀) hs (Or.inl one_ne_zero)
  rw [inv_one, one_mul] at hl
  rw [one_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun x => ?_) fun x => (hle hf x).1
  refine (mul_le_mul_right (hle hf x).2 _).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)

/-- When two independent translations of a cusp have trivial image, the barycentres converge as
the height in the cusp grows, uniformly in the base. -/
theorem IsBoundaryCoupling.exists_tendsto_of_trivial (hP : IsBoundaryCoupling φ P)
    (hat : ∀ x, NullSingletonClass (targetMeasure P x)) {F : UpperHalfSpace3 → UpperHalfSpace3}
    (hF : ∀ x, IsBarycentre (targetMeasure P x) (F x)) (g : SL(2, ℂ)) {a b : ℂ}
    (hab : LinearIndependent ℝ ![a, b]) (α β : Γ)
    (hα : ∀ x : UpperHalfSpace3, (g⁻¹ • α.1 x).base = (g⁻¹ • x).base + a ∧
      (g⁻¹ • α.1 x).height = (g⁻¹ • x).height)
    (hβ : ∀ x : UpperHalfSpace3, (g⁻¹ • β.1 x).base = (g⁻¹ • x).base + b ∧
      (g⁻¹ • β.1 x).height = (g⁻¹ • x).height)
    (h1 : φ α = 1) (h2 : φ β = 1) :
    ∃ p : UpperHalfSpace3, ∀ ε > (0 : ℝ), ∃ T, ∀ x : UpperHalfSpace3,
      T < (g⁻¹ • x).height → dist (F x) p < ε := by
  have := hP.isProbabilityMeasure_targetMeasure
  obtain ⟨σ₀, _, hσ⟩ := hP.exists_tendsto_targetMeasure_of_trivial hat g hab α β hα hβ h1 h2
  obtain ⟨p, hp, -⟩ := existsUnique_isBarycentre (σ₀ : Measure IdealSphere)
  have hlim := Metric.tendsto_nhds.1 (tendsto_isBarycentre hσ (y := F) hF hp)
  refine ⟨p, fun ε hε => ?_⟩
  obtain ⟨T, hT⟩ := (eventually_comap.1 (hlim ε hε)).exists_forall_of_atTop
  exact ⟨T, fun x hx => hT _ hx.le x rfl⟩

end Canon.UpperHalfSpace3

end
