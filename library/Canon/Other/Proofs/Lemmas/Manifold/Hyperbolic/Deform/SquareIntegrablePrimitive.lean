import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EnergyInequality
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameForms
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.WeakExactness
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.WeakImageForms

/-!
# Exactness of square integrable closed forms

For a properly discontinuous group of isometries of hyperbolic three-space, a smooth closed form
of degree one or two that is equivariant and square integrable on a fundamental domain has a weak
primitive that is equivariant and square integrable. In the frame the forms are invariant fields,
and the Matsushima–Murakami inequality bounds a periodised test field by its two images.

## Main results

* `Canon.EquivariantForm.exists_isWeakPrimitive`
-/

noncomputable section

open Set Topology MeasureTheory InnerProductSpace Filter ContinuousAlternatingMap
open scoped ContDiff RealInnerProductSpace

-- for the norm on maps into alternating maps
set_option maxSynthPendingDepth 3

namespace Canon

open UpperHalfSpace3 EquivariantForm

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] {Ω : Set UpperHalfSpace3}

section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {R : Γ → Space → E →L[ℝ] E} {R' : Γ → Space → F →L[ℝ] F} {T : FrameOperator E F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The norm of the image of a periodised test field is invariant. -/
theorem IsInvariantOperator.norm_apply_periodise_chartMap (hR : IsTransport R)
    (hR' : IsTransport R') (h : IsInvariantOperator R R' T) {ξ : Space → E} (hξ : IsTest ξ)
    (γ : Γ) {v : Space} (hv : v ∈ upperHalf) :
    ‖T.apply (periodise R ξ) (chartMap γ.1 v)‖ = ‖T.apply (periodise R ξ) v‖ := by
  have hT := (T.isTest_apply hξ).1
  rw [h.apply_periodise hR hξ (mapsTo_chartMap γ.1 hv), h.apply_periodise hR hξ hv,
    hR'.isInvariantField_periodise hT.hasCompactSupport hT.tsupport_subset
      (fun _ hw => image_eq_zero_of_notMem_tsupport hw) γ v hv, hR'.norm_map γ v hv]

end

namespace EquivariantForm

/-- An inequality between the energies of invariant fields that live on the orbit of a compact set
holds for periodised test fields. -/
theorem lintegral_periodise_le_of_energy {E F : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {R₀ : Γ → Space → E →L[ℝ] E} {R₁ : Γ → Space → Triple →L[ℝ] Triple}
    {R₂ : Γ → Space → F →L[ℝ] F} {T : FrameOperator E Triple} {S : FrameOperator Triple F}
    (hR₀ : IsTransport R₀) (hR₁ : IsTransport R₁) (hR₂ : IsTransport R₂)
    (hT : IsInvariantOperator R₀ R₁ T) (hS : IsInvariantOperator R₁ R₂ S)
    (H : ∀ {Φ : Space → Triple}, IsInvariantField R₁ Φ → ContDiffOn ℝ 1 Φ upperHalf →
      ∀ {K : Set Space}, IsCompact K → K ⊆ upperHalf →
      (∀ v ∈ upperHalf, Φ v ≠ 0 → ∃ γ : Γ, chartMap γ.1 v ∈ K) →
      (∀ γ : Γ, ∀ v ∈ upperHalf, ‖S.apply Φ (chartMap γ.1 v)‖ = ‖S.apply Φ v‖) →
      (∀ γ : Γ, ∀ v ∈ upperHalf,
        ‖T.formalAdjoint.apply Φ (chartMap γ.1 v)‖ = ‖T.formalAdjoint.apply Φ v‖) →
      ∫⁻ p in Ω, ‖Φ p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure ≤
        (∫⁻ p in Ω, ‖S.apply Φ p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure) +
          ∫⁻ p in Ω, ‖T.formalAdjoint.apply Φ p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure)
    {w : Space → Triple} (hw : IsTest w) :
    ∫⁻ p in Ω, ‖periodise R₁ w p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure ≤
      ∫⁻ p in Ω, ‖periodise R₂ (S.apply w) p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure +
        ∫⁻ p in Ω, ‖periodise R₀ (T.formalAdjoint.apply w) p.toEuclidean‖ₑ ^ 2
          ∂hyperbolicMeasure := by
  have h0 : ∀ v ∉ tsupport w, w v = 0 := fun v hv => image_eq_zero_of_notMem_tsupport hv
  have hT' := hT.formalAdjoint hR₀ hR₁
  refine (H (hR₁.isInvariantField_periodise hw.hasCompactSupport hw.tsupport_subset h0)
    ((hR₁.contDiffOn_periodise hw.hasCompactSupport hw.tsupport_subset h0
      hw.contDiff.contDiffOn).of_le (by simp)) hw.hasCompactSupport hw.tsupport_subset
    (fun v hv hne => by
      by_contra h
      push Not at h
      refine hne ?_
      rw [IsTransport.periodise_eq_sum h0 hv (s := ∅) fun γ hγ => absurd hγ (h γ)]
      simp)
    (fun γ v hv => hS.norm_apply_periodise_chartMap hR₁ hR₂ hw γ hv)
    (fun γ v hv => hT'.norm_apply_periodise_chartMap hR₁ hR₀ hw γ hv)).trans_eq ?_
  congr 1 <;> refine lintegral_congr fun p => ?_
  · rw [hS.apply_periodise hR₁ hw (toEuclidean_mem_upperHalf p)]
  · rw [hT'.apply_periodise hR₁ hw (toEuclidean_mem_upperHalf p)]

/-- A field that is continuous on the half-space is measurable. -/
theorem aestronglyMeasurable_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {u : Space → E} (hu : ContinuousOn u upperHalf) : AEStronglyMeasurable u halfMeasure := by
  rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_upperHalf]
  exact hu.aestronglyMeasurable isOpen_upperHalf.measurableSet

/-- A smooth field whose image vanishes has the weak image zero. -/
theorem isWeakImage_zero {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {S : FrameOperator E F} {f : Space → E} (hf : ContDiffOn ℝ 1 f upperHalf)
    (h : ∀ v ∈ upperHalf, S.apply f v = 0) : S.IsWeakImage f fun _ => 0 := fun ξ hξ => by
  rw [← S.integral_inner_apply hf hξ]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_upperHalf] with v hv
  rw [h v hv]

/-- The value of the one-form of a field on a vector, as a linear map of the field. -/
def oneValue (u : Fin 1 → Space) (v : Space) : Triple →L[ℝ] Sl2 :=
  ∑ a, (u 0 a * (v 2)⁻¹) • (fromFibre v).comp (component a)

/-- The value of the two-form of a field on two vectors, as a linear map of the field. -/
def twoValue (u : Fin 2 → Space) (v : Space) : Triple →L[ℝ] Sl2 :=
  ∑ c, ((u 0 (c + 1) * u 1 (c + 2) - u 0 (c + 2) * u 1 (c + 1)) * (v 2 ^ 2)⁻¹) •
    (fromFibre v).comp (component c)

/-- The values of the one-form of a field depend continuously on the point. -/
theorem continuousOn_oneValue (u : Fin 1 → Space) : ContinuousOn (oneValue u) upperHalf :=
  continuousOn_finsetSum _ fun _ _ => (continuousOn_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn.inv₀
      fun _ hv => ne_of_gt hv)).smul
    (contDiffOn_fromFibre.continuousOn.clm_comp continuousOn_const)

/-- The values of the two-form of a field depend continuously on the point. -/
theorem continuousOn_twoValue (u : Fin 2 → Space) : ContinuousOn (twoValue u) upperHalf :=
  continuousOn_finsetSum _ fun _ _ => (continuousOn_const.mul
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn.pow 2).inv₀
      fun _ hv => pow_ne_zero _ (ne_of_gt hv))).smul
    (contDiffOn_fromFibre.continuousOn.clm_comp continuousOn_const)

/-- The value of a one-form through its field. -/
theorem oneValue_oneField (α : Form 1) {v : Space} (hv : v ∈ upperHalf) (u : Fin 1 → Space) :
    α v u = oneValue u v (oneField α v) := by
  rw [← formOne_oneField hv α]
  simp [formOne, oneValue, mul_smul]

/-- The value of a two-form through its field. -/
theorem twoValue_twoField (α : Form 2) {v : Space} (hv : v ∈ upperHalf) (u : Fin 2 → Space) :
    α v u = twoValue u v (twoField α v) := by
  rw [show u = ![u 0, u 1] from funext fun i => by fin_cases i <;> rfl, map_vec_two (α v)]
  simp [twoValue, twoField, frameForm_apply, smul_smul, (ne_of_gt hv : v 2 ≠ 0)]

omit [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] in
/-- The field of a smooth equivariant square integrable one-form is square integrable. -/
theorem isSquareIntegrableField_oneField {α : Form 1} (hα : ContDiffOn ℝ ∞ α upperHalf)
    (hE : IsEquivariant Γ α)
    (hΩ : ∫⁻ p in Ω, ENNReal.ofReal (normSq α p.toEuclidean) ∂hyperbolicMeasure < ⊤) :
    IsSquareIntegrableField (fun γ : Γ => oneTransport γ.1) Ω (oneField α) := by
  refine ⟨(isEquivariant_iff_isInvariantField_oneField α).1 hE,
    aestronglyMeasurable_of_continuousOn (contDiffOn_oneField hα).continuousOn,
    (lintegral_mono fun p => le_of_eq ?_).trans_lt hΩ⟩
  rw [normSq_one, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Exactness in the mean square, degree one.** -/
theorem exists_isWeakPrimitive_one {α : Form 1} (hα : ContDiffOn ℝ ∞ α upperHalf)
    (hclosed : ∀ v ∈ upperHalf, extDeriv α v = 0) (hL : IsSquareIntegrable Γ α) :
    ∃ η : Form 0, IsSquareIntegrable Γ η ∧ IsWeakPrimitive upperHalf α η := by
  obtain ⟨Ω, hΩ, hfin⟩ := hL.exists_lintegral_lt_top
  have hR₀ := isTransport_fibreTransport (Γ := Γ)
  have hR₁ := isTransport_oneTransport (Γ := Γ)
  have hR₂ := isTransport_twoTransport (Γ := Γ)
  have hf := isSquareIntegrableField_oneField hα hL.isEquivariant hfin
  have hS0 : dOne.IsWeakImage (oneField α) fun _ => 0 :=
    isWeakImage_zero ((contDiffOn_oneField hα).of_le (by simp)) fun v hv => by
      rw [dOne_oneField hv ((hα.differentiableOn (by simp)).differentiableAt
        (isOpen_upperHalf.mem_nhds hv))]
      exact PiLp.ext fun c => by simp [twoField, frameForm_apply, hclosed v hv]
  obtain ⟨η, hη, hTη⟩ := isInvariantOperator_dZero.exists_isWeakImage hR₀ hR₁ hR₂ hΩ
    isInvariantOperator_dOne (fun f hf v hv => dOne_dZero_apply hf hv)
    (fun w hw => lintegral_periodise_le_of_energy hR₀ hR₁ hR₂ isInvariantOperator_dZero
      isInvariantOperator_dOne (fun {Φ} => lintegral_norm_sq_le_dOne hΩ) hw) hf hS0
  have he : zeroField (formZero η) = η := funext (zeroField_formZero η)
  refine ⟨formZero η, ⟨?_, aestronglyMeasurable_formZero hη.aestronglyMeasurable, Ω, hΩ, ?_⟩, ?_⟩
  · rw [isEquivariant_iff_isInvariantField_zeroField, he]
    exact hη.isInvariantField
  · refine (lintegral_mono fun p => le_of_eq ?_).trans_lt hη.lintegral_lt_top
    rw [normSq_zero, he, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · refine hTη.isWeakPrimitive (L := fun _ v => fromFibre v) (M := oneValue)
      (fun _ => contDiffOn_fromFibre.continuousOn) continuousOn_oneValue
      (fun f hfd => ⟨formZero f, (contDiffOn_formZero hfd).of_le (by simp), fun v hv =>
        ⟨fun u => by simp [formZero], fun u => ?_⟩⟩)
      (fun K hK hKu => hR₀.memLp_indicator hΩ hη.isInvariantField hη.aestronglyMeasurable
        hη.lintegral_lt_top hK hKu)
      (fun K hK hKu => hR₁.memLp_indicator hΩ hf.isInvariantField hf.aestronglyMeasurable
        hf.lintegral_lt_top hK hKu)
      (fun v _ u => by simp [formZero]) (fun v hv u => oneValue_oneField α hv u)
    rw [oneValue_oneField _ hv u, ← dZero_zeroField hv
      (((contDiffOn_formZero hfd).differentiableOn (by simp)).differentiableAt
        (isOpen_upperHalf.mem_nhds hv)), funext (zeroField_formZero f)]

/-- **Exactness in the mean square, degree two.** -/
theorem exists_isWeakPrimitive_two {α : Form 2} (hα : ContDiffOn ℝ ∞ α upperHalf)
    (hclosed : ∀ v ∈ upperHalf, extDeriv α v = 0) (hL : IsSquareIntegrable Γ α) :
    ∃ η : Form 1, IsSquareIntegrable Γ η ∧ IsWeakPrimitive upperHalf α η := by
  obtain ⟨Ω, hΩ, hfin⟩ := hL.exists_lintegral_lt_top
  have hR₀ := isTransport_oneTransport (Γ := Γ)
  have hR₁ := isTransport_twoTransport (Γ := Γ)
  have hR₂ := isTransport_threeTransport (Γ := Γ)
  have hf : IsSquareIntegrableField (fun γ : Γ => twoTransport γ.1) Ω (twoField α) := by
    refine ⟨hL.isEquivariant.isInvariantField_twoField,
      aestronglyMeasurable_of_continuousOn (contDiffOn_twoField hα).continuousOn,
      (lintegral_mono fun p => ?_).trans_lt hfin⟩
    rw [normSq_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (sq_nonneg _) one_le_two)
  have hS0 : dTwo.IsWeakImage (twoField α) fun _ => 0 :=
    isWeakImage_zero ((contDiffOn_twoField hα).of_le (by simp)) fun v hv => by
      rw [dTwo_twoField hv ((hα.differentiableOn (by simp)).differentiableAt
        (isOpen_upperHalf.mem_nhds hv))]
      simp [threeField, frameForm_apply, hclosed v hv]
  obtain ⟨η, hη, hTη⟩ := isInvariantOperator_dOne.exists_isWeakImage hR₀ hR₁ hR₂ hΩ
    isInvariantOperator_dTwo (fun f hf v hv => dTwo_dOne_apply hf hv)
    (fun w hw => lintegral_periodise_le_of_energy hR₀ hR₁ hR₂ isInvariantOperator_dOne
      isInvariantOperator_dTwo (fun {Φ} => lintegral_norm_sq_le_dTwo hΩ) hw) hf hS0
  refine ⟨formOne η, ⟨?_, aestronglyMeasurable_formOne hη.aestronglyMeasurable, Ω, hΩ, ?_⟩, ?_⟩
  · rw [isEquivariant_iff_isInvariantField_oneField]
    intro γ v hv
    rw [oneField_formOne (mapsTo_chartMap γ.1 hv), oneField_formOne hv]
    exact hη.isInvariantField γ v hv
  · refine (lintegral_mono fun p => le_of_eq ?_).trans_lt hη.lintegral_lt_top
    rw [normSq_one, oneField_formOne (toEuclidean_mem_upperHalf p),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · refine hTη.isWeakPrimitive (L := oneValue) (M := twoValue) continuousOn_oneValue
      continuousOn_twoValue
      (fun f hfd => ⟨formOne f, (contDiffOn_formOne hfd).of_le (by simp), fun v hv =>
        ⟨fun u => by rw [oneValue_oneField _ hv u, oneField_formOne hv], fun u => ?_⟩⟩)
      (fun K hK hKu => hR₀.memLp_indicator hΩ hη.isInvariantField hη.aestronglyMeasurable
        hη.lintegral_lt_top hK hKu)
      (fun K hK hKu => hR₁.memLp_indicator hΩ hf.isInvariantField hf.aestronglyMeasurable
        hf.lintegral_lt_top hK hKu)
      (fun v hv u => by rw [oneValue_oneField _ hv u, oneField_formOne hv])
      (fun v hv u => twoValue_twoField α hv u)
    rw [twoValue_twoField _ hv u, ← dOne_oneField hv
      (((contDiffOn_formOne hfd).differentiableOn (by simp)).differentiableAt
        (isOpen_upperHalf.mem_nhds hv)),
      dOne.apply_congr (Filter.eventually_of_mem (isOpen_upperHalf.mem_nhds hv)
        fun x hx => oneField_formOne hx f)]

/-- A smooth closed equivariant square integrable form of degree one or two has an equivariant
square integrable weak primitive. -/
theorem exists_isWeakPrimitive {q : ℕ} (hq : q ≤ 1) {α : Form (q + 1)}
    (hα : ContDiffOn ℝ ∞ α upperHalf) (hclosed : ∀ v ∈ upperHalf, extDeriv α v = 0)
    (hL : IsSquareIntegrable Γ α) :
    ∃ η : Form q, IsSquareIntegrable Γ η ∧ IsWeakPrimitive upperHalf α η := by
  interval_cases q
  · exact exists_isWeakPrimitive_one hα hclosed hL
  · exact exists_isWeakPrimitive_two hα hclosed hL

end EquivariantForm

end Canon

end
