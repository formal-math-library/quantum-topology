/-
The operators on cylinders over closed orbits.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.EndCylinders
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareFredholm
import Canon.Lemmas.FloerApplications.Taubes.Systems.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.WholeOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphEnds

/-!
# Cylinders over closed orbits

The cylinder over a closed orbit, with its vector field, is the cylinder over the circle of length
one. So the linear equations on it are those on the cylinder over the circle.

## Main result

* `SeibergWitten.VortexSurface.IsOrbitGraph.exists_cylinderEquiv`: **the operators** are the same.
-/

open Complex EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Manifold MeasureTheory Set
open SeibergWitten.VortexLine
open FurtherProofs.InstantonKnot
open scoped ComplexConjugate ContDiff ENNReal Manifold Topology

noncomputable section

namespace SeibergWitten.VortexSurface

attribute [local instance] circleBorel borelSpace_circle

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {X : Y → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) Y → Y}
  {C : NormalGraph α J X E} {T : LinearTube e} {A : ℝ → ℂ →L[ℝ] ℂ} {p q : C.curve.Domain}

/-- The cylinder over a closed orbit is the cylinder over the circle of length one. -/
private theorem IsOrbitGraph.exists_isIdentification [T2Space C.curve.Domain]
    [IsManifold 𝓘(ℂ) ω C.curve.Domain] (h : IsOrbitGraph C T A p q) :
    ∃ j : OpenPartialHomeomorph (ℝ × Circle) (surface C.curve), j.source = univ ∧ j.target = univ ∧
      circleMetric.cylinder.IsIdentification (surfaceMetric C.isFramedCurve.isSurfaceField) j ∧
        ∀ ζ : ℂ, (j (circularPoint ζ) : C.curve.Domain) = endMap C.curve p 1 ζ := by
  let F (ζ : ℂ) : ℂ := chartAt ℂ p p + exp (-(2 * Real.pi * ((1 : ℤˣ) : ℤ) * ζ))
  have hF (ζ : ℂ) : HasDerivAt F (-(2 * Real.pi) * (F ζ - chartAt ℂ p p)) ζ :=
    ((((hasDerivAt_id ζ).const_mul (2 * Real.pi * ((1 : ℤˣ) : ℤ) : ℂ)).fun_neg.cexp).const_add
      _).congr_deriv (by simp [F]; ring)
  have hF0 (ζ : ℂ) : F ζ ≠ chartAt ℂ p p := by simp [F, exp_ne_zero]
  have hF1 (ζ : ℂ) : F ζ ∈ (chartAt ℂ p).target := h.chart_eq.2 ▸ mem_univ _
  have hΨ : endMap C.curve p 1 = (chartAt ℂ p).symm ∘ F := funext (endMap_eq C.curve p 1)
  have hv (ζ : ℂ) : endMap C.curve p 1 ζ ∈ C.curve.interior := by
    have h1 := (chartAt ℂ p).map_target (hF1 ζ)
    rw [h.chart_eq.1] at h1
    refine fun h2 => ?_
    rw [h.punctures_eq, hΨ] at h2
    rcases h2 with h2 | h2
    · exact hF0 ζ (((chartAt ℂ p).right_inv (hF1 ζ)).symm.trans (congrArg _ h2))
    · exact h1 h2
  have h1 := (isCoordinate_chart C.isFramedCurve.isSurfaceField p).comp isOpen_univ (E := F)
    (fun ζ _ => (hF ζ).differentiableAt.differentiableWithinAt)
    (fun ζ _ => by
      rw [(hF ζ).deriv]
      exact mul_ne_zero (by simp) (sub_ne_zero.2 (hF0 ζ)))
    fun ζ _ => ⟨hF1 ζ, mem_preimage.2 (mem_of_eq_of_mem (congrFun hΨ ζ).symm (hv ζ))⟩
  obtain ⟨j, hj, hjΨ, hj1, hj2, hj3⟩ := exists_openPartialHomeomorph_of_circularPoint isOpen_univ
    ⟨0, mem_univ _⟩ (fun ζ _ => hv ζ) (fun ζ _ => isLocalDiffeomorphAt_endMap (hF1 ζ))
    fun ζ ζ' _ _ => endMap_eq_endMap_iff (hF1 ζ) (hF1 ζ')
  refine ⟨j, eq_univ_of_forall fun x => (hj x).2 (mem_univ _), eq_univ_of_forall fun z => ?_,
    ⟨hj1, hj2, fun i x hx => ?_⟩, fun ζ => hjΨ ζ (mem_univ _)⟩
  · have hz : (z : C.curve.Domain) ∉ C.curve.punctures := z.2
    rw [← Finset.mem_coe, h.punctures_eq] at hz
    have hz' : (z : C.curve.Domain) ∈ (chartAt ℂ p).source := h.chart_eq.1 ▸ fun h => hz (.inr h)
    have h2 : j (circularPoint (endCoordinate C.curve p 1 z)) = z :=
      Subtype.ext ((hjΨ _ (mem_univ _)).trans (endMap_endCoordinate 1 hz' fun h => hz (.inl h)))
    exact h2 ▸ j.map_source ((hj _).2 (mem_univ _))
  · obtain ⟨ζ, rfl⟩ := circularPoint_surjective x
    have h2 := h1.mfderiv_eq (mem_univ ζ) i
    rw [← hΨ] at h2
    have h3 : conj (conj (deriv F ζ) * (conj (fieldInChart C.curve C.field p (F ζ)))⁻¹) = 1 := by
      rw [h.field_eq _ (hF0 ζ), (hF ζ).deriv, map_mul, map_inv₀, conj_conj]
      exact mul_inv_cancel₀ (mul_ne_zero (by simp) (sub_ne_zero.2 (hF0 ζ)))
    rw [h3, one_mul, ← hjΨ ζ (mem_univ _)] at h2
    exact (hj3 i ζ (mem_univ _)).trans h2

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- A term that does not depend on the derivatives. -/
private theorem exists_termOperator_eq {v : Parametrisation Y} [T1Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {Z : v.Domain → ℂ}
    (hZ : IsSurfaceField v σ l Z) {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} (hB : IsBoundedTerm v B)
    {β : surface v → ℂ →L[ℝ] ℂ} (hβ : ∀ (z : surface v) w, B z w = -β z w.1) :
    ∃ h : MemLp β ∞ (surfaceMetric hZ).volume, termOperator hZ hB =
      (MetricBundle.trivial (surfaceMetric hZ) ℂ).diracOperator ![.id ℝ ℂ, mulI]
        (fieldMulL _ β h) := by
  have h0 (z : surface v) : β z = -(B z).comp (.inl ℝ ℂ (ℂ × ℂ)) := by
    ext w
    simp [hβ]
  have h1 : Continuous fun z : surface v => B z :=
    hB.continuousOn.comp_continuous continuous_subtype_val fun z => z.2
  obtain ⟨K, hK⟩ := hB.exists_norm_le
  have h2 : MemLp β ∞ (surfaceMetric hZ).volume := by
    rw [funext h0]
    refine memLp_top_of_bound (h1.clm_comp continuous_const).neg.aestronglyMeasurable
      (K * ‖ContinuousLinearMap.inl ℝ ℂ (ℂ × ℂ)‖) (ae_of_all _ fun z => ?_)
    rw [norm_neg]
    exact ((B z).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right (hK z z.2) (norm_nonneg _))
  have hD := exists_termMap hZ hB.continuousOn hB.exists_norm_le
  refine ⟨h2, ContinuousLinearMap.ext fun L => ?_⟩
  rw [MetricBundle.diracOperator_eq_add, termOperator, sub_apply, sub_eq_add_neg]
  refine congrArg (_ + ·) (Lp.ext ?_)
  filter_upwards [Lp.coeFn_neg (hD.choose L), hD.choose_spec L, coeFn_fieldMulL h2
    ((MetricBundle.trivial (surfaceMetric hZ) ℂ).jetValue L)] with z k1 k2 k3
  rw [k1, Pi.neg_apply, k2, k3, hβ, neg_neg]
  rfl

/-- **The operators** on the cylinder over a closed orbit are those on the cylinder over the
circle. -/
theorem IsOrbitGraph.exists_cylinderEquiv [T2Space C.curve.Domain]
    [IsManifold 𝓘(ℂ) ω C.curve.Domain] (h : IsOrbitGraph C T A p q) :
    ∃ (a : SobolevField C.isFramedCurve.isSurfaceField ≃L[ℝ] CylinderSobolev)
      (b : SquareField C.isFramedCurve.isSurfaceField ≃L[ℝ] CylinderSquare),
      ∀ {f : ℝ × ℝ → ℂ →L[ℝ] ℂ} {B} (hB : IsBoundedTerm C.curve B), Continuous f →
        (∀ s t, f (s, t + 1) = f (s, t)) → (∃ K, ∀ x, ‖f x‖ ≤ K) →
        (∀ z ∈ C.curve.interior, ∀ w, let ζ := endCoordinate C.curve p 1 z
          B z w = -f (ζ.re, ζ.im) w.1) →
        ∀ K, b (termOperator C.isFramedCurve.isSurfaceField hB K) = periodicMap f (a K) := by
  have := C.compactSpace
  obtain ⟨j, hs, ht, hj, hjΨ⟩ := h.exists_isIdentification
  have hG := hj.trivial (V := ℂ)
  refine ⟨(hG.jetEquiv hs ht).toContinuousLinearEquiv, (hj.lpEquiv ℂ hs ht).toContinuousLinearEquiv,
    fun {f B} hB hf hf1 ⟨K₀, hK₀⟩ hBf K => ?_⟩
  have hc : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  have hm : Measurable fun x : ℝ × Circle => (x.1, arg x.2 / (2 * Real.pi)) :=
    measurable_fst.prodMk ((measurable_arg.comp (hc.measurable.comp measurable_snd)).div_const _)
  have hf' : MemLp (onCylinder f) ∞ circleMetric.cylinder.volume :=
    memLp_top_of_bound (hf.stronglyMeasurable.comp_measurable hm).aestronglyMeasurable K₀
      (ae_of_all _ fun x => hK₀ _)
  obtain ⟨hβ, h1⟩ := exists_termOperator_eq C.isFramedCurve.isSurfaceField hB fun z => hBf z z.2
  have h2 (x : ℝ × Circle) : onCylinder f x =
      let ζ := endCoordinate C.curve p 1 (j x)
      f (ζ.re, ζ.im) := by
    let ζ : ℂ := ⟨x.1, arg x.2 / (2 * Real.pi)⟩
    have h2 : circularPoint ζ = x := Prod.ext rfl ((congrArg Circle.exp
      (mul_div_cancel₀ _ Real.two_pi_pos.ne')).trans (Circle.exp_arg x.2))
    have h3 : (j x : C.curve.Domain) = endMap C.curve p 1 ζ := h2 ▸ hjΨ ζ
    obtain ⟨n, hn⟩ := exists_endCoordinate_endMap (v := C.curve) (p := p) (s := 1) (ζ := ζ)
      (h.chart_eq.2 ▸ mem_univ _)
    have h4 : Function.Periodic (fun t => f (x.1, t)) 1 := hf1 x.1
    rw [h3, hn]
    simpa [ζ, onCylinder] using (h4.sub_int_mul_eq n).symm
  rw [periodicMap, dif_pos hf', h1]
  exact (hG.diracOperator_jetEquiv hs ht _ hβ hf' h2 K).symm

end SeibergWitten.VortexSurface
