import Canon.Other.Proofs.Lemmas.Analysis.PoincareLemma
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.WeakConstancy

/-!
# Weak primitives under linear maps and isometries

Weak primitives restrict to smaller open sets, subtract, and commute with linear maps of the
values. An isometry of hyperbolic space keeps null sets and local integrability of forms, and
transports the Poincaré lemma to sets that are convex after the isometry.

## Main results

* `Canon.EquivariantForm.IsWeakPrimitive.sub`
* `Canon.EquivariantForm.locallyIntegrableOn_pullback`
* `Canon.EquivariantForm.exists_extDeriv_eq_of_convex_preimage`
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

-- for the norm on maps into alternating maps
set_option maxSynthPendingDepth 3

namespace Canon.EquivariantForm

open UpperHalfSpace3

/-- A locally integrable function times a continuous one with compact support in its domain is
integrable. -/
theorem integrable_smul_of_locallyIntegrableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Space} {f : Space → E} (hf : LocallyIntegrableOn f U) {p : Space → ℝ}
    (hp : Continuous p) (hc : HasCompactSupport p) (hs : tsupport p ⊆ U) :
    Integrable fun v => p v • f v :=
  ((hf.integrableOn_compact_subset hs hc).continuousOn_smul hp.continuousOn hc)
    |>.integrable_of_forall_notMem_eq_zero fun v hv => by
      simp [image_eq_zero_of_notMem_tsupport hv]

namespace IsWeakPrimitive

variable {q : ℕ} {U V : Set Space} {α α' : Form (q + 1)} {η η' : Form q}

/-- A weak primitive restricts. -/
theorem mono (h : IsWeakPrimitive U α η) (hVU : V ⊆ U) : IsWeakPrimitive V α η :=
  ⟨fun u => (h.1 u).mono_set hVU, fun φ hφ hc hs => h.2 φ hφ hc (hs.trans hVU)⟩

/-- A weak primitive depends on the form only on the set. -/
theorem congr (h : IsWeakPrimitive U α η) (he : EqOn α α' U) : IsWeakPrimitive U α' η := by
  refine ⟨h.1, fun φ hφ hc hs u => ?_⟩
  rw [← h.2 φ hφ hc hs u]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  by_cases hv : v ∈ tsupport φ
  · simp only [he (hs hv)]
  · simp [image_eq_zero_of_notMem_tsupport hv]

/-- Weak primitives subtract. -/
theorem sub (h : IsWeakPrimitive U α η) (h' : IsWeakPrimitive U α' η')
    (hα : ∀ u, LocallyIntegrableOn (fun v => α v u) U)
    (hα' : ∀ u, LocallyIntegrableOn (fun v => α' v u) U) :
    IsWeakPrimitive U (fun v => α v - α' v) fun v => η v - η' v := by
  refine ⟨fun u => (h.1 u).sub (h'.1 u), fun φ hφ hc hs u => ?_⟩
  simp only [ContinuousAlternatingMap.sub_apply, smul_sub]
  have hd : ∀ j, Continuous (fun v => fderiv ℝ φ v (u j)) ∧
      HasCompactSupport (fun v => fderiv ℝ φ v (u j)) ∧
        tsupport (fun v => fderiv ℝ φ v (u j)) ⊆ U := fun j =>
    ⟨(hφ.continuous_fderiv (by simp)).clm_apply continuous_const, hc.fderiv_apply ℝ (u j),
      (tsupport_fderiv_apply_subset ℝ (u j)).trans hs⟩
  have hi : ∀ {θ : Form (q + 1)}, (∀ u, LocallyIntegrableOn (fun v => θ v u) U) →
      Integrable fun v => φ v • θ v u := fun hθ =>
    integrable_smul_of_locallyIntegrableOn (hθ u) hφ.continuous hc hs
  rw [integral_sub (hi hα) (hi hα'), h.2 φ hφ hc hs u, h'.2 φ hφ hc hs u, neg_sub_neg,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sub
      (integrable_smul_of_locallyIntegrableOn (h.1 _) (hd j).1 (hd j).2.1 (hd j).2.2)
      (integrable_smul_of_locallyIntegrableOn (h'.1 _) (hd j).1 (hd j).2.1 (hd j).2.2),
    smul_sub, neg_sub]

/-- A weak primitive commutes with a linear map of the values. -/
theorem map (h : IsWeakPrimitive U α η) (hα : ∀ u, LocallyIntegrableOn (fun v => α v u) U)
    (L : Sl2 →L[ℝ] Sl2) :
    IsWeakPrimitive U (fun v => L.compContinuousAlternatingMap (α v))
      fun v => L.compContinuousAlternatingMap (η v) := by
  refine ⟨fun u v hv => ?_, fun φ hφ hc hs u => ?_⟩
  · obtain ⟨N, hN, hi⟩ := h.1 u v hv
    exact ⟨N, hN, L.integrable_comp hi⟩
  simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    ← map_smul]
  rw [L.integral_comp_comm (integrable_smul_of_locallyIntegrableOn (hα u) hφ.continuous hc hs),
    h.2 φ hφ hc hs u, map_neg, _root_.map_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul, L.integral_comp_comm (integrable_smul_of_locallyIntegrableOn (h.1 _)
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ (u j))
    ((tsupport_fderiv_apply_subset ℝ (u j)).trans hs))]

end IsWeakPrimitive

variable (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)

/-- An isometry of the upper half-space has no critical points. -/
theorem fderiv_chartMap_inv {v : Space} (hv : v ∈ upperHalf) (u : Space) :
    fderiv ℝ (chartMap γ) (chartMap γ⁻¹ v) (fderiv ℝ (chartMap γ⁻¹) v u) = u := by
  have h : ∀ w ∈ upperHalf, chartMap γ (chartMap γ⁻¹ w) = w := fun w hw => by
    rw [← chartMap_mul, mul_inv_cancel, chartMap_one hw]
  have hd : ∀ (δ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {w : Space}, w ∈ upperHalf →
      DifferentiableAt ℝ (chartMap δ) w := fun δ w hw =>
    ((contDiffOn_chartMap δ).differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalf.mem_nhds hw)
  have := fderiv_comp v (hd γ (mapsTo_chartMap γ⁻¹ hv)) (hd γ⁻¹ hv)
  have he : chartMap γ ∘ chartMap γ⁻¹ =ᶠ[𝓝 v] id :=
    Filter.eventually_of_mem (isOpen_upperHalf.mem_nhds hv) h
  rw [he.fderiv_eq, fderiv_id] at this
  exact DFunLike.congr_fun this.symm u

/-- An isometry of the upper half-space keeps null sets. -/
theorem ae_comp_chartMap {P : Space → Prop} (hP : ∀ᵐ v : Space, P v) :
    ∀ᵐ v : Space, v ∈ upperHalf → P (chartMap γ v) := by
  rw [ae_iff] at hP ⊢
  refine measure_mono_null (fun v hv => ?_)
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (((contDiffOn_chartMap γ⁻¹).differentiableOn (by simp)).mono
        (inter_subset_left (t := {v | ¬ P v})))
      (measure_mono_null inter_subset_right hP))
  simp only [mem_ofPred_eq, Classical.not_imp] at hv
  exact ⟨chartMap γ v, ⟨mapsTo_chartMap γ hv.1, hv.2⟩,
    by rw [← chartMap_mul, inv_mul_cancel, chartMap_one hv.1]⟩

/-- The pullback of a locally integrable one-form is locally integrable. -/
theorem locallyIntegrableOn_pullback {U : Set Space} (hU : IsOpen U) {θ : Form 1}
    (hθ : ∀ u, LocallyIntegrableOn (fun v => θ v u) U) (u : Fin 1 → Space) :
    LocallyIntegrableOn (fun v => (θ (chartMap γ v)).compContinuousLinearMap
      (fderiv ℝ (chartMap γ) v) u) (upperHalf ∩ chartMap γ ⁻¹' U) := by
  have hopen := (contDiffOn_chartMap γ).continuousOn.isOpen_inter_preimage isOpen_upperHalf hU
  have hk : ∀ k : Fin 3, LocallyIntegrableOn
      (fun v => fderiv ℝ (chartMap γ) v (u 0) k • θ (chartMap γ v) ![EuclideanSpace.single k 1])
      (upperHalf ∩ chartMap γ ⁻¹' U) := fun k =>
    (locallyIntegrableOn_comp_chartMap γ hU (hθ _)).continuousOn_smul hopen.isLocallyClosed
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn
        ((((contDiffOn_chartMap γ).continuousOn_fderiv_of_isOpen isOpen_upperHalf
          (by simp)).clm_apply continuousOn_const).mono inter_subset_left))
  intro v hv
  choose N hN hi using fun k => hk k v hv
  refine ⟨⋂ k, N k, Filter.iInter_mem.2 hN, ?_⟩
  have := integrable_finsetSum Finset.univ
    (f := fun k v =>
      fderiv ℝ (chartMap γ) v (u 0) k • θ (chartMap γ v) ![EuclideanSpace.single k 1])
    (μ := volume.restrict (⋂ k, N k)) fun k _ => (hi k).mono_set (iInter_subset N k)
  refine this.congr (ae_of_all _ fun w => ?_)
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [show fderiv ℝ (chartMap γ) w ∘ u = ![fderiv ℝ (chartMap γ) w (u 0)] from
      funext fun i => by fin_cases i; rfl]
  exact (apply_eq_sum_coord _ _).symm

/-- The Poincaré lemma for one-forms on a set that is convex after an isometry. -/
theorem exists_extDeriv_eq_of_convex_preimage {U : Set Space} (hU : IsOpen U)
    (hUU : U ⊆ upperHalf) (hconv : Convex ℝ (upperHalf ∩ chartMap γ ⁻¹' U)) {ζ : Form 1}
    (hζ : ContDiffOn ℝ ∞ ζ U) (hclosed : ∀ v ∈ U, extDeriv ζ v = 0) :
    ∃ η : Form 0, ContDiffOn ℝ ∞ η U ∧ ∀ v ∈ U, extDeriv η v = ζ v := by
  set Φ := chartMap γ with hΦ
  set Ψ := chartMap γ⁻¹ with hΨ
  set S := upperHalf ∩ Φ ⁻¹' U
  rcases U.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨fun _ => 0, contDiffOn_const, fun v hv => hv.elim⟩
  have hΦΨ : ∀ v ∈ upperHalf, Φ (Ψ v) = v := fun v hv => by
    rw [hΦ, hΨ, ← chartMap_mul, mul_inv_cancel, chartMap_one hv]
  have hmaps : MapsTo Ψ U S := fun v hv =>
    ⟨mapsTo_chartMap _ (hUU hv), by rw [mem_preimage, hΦΨ v (hUU hv)]; exact hv⟩
  have hS : IsOpen S := (contDiffOn_chartMap γ).continuousOn.isOpen_inter_preimage
    isOpen_upperHalf hU
  have hat : ∀ (δ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {v : Space}, v ∈ upperHalf →
      ContDiffAt ℝ ∞ (chartMap δ) v := fun δ v hv =>
    (contDiffOn_chartMap δ).contDiffAt (isOpen_upperHalf.mem_nhds hv)
  have hsm : ContDiffOn ℝ ∞
      (fun v => (ζ (Φ v)).compContinuousLinearMap (fderiv ℝ Φ v)) S := by
    let E := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Space) (F := Sl2)
      (0 : Fin 1)).toContinuousLinearEquiv
    refine ((E.contDiff.comp_contDiffOn (((E.symm.contDiff.comp_contDiffOn hζ).comp
      ((contDiffOn_chartMap γ).mono inter_subset_left) fun v hv => hv.2).clm_comp
        (((contDiffOn_chartMap γ).fderiv_of_isOpen isOpen_upperHalf (m := ∞) (by simp)).mono
          inter_subset_left)))).congr fun v _ => ?_
    ext1 u
    show ζ (Φ v) (fderiv ℝ Φ v ∘ u) = _
    simp only [Function.comp_apply, E]
    rw [show fderiv ℝ Φ v ∘ u = ![fderiv ℝ Φ v (u 0)] from funext fun i => by fin_cases i; rfl]
    conv_lhs => rw [← E.apply_symm_apply (ζ (Φ v))]
    rfl
  obtain ⟨η, hη, hdη⟩ := exists_extDeriv_eq hS (hconv.starConvex (hmaps hz)) hsm fun v hv => by
    rw [extDeriv_pullback (r := ∞)
      ((hζ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hv.2)) (hat γ hv.1)
      (by simp; exact WithTop.coe_le_coe.2 le_top), hclosed _ hv.2]
    ext1 u
    rfl
  refine ⟨fun v => η (Ψ v), hη.comp ((contDiffOn_chartMap γ⁻¹).mono hUU) hmaps, fun v hv => ?_⟩
  rw [show (fun v => η (Ψ v)) = fun v => (η (Ψ v)).compContinuousLinearMap (fderiv ℝ Ψ v) from
      funext fun v => by
        ext1 u
        exact congrArg (η (Ψ v)) (Subsingleton.elim _ _),
    extDeriv_pullback (r := ∞)
      ((hη.differentiableOn (by simp)).differentiableAt (hS.mem_nhds (hmaps hv)))
      (hat γ⁻¹ (hUU hv)) (by simp; exact WithTop.coe_le_coe.2 le_top), hdη _ (hmaps hv)]
  ext1 u
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [hΦΨ v (hUU hv)]
  exact congrArg (ζ v) (funext fun j => fderiv_chartMap_inv γ (hUU hv) (u j))

end Canon.EquivariantForm

end
