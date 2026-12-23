/-
Inverting along slices a map that is the identity on one slice.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Family.Trivialisation

/-!
# Inverses along slices

A differentiable function of a complex variable and parameters which is the variable itself at one
parameter is, near it, invertible in the variable, and the dilatation of the inverse is small.

## Main results

* `StableMappingClass.Moduli.exists_sliceInverse`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- **Inverse along the slices** of a map that is the identity on one of them. -/
theorem exists_sliceInverse {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {T : ℂ × P → ℂ} {O : Set (ℂ × P)} (hO : IsOpen O) (hT : ContDiffOn ℝ 1 T O) {z₀ : ℂ}
    (hz₀ : (z₀, (0 : P)) ∈ O) (h0 : ∀ z, (z, (0 : P)) ∈ O → T (z, 0) = z) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : OpenPartialHomeomorph (ℂ × P) (ℂ × P), (z₀, (0 : P)) ∈ e.source ∧ e.source ⊆ O ∧
      (∀ q, e q = (T q, q.2)) ∧ ∀ q ∈ e.target,
        ContDiffAt ℝ 1 (fun w => (e.symm (w, q.2)).1) q.1 ∧
          HasDilatationLE (fun w => (e.symm (w, q.2)).1) {q.1} ε := by
  set g : ℂ × P → ℂ × P := fun q => (T q, q.2)
  have hg : ContDiffOn ℝ 1 g O := hT.prodMk contDiffOn_snd
  -- the derivative of `g`
  let A : ℂ × P → ℂ →L[ℝ] ℂ := fun q => (fderiv ℝ T q).comp (ContinuousLinearMap.inl ℝ ℂ P)
  have hd : ∀ q ∈ O, HasFDerivAt T (fderiv ℝ T q) q := fun q hq =>
    ((hT.contDiffAt (hO.mem_nhds hq)).differentiableAt one_ne_zero).hasFDerivAt
  have hgd : ∀ q ∈ O, HasFDerivAt g ((fderiv ℝ T q).prod (ContinuousLinearMap.snd ℝ ℂ P)) q :=
    fun q hq => (hd q hq).prodMk hasFDerivAt_snd
  set η : ℝ := min (1 / 4) (ε / 4)
  have hη : 0 < η := by positivity
  have hA0 : A (z₀, 0) = ContinuousLinearMap.id ℝ ℂ := by
    refine ((hd _ hz₀).comp z₀ (hasFDerivAt_prodMk_left z₀ (0 : P))).unique
      ((hasFDerivAt_id (𝕜 := ℝ) z₀).congr_of_eventuallyEq ?_)
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hO.mem_nhds hz₀)] with z hz
    exact h0 z hz
  have hAc : ContinuousOn (fun q => ‖A q - ContinuousLinearMap.id ℝ ℂ‖) O :=
    (((hT.continuousOn_fderiv_of_isOpen hO le_rfl).clm_comp continuousOn_const).sub
      continuousOn_const).norm
  set O' : Set (ℂ × P) := O ∩ (fun q => ‖A q - ContinuousLinearMap.id ℝ ℂ‖) ⁻¹' Iio η
  have hO' : IsOpen O' := hAc.isOpen_inter_preimage hO isOpen_Iio
  have hz₀' : (z₀, (0 : P)) ∈ O' := ⟨hz₀, by simpa [hA0] using hη⟩
  have hAbij : ∀ q ∈ O', Bijective (A q) := fun q hq => by
    have hi : Injective (A q) := (injective_iff_map_eq_zero _).2 fun v hv => by
      have h := (A q - ContinuousLinearMap.id ℝ ℂ).le_of_opNorm_le (le_of_lt hq.2) v
      simp only [sub_apply, ContinuousLinearMap.id_apply, hv, zero_sub, norm_neg] at h
      have h4 : η ≤ 1 / 4 := min_le_left _ _
      exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v])
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := (A q).toLinearMap)).1 hi⟩
  have hgbij : ∀ q ∈ O', ∃ L : (ℂ × P) ≃L[ℝ] (ℂ × P), HasFDerivAt g (L : ℂ × P →L[ℝ] ℂ × P) q := by
    intro q hq
    set D := (fderiv ℝ T q).prod (ContinuousLinearMap.snd ℝ ℂ P)
    have hD : ∀ v : ℂ × P, D v = (A q v.1 + fderiv ℝ T q (0, v.2), v.2) := fun v => by
      refine Prod.ext ?_ rfl
      change fderiv ℝ T q v = fderiv ℝ T q (v.1, 0) + fderiv ℝ T q (0, v.2)
      rw [← map_add]
      simp
    have hb : Bijective D := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun v => ?_⟩
      · rw [hD, Prod.mk_eq_zero] at hv
        obtain ⟨h1, h2⟩ := hv
        rw [h2, show ((0 : ℂ), (0 : P)) = 0 from rfl, map_zero, add_zero] at h1
        exact Prod.ext ((hAbij q hq).1 (h1.trans (map_zero _).symm)) h2
      · obtain ⟨u, hu⟩ := (hAbij q hq).2 (v.1 - fderiv ℝ T q (0, v.2))
        exact ⟨(u, v.2), by rw [hD]; simp [hu]⟩
    exact ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.2 hb.1)
      (LinearMap.range_eq_top.2 hb.2), by
        rw [ContinuousLinearEquiv.coe_ofBijective]
        exact hgd q hq.1⟩
  obtain ⟨L₀, hL₀⟩ := hgbij _ hz₀'
  have hgc : ∀ q ∈ O, ContDiffAt ℝ 1 g q := fun q hq => hg.contDiffAt (hO.mem_nhds hq)
  set e₀ := (hgc _ hz₀).toOpenPartialHomeomorph g hL₀ one_ne_zero
  have he₀ : (e₀ : ℂ × P → ℂ × P) = g := (hgc _ hz₀).toOpenPartialHomeomorph_coe hL₀ one_ne_zero
  set e := e₀.restrOpen O' hO'
  have he : ∀ q, e q = g q := fun q => congrFun he₀ q
  refine ⟨e, ⟨(hgc _ hz₀).mem_toOpenPartialHomeomorph_source hL₀ one_ne_zero, hz₀'⟩,
    fun q hq => hq.2.1, he, fun q hq => ?_⟩
  have hmem : e.symm q ∈ O' := (e.map_target hq).2
  obtain ⟨L, hL⟩ := hgbij _ hmem
  have hLe : HasFDerivAt e (L : ℂ × P →L[ℝ] ℂ × P) (e.symm q) := by
    rwa [show (e : ℂ × P → ℂ × P) = g from funext he]
  have hce : ContDiffAt ℝ 1 e (e.symm q) := by
    rw [show (e : ℂ × P → ℂ × P) = g from funext he]
    exact hgc _ hmem.1
  have hcs : ContDiffAt ℝ 1 e.symm q := e.contDiffAt_symm hq hLe hce
  have hS : ContDiffAt ℝ 1 (fun w => (e.symm (w, q.2)).1) q.1 :=
    contDiffAt_fst.comp q.1 (hcs.comp (f := fun w : ℂ => (w, q.2)) q.1
      (contDiffAt_id.prodMk contDiffAt_const))
  refine ⟨hS, fun x hx M hM => ?_⟩
  obtain rfl : x = q.1 := hx
  have hMd : HasFDerivAt (fun w => (e.symm (w, q.2)).1) M q.1 := by
    rw [hM, mfderiv_eq_fderiv]
    exact (hS.differentiableAt one_ne_zero).hasFDerivAt
  -- the second entry does not move
  have hev : ∀ᶠ w in 𝓝 q.1, (w, q.2) ∈ e.target :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds hq)
  have hsnd : ∀ w, (w, q.2) ∈ e.target → e.symm (w, q.2) = ((e.symm (w, q.2)).1, q.2) ∧
      T ((e.symm (w, q.2)).1, q.2) = w := fun w hw => by
    have h := e.right_inv hw
    rw [he] at h
    have h2 : (e.symm (w, q.2)).2 = q.2 := (Prod.ext_iff.1 h).2
    have h3 : e.symm (w, q.2) = ((e.symm (w, q.2)).1, q.2) := Prod.ext rfl h2
    exact ⟨h3, (congrArg T h3).symm.trans (congrArg Prod.fst h)⟩
  have hpt : ((e.symm q).1, q.2) = e.symm q := (hsnd q.1 hq).1.symm
  have hcomp : ∀ v, A (e.symm q) (M v) = v := by
    have h1 : HasFDerivAt (fun w : ℂ => T (w, q.2)) (A (e.symm q)) (e.symm q).1 := by
      have h2 : HasFDerivAt T (fderiv ℝ T (e.symm q)) ((e.symm q).1, q.2) := by
        rw [hpt]
        exact hd _ hmem.1
      exact h2.comp (e.symm q).1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) (e.symm q).1 q.2)
    have h3 : HasFDerivAt (fun w => T ((e.symm (w, q.2)).1, q.2)) ((A (e.symm q)).comp M) q.1 :=
      HasFDerivAt.comp (g := fun w : ℂ => T (w, q.2)) q.1 h1 hMd
    have h4 := h3.unique ((hasFDerivAt_id (𝕜 := ℝ) q.1).congr_of_eventuallyEq
      (hev.mono fun w hw => (hsnd w hw).2))
    exact fun v => DFunLike.congr_fun h4 v
  exact dilatation_symm_le (le_of_lt hmem.2) (min_le_left _ _)
    (by linarith [min_le_right (1 / 4) (ε / 4)]) (hAbij _ hmem) hcomp

end StableMappingClass.Moduli
