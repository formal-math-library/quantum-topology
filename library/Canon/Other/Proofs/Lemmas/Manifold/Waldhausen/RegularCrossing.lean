import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelChart
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Retraction

/-!
# Regular values on a level

By the theorem of Morse and Sard almost every value of a smooth function is also regular for its
restriction to the regular part of a level of another function. So for almost every slope the
difference of a function and a multiple of another is regular, and independent of a third, where
the multiple does not vanish.

## Main results

* `Canon.volume_image_critical_onLevel_eq_zero`: the critical values on a level are null.
* `Canon.exists_regular_slope`: the slope.
-/

noncomputable section

open Set Filter MeasureTheory Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {U V : Set M} {a b m q : M → ℝ}

/-- The values at the interior points of a regular level at which the differential of a function
vanishes along the level form a null set. -/
theorem volume_image_critical_onLevel_eq_zero [SecondCountableTopology M] (hU : IsOpen U)
    (hq : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ q U) (hV : IsOpen V)
    (hb : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ b V) :
    volume (q '' {x | x ∈ U ∧ x ∈ V ∧ b x = 0 ∧ x ∉ (𝓡∂ 3).boundary M ∧
      (∃ w : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b x w ≠ (0 : ℝ)) ∧
      ∀ v : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b x v = (0 : ℝ) →
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) q x v = (0 : ℝ)}) = 0 := by
  refine measure_image_eq_zero_of_locally q fun z hz => ?_
  obtain ⟨hzU, hzV, hbz, hzi, ⟨w, hw⟩, -⟩ := hz
  obtain ⟨e, he, hze, hsub, heq⟩ :=
    exists_levelChart hV hb hzV ⟨w, fun h => absurd h hzi, hw⟩
  refine ⟨e.source, e.open_source.mem_nhds hze, ?_⟩
  let P : E2 →L[ℝ] E3 := LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[u 0, u 1, 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun a v => by ext i; fin_cases i <;> simp }
  set W : Set E3 := (𝓡∂ 3).symm ⁻¹' (e.target ∩ e.symm ⁻¹' U) ∩ {p | 0 < p 0}
  have hW : IsOpen W := ((e.isOpen_inter_preimage_symm hU).preimage
    (𝓡∂ 3).continuous_symm).inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))
  have hWs : W ⊆ (𝓡∂ 3).symm ⁻¹' e.target ∩ upperHalf := fun p hp =>
    ⟨hp.1.1, show (0 : ℝ) ≤ p 0 from hp.2.le⟩
  let φ : E2 → M := (e.symm ∘ (𝓡∂ 3).symm) ∘ P
  set O := P ⁻¹' W
  have hO : IsOpen O := hW.preimage P.continuous
  have hφ : ContMDiffOn 𝓘(ℝ, E2) (𝓡∂ 3) ∞ φ O :=
    ((contMDiffOn_chart_symm_model he).mono hWs).comp P.contDiff.contMDiff.contMDiffOn
      fun u hu => hu
  have hg : ContDiffOn ℝ ∞ (q ∘ φ) O := (hq.comp hφ fun u hu => hu.1.2).contDiffOn
  refine measure_mono_null ?_ (volume_image_critical_eq_zero hO hg)
  rintro _ ⟨x, ⟨⟨hxU, hxV, hbx, hxi, -, hx0⟩, hxe⟩, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : E2, P u = (e x).val := ⟨!₂[(e x).val 0, (e x).val 1], by
    ext i
    fin_cases i
    · simp [P]
    · simp [P]
    · simpa [P] using ((heq x hxe).trans hbx).symm⟩
  have hφu : φ u = x := by
    show e.symm ((𝓡∂ 3).symm (P u)) = x
    rw [hu, show (𝓡∂ 3).symm (e x).val = e x from (𝓡∂ 3).left_inv _, e.left_inv hxe]
  have huO : u ∈ O := by
    show P u ∈ W
    rw [hu]
    refine ⟨?_, lt_of_le_of_ne (e x).2 fun h => hxi ((mem_boundary_iff_chart_zero e hxe).2 h.symm)⟩
    show (𝓡∂ 3).symm (e x).val ∈ e.target ∩ e.symm ⁻¹' U
    rw [show (𝓡∂ 3).symm (e x).val = e x from (𝓡∂ 3).left_inv _]
    exact ⟨e.map_source hxe, by rwa [mem_preimage, e.left_inv hxe]⟩
  subst hφu
  refine ⟨u, ⟨huO, ?_⟩, rfl⟩
  have hφd : HasMFDerivAt 𝓘(ℝ, E2) (𝓡∂ 3) φ u (mfderiv 𝓘(ℝ, E2) (𝓡∂ 3) φ u) :=
    ((hφ.contMDiffAt (hO.mem_nhds huO)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hbd := ((hb.contMDiffAt (hV.mem_nhds hxV)).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    u hφd
  have hqd := ((hq.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    u hφd
  have hb0 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (b ∘ φ) u 0 := by
    refine (hasMFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds huO] with u' hu'
    have ht := (hWs hu').1
    show b (e.symm ((𝓡∂ 3).symm (P u'))) = 0
    rw [← heq _ (e.map_target ht), chart_symm_model_symm (hWs hu').2 ht]
    simp [P]
  rw [← mfderiv_eq_fderiv, hqd.mfderiv]
  exact ContinuousLinearMap.ext fun v =>
    hx0 _ (DFunLike.congr_fun (hasMFDerivAt_unique hbd hb0) v)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Where a function is a multiple of another that does not vanish, the differential of the
difference is a non-zero multiple of the differential of the quotient. -/
theorem mfderiv_sub_const_mul {x : M} (ha : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) a x)
    (hm : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) m x)
    (hq : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => a y / m y) x) {c : ℝ} (hx : m x ≠ 0)
    (hax : a x = c * m x) (v : E3) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => a y - c * m y) x v) =
      m x * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => a y / m y) x v) := by
  have h1 := ha.hasMFDerivAt.sub (hm.hasMFDerivAt.const_smul c)
  have h2 := (hm.hasMFDerivAt.mul hq.hasMFDerivAt).congr_of_eventuallyEq (f₁ := a) (by
    filter_upwards [hm.continuousAt.eventually_ne hx] with y hy
    simp only [Pi.mul_apply]
    field_simp)
  rw [show (fun y => a y - c * m y) = a - c • m from rfl, h1.mfderiv, h2.mfderiv]
  have hqx : a x / m x = c := by rw [hax]; field_simp
  show (m x * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => a y / m y) x v) +
    a x / m x * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) m x v)) -
      c * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) m x v) = _
  rw [hqx]
  ring

/-- Some slope in an interval makes the difference regular, and independent of a third function on
the interior of its level, at all zeros where the multiple does not vanish. -/
theorem exists_regular_slope [SecondCountableTopology M] (hU : IsOpen U)
    (ha : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ a U) (hm : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ m U)
    (hV : IsOpen V) (hb : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ b V) {l u : ℝ} (hlu : l < u) :
    ∃ c ∈ Ioo l u, ∀ x ∈ U, m x ≠ 0 → a x = c * m x →
      (∃ v : E3, (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => a y - c * m y) x v ≠ (0 : ℝ)) ∧
      (x ∈ V → b x = 0 → x ∉ (𝓡∂ 3).boundary M →
        (∃ w : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b x w ≠ (0 : ℝ)) →
          ∃ v : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b x v = (0 : ℝ) ∧
            mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => a y - c * m y) x v ≠ (0 : ℝ)) := by
  set W := U ∩ m ⁻¹' {0}ᶜ
  have hW : IsOpen W := hm.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  have hq : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y => a y / m y) W :=
    (ha.mono inter_subset_left).div₀ (hm.mono inter_subset_left) fun y hy => hy.2
  obtain ⟨c, hc, hc0⟩ := not_subset.1 fun hsub => by
    have := measure_mono_null (show Ioo l u ⊆ _ from hsub) (measure_union_null
      (volume_image_irregular_eq_zero hW hq) (volume_image_critical_onLevel_eq_zero hW hq hV hb))
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  rw [mem_union, not_or] at hc0
  refine ⟨c, hc, fun x hx hmx hax => ?_⟩
  have hxW : x ∈ W := ⟨hx, hmx⟩
  have hqx : a x / m x = c := by rw [hax]; field_simp
  have key : ∀ v : E3, (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => a y - c * m y) x v) = 0 →
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => a y / m y) x v) = 0 := fun v h => by
    rw [mfderiv_sub_const_mul ((ha.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      ((hm.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      ((hq.contMDiffAt (hW.mem_nhds hxW)).mdifferentiableAt (by simp)) hmx hax v] at h
    exact (mul_eq_zero.1 h).resolve_left hmx
  refine ⟨?_, fun hxV hbx hxi hb0 => ?_⟩
  · by_contra! hall
    exact hc0.1 ⟨x, ⟨hxW, fun v hv => key v (hall v hv)⟩, hqx⟩
  · by_contra! hall
    exact hc0.2 ⟨x, ⟨hxW, hxV, hbx, hxi, hb0, fun v hv => key v (hall v hv)⟩, hqx⟩

end Canon

end
