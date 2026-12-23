/-
The defect of holomorphy of the fields which freeze families of coordinates.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Coordinates
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Forms
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Fields which freeze coordinates

A family of holomorphic coordinates of a path of curves determines, in a chart of the curve of one
time, the velocity which keeps the coordinates constant to first order.  Two families of
coordinates of the same curves have the same Beltrami coefficient at every time; its derivative
is `∂̄` of both velocities, so these differ by a holomorphic field.

## Main results

* `FarTopology.ConformalBlocks.freezingField`: the velocity.
* `FarTopology.ConformalBlocks.PointedCurve.wirtingerBar_freezingField_eq`: the defects agree.
-/

open BordismB Set Filter StableMappingClass.Moduli
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The time derivative of the Wirtinger derivatives of a smooth family. -/
theorem hasDerivAt_wirtingerBar_family {G : ℝ × ℂ → ℂ} {P : Set (ℝ × ℂ)} (hP : IsOpen P)
    (hG : ContDiffOn ℝ ∞ G P) {t : ℝ} {w : ℂ} (hw : (t, w) ∈ P) :
    HasDerivAt (fun τ => wirtingerBar (fun u => G (τ, u)) w)
        (wirtingerBar (fun u => deriv (fun τ => G (τ, u)) t) w) t ∧
      DifferentiableAt ℝ (fun τ => wirtinger (fun u => G (τ, u)) w) t ∧
      ContDiffAt ℝ ∞ (fun u => deriv (fun τ => G (τ, u)) t) w := by
  set D : ℝ × ℂ → (ℝ × ℂ →L[ℝ] ℂ) := fderiv ℝ G
  have hd : ∀ q ∈ P, HasFDerivAt G (D q) q := fun q hq =>
    ((hG.differentiableOn (by simp)).differentiableAt (hP.mem_nhds hq)).hasFDerivAt
  have hDs : ContDiffAt ℝ ∞ D (t, w) :=
    (hG.contDiffAt (hP.mem_nhds hw)).fderiv_right le_rfl
  set L := fderiv ℝ D (t, w)
  have hL : HasFDerivAt D L (t, w) := (hDs.differentiableAt (by simp)).hasFDerivAt
  have hsymm : ∀ a b, L a b = L b a :=
    second_derivative_symmetric_of_eventually (eventually_of_mem (hP.mem_nhds hw) hd) hL
  -- derivatives in the point at the nearby times
  have hsl : ∀ v : ℂ, HasDerivAt (fun τ => fderiv ℝ (fun u => G (τ, u)) w v)
      (L (1, 0) (0, v)) t := fun v => by
    have h1 : HasFDerivAt (fun q => D q (0, v))
        ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), v)).comp L) (t, w) :=
      (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), v)).hasFDerivAt.comp (t, w) hL
    refine (h1.comp_hasDerivAt t (f := fun τ : ℝ => (τ, w))
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t w))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hP.mem_nhds hw)] with τ hτ
    exact DFunLike.congr_fun
      ((hd (τ, w) hτ).comp w (hasFDerivAt_prodMk_right τ w)).fderiv v
  have hev : (fun u => deriv (fun τ => G (τ, u)) t) =ᶠ[𝓝 w] fun u => D (t, u) (1, 0) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hP.mem_nhds hw)] with u hu
    exact ((hd (t, u) hu).comp_hasDerivAt t (f := fun τ : ℝ => (τ, u))
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t u))).deriv
  have hF : HasFDerivAt (fun u => D (t, u) (1, 0))
      (((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℂ))).comp L).comp
        (ContinuousLinearMap.inr ℝ ℝ ℂ)) w :=
    ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℂ))).hasFDerivAt.comp (t, w) hL).comp w
      (hasFDerivAt_prodMk_right t w)
  refine ⟨?_, ?_, ?_⟩
  · rw [(wirtinger_congr hev).2, wirtingerBar, hF.fderiv]
    show HasDerivAt _ ((L (0, 1) (1, 0) + Complex.I * L (0, Complex.I) (1, 0)) / 2) t
    rw [hsymm (0, 1), hsymm (0, Complex.I)]
    exact ((hsl 1).add ((hsl Complex.I).const_mul Complex.I)).div_const 2
  · exact (((hsl 1).sub ((hsl Complex.I).const_mul Complex.I)).div_const 2).differentiableAt
  · exact ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℂ))).contDiff.contDiffAt.comp w
      (hDs.comp w (contDiffAt_const.prodMk contDiffAt_id))).congr_of_eventuallyEq hev

variable {S : MarkedSurface} {m : ℕ}

/-- The velocity, read in the chart `e`, which keeps the family `z` of coordinates constant to
first order at time `t`. -/
def freezingField (z : ℝ → S.surface.carrier → ℂ) (t : ℝ)
    (e : OpenPartialHomeomorph S.surface.carrier ℂ) (w : ℂ) : ℂ :=
  -(deriv (fun τ => z τ (e.symm w)) t / deriv (fun u => z t (e.symm u)) w)

namespace PointedCurve

variable {c : ℝ → PointedCurve S m} {t : ℝ} {z z' : ℝ → S.surface.carrier → ℂ}
  {O O' : Set (ℝ × S.surface.carrier)} {e : OpenPartialHomeomorph S.surface.carrier ℂ} {w : ℂ}

/-- A family of coordinates, read in a chart of one time, is smooth. -/
theorem contDiffOn_family_chart (he : e ∈ (c t).complexStructure.chartedSpace.atlas)
    (hO : IsOpen O)
    (hz : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × S.surface.carrier => z q.1 q.2) O) :
    IsOpen {q : ℝ × ℂ | q.2 ∈ e.target ∧ (q.1, e.symm q.2) ∈ O} ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => z q.1 (e.symm q.2))
        {q : ℝ × ℂ | q.2 ∈ e.target ∧ (q.1, e.symm q.2) ∈ O} := by
  have hs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm e.target :=
    contMDiffOn_symm_of_bijective ((c t).complexStructure.contMDiffOn_chart e he) fun y hy =>
      bijective_coordinateDifferential_of_preservesAt
        ((c t).complexStructure.preservesAt_chart e he y hy)
  set j : ℝ × ℂ → ℝ × S.surface.carrier := fun q => (q.1, e.symm q.2)
  have hj : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ j (univ ×ˢ e.target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hs.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
  have hPe : {q : ℝ × ℂ | q.2 ∈ e.target ∧ (q.1, e.symm q.2) ∈ O} =
      (univ ×ˢ e.target) ∩ j ⁻¹' O := by
    ext q
    simp [j]
  rw [hPe]
  exact ⟨hj.continuousOn.isOpen_inter_preimage (isOpen_univ.prod e.open_target) hO,
    contMDiffOn_iff_contDiffOn.1 (hz.comp (hj.mono inter_subset_left) fun q hq => hq.2)⟩

/-- **Families of coordinates of the same curves have the same Beltrami coefficient.** -/
theorem wirtingerBar_mul_wirtinger_eq {τ : ℝ} (he : e ∈ (c t).complexStructure.chartedSpace.atlas)
    (hw : w ∈ e.target)
    (hz : (c τ).complexStructure.IsHolomorphicOn (z τ) {e.symm w})
    (hz' : (c τ).complexStructure.IsHolomorphicOn (z' τ) {e.symm w}) :
    wirtingerBar (fun u => z τ (e.symm u)) w * wirtinger (fun u => z' τ (e.symm u)) w =
      wirtinger (fun u => z τ (e.symm u)) w * wirtingerBar (fun u => z' τ (e.symm u)) w := by
  let := (c τ).complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := (c τ).complexStructure.isRiemannSurface
  set y := e.symm w
  set χ := chartAt ℂ y
  have hyχ : y ∈ χ.source := mem_chart_source ℂ y
  have hs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm e.target :=
    contMDiffOn_symm_of_bijective ((c t).complexStructure.contMDiffOn_chart e he) fun y hy =>
      bijective_coordinateDifferential_of_preservesAt
        ((c t).complexStructure.preservesAt_chart e he y hy)
  have hψ : DifferentiableAt ℝ (fun u => χ (e.symm u)) w :=
    mdifferentiableAt_iff_differentiableAt.1
      (((((c τ).complexStructure.contMDiffOn_chart χ (chart_mem_atlas ℂ y)).contMDiffAt
        (χ.open_source.mem_nhds hyχ)).comp w
          (hs.contMDiffAt (e.open_target.mem_nhds hw))).mdifferentiableAt (by simp))
  have key : ∀ {f : S.surface.carrier → ℂ}, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y →
      ∃ a, wirtingerBar (fun u => f (e.symm u)) w =
          a * wirtingerBar (fun u => χ (e.symm u)) w ∧
        wirtinger (fun u => f (e.symm u)) w = a * wirtinger (fun u => χ (e.symm u)) w := by
    intro f hf
    have hh : DifferentiableAt ℂ (f ∘ χ.symm) (χ y) := by
      refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ)) _ ?_
        (((contMDiffOn_symm_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (n := ω) y)).contMDiffAt
          (χ.open_target.mem_nhds (χ.map_source hyχ))).mdifferentiableAt (by simp)))
      rwa [χ.left_inv hyχ]
    have hev : (fun u => f (e.symm u)) =ᶠ[𝓝 w] (f ∘ χ.symm) ∘ fun u => χ (e.symm u) := by
      filter_upwards [(e.continuousAt_symm hw).preimage_mem_nhds
        (χ.open_source.mem_nhds hyχ)] with u hu
      exact congrArg f (χ.left_inv hu).symm
    obtain ⟨h1, h2⟩ := wirtinger_comp (f := f ∘ χ.symm) (g := fun u => χ (e.symm u)) (z := w)
      (hh.restrictScalars ℝ) hψ
    obtain ⟨h3, h4⟩ := wirtinger_of_differentiableAt hh
    refine ⟨deriv (f ∘ χ.symm) (χ y), ?_, ?_⟩
    · rw [(wirtinger_congr hev).2, h2, h3, h4, zero_mul, add_zero]
    · rw [(wirtinger_congr hev).1, h1, h3, h4, zero_mul, add_zero]
  obtain ⟨a, h1, h2⟩ := key (hz y rfl)
  obtain ⟨b, h3, h4⟩ := key (hz' y rfl)
  rw [h1, h2, h3, h4]
  ring

/-- The derivative in the chart of the coordinates of the time of the chart is their `∂`. -/
theorem differentiableAt_coordinates (he : e ∈ (c t).complexStructure.chartedSpace.atlas)
    (hw : w ∈ e.target) (hz : (c t).complexStructure.IsHolomorphicOn (z t) {e.symm w}) :
    DifferentiableAt ℂ (fun u => z t (e.symm u)) w := by
  let := (c t).complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := (c t).complexStructure.isRiemannSurface
  have he' : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.surface.carrier :=
    IsManifold.subset_maximalAtlas he
  have hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (z t) (e.symm w) := hz _ rfl
  have hes : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm w :=
    ((contMDiffOn_symm_of_mem_maximalAtlas he').contMDiffAt
      (e.open_target.mem_nhds hw)).mdifferentiableAt (by simp)
  exact mdifferentiableAt_iff_differentiableAt.1 (hf.comp w hes)

/-- The velocity which freezes a family is smooth where the coordinates are regular. -/
theorem contDiffAt_freezingField (he : e ∈ (c t).complexStructure.chartedSpace.atlas)
    (hO : IsOpen O)
    (hz : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × S.surface.carrier => z q.1 q.2) O)
    (hhol : ∀ τ, (c τ).complexStructure.IsHolomorphicOn (z τ) {y | (τ, y) ∈ O})
    (hw : w ∈ e.target) (hwO : (t, e.symm w) ∈ O)
    (hreg : deriv (fun u => z t (e.symm u)) w ≠ 0) :
    ContDiffAt ℝ ∞ (freezingField z t e) w := by
  obtain ⟨hP, hG⟩ := contDiffOn_family_chart he hO hz
  have h1 := (hasDerivAt_wirtingerBar_family hP hG (t := t) (w := w) ⟨hw, hwO⟩).2.2
  have hev : ∀ᶠ u in 𝓝 w, u ∈ e.target ∧ (t, e.symm u) ∈ O :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually_mem
      (hP.mem_nhds (show (t, w) ∈ _ from ⟨hw, hwO⟩))
  have hZ : AnalyticAt ℂ (fun u => z t (e.symm u)) w := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hev] with u hu
    exact differentiableAt_coordinates he hu.1 fun y hy => hhol t y (by
      rw [mem_singleton_iff] at hy
      exact hy ▸ hu.2)
  exact (h1.mul (((hZ.deriv.inv hreg).contDiffAt (n := ∞)).restrict_scalars ℝ)).neg
    |>.congr_of_eventuallyEq (.of_forall fun u => by
      simp [freezingField, div_eq_mul_inv])

/-- **The defects of two freezing velocities agree.** -/
theorem wirtingerBar_freezingField_eq (he : e ∈ (c t).complexStructure.chartedSpace.atlas)
    (hO : IsOpen O) (hO' : IsOpen O')
    (hz : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × S.surface.carrier => z q.1 q.2) O)
    (hz' : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × S.surface.carrier => z' q.1 q.2) O')
    (hhol : ∀ τ, (c τ).complexStructure.IsHolomorphicOn (z τ) {y | (τ, y) ∈ O})
    (hhol' : ∀ τ, (c τ).complexStructure.IsHolomorphicOn (z' τ) {y | (τ, y) ∈ O'})
    (hw : w ∈ e.target) (hwO : (t, e.symm w) ∈ O) (hwO' : (t, e.symm w) ∈ O')
    (hreg : deriv (fun u => z t (e.symm u)) w ≠ 0)
    (hreg' : deriv (fun u => z' t (e.symm u)) w ≠ 0) :
    wirtingerBar (freezingField z t e) w = wirtingerBar (freezingField z' t e) w := by
  -- `∂̄` of a freezing velocity
  have key : ∀ {z : ℝ → S.surface.carrier → ℂ} {O : Set (ℝ × S.surface.carrier)}, IsOpen O →
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        (fun q : ℝ × S.surface.carrier => z q.1 q.2) O →
      (∀ τ, (c τ).complexStructure.IsHolomorphicOn (z τ) {y | (τ, y) ∈ O}) →
      (t, e.symm w) ∈ O → deriv (fun u => z t (e.symm u)) w ≠ 0 →
      wirtingerBar (freezingField z t e) w =
        -(wirtingerBar (fun u => deriv (fun τ => z τ (e.symm u)) t) w *
          (deriv (fun u => z t (e.symm u)) w)⁻¹) := by
    intro z O hO hz hhol hwO hreg
    obtain ⟨hP, hG⟩ := contDiffOn_family_chart he hO hz
    have h1 := (hasDerivAt_wirtingerBar_family hP hG (t := t) (w := w) ⟨hw, hwO⟩).2.2
    have hev : ∀ᶠ u in 𝓝 w, u ∈ e.target ∧ (t, e.symm u) ∈ O :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually_mem
        (hP.mem_nhds (show (t, w) ∈ _ from ⟨hw, hwO⟩))
    have hZ : AnalyticAt ℂ (fun u => z t (e.symm u)) w := by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards [hev] with u hu
      exact differentiableAt_coordinates he hu.1 fun y hy => hhol t y (by
        rw [mem_singleton_iff] at hy
        exact hy ▸ hu.2)
    have hd1 := h1.differentiableAt (by simp)
    have hd2 := (hZ.deriv.inv hreg).differentiableAt
    have hm := (wirtinger_mul hd1 (hd2.restrictScalars ℝ)).2
    rw [(wirtinger_of_differentiableAt hd2).2, mul_zero, add_zero] at hm
    have hn : wirtingerBar (fun u => -1 * (deriv (fun τ => z τ (e.symm u)) t *
        (deriv (fun u => z t (e.symm u)) u)⁻¹)) w = -1 * wirtingerBar (fun u =>
        deriv (fun τ => z τ (e.symm u)) t * (deriv (fun u => z t (e.symm u)) u)⁻¹) w :=
      (wirtinger_const_mul (-1) (hd1.mul (hd2.restrictScalars ℝ))).2
    simp only [Pi.inv_apply] at hm
    rw [hm] at hn
    rw [show freezingField z t e = fun u => -1 * (deriv (fun τ => z τ (e.symm u)) t *
      (deriv (fun u => z t (e.symm u)) u)⁻¹) from funext fun u => by
        simp [freezingField, div_eq_mul_inv], hn]
    ring
  rw [key hO hz hhol hwO hreg, key hO' hz' hhol' hwO' hreg']
  obtain ⟨hP, hG⟩ := contDiffOn_family_chart he hO hz
  obtain ⟨hP', hG'⟩ := contDiffOn_family_chart he hO' hz'
  obtain ⟨hA, hB, -⟩ := hasDerivAt_wirtingerBar_family hP hG (t := t) (w := w) ⟨hw, hwO⟩
  obtain ⟨hA', hB', -⟩ := hasDerivAt_wirtingerBar_family hP' hG' (t := t) (w := w) ⟨hw, hwO'⟩
  have hev : (fun τ => wirtingerBar (fun u => z τ (e.symm u)) w *
      wirtinger (fun u => z' τ (e.symm u)) w) =ᶠ[𝓝 t]
      fun τ => wirtinger (fun u => z τ (e.symm u)) w * wirtingerBar (fun u => z' τ (e.symm u)) w := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hO.mem_nhds hwO), (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hO'.mem_nhds hwO')] with τ h h'
    exact wirtingerBar_mul_wirtinger_eq he hw
      (fun y hy => hhol τ y (by rw [mem_singleton_iff] at hy; exact hy ▸ h))
      fun y hy => hhol' τ y (by rw [mem_singleton_iff] at hy; exact hy ▸ h')
  have hd := ((hA.mul hB'.hasDerivAt).congr_of_eventuallyEq hev.symm).unique
    (hB.hasDerivAt.mul hA')
  have h0 := wirtinger_of_differentiableAt (differentiableAt_coordinates (z := z) he hw
    fun y hy => hhol t y (by rw [mem_singleton_iff] at hy; exact hy ▸ hwO))
  have h0' := wirtinger_of_differentiableAt (differentiableAt_coordinates (z := z') he hw
    fun y hy => hhol' t y (by rw [mem_singleton_iff] at hy; exact hy ▸ hwO'))
  simp only [h0.1, h0.2, h0'.1, h0'.2, zero_mul, add_zero, mul_zero, zero_add] at hd
  field_simp
  linear_combination (-1) * hd

end PointedCurve

end FarTopology.ConformalBlocks

end
