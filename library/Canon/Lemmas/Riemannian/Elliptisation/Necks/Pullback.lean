/-
The pullback of a metric by a neck, and the transition between two necks.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Closeness
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Necks as charts

A neck of quality less than `2` is a chart: in it the rescaled metric is a metric in coordinates,
and two necks differ by a diffeomorphism that pulls one of these metrics back to a multiple of the
other.

* `Riemannian.Surgery.IsNeck.isMetricOn`: the rescaled pullback is a metric on the shell.
* `Riemannian.Surgery.IsNeck.map_nhds`: a neck is open.
* `Riemannian.Surgery.IsNeck.transition`: the transition to another neck.
* `Riemannian.Surgery.IsNeck.isNearCylinder`: it is close to the cylinder with two derivatives.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 6

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)
open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
    (fun x : M => TangentSpace (𝓡 n) x)}
  {ε ε' Q Q' : ℝ} {φ ψ : Space n → M} {x y : Space n}

/-- A field of forms on the model space is its own expression in the identity chart. -/
theorem chartMetric_refl (G : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) :
    chartMetric (M := Space n) G (OpenPartialHomeomorph.refl (Space n)) = G := by
  funext z
  have h : mfderiv (𝓡 n) (𝓡 n) (OpenPartialHomeomorph.refl (Space n)).symm z =
      ContinuousLinearMap.id ℝ (Space n) := mfderiv_id
  ext u v
  show G z _ _ = G z u v
  rw [h]
  rfl

/-- The pullback depends only on the map near the point. -/
theorem pullback_eq_of_eventuallyEq (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
    (fun x : M => TangentSpace (𝓡 n) x))
    (h : φ =ᶠ[𝓝 x] ψ) : pullback g φ x = pullback g ψ x := by
  ext v w
  show g.inner (φ x) (mfderiv (𝓡 n) (𝓡 n) φ x v) (mfderiv (𝓡 n) (𝓡 n) φ x w) = _
  rw [h.mfderiv_eq]
  exact congrArg (fun p => (g.inner p : Space n →L[ℝ] Space n →L[ℝ] ℝ)
    (mfderiv (𝓡 n) (𝓡 n) ψ x v) (mfderiv (𝓡 n) (𝓡 n) ψ x w)) h.eq_of_nhds

/-- **A neck in a chart.** Read in a chart, the parametrisation is smooth and pulls the coordinate
metric back to the pullback. -/
theorem IsNeck.pullsBackNear_chart (h : IsNeck g ε Q φ) (hx : x ∈ shell n ε⁻¹)
    {e : OpenPartialHomeomorph M (Space n)} (he : e ∈ atlas (Space n) M) (hxe : φ x ∈ e.source) :
    ContDiffAt ℝ ∞ (e ∘ φ) x ∧ PullsBackNear (pullback g φ) (chartMetric g.inner e) (e ∘ φ) x := by
  have hr : OpenPartialHomeomorph.refl (Space n) ∈ atlas (Space n) (Space n) := by simp
  obtain ⟨h1, h2⟩ := pullsBackNear_chartMetric_comap (N := Space n) (M := M)
    (fun z => pullback g φ z) g.inner hr he (y := x) (mem_univ x) hxe
    (isOpen_shell n ε⁻¹) hx h.contMDiffOn (fun z _ v w => rfl)
  rw [chartMetric_refl] at h2
  exact ⟨h1, h2⟩

/-- The pullback is smooth on the shell. -/
theorem IsNeck.contDiffAt_pullback (h : IsNeck g ε Q φ) (hx : x ∈ shell n ε⁻¹) :
    ContDiffAt ℝ ∞ (pullback g φ) x := by
  obtain ⟨h1, h2⟩ := h.pullsBackNear_chart hx (chart_mem_atlas _ (φ x)) (mem_chart_source _ _)
  exact contDiffAt_of_pullsBackNear h1 ((contDiffOn_chartMetric g (chart_mem_atlas _ _)).contDiffAt
    ((chartAt _ (φ x)).open_target.mem_nhds
      ((chartAt _ (φ x)).map_source (mem_chart_source _ _)))) h2

/-- **The metric of a neck.** The rescaled pullback is a metric on the shell. -/
theorem IsNeck.isMetricOn (h : IsNeck g ε Q φ) (hε : ε < 2) :
    IsMetricOn (fun z => Q • pullback g φ z) (shell n ε⁻¹) where
  isOpen := isOpen_shell n ε⁻¹
  contDiffOn z hz := ((h.contDiffAt_pullback hz).const_smul Q).contDiffWithinAt
  symm z u v := by
    let A : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) φ z
    show Q • g.inner (φ z) (A u) (A v) = Q • g.inner (φ z) (A v) (A u)
    exact congrArg (Q • ·) (g.symm (φ z) (A u) (A v))
  pos z hz u hu := by
    let A : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) φ z
    show 0 < Q * g.inner (φ z) (A u) (A u)
    refine mul_pos h.scale_pos (g.pos _ _ fun h0 => hu ?_)
    exact (h.injective_mfderiv hε hz) (h0.trans (map_zero A).symm)

/-- Read in a chart, a neck of quality less than `2` has an invertible derivative. -/
theorem IsNeck.exists_hasFDerivAt_equiv (h : IsNeck g ε Q φ) (hε : ε < 2) (hx : x ∈ shell n ε⁻¹) :
    ∃ A : Space n ≃L[ℝ] Space n, HasFDerivAt (chartAt (Space n) (φ x) ∘ φ) A.toContinuousLinearMap x := by
  obtain ⟨h1, h2⟩ := h.pullsBackNear_chart hx (chart_mem_atlas _ (φ x)) (mem_chart_source _ _)
  have hinj : Injective (fderiv ℝ (chartAt (Space n) (φ x) ∘ φ) x) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => by_contra fun h0 => ?_
    have := (h.isMetricOn hε).pos x hx u h0
    rw [smul_apply, smul_apply, h2.self_of_nhds u u, hu] at this
    simp at this
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv,
    (h1.differentiableAt (by simp)).hasFDerivAt⟩

/-- A neck of quality less than `2` is open. -/
theorem IsNeck.map_nhds (h : IsNeck g ε Q φ) (hε : ε < 2) (hx : x ∈ shell n ε⁻¹) :
    Filter.map φ (𝓝 x) = 𝓝 (φ x) := by
  obtain ⟨A, hA⟩ := h.exists_hasFDerivAt_equiv hε hx
  have h1 := (h.pullsBackNear_chart hx (chart_mem_atlas _ (φ x)) (mem_chart_source _ _)).1
  set e := chartAt (Space n) (φ x)
  have hm := (h1.hasStrictFDerivAt' hA (by simp)).map_nhds_eq_of_equiv
  rw [← Filter.map_map, comp_apply, ← e.map_nhds_eq (mem_chart_source _ _)] at hm
  have hc : Tendsto φ (𝓝 x) (𝓝 (φ x)) :=
    (h.contMDiffOn.contMDiffAt ((isOpen_shell n ε⁻¹).mem_nhds hx)).continuousAt
  refine le_antisymm hc ?_
  intro s hs
  have hs' : e '' (s ∩ e.source) ∈ Filter.map e (Filter.map φ (𝓝 x)) :=
    image_mem_map (inter_mem hs (hc (e.open_source.mem_nhds (mem_chart_source _ _))))
  rw [hm, Filter.mem_map] at hs'
  filter_upwards [hs', e.open_source.mem_nhds (mem_chart_source _ _)] with p ⟨q, hq, hqp⟩ hp
  exact e.injOn hq.2 hp hqp ▸ hq.1

/-- **The transition between necks.** Near a point of a second neck inside a first of quality less
than `2`, the second followed by the inverse of the first is smooth. -/
theorem IsNeck.transition (h : IsNeck g ε Q φ) (h' : IsNeck g ε' Q' ψ) (hε : ε < 2)
    (hy : y ∈ shell n ε'⁻¹) (hm : ψ y ∈ φ '' shell n ε⁻¹) :
    ContDiffAt ℝ ∞ (invFunOn φ (shell n ε⁻¹) ∘ ψ) y ∧
      ∀ᶠ z in 𝓝 y, z ∈ shell n ε'⁻¹ ∧ (invFunOn φ (shell n ε⁻¹) ∘ ψ) z ∈ shell n ε⁻¹ ∧
        φ ((invFunOn φ (shell n ε⁻¹) ∘ ψ) z) = ψ z := by
  obtain ⟨x, hx, hxy⟩ := hm
  obtain ⟨A, hA⟩ := h.exists_hasFDerivAt_equiv hε hx
  set e := chartAt (Space n) (φ x)
  have hxe : φ x ∈ e.source := mem_chart_source _ _
  have ha := (h.pullsBackNear_chart hx (chart_mem_atlas _ (φ x)) hxe).1
  have hb := (h'.pullsBackNear_chart hy (chart_mem_atlas _ (φ x)) (hxy ▸ hxe)).1
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set τ := ha.localInverse hA hn ∘ e ∘ ψ with hτ
  have hby : e (ψ y) = e (φ x) := by rw [hxy]
  have hτc : ContDiffAt ℝ ∞ τ y := by
    refine ContDiffAt.comp y ?_ hb
    rw [comp_apply, hby]
    exact ha.to_localInverse hA hn
  have hτy : τ y = x := by
    rw [hτ, comp_apply, comp_apply, hby]
    exact ha.localInverse_apply_image hA hn
  have hψc : ContinuousAt ψ y :=
    (h'.contMDiffOn.contMDiffAt ((isOpen_shell n ε'⁻¹).mem_nhds hy)).continuousAt
  have hφc : ContinuousAt φ x :=
    (h.contMDiffOn.contMDiffAt ((isOpen_shell n ε⁻¹).mem_nhds hx)).continuousAt
  have hτt : Tendsto τ (𝓝 y) (𝓝 x) := hτy ▸ hτc.continuousAt.tendsto
  have hr : ∀ᶠ z in 𝓝 y, e (φ (τ z)) = e (ψ z) := by
    have := (ha.hasStrictFDerivAt' hA hn).eventually_right_inverse
    rw [comp_apply, ← hby] at this
    exact hb.continuousAt.tendsto.eventually this
  have hev : ∀ᶠ z in 𝓝 y, z ∈ shell n ε'⁻¹ ∧ τ z ∈ shell n ε⁻¹ ∧ φ (τ z) = ψ z := by
    have h1 : ∀ᶠ z in 𝓝 y, τ z ∈ shell n ε⁻¹ :=
      hτt.eventually_mem ((isOpen_shell n ε⁻¹).mem_nhds hx)
    have h2 : ∀ᶠ z in 𝓝 y, φ (τ z) ∈ e.source :=
      (hφc.tendsto.comp hτt).eventually_mem (e.open_source.mem_nhds hxe)
    have h3 : ∀ᶠ z in 𝓝 y, ψ z ∈ e.source :=
      hψc.eventually_mem (e.open_source.mem_nhds (hxy ▸ hxe))
    filter_upwards [(isOpen_shell n ε'⁻¹).mem_nhds hy, h1, h2, h3, hr] with z hz hz' h2 h3 hz''
    exact ⟨hz, hz', e.injOn h2 h3 hz''⟩
  have heq : ∀ᶠ z in 𝓝 y, (invFunOn φ (shell n ε⁻¹) ∘ ψ) z = τ z := hev.mono fun z hz => by
    rw [comp_apply, ← hz.2.2]
    exact h.injOn.leftInvOn_invFunOn hz.2.1
  refine ⟨hτc.congr_of_eventuallyEq heq, ?_⟩
  filter_upwards [hev, heq] with z hz hz'
  rw [hz']
  exact hz

/-- The transition pulls the rescaled metric of the first neck back to a multiple of that of the
second. -/
theorem IsNeck.transition_pullback (h : IsNeck g ε Q φ) (h' : IsNeck g ε' Q' ψ) (hε : ε < 2)
    (hy : y ∈ shell n ε'⁻¹) (hm : ψ y ∈ φ '' shell n ε⁻¹) :
    ∀ᶠ z in 𝓝 y, ∀ u v, Q' * pullback g ψ z u v = Q' / Q *
      (Q * pullback g φ ((invFunOn φ (shell n ε⁻¹) ∘ ψ) z)
        (fderiv ℝ (invFunOn φ (shell n ε⁻¹) ∘ ψ) z u)
        (fderiv ℝ (invFunOn φ (shell n ε⁻¹) ∘ ψ) z v)) := by
  obtain ⟨hc, hev⟩ := h.transition h' hε hy hm
  set τ := invFunOn φ (shell n ε⁻¹) ∘ ψ
  filter_upwards [hev.eventually_nhds, (hc.of_le (m := 1) (by simp)).eventually (by simp)]
    with z hz hcz u v
  obtain ⟨hzs, hτs, hzeq⟩ := hz.self_of_nhds
  have hd : HasMFDerivAt (𝓡 n) (𝓡 n) τ z (fderiv ℝ τ z) :=
    (hcz.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  have hφd := (h.contMDiffOn.contMDiffAt ((isOpen_shell n ε⁻¹).mem_nhds hτs)).mdifferentiableAt
    (by simp) |>.hasMFDerivAt
  let D : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) φ (τ z)
  let B : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) ψ z
  have hB : B = D.comp (fderiv ℝ τ z) :=
    ((hφd.comp z hd).congr_of_eventuallyEq (hz.mono fun w hw => hw.2.2.symm)).mfderiv
  let G : Space n →L[ℝ] Space n →L[ℝ] ℝ := g.inner (ψ z)
  let G' : Space n →L[ℝ] Space n →L[ℝ] ℝ := g.inner (φ (τ z))
  have hG : G' = G := by
    show (g.inner (φ (τ z)) : Space n →L[ℝ] Space n →L[ℝ] ℝ) = g.inner (ψ z)
    rw [hzeq]
  show Q' * G (B u) (B v) = Q' / Q * (Q * G' (D (fderiv ℝ τ z u)) (D (fderiv ℝ τ z v)))
  rw [hG, hB, ← mul_assoc, div_mul_cancel₀ _ h.scale_pos.ne']
  rfl

open Neck (IsNearCylinder)

/-- **A neck of quality at most `1/2` is near the cylinder with two derivatives.** -/
theorem IsNeck.isNearCylinder {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    [IsManifold (𝓡 3) ∞ M]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
      (fun x : M => TangentSpace (𝓡 3) x)}
    {φ : Space 3 → M} (h : IsNeck g ε Q φ) (hε : ε ≤ 1 / 2) :
    IsNearCylinder (fun z => Q • pullback g φ z) (shell 3 ε⁻¹) ε := by
  have hG := h.isMetricOn (by linarith)
  set G := fun z => Q • pullback g φ z with hGdef
  have h2 : (2 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ two_pos h.quality_pos]
    simpa using hε
  have hdist := fun z hz => Neck.norm_iteratedFDeriv_sub_eq_dist (f := G)
    (g := cylinder (E := Space 3)) (isOpen_shell 3 ε⁻¹) (z := z) hz (fun w hw => hG.contDiffAt hw)
    fun w hw => Neck.isMetricOn_cylinder.contDiffAt (ne_zero_of_mem_shell hw)
  refine ⟨hG, fun z hz => ne_zero_of_mem_shell hz, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [← (hdist z hz).1]
    exact h.close 0 (by simpa using h.quality_pos.le) z hz
  · rw [← (hdist z hz).2.1]
    exact h.close 1 (by simp; linarith) z hz
  · rw [← (hdist z hz).2.2]
    exact h.close 2 (by exact_mod_cast h2) z hz

end Riemannian.Surgery
