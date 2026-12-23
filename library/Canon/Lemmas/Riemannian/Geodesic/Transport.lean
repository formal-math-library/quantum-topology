/-
Variations along geodesics that cross several charts.
-/
import Canon.Lemmas.Riemannian.Coordinate.Defs
import Canon.Lemmas.Riemannian.Geodesic.Junction
import Canon.Lemmas.Riemannian.Geodesic.Segment
import Canon.Lemmas.Riemannian.Geometrisation.EinsteinThree
import Canon.Riemannian.Ricci
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UnitInterval

/-!
# Parallel transport and the index form along a geodesic

* `Riemannian.ricciAlong g γ s`: the Ricci curvature of the velocity of `γ` at the time `s`.
* `Riemannian.IsTransport g γ e e' Q Q' K a b`: the frame `Q'` at `γ b` is transported from `Q`
  at `γ a`, `K` is the curvature form in this frame, and affine multiples of the frame give
  variations of length at most the first and second variations.
* `Riemannian.exists_isTransport`: such data exist along every unit geodesic.
-/

open Bundle Set Filter MeasureTheory Module
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord (Space)

variable {n : ℕ}

/-- The bilinear form `(x, y) ↦ g(R(P x, T) P y, T)` at the point `z` of a coordinate metric. -/
noncomputable def curvatureForm (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (z T : Space n)
    (P : Space n →L[ℝ] Space n) :
    Space n →L[ℝ] Space n →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (Space n) (Space n) ℝ ((g z).flip T)).comp
    ((fderiv ℝ (christoffelCLM g) z).flip T - fderiv ℝ (christoffelCLM g) z T +
      ((ContinuousLinearMap.compL ℝ (Space n) (Space n) (Space n)).flip (christoffelCLM g z T)).comp
        (christoffelCLM g z) -
      (ContinuousLinearMap.compL ℝ (Space n) (Space n) (Space n) (christoffelCLM g z T)).comp
        (christoffelCLM g z))).bilinearComp P P

/-- The curvature form is the curvature. -/
theorem curvatureForm_apply {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}
    (hg : IsMetricOn g U)
    {z : (Space n)} (hz : z ∈ U) (T : Space n) (P : Space n →L[ℝ] Space n) (x y : Space n) :
    curvatureForm g z T P x y = g z (curvature g z (P x) T (P y)) T := by
  simp [curvatureForm, hg.curvature_eq hz]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))

/-- The Ricci curvature of the velocity of the curve `γ` at the time `s`. -/
noncomputable def ricciAlong (γ : ℝ → M) (s : ℝ) : ℝ :=
  ricciTensor g (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)

variable {g} {γ : ℝ → M} {a b : ℝ}

/-- The velocity of a geodesic read in a chart. -/
theorem mfderiv_comp_velocity {e : OpenPartialHomeomorph M (Space n)} (he : e ∈ atlas (Space n) M) {J : Set ℝ}
    (hm : MapsTo γ J e.source) (hJ : IsGeodesicOn (chartMetric g.inner e) e.target (e ∘ γ) J)
    {s : ℝ} (hs : s ∈ J) :
    mfderiv (𝓡 n) (𝓡 n) e (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) = deriv (e ∘ γ) s := by
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (e ∘ γ) s :=
    mdifferentiableAt_iff_differentiableAt.2 (hJ.hasDerivAt s hs).differentiableAt
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ s := by
    refine ((mdifferentiableAt_atlas_symm he (hJ.mem s hs)).comp s hcd).congr_of_eventuallyEq ?_
    filter_upwards [hJ.isOpen.mem_nhds hs] with t ht
    simp [e.left_inv (hm ht)]
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (e ∘ γ) s (1 : ℝ) = deriv (e ∘ γ) s := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv
  rw [← h1, mfderiv_comp s (mdifferentiableAt_atlas he (hm hs)) hγ]
  rfl

/-- The Ricci curvature of the velocity, computed in a chart. -/
theorem ricciAlong_eq {e : OpenPartialHomeomorph M (Space n)} (he : e ∈ atlas (Space n) M)
    {J : Set ℝ}
    (hm : MapsTo γ J e.source) (hJ : IsGeodesicOn (chartMetric g.inner e) e.target (e ∘ γ) J)
    {s : ℝ} (hs : s ∈ J) :
    ricciAlong g γ s =
      ricci (chartMetric g.inner e) (e (γ s)) (deriv (e ∘ γ) s) (deriv (e ∘ γ) s) := by
  rw [ricciAlong, ricciTensor_eq_ricci g he (hm hs), mfderiv_comp_velocity he hm hJ hs]

/-- The set of times at which a curve is a geodesic inside a chart is open. -/
theorem isOpen_setOf_isGeodesicAt (f : OpenPartialHomeomorph M (Space n)) :
    IsOpen {s | IsGeodesicAt g γ s ∧ γ s ∈ f.source} := by
  refine isOpen_iff_mem_nhds.2 fun s ⟨hs, hsf⟩ => ?_
  obtain ⟨e, he, J, hsJ, hm, hJ⟩ := id hs
  filter_upwards [hJ.isOpen.mem_nhds hsJ,
    hs.continuousAt.preimage_mem_nhds (f.open_source.mem_nhds hsf)] with t ht htf
  exact ⟨⟨e, he, J, ht, hm, hJ⟩, htf⟩

/-- The Ricci curvature of the velocity is continuous along a geodesic. -/
theorem continuousOn_ricciAlong (h : ∀ s ∈ Icc a b, IsGeodesicAt g γ s) :
    ContinuousOn (ricciAlong g γ) (Icc a b) := by
  intro s hs
  refine ContinuousAt.continuousWithinAt ?_
  set e := chartAt (Space n) (γ s)
  have he : e ∈ atlas (Space n) M := chart_mem_atlas _ _
  set O := {t | IsGeodesicAt g γ t ∧ γ t ∈ e.source}
  have hO : IsOpen O := isOpen_setOf_isGeodesicAt e
  have hsO : s ∈ O := ⟨h s hs, mem_chart_source _ _⟩
  have hJ := IsGeodesicAt.isGeodesicOn_chart hO (fun t ht => ht.1) he fun t ht => ht.2
  have hG := isMetricOn_chartMetric g he
  obtain ⟨hc, hv⟩ := hJ.contDiffOn hG
  have hmem : MapsTo (e ∘ γ) O e.target := fun t ht => hJ.mem t ht
  have hC := hG.contDiffOn_christoffelCLM.continuousOn.comp hc.continuousOn hmem
  have hD := (hG.contDiffOn_christoffelCLM.continuousOn_fderiv_of_isOpen hG.isOpen (by simp)).comp
    hc.continuousOn hmem
  have hcont : ContinuousOn (fun t => ricci (chartMetric g.inner e) ((e ∘ γ) t)
      (deriv (e ∘ γ) t) (deriv (e ∘ γ) t)) O := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp_continuousOn ?_
    set u : (Space n) := EuclideanSpace.single i 1
    have hu : ContinuousOn (fun _ : ℝ => u) O := continuousOn_const
    refine ContinuousOn.congr ((((hD.clm_apply hu).clm_apply hv.continuousOn).clm_apply
      hv.continuousOn).sub (((hD.clm_apply hv.continuousOn).clm_apply hu).clm_apply
      hv.continuousOn) |>.add ((hC.clm_apply hu).clm_apply
      ((hC.clm_apply hv.continuousOn).clm_apply hv.continuousOn)) |>.sub
      ((hC.clm_apply hv.continuousOn).clm_apply
      ((hC.clm_apply hu).clm_apply hv.continuousOn))) fun t ht => ?_
    exact hG.curvature_eq (hmem ht) _ _ _
  refine (hcont.continuousAt (hO.mem_nhds hsO)).congr ?_
  filter_upwards [hO.mem_nhds hsO] with t ht
  exact (ricciAlong_eq he (fun r hr => hr.2) hJ ht).symm

variable (g γ)

/-- **Transport along a geodesic.** The frame `Q'` at `γ b`, read in the chart `e'`, comes from
`Q` at `γ a`, read in `e`; `K` is the curvature form of the frame and the velocity; and the
variations of the two ends by affine multiples of the frame have distance at most the length,
plus the first variation, plus half the index form, up to `η ‖x‖²`. -/
structure IsTransport (e e' : OpenPartialHomeomorph M (Space n)) (Q Q' : Space n →L[ℝ] Space n)
    (K : ℝ → Space n →L[ℝ] Space n →L[ℝ] ℝ) (a b : ℝ) : Prop where
  /-- Inner products are kept. -/
  apply_eq : ∀ x y, chartMetric g.inner e' (e' (γ b)) (Q' x) (Q' y) =
    chartMetric g.inner e (e (γ a)) (Q x) (Q y)
  /-- The angle with the geodesic is kept. -/
  apply_deriv : ∀ x, chartMetric g.inner e' (e' (γ b)) (Q' x) (deriv (e' ∘ γ) b) =
    chartMetric g.inner e (e (γ a)) (Q x) (deriv (e ∘ γ) a)
  /-- The curvature form is integrable. -/
  intervalIntegrable : IntervalIntegrable K volume a b
  /-- In an orthonormal frame its trace is minus the Ricci curvature of the velocity. -/
  trace_eq : ∀ B : Basis (Fin n) ℝ (Space n),
    (∀ i j, chartMetric g.inner e (e (γ a)) (Q (B i)) (Q (B j)) = if i = j then 1 else 0) →
      ∀ s ∈ Icc a b, ∑ i, K s (B i) (B i) = -ricciAlong g γ s
  /-- The second variation inequality. -/
  edist_le : ∀ α β η : ℝ, 0 < η →
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ x in 𝓝 (0 : Space n),
      Manifold.riemannianEDist (𝓡 n)
          (e.symm (variationPoint (chartMetric g.inner e) (e (γ a)) ((α + β * a) • Q x)))
          (e'.symm (variationPoint (chartMetric g.inner e') (e' (γ b)) ((α + β * b) • Q' x))) ≠ ⊤ ∧
      (Manifold.riemannianEDist (𝓡 n)
          (e.symm (variationPoint (chartMetric g.inner e) (e (γ a)) ((α + β * a) • Q x)))
          (e'.symm (variationPoint (chartMetric g.inner e') (e' (γ b))
            ((α + β * b) • Q' x)))).toReal ≤
        (b - a) * (1 + β * chartMetric g.inner e (e (γ a)) (Q x) (deriv (e ∘ γ) a)) +
          ((b - a) * β ^ 2 * (chartMetric g.inner e (e (γ a)) (Q x) (Q x) -
              chartMetric g.inner e (e (γ a)) (Q x) (deriv (e ∘ γ) a) ^ 2) +
            ∫ s in a..b, (α + β * s) ^ 2 * K s x x) / 2 + η * ‖x‖ ^ 2

variable {g γ} {e e' f : OpenPartialHomeomorph M (Space n)} {Q Q₁ Q' : Space n →L[ℝ] Space n}
  {K₁ K₂ : ℝ → Space n →L[ℝ] Space n →L[ℝ] ℝ} {m : ℝ}

/-- The weighted values of an integrable form are integrable. -/
theorem intervalIntegrable_mul_apply {K : ℝ → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    (hK : IntervalIntegrable K volume a b) {φ : ℝ → ℝ} (hφ : Continuous φ) (x y : Space n) :
    IntervalIntegrable (fun s => φ s * K s x y) volume a b := by
  set L := (ContinuousLinearMap.apply ℝ ℝ y).comp (ContinuousLinearMap.apply ℝ (Space n →L[ℝ] ℝ) x)
  exact (show IntervalIntegrable (fun s => L (K s)) volume a b from
    ⟨L.integrable_comp hK.1, L.integrable_comp hK.2⟩).continuousOn_mul hφ.continuousOn

/-- Transports compose. -/
theorem IsTransport.trans (h₁ : IsTransport g γ e f Q Q₁ K₁ a m)
    (h₂ : IsTransport g γ f e' Q₁ Q' K₂ m b) (ham : a ≤ m) (hmb : m ≤ b) :
    IsTransport g γ e e' Q Q' (fun s => if s ≤ m then K₁ s else K₂ s) a b := by
  have hK₁ : EqOn K₁ (fun s => if s ≤ m then K₁ s else K₂ s) (uIoc a m) := fun s hs => by
    rw [uIoc_of_le ham] at hs
    simp [hs.2]
  have hK₂ : EqOn K₂ (fun s => if s ≤ m then K₁ s else K₂ s) (uIoc m b) := fun s hs => by
    rw [uIoc_of_le hmb] at hs
    simp [not_le.2 hs.1]
  refine ⟨fun x y => (h₂.apply_eq x y).trans (h₁.apply_eq x y),
    fun x => (h₂.apply_deriv x).trans (h₁.apply_deriv x),
    (h₁.intervalIntegrable.congr hK₁).trans (h₂.intervalIntegrable.congr hK₂),
    fun B hB s hs => ?_, fun α β η hη => ?_⟩
  · by_cases hsm : s ≤ m
    · simp only [if_pos hsm]
      exact h₁.trace_eq B hB s ⟨hs.1, hsm⟩
    · simp only [if_neg hsm]
      exact h₂.trace_eq B (fun i j => by rw [h₁.apply_eq]; exact hB i j) s ⟨(not_le.1 hsm).le, hs.2⟩
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  filter_upwards [h₁.edist_le α β (η / 2) (half_pos hη), h₂.edist_le α β (η / 2) (half_pos hη)]
    with x ⟨ht₁, hl₁⟩ ⟨ht₂, hl₂⟩
  have htri := Manifold.riemannianEDist_triangle (I := 𝓡 n)
    (x := e.symm (variationPoint (chartMetric g.inner e) (e (γ a)) ((α + β * a) • Q x)))
    (y := f.symm (variationPoint (chartMetric g.inner f) (f (γ m)) ((α + β * m) • Q₁ x)))
    (z := e'.symm (variationPoint (chartMetric g.inner e') (e' (γ b)) ((α + β * b) • Q' x)))
  refine ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ht₁, ht₂⟩) htri,
    ((ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ht₁, ht₂⟩) htri).trans_eq
      (ENNReal.toReal_add ht₁ ht₂)).trans ?_⟩
  rw [h₁.apply_deriv, h₁.apply_eq] at hl₂
  have hi : (∫ s in a..b, (α + β * s) ^ 2 * (if s ≤ m then K₁ s else K₂ s) x x) =
      (∫ s in a..m, (α + β * s) ^ 2 * K₁ s x x) + ∫ s in m..b, (α + β * s) ^ 2 * K₂ s x x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := m)
      (intervalIntegrable_mul_apply (h₁.intervalIntegrable.congr hK₁) (by fun_prop) x x)
      (intervalIntegrable_mul_apply (h₂.intervalIntegrable.congr hK₂) (by fun_prop) x x)]
    congr 1
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
      simp only [← hK₁ hs]
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
      simp only [← hK₂ hs]
  rw [hi]
  linarith

/-- The transport across one chart. -/
theorem exists_isTransport_of_chart (hab : a ≤ b) (hγ : ∀ s ∈ Icc a b, IsUnitGeodesicAt g γ s)
    (hf : f ∈ atlas (Space n) M) (hfm : MapsTo γ (Icc a b) f.source) (he : e ∈ atlas (Space n) M)
    (hea : γ a ∈ e.source) (he' : e' ∈ atlas (Space n) M)
    (heb : γ b ∈ e'.source)
    (Q : Space n →L[ℝ] Space n) :
    ∃ Q' K, IsTransport g γ e e' Q Q' K a b := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have hG := isMetricOn_chartMetric g hf
  set O := {s | IsGeodesicAt g γ s ∧ γ s ∈ f.source}
  obtain ⟨δ, hδ, hδO⟩ := isCompact_Icc.exists_cthickening_subset_open
    (isOpen_setOf_isGeodesicAt f) (show Icc a b ⊆ O from fun s hs => ⟨(hγ s hs).1, hfm hs⟩)
  have hsub : Icc (a - δ) (b + δ) ⊆ O := fun s ⟨hs1, hs2⟩ => hδO <| by
    by_cases h1 : s < a
    · refine Metric.mem_cthickening_of_dist_le s a δ _ (left_mem_Icc.2 hab) ?_
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith, by linarith⟩
    by_cases h2 : b < s
    · refine Metric.mem_cthickening_of_dist_le s b δ _ (right_mem_Icc.2 hab) ?_
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith, by linarith⟩
    exact Metric.self_subset_cthickening _ ⟨not_lt.1 h1, not_lt.1 h2⟩
  have hgeoO : IsGeodesicOn (chartMetric g.inner f) f.target (f ∘ γ) O :=
    IsGeodesicAt.isGeodesicOn_chart (g := g) (γ := γ) (isOpen_setOf_isGeodesicAt f)
      (fun s hs => hs.1) hf fun s hs => hs.2
  set c := f ∘ γ with hc
  set J := Ioo (a - δ) (b + δ)
  have hJO : J ⊆ O := Ioo_subset_Icc_self.trans hsub
  have hgeo := hgeoO.mono isOpen_Ioo hJO
  have hIJ : Icc a b ⊆ J := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab
  have hbI : b ∈ Icc a b := right_mem_Icc.2 hab
  set A := fderiv ℝ (f ∘ e.symm) (e (γ a)) with hA
  obtain ⟨P, hP0, hP⟩ := hgeoO.exists_isParallelAlong hG
    (show a - δ ≤ b + δ by linarith) hsub a (A.comp Q)
  set B' := fderiv ℝ (e' ∘ f.symm) (f (γ b)) with hB'
  have hunit : ∀ s ∈ Icc a b,
      chartMetric g.inner f (c s) (deriv c s) (deriv c s) = 1 := fun s hs =>
    (hγ s hs).2 f hf (hfm hs)
  have hTa : A (deriv (e ∘ γ) a) = deriv c a := by
    obtain ⟨J₀, hJ₀⟩ : ∃ J₀, a ∈ J₀ ∧ MapsTo γ J₀ e.source ∧
        IsGeodesicOn (chartMetric g.inner e) e.target (e ∘ γ) J₀ := by
      obtain ⟨_, _, _, _, h⟩ := (hγ a haI).1.exists_chart he hea
      exact h
    have hd : HasDerivAt c (A (deriv (e ∘ γ) a)) a := by
      refine ((((contDiffAt_transition he hf (e.map_source hea)
        (by rw [e.left_inv hea]; exact hfm haI)).differentiableAt
          (by simp)).hasFDerivAt).comp_hasDerivAt a
            (hJ₀.2.2.hasDerivAt a hJ₀.1)).congr_of_eventuallyEq ?_
      filter_upwards [hJ₀.2.2.isOpen.mem_nhds hJ₀.1] with t ht
      simp [hc, e.left_inv (hJ₀.2.1 ht)]
    exact hd.deriv.symm
  have hTb : deriv (e' ∘ γ) b = B' (deriv c b) := by
    have hd : HasDerivAt (e' ∘ γ) (B' (deriv c b)) b := by
      refine ((((contDiffAt_transition hf he' (f.map_source (hfm hbI))
        (by rw [f.left_inv (hfm hbI)]; exact heb)).differentiableAt
          (by simp)).hasFDerivAt).comp_hasDerivAt b
            (hgeo.hasDerivAt b (hIJ hbI))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds (hIJ hbI)] with t ht
      simp [hc, f.left_inv (hJO ht).2]
    exact hd.deriv
  have hGa : ∀ u w, chartMetric g.inner f (c a) (A u) (A w) =
      chartMetric g.inner e (e (γ a)) u w := fun u w => by
    have h := chartMetric_apply_fderiv g he hf (e.map_source hea)
      (by rw [e.left_inv hea]; exact hfm haI) u w
    rwa [e.left_inv hea] at h
  have hGb : ∀ u w, chartMetric g.inner e' (e' (γ b)) (B' u) (B' w) =
      chartMetric g.inner f (c b) u w := fun u w => by
    have h := chartMetric_apply_fderiv g hf he' (f.map_source (hfm hbI))
      (by rw [f.left_inv (hfm hbI)]; exact heb) u w
    rwa [f.left_inv (hfm hbI)] at h
  have hPQ : ∀ s ∈ Icc a b, ∀ x y, chartMetric g.inner f (c s) (P s x) (P s y) =
      chartMetric g.inner e (e (γ a)) (Q x) (Q y) := fun s hs x y => by
    rw [hP.apply_eq hgeo hG isPreconnected_Ioo (hIJ hs) (hIJ haI) x y, hP0]
    exact hGa _ _
  have hPT : ∀ s ∈ Icc a b, ∀ x, chartMetric g.inner f (c s) (P s x) (deriv c s) =
      chartMetric g.inner e (e (γ a)) (Q x) (deriv (e ∘ γ) a) := fun s hs x => by
    rw [hP.apply_deriv_eq hgeo hG isPreconnected_Ioo (hIJ hs) (hIJ haI) x, hP0, ← hTa]
    exact hGa _ _
  set K : ℝ → Space n →L[ℝ] Space n →L[ℝ] ℝ := fun s =>
    curvatureForm (chartMetric g.inner f) (c s) (deriv c s) (P s) with hK
  have hKa : ∀ s ∈ J, ∀ x y, K s x y = chartMetric g.inner f (c s)
      (curvature (chartMetric g.inner f) (c s) (P s x) (deriv c s) (P s y)) (deriv c s) :=
    fun s hs x y => curvatureForm_apply hG (hgeo.mem s hs) _ _ _ _
  have hKc : ContinuousOn K J := by
    refine continuousOn_clm_apply.2 fun x => continuousOn_clm_apply.2 fun y => ?_
    obtain ⟨hcs, hvs⟩ := hgeo.contDiffOn hG
    have hPs := (hP.contDiffOn hgeo hG).continuousOn
    have hv := hvs.continuousOn
    have hmem : MapsTo c J f.target := fun t ht => hgeo.mem t ht
    have hC := hG.contDiffOn_christoffelCLM.continuousOn.comp hcs.continuousOn hmem
    have hD := (hG.contDiffOn_christoffelCLM.continuousOn_fderiv_of_isOpen hG.isOpen
      (by simp)).comp hcs.continuousOn hmem
    have hgc := hG.contDiffOn.continuousOn.comp hcs.continuousOn hmem
    have hx := hPs.clm_apply (continuousOn_const (c := x))
    have hy := hPs.clm_apply (continuousOn_const (c := y))
    refine ContinuousOn.congr ((hgc.clm_apply ((((hD.clm_apply hx).clm_apply hv).clm_apply hy).sub
      (((hD.clm_apply hv).clm_apply hx).clm_apply hy) |>.add
      ((hC.clm_apply hx).clm_apply ((hC.clm_apply hv).clm_apply hy)) |>.sub
      ((hC.clm_apply hv).clm_apply ((hC.clm_apply hx).clm_apply hy)))).clm_apply hv) fun t ht => ?_
    rw [hKa t ht x y, hG.curvature_eq (hmem ht)]
    rfl
  refine ⟨B'.comp (P b), K, ⟨fun x y => (hGb _ _).trans (hPQ b hbI x y), fun x => ?_,
    (hKc.mono hIJ).intervalIntegrable_of_Icc hab, fun B hB s hs => ?_, fun α β η hη => ?_⟩⟩
  · rw [hTb]
    exact (hGb _ _).trans (hPT b hbI x)
  · -- the frame at the time `s`
    have hw : ∀ i j, chartMetric g.inner f (c s) (P s (B i)) (P s (B j)) =
        if i = j then 1 else 0 := fun i j => (hPQ s hs _ _).trans (hB i j)
    have hli : LinearIndependent ℝ fun i => P s (B i) := by
      refine Fintype.linearIndependent_iff.2 fun u hu j => ?_
      have := congrArg (fun w => chartMetric g.inner f (c s) w (P s (B j))) hu
      simpa [map_sum, hw] using this
    set W := Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by simp)).ge
    have hWi : ∀ i, W i = P s (B i) := fun i => by simp [W]
    rw [ricciAlong_eq hf (fun t ht => (hJO ht).2) hgeo (hIJ hs)]
    show _ = -ricci _ (c s) (deriv c s) (deriv c s)
    rw [hG.ricci_eq_sum (hgeo.mem s (hIJ hs)) W
        (fun i j hij => by rw [hWi, hWi]; exact (hw i j).trans (if_neg hij)),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hKa s (hIJ hs), hWi, hw i i, if_pos rfl, div_one]
    exact hG.apply_curvature_swap (hgeo.mem s (hIJ hs)) _ _ _ _
  -- the second variation
  set k := max (((α + β * a) * ‖Q‖) ^ 2) (((α + β * b) * ‖P b‖) ^ 2) + 1
  have hk : 0 < k := by positivity
  have hsmul : ∀ (r : ℝ) (R : Space n →L[ℝ] Space n),
      Tendsto (fun x => r • R x) (𝓝 0) (𝓝 (0 : Space n)) :=
    fun r R => (R.continuous.const_smul r).tendsto' _ _ (by simp)
  have hja := (hsmul (α + β * a) Q).eventually
    (eventually_edist_junction_le g he hf hea (hfm haI) (η := η / 3 / k) (by positivity))
  have hjb := (hsmul (α + β * b) (P b)).eventually
    (eventually_edist_junction_le g hf he' (hfm hbI) heb (η := η / 3 / k) (by positivity))
  filter_upwards [hja, hjb, hgeo.eventually_integral_sqrt_le hG hP hab hIJ hunit α β
    (η := η / 3) (by positivity)] with x h₁ h₃ ⟨hsm, hmem, hint⟩
  have hnorm : ∀ (r : ℝ) (R : Space n →L[ℝ] Space n), (r * ‖R‖) ^ 2 ≤ k →
      η / 3 / k * ‖r • R x‖ ^ 2 ≤ η / 3 * ‖x‖ ^ 2 := fun r R hr => by
    have h := R.le_opNorm x
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_mul_eq_mul_div, div_le_iff₀ hk]
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg r)
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ η / 3 by positivity),
      mul_le_mul_of_nonneg_left hr (show 0 ≤ η / 3 * ‖x‖ ^ 2 by positivity)]
  have hka : ((α + β * a) * ‖Q‖) ^ 2 ≤ k :=
    (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hkb : ((α + β * b) * ‖P b‖) ^ 2 ≤ k :=
    (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have h₁' := h₁.trans (ENNReal.ofReal_le_ofReal (hnorm (α + β * a) Q hka))
  have h₃' := h₃.trans (ENNReal.ofReal_le_ofReal (hnorm (α + β * b) (P b) hkb))
  have h₂ := riemannianEDist_symm_comp_le g hf isOpen_Ioo (hsm.of_le (by simp)) hab hIJ hmem
  have hea' : fderiv ℝ (f ∘ e.symm) (e (γ a)) ((α + β * a) • Q x) = (α + β * a) • P a x := by
    rw [map_smul, hP0]
    rfl
  have heb' : fderiv ℝ (e' ∘ f.symm) (f (γ b)) ((α + β * b) • P b x) =
      (α + β * b) • (B'.comp (P b)) x := map_smul _ _ _
  rw [hea'] at h₁'
  rw [heb'] at h₃'
  have htri := (Manifold.riemannianEDist_triangle (I := 𝓡 n)
    (x := e.symm (variationPoint (chartMetric g.inner e) (e (γ a)) ((α + β * a) • Q x)))
    (y := f.symm (variationPoint (chartMetric g.inner f) (f (γ a)) ((α + β * a) • P a x)))
    (z := e'.symm (variationPoint (chartMetric g.inner e') (e' (γ b))
      ((α + β * b) • (B'.comp (P b)) x)))).trans (add_le_add h₁'
      ((Manifold.riemannianEDist_triangle (I := 𝓡 n)
        (y := f.symm (variationPoint (chartMetric g.inner f) (f (γ b))
          ((α + β * b) • P b x)))).trans (add_le_add h₂ h₃')))
  have hI0 : 0 ≤ ∫ s in a..b, √(chartMetric g.inner f (variationPoint (chartMetric g.inner f) (c s)
      ((α + β * s) • P s x))
      (deriv (fun r => variationPoint (chartMetric g.inner f) (c r) ((α + β * r) • P r x)) s)
      (deriv (fun r => variationPoint (chartMetric g.inner f) (c r) ((α + β * r) • P r x)) s)) :=
    intervalIntegral.integral_nonneg hab fun _ _ => Real.sqrt_nonneg _
  have hη3 : 0 ≤ η / 3 * ‖x‖ ^ 2 := by positivity
  rw [← ENNReal.ofReal_add hI0 hη3, ← ENNReal.ofReal_add hη3 (add_nonneg hI0 hη3)] at htri
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top htri,
    (ENNReal.toReal_le_of_le_ofReal (add_nonneg hη3 (add_nonneg hI0 hη3)) htri).trans ?_⟩
  have hsplit : (∫ s in a..b, (β ^ 2 * (chartMetric g.inner f (c a) (P a x) (P a x) -
      chartMetric g.inner f (c a) (P a x) (deriv c a) ^ 2) +
      (α + β * s) ^ 2 * chartMetric g.inner f (c s)
        (curvature (chartMetric g.inner f) (c s) (P s x) (deriv c s) (P s x)) (deriv c s))) =
      (b - a) * β ^ 2 * (chartMetric g.inner e (e (γ a)) (Q x) (Q x) -
          chartMetric g.inner e (e (γ a)) (Q x) (deriv (e ∘ γ) a) ^ 2) +
        ∫ s in a..b, (α + β * s) ^ 2 * K s x x := by
    rw [hPQ a haI, hPT a haI, intervalIntegral.integral_congr (g := fun s =>
      β ^ 2 * (chartMetric g.inner e (e (γ a)) (Q x) (Q x) -
          chartMetric g.inner e (e (γ a)) (Q x) (deriv (e ∘ γ) a) ^ 2) +
        (α + β * s) ^ 2 * K s x x) fun s hs => by
          rw [uIcc_of_le hab] at hs
          simp only [hKa s (hIJ hs)],
      intervalIntegral.integral_add intervalIntegrable_const (intervalIntegrable_mul_apply
        ((hKc.mono hIJ).intervalIntegrable_of_Icc hab) (by fun_prop) x x),
      intervalIntegral.integral_const, smul_eq_mul, mul_assoc]
  rw [hsplit, hPT a haI] at hint
  linarith

/-- **Transport along a geodesic** through any number of charts. -/
theorem exists_isTransport (hab : a ≤ b) (hγ : ∀ s ∈ Icc a b, IsUnitGeodesicAt g γ s)
    (he : e ∈ atlas (Space n) M) (hea : γ a ∈ e.source) (he' : e' ∈ atlas (Space n) M)
    (heb : γ b ∈ e'.source)
    (Q : Space n →L[ℝ] Space n) : ∃ Q' K, IsTransport g γ e e' Q Q' K a b := by
  have hcont : ContinuousOn γ (Icc a b) := fun s hs =>
    (hγ s hs).1.continuousAt.continuousWithinAt
  have hcr := continuousOn_iff_continuous_domRestrict.1 hcont
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun i : Icc a b => {s : Icc a b | γ s ∈ (chartAt (Space n) (γ i)).source})
    (fun i => (chartAt (Space n) (γ i)).open_source.preimage hcr)
    fun s _ => mem_iUnion.2 ⟨s, mem_chart_source _ _⟩
  suffices key : ∀ k : ℕ, ∀ e' ∈ atlas (Space n) M, γ (t k) ∈ e'.source →
      ∀ Q : Space n →L[ℝ] Space n,
      ∃ Q' K, IsTransport g γ e e' Q Q' K a (t k) by
    have h := key N e' he'
    rw [hN N le_rfl] at h
    exact h heb Q
  intro k
  induction k with
  | zero =>
    intro e'' he'' h'' Q
    rw [ht0] at h'' ⊢
    refine exists_isTransport_of_chart le_rfl (fun s hs => hγ s ⟨hs.1, hs.2.trans hab⟩) he
      (fun s hs => ?_) he hea he'' h'' Q
    rwa [le_antisymm hs.2 hs.1]
  | succ k ih =>
    intro e'' he'' h'' Q
    obtain ⟨i, hi⟩ := htc k
    obtain ⟨Q₁, K₁, h₁⟩ := ih _ (chart_mem_atlas (Space n) (γ (t k))) (mem_chart_source _ _) Q
    have hle : (t k : ℝ) ≤ t (k + 1) := htm (Nat.le_succ k)
    have hI : ∀ s ∈ Icc (t k : ℝ) (t (k + 1)), s ∈ Icc a b := fun s hs =>
      ⟨(t k).2.1.trans hs.1, hs.2.trans (t (k + 1)).2.2⟩
    obtain ⟨Q₂, K₂, h₂⟩ := exists_isTransport_of_chart hle (fun s hs => hγ s (hI s hs))
      (chart_mem_atlas (Space n) (γ i)) (fun s hs => hi (a := ⟨s, hI s hs⟩) hs)
      (chart_mem_atlas (Space n) (γ (t k))) (mem_chart_source _ _) he'' h'' Q₁
    exact ⟨Q₂, _, h₁.trans h₂ (t k).2.1 hle⟩

end Riemannian
