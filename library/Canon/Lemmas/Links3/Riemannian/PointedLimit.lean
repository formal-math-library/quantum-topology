/-
Pointed limits of Riemannian manifolds and the covering of balls.
-/
import Canon.Lemmas.Links3.Analysis.SmoothConvergence
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Geometrisation.HopfRinow
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedEmbeddings
import Canon.Lemmas.Riemannian.Surgery.Necks.PointedNecks
import Canon.Published3.Riemannian.PointedLimit

/-!
# Smooth pointed convergence

Maps that show the smooth convergence of pointed Riemannian manifolds to a complete limit cover
every ball about the base points by the image of one compact set.  So they form a pointed limit in
the sense of `Riemannian.IsPointedLimit`, and conversely.

* `Published3.Riemannian.IsPointedConvergence.isPointedLimit`
* `Published3.Riemannian.isPointedConvergence_of_isPointedLimit`
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology ENNReal
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Published3.Riemannian

variable {ι : Type*} {l : Filter ι} {n : ℕ} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : M i => TangentSpace (𝓡 n) y)} {x : ∀ i, M i}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : N => TangentSpace (𝓡 n) y)} {p : N} {φ : ∀ i, N → M i}

/-- A map that is smooth with bijective differentials at the points of a set is a local
diffeomorphism on the interior. -/
theorem isLocalDiffeomorphOn_interior {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f : N → M} {L : Set N}
    (hf : ∀ z ∈ L, ContMDiffAt (𝓡 n) (𝓡 n) ∞ f z ∧
      Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f z)) :
    IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ f (interior L) := fun z =>
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    ((isOpen_interior.eventually_mem z.2).mono fun w hw => (hf w (interior_subset hw)).1)
    (hf z (interior_subset z.2)).2

/-- In a chart the form that a map pulls back is the pull-back by the parametrisation. -/
theorem chartMetric_comapForm {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : M => TangentSpace (𝓡 n) y)) {f : N → M}
    {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) N) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ e.target) (hf : MDifferentiableAt (𝓡 n) (𝓡 n) f (e.symm z)) :
    chartMetric (_root_.Riemannian.comapForm f g) e z = pullbackMetric g (f ∘ e.symm) z := by
  have h := mfderiv_comp z hf ((mdifferentiable_of_mem_atlas he).mdifferentiableAt_symm hz)
  ext u v
  change g.inner (f (e.symm z)) (mfderiv (𝓡 n) (𝓡 n) f (e.symm z) (mfderiv (𝓡 n) (𝓡 n) e.symm z u))
    (mfderiv (𝓡 n) (𝓡 n) f (e.symm z) (mfderiv (𝓡 n) (𝓡 n) e.symm z v)) =
      g.inner (f (e.symm z)) (mfderiv (𝓡 n) (𝓡 n) (f ∘ e.symm) z u)
        (mfderiv (𝓡 n) (𝓡 n) (f ∘ e.symm) z v)
  rw [h]
  rfl

/-- Maps that are smooth near the point eventually pull back the same near it in both senses. -/
theorem eventually_eqOn_pullbackMetric
    (hφ : ∀ K : Set N, IsCompact K → ∀ᶠ i in l, ∀ z ∈ K, ContMDiffAt (𝓡 n) (𝓡 n) ∞ (φ i) z)
    {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) N) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ e.target) : ∃ W ∈ 𝓝 z, ∀ᶠ i in l,
      EqOn (chartMetric (_root_.Riemannian.comapForm (φ i) (g i)) e)
        (pullbackMetric (g i) (φ i ∘ e.symm)) W := by
  obtain ⟨W, hW, hWe, hWc⟩ := local_compact_nhds (e.open_target.mem_nhds hz)
  refine ⟨W, hW, (hφ _ (hWc.image_of_continuousOn (e.continuousOn_symm.mono hWe))).mono
    fun i hi w hw => ?_⟩
  exact chartMetric_comapForm (g i) he (hWe hw)
    ((hi _ (mem_image_of_mem _ hw)).mdifferentiableAt (by simp))

/-- The forms pulled back are uniformly close to the limit on compact sets. -/
theorem eventually_abs_sub_le_of_tendstoNear (ht : ∀ y : N, SmoothConvergence.TendstoNear l
      (fun i => chartMetric (_root_.Riemannian.comapForm (φ i) (g i))
        (chartAt (EuclideanSpace ℝ (Fin n)) y))
      (chartMetric h.inner (chartAt (EuclideanSpace ℝ (Fin n)) y))
      (chartAt (EuclideanSpace ℝ (Fin n)) y y)) {K : Set N} (hK : IsCompact K) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ i in l, ∀ y ∈ K, ∀ v : TangentSpace (𝓡 n) y,
      |_root_.Riemannian.comapForm (φ i) (g i) y v v - h.inner y v v| ≤ δ * h.inner y v v :=
  _root_.Riemannian.eventually_abs_form_sub_le h
    (fun i => _root_.Riemannian.comapForm (φ i) (g i)) hK (fun y _ => ht y) hδ

/-- If the forms pulled back converge, the differentials are eventually bijective on compact
sets. -/
theorem eventually_bijective_mfderiv_of_tendstoNear (ht : ∀ y : N, SmoothConvergence.TendstoNear l
      (fun i => chartMetric (_root_.Riemannian.comapForm (φ i) (g i))
        (chartAt (EuclideanSpace ℝ (Fin n)) y))
      (chartMetric h.inner (chartAt (EuclideanSpace ℝ (Fin n)) y))
      (chartAt (EuclideanSpace ℝ (Fin n)) y y)) {K : Set N} (hK : IsCompact K) :
    ∀ᶠ i in l, ∀ y ∈ K, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) (φ i) y) := by
  filter_upwards [eventually_abs_sub_le_of_tendstoNear ht hK (show (0 : ℝ) < 1 / 2 by norm_num)]
    with i hi y hy
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) (φ i) y
  have hinj : Function.Injective L := (injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra hne
    have h0 : _root_.Riemannian.comapForm (φ i) (g i) y v v = 0 := by
      show (g i).inner (φ i y) (L v) (L v) = 0
      rw [hv]
      exact congrArg (fun B : TangentSpace (𝓡 n) (φ i y) →L[ℝ] ℝ => B 0) (map_zero _)
    have h1 := hi y hy v
    rw [h0, zero_sub, abs_neg, abs_of_pos (h.pos y v hne)] at h1
    linarith [h.pos y v hne]
  exact ⟨hinj, LinearMap.surjective_of_injective (f := L.toLinearMap) hinj⟩

namespace IsPointedConvergence

variable (hφ : IsPointedConvergence l g x h p φ)
include hφ

/-- The maps are eventually smooth at the points of a compact set. -/
theorem eventually_contMDiffAt (K : Set N) (hK : IsCompact K) :
    ∀ᶠ i in l, ∀ z ∈ K, ContMDiffAt (𝓡 n) (𝓡 n) ∞ (φ i) z :=
  (hφ.exists_isOpen K hK).mono fun _ ⟨_, _, hKU, _, hs⟩ _ hz =>
    (hs ⟨_, hKU hz⟩).contMDiffAt

/-- The forms pulled back converge near each point. -/
theorem tendstoNear (y : N) : SmoothConvergence.TendstoNear l
    (fun i => chartMetric (_root_.Riemannian.comapForm (φ i) (g i))
      (chartAt (EuclideanSpace ℝ (Fin n)) y))
    (chartMetric h.inner (chartAt (EuclideanSpace ℝ (Fin n)) y))
    (chartAt (EuclideanSpace ℝ (Fin n)) y y) := by
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) y).map_source (mem_chart_source _ y)
  obtain ⟨W, hW, hev⟩ := eventually_eqOn_pullbackMetric (g := g) hφ.eventually_contMDiffAt
    (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) y) hy
  exact (((tendstoSmoothlyOn_iff_tendstoNear (chartAt _ y).open_target).1 (hφ.tendsto y)).2 _
    hy).congr hW hev fun _ _ => rfl

/-- The forms pulled back are uniformly close to the limit on compact sets. -/
theorem eventually_abs_sub_le {K : Set N} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ y ∈ K, ∀ v : TangentSpace (𝓡 n) y,
      |_root_.Riemannian.comapForm (φ i) (g i) y v v - h.inner y v v| ≤ δ * h.inner y v v :=
  eventually_abs_sub_le_of_tendstoNear hφ.tendstoNear hK hδ

/-- On compact sets the differentials are eventually bijective. -/
theorem eventually_bijective_mfderiv {K : Set N} (hK : IsCompact K) :
    ∀ᶠ i in l, ∀ y ∈ K, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) (φ i) y) :=
  eventually_bijective_mfderiv_of_tendstoNear hφ.tendstoNear hK

/-- In the interior of a compact set the maps are eventually open embeddings. -/
theorem eventually_exists_openPartialHomeomorph {L : Set N} (hL : IsCompact L) :
    ∀ᶠ i in l, ∃ Φ : OpenPartialHomeomorph N (M i), Φ.source = interior L ∧ ⇑Φ = φ i ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source := by
  have : Nonempty N := ⟨p⟩
  filter_upwards [hφ.exists_isOpen L hL, hφ.eventually_contMDiffAt L hL,
    hφ.eventually_bijective_mfderiv hL] with i ⟨U, _, hLU, hinj, _⟩ hsm hbij
  exact _root_.Riemannian.exists_openPartialHomeomorph_interior (hinj.mono hLU) hsm hbij

/-- Maps to a complete limit cover the balls about the base points by the images of compact
sets. -/
theorem exists_ball_subset [T2Space N] [∀ i, T2Space (M i)] (hc : _root_.Riemannian.IsComplete h)
    (R : ℝ) : ∃ K, IsCompact K ∧ ∀ᶠ i in l, _root_.Riemannian.ball (g i) (x i) R ⊆ φ i '' K := by
  have hK := _root_.Riemannian.isCompact_setOf_riemannianEDist_le h hc p (2 * R)
  refine ⟨_, hK, ?_⟩
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) N
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  filter_upwards [hφ.apply_base, hφ.eventually_exists_openPartialHomeomorph hL,
    hφ.eventually_abs_sub_le hL (show (0 : ℝ) < 3 / 4 by norm_num)]
    with i hb ⟨Φ, hΦ, he, hs⟩ hi y hy
  rw [← he] at hb hi ⊢
  have hle : ∀ z ∈ Φ.source, ∀ v : TangentSpace (𝓡 n) z,
      (1 / 2) ^ 2 * h.inner z v v ≤ _root_.Riemannian.Global.comapForm (g i) Φ z v v :=
    fun z hz v => by
      have h1 := (abs_le.1 (hi z (interior_subset (hΦ ▸ hz)) v)).1
      change _ ≤ _root_.Riemannian.comapForm Φ (g i) z v v
      linarith
  obtain ⟨q, hq, hqy⟩ := _root_.Riemannian.exists_preimage_of_riemannianEDist_lt (g := h) (p := p)
    (R := ENNReal.ofReal (2 * R)) hs (by norm_num) hle hK (hΦ ▸ hKL) (fun z hz => hz.le) (z := y)
    (by
      rw [hb, ← ENNReal.ofReal_mul (by norm_num), show 1 / 2 * (2 * R) = R by ring]
      exact hy)
  exact ⟨q, hq.le, hqy⟩

/-- Maps that show the smooth convergence to a complete limit form a pointed limit. -/
theorem isPointedLimit [T2Space N] [∀ i, T2Space (M i)] (hc : _root_.Riemannian.IsComplete h) :
    _root_.Riemannian.IsPointedLimit l g x h p φ where
  base := hφ.apply_base
  smooth := hφ.eventually_contMDiffAt
  injOn K hK := (hφ.exists_isOpen K hK).mono fun _ ⟨_, _, hKU, hinj, _⟩ => hinj.mono hKU
  tendstoNear := hφ.tendstoNear
  exhausts := hφ.exists_ball_subset hc

end IsPointedConvergence

/-- A pointed limit through maps is given by maps that show the smooth convergence. -/
theorem isPointedConvergence_of_isPointedLimit [T2Space N]
    (hF : _root_.Riemannian.IsPointedLimit l g x h p φ) : IsPointedConvergence l g x h p φ where
  apply_base := hF.base
  exists_isOpen K hK := by
    have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) N
    obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
    filter_upwards [hF.smooth L hL, hF.injOn L hL,
      eventually_bijective_mfderiv_of_tendstoNear hF.tendstoNear hL] with i hs hi hb
    exact ⟨interior L, isOpen_interior, hKL, hi.mono interior_subset,
      isLocalDiffeomorphOn_interior fun z hz => ⟨hs z hz, hb z hz⟩⟩
  tendsto y := (tendstoSmoothlyOn_iff_tendstoNear (chartAt _ y).open_target).2
    ⟨_root_.Riemannian.contDiffOn_chartMetric h (chart_mem_atlas _ y), fun z hz =>
      hF.tendstoNear_pullback (chartAt _ y).open_target (contMDiffOn_chart_symm) hz⟩

end Published3.Riemannian
