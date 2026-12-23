/-
Smooth pointed convergence through embeddings of the compact sets of the limit.
-/
import Canon.Lemmas.Gauge.Patching.SmoothConvergence
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.Riemannian.Geometrisation.PinchedLimit

/-!
# Pointed limits through embeddings

Manifolds `(M i, g i, x i)` converge to `(H, h, p)` through maps `F i : H → M i` when on each
compact set the maps are eventually smooth and injective, pull `g i` back to forms tending to `h`
with all derivatives, take `p` to `x i`, and eventually cover every ball about `x i` by the image
of a compact set.

* `Riemannian.eventually_abs_form_sub_le`: forms converging in the preferred charts are uniformly
  close to the metric on compact sets.
* `Riemannian.exists_openPartialHomeomorph_interior`: an injective local diffeomorphism of a set is
  an open embedding of its interior.
* `Riemannian.IsPointedLimit`, `IsPointedLimit.comp_tendsto`.
* `Riemannian.IsPointedLimit.eventually_abs_comapForm_sub_le`: the forms are uniformly close to `h`
  on compact sets.
* `Riemannian.IsPointedLimit.eventually_exists_openPartialHomeomorph`: near a compact set the maps
  are eventually open embeddings.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open SmoothConvergence (TendstoNear)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

variable {n : ℕ} {ι : Type*} {H : Type*} [TopologicalSpace H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H] {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)]

/-- **Forms converging in the preferred charts are uniformly close to the metric** on compact
sets, relative to it. -/
theorem eventually_abs_form_sub_le {l : Filter ι}
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : H => TangentSpace (𝓡 n) x))
    (A : ι → (y : H) → TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y →L[ℝ] ℝ) {K : Set H}
    (hK : IsCompact K)
    (hA : ∀ y ∈ K, TendstoNear l
      (fun i => chartMetric (A i) (chartAt (EuclideanSpace ℝ (Fin n)) y))
      (chartMetric h.inner (chartAt (EuclideanSpace ℝ (Fin n)) y))
      (chartAt (EuclideanSpace ℝ (Fin n)) y y))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ y ∈ K, ∀ v : TangentSpace (𝓡 n) y,
      |A i y v v - h.inner y v v| ≤ δ * h.inner y v v := by
  refine hK.induction_on
    (p := fun S => ∀ᶠ i in l, ∀ y ∈ S, ∀ v : TangentSpace (𝓡 n) y,
      |A i y v v - h.inner y v v| ≤ δ * h.inner y v v)
    (Eventually.of_forall fun _ y hy => absurd hy (notMem_empty y))
    (fun s t hst ht => ht.mono fun i hi y hy => hi y (hst hy))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with i hi hi' y hy
      exact hy.elim (hi y) (hi' y)) fun y hy => ?_
  set c := chartAt (EuclideanSpace ℝ (Fin n)) y
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) H := chart_mem_atlas _ y
  have hm := isMetricOn_chartMetric h hc
  have hy0 : c y ∈ c.target := c.map_source (mem_chart_source _ y)
  set B₀ := chartMetric h.inner c (c y) with hB₀
  obtain ⟨a, ha, haB⟩ := LocalModels.exists_pos_mul_sq_le B₀ (hm.pos _ hy0)
  obtain ⟨V, hV, hyV, hfV, -, hd⟩ := hA y hy
  have hnear : ∀ᶠ z in 𝓝 (c y), ‖chartMetric h.inner c z - B₀‖ < a / 2 :=
    Metric.tendsto_nhds.1 (hm.contDiffOn.continuousOn.continuousAt (c.open_target.mem_nhds hy0))
      (a / 2) (half_pos ha) |>.mono fun z hz => by rwa [dist_eq_norm] at hz
  obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1
    (hnear.and ((hV.eventually_mem hyV).and (c.open_target.eventually_mem hy0)))
  refine ⟨c.source ∩ c ⁻¹' W, mem_nhdsWithin_of_mem_nhds
    ((c.isOpen_inter_preimage hWo).mem_nhds ⟨mem_chart_source _ y, hyW⟩), ?_⟩
  filter_upwards [(hd 0).eventually_norm_sub_lt (mul_pos hδ (half_pos ha))] with i hi z hz v
  obtain ⟨hz1, hzV, -⟩ := hW _ hz.2
  let w : EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) c z v
  rw [← chartMetric_form_mfderiv (A i) hc hz.1 v v,
    ← chartMetric_form_mfderiv h.inner hc hz.1 v v]
  change |chartMetric (A i) c (c z) w w - chartMetric h.inner c (c z) w w| ≤
    δ * chartMetric h.inner c (c z) w w
  have h1 : a / 2 * ‖w‖ ^ 2 ≤ chartMetric h.inner c (c z) w w := by
    have h2 := (chartMetric h.inner c (c z) - B₀).le_opNorm₂ w w
    rw [sub_apply, sub_apply, Real.norm_eq_abs] at h2
    nlinarith [abs_le.1 (h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hz1.le (norm_nonneg w)) (norm_nonneg w))), haB w]
  have h3 := (chartMetric (A i) c (c z) -
    chartMetric h.inner c (c z)).le_opNorm₂ w w
  rw [sub_apply, sub_apply, Real.norm_eq_abs] at h3
  refine h3.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hi (c z) hzV).le
    (norm_nonneg w)) (norm_nonneg w)).trans ?_)
  calc δ * (a / 2) * ‖w‖ * ‖w‖ = δ * (a / 2 * ‖w‖ ^ 2) := by ring
    _ ≤ δ * chartMetric h.inner c (c z) w w := mul_le_mul_of_nonneg_left h1 hδ.le

omit [IsManifold (𝓡 n) ∞ H] in
/-- An injective local diffeomorphism of a set is an open embedding of its interior. -/
theorem exists_openPartialHomeomorph_interior [Nonempty H] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : H → M} {L : Set H} (hinj : InjOn f L)
    (hsm : ∀ y ∈ L, ContMDiffAt (𝓡 n) (𝓡 n) ∞ f y)
    (hbij : ∀ y ∈ L, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f y)) :
    ∃ Φ : OpenPartialHomeomorph H M, Φ.source = interior L ∧ ⇑Φ = f ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source := by
  have hsm' : ContMDiffOn (𝓡 n) (𝓡 n) ∞ f (interior L) := fun y hy =>
    (hsm y (interior_subset hy)).contMDiffWithinAt
  have hopen : IsOpenMap ((interior L).domRestrict f) := by
    refine isOpenMap_iff_nhds_le.2 fun y => ?_
    rw [show (interior L).domRestrict f = f ∘ Subtype.val from rfl, ← Filter.map_map,
      isOpen_interior.isOpenEmbedding_subtypeVal.map_nhds_eq y,
      Manifold.map_nhds_eq_of_bijective_mfderiv
        ((hsm y (interior_subset y.2)).of_le (WithTop.coe_le_coe.2 le_top))
        (hbij y (interior_subset y.2))]
    exact le_rfl
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((hinj.mono interior_subset).toPartialEquiv f (interior L)) hsm'.continuousOn hopen
      isOpen_interior, rfl, rfl, hsm'⟩

/-- `(H, h, p)` is the limit of the pointed manifolds `(M i, g i, x i)` through the maps `F i`:
on compact sets these are eventually smooth and injective and pull `g i` back to forms that tend to
`h` with all derivatives, and eventually they cover every ball about `x i` by a compact set. -/
structure IsPointedLimit (l : Filter ι)
    (g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M i => TangentSpace (𝓡 n) x))
    (x : ∀ i, M i)
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : H => TangentSpace (𝓡 n) x))
    (p : H) (F : ∀ i, H → M i) : Prop where
  /-- The base points correspond. -/
  base : ∀ᶠ i in l, F i p = x i
  /-- The maps are eventually smooth on each compact set. -/
  smooth : ∀ K, IsCompact K → ∀ᶠ i in l, ∀ y ∈ K, ContMDiffAt (𝓡 n) (𝓡 n) ∞ (F i) y
  /-- The maps are eventually injective on each compact set. -/
  injOn : ∀ K, IsCompact K → ∀ᶠ i in l, InjOn (F i) K
  /-- The forms pulled back converge with all derivatives. -/
  tendstoNear : ∀ y : H, TendstoNear l
    (fun i => chartMetric (comapForm (F i) (g i)) (chartAt (EuclideanSpace ℝ (Fin n)) y))
    (chartMetric h.inner (chartAt (EuclideanSpace ℝ (Fin n)) y))
    (chartAt (EuclideanSpace ℝ (Fin n)) y y)
  /-- The images of compact sets exhaust. -/
  exhausts : ∀ R : ℝ, ∃ K, IsCompact K ∧ ∀ᶠ i in l, ball (g i) (x i) R ⊆ F i '' K

namespace IsPointedLimit

variable {l : Filter ι}
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M i => TangentSpace (𝓡 n) x)}
  {x : ∀ i, M i}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)}
  {p : H} {F : ∀ i, H → M i}

/-- Convergence passes to subsequences. -/
theorem comp_tendsto (hF : IsPointedLimit l g x h p F) {κ : Type*} {l' : Filter κ} {σ : κ → ι}
    (hσ : Tendsto σ l' l) :
    IsPointedLimit l' (fun k => g (σ k)) (fun k => x (σ k)) h p (fun k => F (σ k)) where
  base := hσ.eventually hF.base
  smooth K hK := hσ.eventually (hF.smooth K hK)
  injOn K hK := hσ.eventually (hF.injOn K hK)
  tendstoNear y := by
    obtain ⟨V, hV, hyV, hfV, hgV, hd⟩ := hF.tendstoNear y
    exact ⟨V, hV, hyV, hσ.eventually hfV, hgV,
      fun k j hj ε hε => hσ.eventually (hd k j hj ε hε)⟩
  exhausts R := (hF.exhausts R).imp fun K hK => ⟨hK.1, hσ.eventually hK.2⟩

/-- **The forms are uniformly close to the limit on compact sets.** -/
theorem eventually_abs_comapForm_sub_le (hF : IsPointedLimit l g x h p F) {K : Set H}
    (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ y ∈ K, ∀ v : TangentSpace (𝓡 n) y,
      |comapForm (F i) (g i) y v v - h.inner y v v| ≤ δ * h.inner y v v :=
  eventually_abs_form_sub_le h (fun i => comapForm (F i) (g i)) hK (fun y _ => hF.tendstoNear y) hδ

/-- On compact sets the differentials are eventually bijective. -/
theorem eventually_bijective_mfderiv (hF : IsPointedLimit l g x h p F) {K : Set H}
    (hK : IsCompact K) :
    ∀ᶠ i in l, ∀ y ∈ K, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) (F i) y) := by
  filter_upwards [hF.eventually_abs_comapForm_sub_le hK (show (0 : ℝ) < 1 / 2 by norm_num)]
    with i hi y hy
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) (F i) y
  have hinj : Function.Injective L := (injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra hne
    have h0 : comapForm (F i) (g i) y v v = 0 := by
      show (g i).inner (F i y) (L v) (L v) = 0
      rw [hv]
      exact congrArg (fun B : TangentSpace (𝓡 n) (F i y) →L[ℝ] ℝ => B 0) (map_zero _)
    have h1 := hi y hy v
    rw [h0, zero_sub, abs_neg, abs_of_pos (h.pos y v hne)] at h1
    linarith [h.pos y v hne]
  exact ⟨hinj, LinearMap.surjective_of_injective (f := L.toLinearMap) hinj⟩

/-- **Open embeddings.** A compact set has an open neighbourhood with compact closure on which the
maps are eventually open smooth embeddings. -/
theorem eventually_exists_openPartialHomeomorph (hF : IsPointedLimit l g x h p F) [T2Space H]
    {K : Set H} (hK : IsCompact K) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ IsCompact (closure O) ∧ ∀ᶠ i in l,
      ∃ Φ : OpenPartialHomeomorph H (M i), Φ.source = O ∧ ⇑Φ = F i ∧
        ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source := by
  have : LocallyCompactSpace H :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) H
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  have : Nonempty H := ⟨p⟩
  refine ⟨interior L, isOpen_interior, hKL,
    hL.of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset hL.isClosed), ?_⟩
  filter_upwards [hF.injOn L hL, hF.smooth L hL, hF.eventually_bijective_mfderiv hL]
    with i hinj hsm hbij
  exact exists_openPartialHomeomorph_interior hinj hsm hbij

end IsPointedLimit

end Riemannian
