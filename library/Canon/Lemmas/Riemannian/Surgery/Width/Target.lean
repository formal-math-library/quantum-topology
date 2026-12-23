/-
The ambient metric of a retraction onto an embedded Riemannian manifold.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.Immersion
import Canon.Lemmas.Riemannian.ChartMetric
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The ambient metric of an embedded Riemannian manifold

Let `ι` embed `M` into a Euclidean space and let `r` retract an open set `U` onto it.  A cut-off
`χ` supported in `U` extends the retraction metric `r^* g + |d(x - ι (r x))|²` to a metric of the
whole space, linearly in `g`.  Where `χ = 1` the submanifold is isometrically and totally
geodesically embedded, and `ι ∘ r` does not increase lengths there.

## Main definitions

* `Riemannian.Width.ambientMetric`.

## Main results

* `Riemannian.Width.exists_ambient_cutoff`: a cut-off with the properties used here exists.
* `Riemannian.Width.isMetricOn_ambientMetric`: it is a metric on the whole space.
* `Riemannian.Width.ambientMetric_map`, `Riemannian.Width.ambientMetric_retraction_le`: isometry
  and contraction.
* `Riemannian.Width.map_curvature_ambientMetric`: curvature on tangent vectors.
-/

open Bundle Filter Set
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {ι : M → EuclideanSpace ℝ (Fin N)} {r : EuclideanSpace ℝ (Fin N) → M}
  {χ : EuclideanSpace ℝ (Fin N) → ℝ} {U : Set (EuclideanSpace ℝ (Fin N))}

/-- A retraction and a cut-off around an embedded manifold. -/
structure IsTube (ι : M → EuclideanSpace ℝ (Fin N)) (r : EuclideanSpace ℝ (Fin N) → M)
    (χ : EuclideanSpace ℝ (Fin N) → ℝ) (U : Set (EuclideanSpace ℝ (Fin N))) : Prop where
  /-- The domain of the retraction is open. -/
  isOpen : IsOpen U
  /-- The embedding is smooth. -/
  contMDiff_embedding : ContMDiff (𝓡 n) (𝓡 N) ∞ ι
  /-- The retraction is smooth. -/
  contMDiffOn_retraction : ContMDiffOn (𝓡 N) (𝓡 n) ∞ r U
  /-- It is a retraction. -/
  left_inv : ∀ p, r (ι p) = p
  /-- The cut-off is smooth. -/
  contDiff_cutoff : ContDiff ℝ ∞ χ
  /-- It takes its values in `[0, 1]`. -/
  mem_Icc : ∀ x, χ x ∈ Icc (0 : ℝ) 1
  /-- It is supported in the domain of the retraction. -/
  tsupport_subset : tsupport χ ⊆ U
  /-- It is one near the manifold. -/
  eventually_eq_one : ∀ p, ∀ᶠ x in 𝓝 (ι p), χ x = 1

omit [IsManifold (𝓡 n) ∞ M] in
/-- An embedded compact manifold with a retraction has a cut-off. -/
theorem exists_ambient_cutoff [CompactSpace M] (hU : IsOpen U) (hι : ContMDiff (𝓡 n) (𝓡 N) ∞ ι)
    (hr : ContMDiffOn (𝓡 N) (𝓡 n) ∞ r U) (hmem : ∀ p, ι p ∈ U) (hinv : ∀ p, r (ι p) = p) :
    ∃ χ, IsTube (n := n) ι r χ U := by
  have hK : IsCompact (range ι) := isCompact_range hι.continuous
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU (range_subset_iff.2 hmem)
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 N)
    (s := (Metric.thickening δ (range ι))ᶜ) (t := Metric.cthickening (δ / 2) (range ι))
    Metric.isOpen_thickening.isClosed_compl Metric.isClosed_cthickening
    (disjoint_compl_left_iff_subset.2 (Metric.cthickening_subset_thickening' hδ (by linarith) _))
  refine ⟨f, hU, hι, hr, hinv, contMDiff_iff_contDiff.1 f.contMDiff, hf, ?_, fun p => ?_⟩
  · refine (closure_minimal (fun x hx => ?_) Metric.isClosed_cthickening).trans hδU
    exact Metric.thickening_subset_cthickening _ _ (by_contra fun h => hx (hf0 h))
  · exact Filter.mem_of_superset (Metric.isOpen_thickening.mem_nhds
      (Metric.self_subset_thickening (half_pos hδ) _ (mem_range_self p)))
      fun x hx => hf1 (Metric.thickening_subset_cthickening _ _ hx)

variable (g ι r χ) in
/-- The extension of the retraction metric by the cut-off. -/
def ambientMetric (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  let A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 N) (𝓡 n) r x
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := g.inner (r x)
  let S : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    ContinuousLinearMap.id ℝ _ - fderiv ℝ (ι ∘ r) x
  let I : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := innerSL ℝ
  χ x • (B.bilinearComp A A + I.bilinearComp S S) + (1 - χ x) • I

/-- The value of the ambient metric. -/
theorem ambientMetric_apply (x a b : EuclideanSpace ℝ (Fin N)) :
    ambientMetric g ι r χ x a b =
      χ x * (g.inner (r x) (mfderiv (𝓡 N) (𝓡 n) r x a) (mfderiv (𝓡 N) (𝓡 n) r x b) +
          ⟪a - fderiv ℝ (ι ∘ r) x a, b - fderiv ℝ (ι ∘ r) x b⟫) + (1 - χ x) * ⟪a, b⟫ := by
  simp only [ambientMetric, add_apply, smul_apply, smul_eq_mul]
  rfl

variable (hT : IsTube (n := n) ι r χ U)
include hT

/-- The retraction and its composite with the embedding, read in a chart. -/
theorem IsTube.chart_read {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ U)
    (hrx : r x ∈ e.source) :
    ContDiffAt ℝ ∞ (e ∘ r) x ∧ ContDiffAt ℝ ∞ (ι ∘ e.symm) (e (r x)) ∧
      ∀ a b : EuclideanSpace ℝ (Fin N),
        g.inner (r x) (mfderiv (𝓡 N) (𝓡 n) r x a) (mfderiv (𝓡 N) (𝓡 n) r x b) =
            chartMetric g.inner e (e (r x)) (fderiv ℝ (e ∘ r) x a) (fderiv ℝ (e ∘ r) x b) ∧
          fderiv ℝ (ι ∘ r) x a = fderiv ℝ (ι ∘ e.symm) (e (r x)) (fderiv ℝ (e ∘ r) x a) := by
  have hrs : ContMDiffAt (𝓡 N) (𝓡 n) ∞ r x :=
    hT.contMDiffOn_retraction.contMDiffAt (hT.isOpen.mem_nhds hx)
  have hes : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e (r x) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hrx
  have hR : ContDiffAt ℝ ∞ (e ∘ r) x := contMDiffAt_iff_contDiffAt.1 (hes.comp x hrs)
  have hφ : ContDiffAt ℝ ∞ (ι ∘ e.symm) (e (r x)) :=
    contMDiffAt_iff_contDiffAt.1 (hT.contMDiff_embedding.contMDiffAt.comp (e (r x))
      ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hrx))))
  refine ⟨hR, hφ, fun a b => ⟨?_, ?_⟩⟩
  · have hc : ∀ c, fderiv ℝ (e ∘ r) x c =
        mfderiv (𝓡 n) (𝓡 n) e (r x) (mfderiv (𝓡 N) (𝓡 n) r x c) := fun c => by
      rw [← mfderiv_eq_fderiv, mfderiv_comp x (hes.mdifferentiableAt (by simp))
        (hrs.mdifferentiableAt (by simp))]
      rfl
    rw [hc, hc]
    exact (chartMetric_apply_mfderiv g he hrx _ _).symm
  · have he' : (ι ∘ r) =ᶠ[𝓝 x] (ι ∘ e.symm) ∘ (e ∘ r) := by
      filter_upwards [hrs.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hrx)] with z hz
      simp [e.left_inv hz]
    rw [he'.fderiv_eq, fderiv_comp x (hφ.differentiableAt (by simp))
      (hR.differentiableAt (by simp))]
    rfl

/-- The ambient metric is a metric on the whole space. -/
theorem isMetricOn_ambientMetric : IsMetricOn (ambientMetric g ι r χ) univ where
  isOpen := isOpen_univ
  contDiffOn := fun x _ => ContDiffAt.contDiffWithinAt <| contDiffAt_clm_apply fun a =>
    contDiffAt_clm_apply fun b => by
      simp only [ambientMetric_apply]
      by_cases hx : x ∈ tsupport χ
      · have hxU := hT.tsupport_subset hx
        set e := chartAt (EuclideanSpace ℝ (Fin n)) (r x) with he_def
        have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ _
        have hrx : r x ∈ e.source := mem_chart_source _ _
        obtain ⟨hR, hφ, -⟩ := hT.chart_read (g := g) he hxU hrx
        have hd : ∀ c, ContDiffAt ℝ ∞ (fun z => fderiv ℝ (e ∘ r) z c) x := fun c =>
          (hR.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
        have hd' : ∀ c, ContDiffAt ℝ ∞
            (fun z => fderiv ℝ (ι ∘ e.symm) (e (r z)) (fderiv ℝ (e ∘ r) z c)) x := fun c =>
          ((hφ.fderiv_right (m := ∞) (by simp)).comp x hR).clm_apply (hd c)
        have hh : ContDiffAt ℝ ∞ (fun z => chartMetric g.inner e (e (r z))) x :=
          ContDiffAt.comp (g := chartMetric g.inner e) (f := e ∘ r) x
            ((contDiffOn_chartMetric g he).contDiffAt
              (e.open_target.mem_nhds (e.map_source hrx))) hR
        have hs := ((hT.contDiff_cutoff.contDiffAt (x := x)).mul
          (((hh.clm_apply (hd a)).clm_apply (hd b)).add
            (((contDiffAt_const (c := a)).sub (hd' a)).inner ℝ
              ((contDiffAt_const (c := b)).sub (hd' b))))).add
          (((contDiffAt_const (c := (1 : ℝ))).sub hT.contDiff_cutoff.contDiffAt).mul
            (contDiffAt_const (c := (⟪a, b⟫ : ℝ))))
        refine hs.congr_of_eventuallyEq ?_
        filter_upwards [hT.isOpen.mem_nhds hxU,
          ((hT.contMDiffOn_retraction.contMDiffAt
            (hT.isOpen.mem_nhds hxU)).continuousAt.preimage_mem_nhds
            (e.open_source.mem_nhds hrx))] with z hzU hz
        obtain ⟨-, -, h⟩ := hT.chart_read (g := g) he hzU hz
        simp only [(h a b).1, (h a b).2, (h b a).2]
      · refine (contDiffAt_const (c := (⟪a, b⟫ : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with z hz
        simp [image_eq_zero_of_notMem_tsupport hz]
  symm x a b := by
    simp only [ambientMetric_apply]
    rw [g.symm (r x) _ _, real_inner_comm (a - _), real_inner_comm a]
  pos x _ a ha := by
    rw [ambientMetric_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    obtain ⟨h0, h1⟩ := hT.mem_Icc x
    have ha0 : 0 < ‖a‖ ^ 2 := by positivity
    set v := mfderiv (𝓡 N) (𝓡 n) r x a with hv
    by_cases hv0 : v = 0
    · rcases eq_or_lt_of_le h0 with h | h
      · rw [← h]
        simpa using ha0
      have hxU : x ∈ U := hT.tsupport_subset (subset_tsupport _ h.ne')
      have hd : fderiv ℝ (ι ∘ r) x a = 0 := by
        rw [← mfderiv_eq_fderiv, mfderiv_comp x (hT.contMDiff_embedding.mdifferentiable (by simp) _)
          ((hT.contMDiffOn_retraction.contMDiffAt (hT.isOpen.mem_nhds hxU)).mdifferentiableAt
            (by simp))]
        show mfderiv (𝓡 n) (𝓡 N) ι (r x) v = 0
        rw [hv0, map_zero]
      rw [hv0, hd, sub_zero]
      simp only [map_zero, zero_add]
      nlinarith
    · have := g.pos (r x) v hv0
      rcases eq_or_lt_of_le h0 with h | h
      · rw [← h]
        simpa using ha0
      have h2 : 0 ≤ ‖a - fderiv ℝ (ι ∘ r) x a‖ ^ 2 := sq_nonneg _
      nlinarith [mul_pos h this]

/-- Near the manifold the ambient metric is the retraction metric, read in any chart. -/
theorem ambientMetric_eventually_eq {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {p : M} (hp : p ∈ e.source) :
    ∀ᶠ x in 𝓝 (ι p), ∀ a b, ambientMetric g ι r χ x a b =
      chartMetric g.inner e ((e ∘ r) x) (fderiv ℝ (e ∘ r) x a) (fderiv ℝ (e ∘ r) x b) +
        ⟪a - fderiv ℝ (ι ∘ e.symm) ((e ∘ r) x) (fderiv ℝ (e ∘ r) x a),
          b - fderiv ℝ (ι ∘ e.symm) ((e ∘ r) x) (fderiv ℝ (e ∘ r) x b)⟫ := by
  have hmem : ι p ∈ U := hT.tsupport_subset (subset_tsupport _
    (show χ (ι p) ≠ 0 by rw [(hT.eventually_eq_one p).self_of_nhds]; exact one_ne_zero))
  have hr := (hT.contMDiffOn_retraction.contMDiffAt (hT.isOpen.mem_nhds hmem)).continuousAt
  filter_upwards [hT.eventually_eq_one p, hT.isOpen.mem_nhds hmem,
    hr.preimage_mem_nhds (e.open_source.mem_nhds (by rw [hT.left_inv]; exact hp))]
    with x h1 hxU hxe
  intro a b
  obtain ⟨-, -, h⟩ := hT.chart_read (g := g) he hxU hxe
  rw [ambientMetric_apply, h1, (h a b).1, (h a b).2, (h b a).2]
  simp

/-- **Curvature on tangent vectors.**  In a chart the parametrisation of the submanifold is
totally geodesic, and it carries the curvature of `g` to that of the ambient metric. -/
theorem map_curvature_ambientMetric {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ e.target) :
    (∀ u v, fderiv ℝ (ι ∘ e.symm) y (christoffel (chartMetric g.inner e) y u v) =
        fderiv ℝ (fderiv ℝ (ι ∘ e.symm)) y u v + christoffel (ambientMetric g ι r χ) (ι (e.symm y))
          (fderiv ℝ (ι ∘ e.symm) y u) (fderiv ℝ (ι ∘ e.symm) y v)) ∧
      ∀ u v w, fderiv ℝ (ι ∘ e.symm) y (curvature (chartMetric g.inner e) y u v w) =
        curvature (ambientMetric g ι r χ) (ι (e.symm y)) (fderiv ℝ (ι ∘ e.symm) y u)
          (fderiv ℝ (ι ∘ e.symm) y v) (fderiv ℝ (ι ∘ e.symm) y w) := by
  have hev : ∀ z ∈ e.target, ∀ u v,
      fderiv ℝ (ι ∘ e.symm) z (christoffel (chartMetric g.inner e) z u v) =
        fderiv ℝ (fderiv ℝ (ι ∘ e.symm)) z u v + christoffel (ambientMetric g ι r χ)
          ((ι ∘ e.symm) z) (fderiv ℝ (ι ∘ e.symm) z u) (fderiv ℝ (ι ∘ e.symm) z v) := by
    intro z hz
    have hmem : ι (e.symm z) ∈ U := hT.tsupport_subset (subset_tsupport _
      (show χ (ι (e.symm z)) ≠ 0 by
        rw [(hT.eventually_eq_one _).self_of_nhds]; exact one_ne_zero))
    have hrz : r (ι (e.symm z)) ∈ e.source := by rw [hT.left_inv]; exact e.map_target hz
    obtain ⟨hR, hφ, -⟩ := hT.chart_read (g := g) he hmem hrz
    rw [hT.left_inv, e.right_inv hz] at hφ
    refine map_christoffel_of_retraction (isMetricOn_chartMetric g he)
      (isMetricOn_ambientMetric (g := g) hT) hz (mem_univ _) (hφ.of_le (WithTop.coe_le_coe.2 le_top))
      (hR.of_le (WithTop.coe_le_coe.2 le_top)) ?_
      (ambientMetric_eventually_eq (g := g) hT he (e.map_target hz))
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    simp [hT.left_inv, e.right_inv hw]
  refine ⟨hev y hy, map_curvature_of_totallyGeodesic (isMetricOn_chartMetric g he)
    (isMetricOn_ambientMetric (g := g) hT) hy (mem_univ _) ?_
    (Filter.eventually_of_mem (e.open_target.mem_nhds hy) hev)⟩
  exact (contMDiffAt_iff_contDiffAt.1 (hT.contMDiff_embedding.contMDiffAt.comp y
    ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
      (e.open_target.mem_nhds hy)))).of_le (WithTop.coe_le_coe.2 le_top)

/-- **The embedding is isometric.** -/
theorem ambientMetric_map (p : M) (v w : TangentSpace (𝓡 n) p) :
    ambientMetric g ι r χ (ι p) (mfderiv (𝓡 n) (𝓡 N) ι p v) (mfderiv (𝓡 n) (𝓡 N) ι p w) =
      g.inner p v w := by
  have hmem : ι p ∈ U := hT.tsupport_subset (subset_tsupport _
    (show χ (ι p) ≠ 0 by rw [(hT.eventually_eq_one p).self_of_nhds]; exact one_ne_zero))
  have hrd : MDifferentiableAt (𝓡 N) (𝓡 n) r (ι p) :=
    (hT.contMDiffOn_retraction.contMDiffAt (hT.isOpen.mem_nhds hmem)).mdifferentiableAt (by simp)
  have hid := hT.left_inv
  have hιd := hT.contMDiff_embedding.mdifferentiable (by simp) p
  have hc : ∀ c, mfderiv (𝓡 N) (𝓡 n) r (ι p) (mfderiv (𝓡 n) (𝓡 N) ι p c) = c := fun c => by
    have h := mfderiv_comp p hrd hιd
    rw [show r ∘ ι = id from funext hid, mfderiv_id] at h
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L c) h).symm
  have hπ : ∀ c, fderiv ℝ (ι ∘ r) (ι p) (mfderiv (𝓡 n) (𝓡 N) ι p c) =
      mfderiv (𝓡 n) (𝓡 N) ι p c := fun c => by
    have h := mfderiv_comp (ι p) (hT.contMDiff_embedding.mdifferentiable (by simp) (r (ι p))) hrd
    rw [mfderiv_eq_fderiv] at h
    rw [h]
    show mfderiv (𝓡 n) (𝓡 N) ι (r (ι p)) (mfderiv (𝓡 N) (𝓡 n) r (ι p) _) = _
    rw [hc, hid]
  refine (ambientMetric_apply (g := g) (ι := ι) (r := r) (χ := χ) _ _ _).trans ?_
  rw [(hT.eventually_eq_one p).self_of_nhds, hπ, hπ, hc, hc, hid, one_mul, sub_self (1 : ℝ),
    zero_mul, add_zero, add_eq_left]
  have h0 : ∀ a b : EuclideanSpace ℝ (Fin N), (⟪a - a, b - b⟫ : ℝ) = 0 := fun a b => by simp
  exact h0 _ _

/-- **Retraction does not increase lengths.** -/
theorem ambientMetric_retraction_le {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ U) (h1 : χ x = 1)
    (a : EuclideanSpace ℝ (Fin N)) :
    ambientMetric g ι r χ (ι (r x)) (fderiv ℝ (ι ∘ r) x a) (fderiv ℝ (ι ∘ r) x a) ≤
      ambientMetric g ι r χ x a a := by
  have h : fderiv ℝ (ι ∘ r) x a =
      mfderiv (𝓡 n) (𝓡 N) ι (r x) (mfderiv (𝓡 N) (𝓡 n) r x a) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp x (hT.contMDiff_embedding.mdifferentiable (by simp) _)
      ((hT.contMDiffOn_retraction.contMDiffAt (hT.isOpen.mem_nhds hx)).mdifferentiableAt (by simp))]
    rfl
  rw [h, ambientMetric_map hT, ambientMetric_apply, h1, real_inner_self_eq_norm_sq, one_mul,
    sub_self, zero_mul, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Riemannian.Width
