/-
Smooth manifolds are conically smooth stratified spaces with one stratum.
-/
import Canon.Lemmas.Topology.Conical.Examples
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Smooth manifolds as conically smooth spaces

A smooth manifold with one stratum has a conically smooth structure of rank one.  Its atlas
contains, for each chart `φ` of the smooth structure and each ball in the target of `φ`, the
inverse of `φ` on this ball, the ball being read as a Euclidean space.

* `Topology.Conical.manifoldChart`: this chart.
* `Topology.Conical.exists_manifold`: the structure.
-/

open Set OpenPartialHomeomorph
open scoped Manifold ContDiff

noncomputable section

namespace Topology.Conical

open ConicalLevel

variable {n : ℕ} {M : Type} [TopologicalSpace M]

section

variable {φ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
  {c d : EuclideanSpace ℝ (Fin n)} {r s : ℝ}

theorem univBall_mem (hr : 0 < r) (p : EuclideanSpace ℝ (Fin n)) :
    univBall c r p ∈ Metric.ball c r :=
  range_univBall c hr ▸ mem_range_self p

theorem isOpenEmbedding_symm_univBall (hr : 0 < r) (h : Metric.ball c r ⊆ φ.target) :
    IsOpenEmbedding fun x : EuclideanSpace ℝ (Fin n) × OpenCone StratifiedSpace.empty.{0}.carrier =>
      φ.symm (univBall c r x.1) := by
  have hs : ((univBall c r).trans φ.symm).source = univ := by
    rw [OpenPartialHomeomorph.trans_source, univBall_source, univ_inter]
    exact eq_univ_of_forall fun p => h (univBall_mem hr p)
  exact (((univBall c r).trans φ.symm).isOpenEmbedding hs).comp
    (Homeomorph.prodUnique _ _).isOpenEmbedding

variable [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- Where the chart of `φ` on `B(c, r)` lands in the chart of `ψ` on `B(d, s)`, the change between
them is smooth. -/
theorem contDiffOn_univBall_change (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (hr : 0 < r)
    (h : Metric.ball c r ⊆ φ.target) {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : ∀ p ∈ D, φ.symm (univBall c r p) ∈ ψ.source ∧
      ψ (φ.symm (univBall c r p)) ∈ Metric.ball d s) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p => (univBall d s).symm (ψ (φ.symm (univBall c r p)))) D := by
  have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (fun p => φ.symm (univBall c r p)) D :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp
      (contDiff_univBall (n := ⊤)).contMDiff.contMDiffOn fun p _ => h (univBall_mem hr p)
  have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (fun p => ψ (φ.symm (univBall c r p))) D :=
    (contMDiffOn_of_mem_maximalAtlas hψ).comp h1 fun p hp => (hD p hp).1
  exact contDiffOn_univBall_symm.comp (contMDiffOn_iff_contDiffOn.1 h2) fun p hp => (hD p hp).2

/-- A map of basics over two charts of a manifold is a smooth isomorphism onto its image. -/
theorem isSmoothOpenEmbedding_of_symm_univBall (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (hr : 0 < r) (hs : 0 < s)
    (h : Metric.ball c r ⊆ φ.target) (h' : Metric.ball d s ⊆ ψ.target)
    {g : EuclideanSpace ℝ (Fin n) × OpenCone StratifiedSpace.empty.carrier →
      EuclideanSpace ℝ (Fin n) × OpenCone StratifiedSpace.empty.carrier}
    (hg : ∀ x, ψ.symm (univBall d s (g x).1) = φ.symm (univBall c r x.1)) :
    (upTo 1).IsSmoothOpenEmbedding emptyLink₁ emptyLink₁ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) g := by
  have hψ' : ∀ q, ψ (ψ.symm (univBall d s q)) = univBall d s q := fun q =>
    ψ.right_inv (h' (univBall_mem hs q))
  have hφ' : ∀ q, φ (φ.symm (univBall c r q)) = univBall c r q := fun q =>
    φ.right_inv (h (univBall_mem hr q))
  have hf : ∀ p, (g (p, OpenCone.apex)).1 = (univBall d s).symm (ψ (φ.symm (univBall c r p))) :=
    fun p => by
      rw [← hg (p, OpenCone.apex), hψ', (univBall d s).left_inv (univBall_source d s ▸ mem_univ _)]
  have hgf : ∀ p, ψ.symm (univBall d s ((univBall d s).symm (ψ (φ.symm (univBall c r p))))) =
      φ.symm (univBall c r p) := fun p => by
    rw [← hf, hg]
  refine isSmoothOpenEmbedding_emptyLink ?_
    (fun p => (univBall d s).symm (ψ (φ.symm (univBall c r p))))
    (fun q => (univBall c r).symm (φ (ψ.symm (univBall d s q))))
    (fun x => by
      rw [← hf x.1, show x = (x.1, OpenCone.apex) from Prod.ext rfl (Subsingleton.elim _ _)])
    ?_ (fun p => ?_) ?_
  · refine IsOpenEmbedding.of_comp g (isOpenEmbedding_symm_univBall hs h') ?_
    rw [show (fun x : EuclideanSpace ℝ (Fin n) × OpenCone StratifiedSpace.empty.carrier =>
      ψ.symm (univBall d s x.1)) ∘ g = fun x => φ.symm (univBall c r x.1) from funext hg]
    exact isOpenEmbedding_symm_univBall hr h
  · refine contDiffOn_univ.1 (contDiffOn_univBall_change hφ hψ hr h fun p _ => ?_)
    rw [← hg (p, OpenCone.apex), hψ']
    exact ⟨ψ.map_target (h' (univBall_mem hs _)), univBall_mem hs _⟩
  · show (univBall c r).symm (φ (ψ.symm (univBall d s
      ((univBall d s).symm (ψ (φ.symm (univBall c r p))))))) = p
    rw [hgf, hφ', (univBall c r).left_inv (univBall_source c r ▸ mem_univ _)]
  · refine contDiffOn_univBall_change hψ hφ hs h' ?_
    rintro _ ⟨p, rfl⟩
    show ψ.symm (univBall d s ((univBall d s).symm (ψ (φ.symm (univBall c r p))))) ∈ φ.source ∧
      φ (ψ.symm (univBall d s ((univBall d s).symm (ψ (φ.symm (univBall c r p)))))) ∈
        Metric.ball c r
    rw [hgf, hφ']
    exact ⟨φ.map_target (h (univBall_mem hr _)), univBall_mem hr _⟩

end

/-- Every point of a manifold lies at the centre of a small ball of a chart. -/
theorem exists_ball_chart [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (x : M) {u : Set M}
    (hu : IsOpen u) (hx : x ∈ u) :
    ∃ r, 0 < r ∧ Metric.ball (chartAt (EuclideanSpace ℝ (Fin n)) x x) r ⊆
        (chartAt (EuclideanSpace ℝ (Fin n)) x).target ∧
      (chartAt (EuclideanSpace ℝ (Fin n)) x).symm ''
        Metric.ball (chartAt (EuclideanSpace ℝ (Fin n)) x x) r ⊆ u := by
  have hxs := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).isOpen_inter_preimage_symm hu) _
    ⟨(chartAt (EuclideanSpace ℝ (Fin n)) x).map_source hxs, by
      rw [mem_preimage, (chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv hxs]; exact hx⟩
  exact ⟨r, hr, fun y hy => (hb hy).1, image_subset_iff.2 fun y hy => (hb hy).2⟩

variable [T2Space M] [ParacompactSpace M]

/-- The inverse of the chart `φ` of a manifold on the ball `B(c, r)`, read as a Euclidean space. -/
def manifoldChart (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    BasicChart (upTo 1).Str (StratifiedSpace.oneStratum M) :=
  ⟨n, StratifiedSpace.empty, emptyLink₁, fun x => φ.symm (univBall c r x.1)⟩

variable (n M) [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The charts of a manifold on balls satisfy the first two conditions on an atlas. -/
theorem isPreAtlas_manifoldCharts [IsManifold (𝓡 n) ∞ M] :
    (upTo 1).IsPreAtlas 1 (StratifiedSpace.oneStratum M)
      {τ | ∃ φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M, ∃ c r, 0 < r ∧ Metric.ball c r ⊆ φ.target ∧
        τ = manifoldChart φ c r} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨φ, -, c, r, -, -, rfl⟩
    exact inferInstanceAs (CompactSpace PEmpty)
  · rintro _ ⟨φ, -, c, r, -, -, rfl⟩
    exact zero_lt_one
  · rintro _ ⟨φ, -, c, r, hr, h, rfl⟩
    exact isStratifiedOpenEmbedding_of_emptyLink (isOpenEmbedding_symm_univBall hr h)
      (WithUpper.toUpper PUnit.unit) fun _ => rfl
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun x u hx hu => ?_
    · rintro _ ⟨_, ⟨φ, -, c, r, hr, h, rfl⟩, rfl⟩
      exact (isOpenEmbedding_symm_univBall hr h).isOpen_range
    · obtain ⟨r, hr, h, hsub⟩ := exists_ball_chart (n := n) x hu hx
      refine ⟨_, mem_image_of_mem _
        ⟨chartAt _ x, IsManifold.chart_mem_maximalAtlas x, _, r, hr, h, rfl⟩,
        ⟨(0, OpenCone.apex), ?_⟩, ?_⟩
      · exact (congrArg (chartAt _ x).symm (univBall_apply_zero _ r)).trans
          ((chartAt _ x).left_inv (mem_chart_source _ x))
      · rintro _ ⟨y, rfl⟩
        exact hsub (mem_image_of_mem _ (univBall_mem hr y.1))
  · rintro _ ⟨φ, hφ, c, r, hr, h, rfl⟩ _ ⟨ψ, hψ, d, s, hs, h', rfl⟩ g hg
    exact isSmoothOpenEmbedding_of_symm_univBall hφ hψ hr hs h h' (congrFun hg)

include n in
/-- A manifold with one stratum is a `C⁰` stratified space. -/
theorem isCZeroStratified_oneStratum_manifold :
    IsCZeroStratified (StratifiedSpace.oneStratum M) := by
  choose r hr h _ using fun x : M => exists_ball_chart (n := n) x isOpen_univ (mem_univ x)
  have he : ∀ x, IsOpenEmbedding fun p => (chartAt (EuclideanSpace ℝ (Fin n)) x).symm
      (univBall (chartAt (EuclideanSpace ℝ (Fin n)) x x) (r x) p) := fun x =>
    (isOpenEmbedding_symm_univBall (hr x) (h x)).comp
      (Homeomorph.prodUnique _ _).symm.isOpenEmbedding
  refine .of_openCover (ι := M) (fun _ => StratifiedSpace.oneStratum (EuclideanSpace ℝ (Fin n)))
    (fun x => ⟨⟨_, (he x).continuous⟩, ⟨fun _ => WithUpper.toUpper PUnit.unit, continuous_const⟩,
      fun _ => rfl⟩)
    (fun _ => RelEmbedding.refl _) (fun _ => isCZeroStratified_oneStratum_euclidean n) he
    (fun _ _ => rfl) fun x => ⟨x, 0, ?_⟩
  exact (congrArg (chartAt _ x).symm (univBall_apply_zero _ (r x))).trans
    ((chartAt _ x).left_inv (mem_chart_source _ x))

/-- A smooth manifold, with one stratum, has a conically smooth structure whose atlas contains the
inverses of its charts on balls. -/
theorem exists_manifold [IsManifold (𝓡 n) ∞ M] :
    ∃ A : (upTo 1).Atlas 1 (StratifiedSpace.oneStratum M),
      {τ | ∃ φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M, ∃ c r, 0 < r ∧ Metric.ball c r ⊆ φ.target ∧
        τ = manifoldChart φ c r} ⊆ A.charts :=
  exists_atlas_superset (hasRank_oneStratum _) (isCZeroStratified_oneStratum_manifold n M)
    (isPreAtlas_manifoldCharts n M)

end Topology.Conical
