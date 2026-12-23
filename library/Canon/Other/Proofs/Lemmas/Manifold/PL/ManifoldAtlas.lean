import Canon.Other.Proofs.Lemmas.Manifold.PL.ImageComplex
import Canon.Other.Proofs.Lemmas.Manifold.PL.TopologicalChart

/-!
# A polyhedral manifold is a piecewise-linear manifold

Near each of its points a finite complex has a finite subcomplex in any given neighbourhood, so the
inverse of a chart of a polyhedral manifold is piecewise affine. Hence changes of charts are
piecewise linear and the charts form an atlas of a piecewise-linear manifold.

## Main results

* `Canon.IsPLManifoldSet.exists_isPLManifold`
-/

open Set Metric Topology Geometry
open scoped Manifold

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E}

/-- Every point of a finite complex has a neighbourhood that is a finite complex in a given open
set. -/
theorem exists_complex_nhds (hK : K.faces.Finite) {U : Set E} (hU : IsOpen U) {x : E}
    (hx : x ∈ K.space ∩ U) : ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧
      L.space ⊆ K.space ∩ U ∧ ∃ V, IsOpen V ∧ x ∈ V ∧ K.space ∩ V ⊆ L.space := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx.2
  obtain ⟨L₁, hL₁⟩ := exists_dist_le_of_isSignFace (isBounded_space hK)
    (show 0 < r / 4 by linarith)
  obtain ⟨L₂, hL₂⟩ := exists_isSignClosed_convexHull hK
  have hsub : IsSubdivision (signComplex (L₁ ∪ L₂) K.space) K := isSubdivision_signComplex
    (fun t ht ↦ (hL₂ t ht).mono Finset.subset_union_right) (isBounded_space hK)
  set K' := signComplex (L₁ ∪ L₂) K.space with hK'
  have hsmall : ∀ {s}, s ∈ K'.faces → ∀ {y z}, y ∈ convexHull ℝ (s : Set E) →
      z ∈ convexHull ℝ (s : Set E) → dist y z ≤ r / 2 := fun {s} hs {y z} hy hz ↦ by
    have := dist_le_of_mem_signComplex (ε := r / 4)
      (fun y hy z hz ↦ hL₁ y hy z (hz.anti Finset.subset_union_left)) hs hy hz
    linarith
  let L : SimplicialComplex ℝ E :=
    { faces := {s ∈ K'.faces | convexHull ℝ (s : Set E) ⊆ ball x r}
      isRelLowerSet_faces := fun s hs ↦ ⟨K'.nonempty_of_mem_faces hs.1, fun t ht hne ↦
        ⟨K'.down_closed hs.1 ht hne, (convexHull_mono (Finset.coe_subset.2 ht)).trans hs.2⟩⟩
      indep := fun hs ↦ K'.indep hs.1
      inter_subset_convexHull := fun hs ht ↦ K'.inter_subset_convexHull hs.1 ht.1 }
  refine ⟨L, (finite_faces_signComplex _ _).subset fun s hs ↦ hs.1, ?_, ball x (r / 3),
    isOpen_ball, mem_ball_self (by linarith), ?_⟩
  · intro y hy
    obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
    exact ⟨hsub.space_eq ▸ K'.convexHull_subset_space hs.1 hys, hball (hs.2 hys)⟩
  · rintro y ⟨hy, hyV⟩
    rw [← hsub.space_eq] at hy
    obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
    refine SimplicialComplex.mem_space_iff.2 ⟨s, ⟨hs, fun z hz ↦ ?_⟩, hys⟩
    rw [mem_ball] at hyV ⊢
    linarith [dist_triangle z y x, hsmall hs hz hys]

variable {n : ℕ} [NeZero n] {U V : Set E} {f g : E → Fin n → ℝ}

/-- The inverse of a chart of a finite polyhedron is piecewise affine. -/
theorem IsPLChartOn.isPiecewiseAffineOn_invFunOn [Nonempty E] (hK : K.faces.Finite)
    (hf : IsPLChartOn n K.space U f) :
    IsPiecewiseAffineOn (Function.invFunOn f (K.space ∩ U)) (f '' (K.space ∩ U)) := by
  refine isPiecewiseAffineOn_of_locally ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨L, hL, hLsub, O, hO, hxO, hOL⟩ := exists_complex_nhds hK hf.isOpen hx
  obtain ⟨L₁, h, -, -, hh, hinv⟩ := exists_inverse_of_injOn hL
    (hf.isPiecewiseAffineOn.mono hLsub) (hf.injOn.mono hLsub)
  obtain ⟨W, hW, hWeq⟩ := (hf.mono (hO.inter hf.isOpen) inter_subset_right).exists_isOpen
  refine ⟨W, hW, (hWeq.subset (mem_image_of_mem f ⟨hx.1, hxO, hx.2⟩)).1, ?_⟩
  have hmem : ∀ z ∈ f '' (K.space ∩ U) ∩ W, ∃ y ∈ L.space, f y = z := by
    rintro _ ⟨⟨y, hy, rfl⟩, hzW⟩
    obtain ⟨y', hy', he⟩ := hWeq.superset ⟨hzW, hf.nonneg hy⟩
    exact ⟨y', hOL ⟨hy'.1, hy'.2.1⟩, he⟩
  refine (hh.mono fun z hz ↦ ?_).congr fun z hz ↦ ?_
  · obtain ⟨y, hy, rfl⟩ := hmem z hz
    exact mem_image_of_mem f hy
  · obtain ⟨y, hy, rfl⟩ := hmem z hz
    rw [hinv hy, hf.injOn.leftInvOn_invFunOn (hLsub hy)]

/-- Changes between the charts of a finite polyhedron are piecewise linear. -/
theorem IsPLChartOn.trans_isPiecewiseAffineOn (hK : K.faces.Finite)
    (hf : IsPLChartOn n K.space U f) (hg : IsPLChartOn n K.space V g)
    {e e' : OpenPartialHomeomorph K.space (EuclideanHalfSpace n)}
    (he : e.source = {y | y.1 ∈ U}) (hev : ∀ y ∈ e.source, WithLp.ofLp (e y).val = f y.1)
    (he' : e'.source = {y | y.1 ∈ V}) (hev' : ∀ y ∈ e'.source, WithLp.ofLp (e' y).val = g y.1) :
    IsPiecewiseAffineOn ((𝓡∂ n) ∘ (e.symm.trans e') ∘ (𝓡∂ n).symm)
      ((𝓡∂ n).symm ⁻¹' (e.symm.trans e').source ∩ range (𝓡∂ n)) := by
  rcases isEmpty_or_nonempty E with hE | hE
  · refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩ <;>
      exact (IsEmpty.false (e.symm ((𝓡∂ n).symm z) : E)).elim
  have key : ∀ z ∈ (𝓡∂ n).symm ⁻¹' (e.symm.trans e').source ∩ range (𝓡∂ n),
      WithLp.ofLp z ∈ f '' (K.space ∩ U) ∧
        Function.invFunOn f (K.space ∩ U) (WithLp.ofLp z) = (e.symm ((𝓡∂ n).symm z) : E) ∧
        (e.symm ((𝓡∂ n).symm z) : E) ∈ K.space ∩ V := by
    rintro z ⟨hz, hzr⟩
    rw [mem_preimage, OpenPartialHomeomorph.trans_source, mem_inter_iff,
      OpenPartialHomeomorph.symm_source, mem_preimage] at hz
    set y := e.symm ((𝓡∂ n).symm z)
    have hy : y ∈ e.source := e.map_target hz.1
    have hyU : (y : E) ∈ K.space ∩ U := ⟨y.2, he.subset hy⟩
    have hfy : f y.1 = WithLp.ofLp z := by
      rw [← hev y hy, e.right_inv hz.1]
      exact congrArg WithLp.ofLp ((𝓡∂ n).right_inv hzr)
    exact ⟨⟨y.1, hyU, hfy⟩, hfy ▸ hf.injOn.leftInvOn_invFunOn hyU, y.2, he'.subset hz.2⟩
  let φ := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℝ
  have hinv : IsPiecewiseAffineOn (fun z ↦ Function.invFunOn f (K.space ∩ U) (φ z))
      ((𝓡∂ n).symm ⁻¹' (e.symm.trans e').source ∩ range (𝓡∂ n)) :=
    (hf.isPiecewiseAffineOn_invFunOn hK).comp
      (isPiecewiseAffineOn_continuousAffineMap φ.toContinuousLinearMap.toContinuousAffineMap _)
      fun z hz ↦ (key z hz).1
  refine (((isPiecewiseAffineOn_continuousAffineMap
    φ.symm.toContinuousLinearMap.toContinuousAffineMap univ).comp
    (hg.isPiecewiseAffineOn.comp hinv fun z hz ↦ ?_) fun _ _ ↦ trivial)).congr fun z hz ↦ ?_
  · rw [show Function.invFunOn f (K.space ∩ U) (φ z) = _ from (key z hz).2.1]
    exact (key z hz).2.2
  · have hzm := (key z hz).2
    simp only [Function.comp_apply]
    rw [show Function.invFunOn f (K.space ∩ U) (φ z) = _ from hzm.1,
      ← hev' _ (he'.superset hzm.2.2)]
    rfl

/-- A finite polyhedral manifold is a piecewise-linear manifold. -/
theorem IsPLManifoldSet.exists_isPLManifold (hK : K.faces.Finite)
    (hX : IsPLManifoldSet n K.space) :
    ∃ c : ChartedSpace (EuclideanHalfSpace n) K.space,
      @IsPLManifold _ _ _ _ _ (𝓡∂ n) K.space _ c := by
  choose U f hf hxU using fun x : K.space ↦ hX x.1 x.2
  choose e hes hev using fun x : K.space ↦ (hf x).exists_halfSpace_chart x
  let c : ChartedSpace (EuclideanHalfSpace n) K.space :=
    { atlas := range e
      chartAt := e
      mem_chart_source := fun x ↦ (hes x).superset (hxU x)
      chart_mem_atlas := mem_range_self }
  have : HasGroupoid K.space (plGroupoid (𝓡∂ n)) := ⟨by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact mem_plGroupoid_iff.2
      ⟨(hf x).trans_isPiecewiseAffineOn hK (hf y) (hes x) (hev x) (hes y) (hev y),
        (hf y).trans_isPiecewiseAffineOn hK (hf x) (hes y) (hev y) (hes x) (hev x)⟩⟩
  exact ⟨c, { }⟩

end Canon
