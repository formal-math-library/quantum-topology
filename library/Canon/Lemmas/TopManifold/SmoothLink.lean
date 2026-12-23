/-
Smoothly embedded submanifolds are locally flat: images of smooth embeddings, and in particular
the images of parametrized links, are proper submanifolds in the topological sense, and smooth
slice discs are slice discs in the topological sense.
-/
import Canon.TopManifold.SliceDisc
import Canon.Knot.Slice
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.TopManifold.SubtypeChart
import Canon.Lemmas.TopManifold.FlatModels
import Canon.Lemmas.Surface.PlanarPoint
import Canon.Lemmas.Surface.DiscClassification
import Canon.Lemmas.Knot.Circle

/-!
# Smooth links are locally flat

A smooth embedding of a `k`-manifold without boundary in an `n`-manifold without boundary has
slice charts: charts of the target in which the map is a linear inclusion `u ↦ (u, 0)`.  Since an
embedding is a homeomorphism onto its image, such a chart can be shrunk until it meets the image
in the slice only, and is then a submanifold chart of type (α) of `Canon.TopManifold.Submanifold`.

## Main results

* `TopManifold.hasFlatChartAt_of_slice`: the topological core, for an embedding with a slice
  chart.
* `TopManifold.hasFlatChartAt_of_isSmoothEmbedding`: the image of a smooth embedding has a flat
  chart at each of its points.
* `TopManifold.isProperSubmanifold_range_of_isSmoothEmbedding`: the image of a smooth embedding of
  a compact manifold in a Hausdorff manifold is a proper submanifold.
* `Knot.Link.isProperSubmanifold_carrier`: the image of a parametrized link in a smooth
  `n`-manifold is a proper `1`-dimensional submanifold.
* `Knot.Link.isLocallyFlatKnot_toCircle`: the parametrization of a knot in a smooth `3`-manifold
  is a knot in the topological category.

The second half concerns surfaces in the closed unit ball of `ℝ⁴`.  A chart of `ℝ⁴` is *adapted*
to the ball and to a subset `S` when it carries the ball onto the half-space `y₀ ≥ 0` and `S` onto
the half-plane `y₀ ≥ 0`, `y₂ = y₃ = 0`; these are the charts of `Knot.IsSliceSurface`, without
their smoothness.

* `TopManifold.isProperSubmanifold_of_adapted`: a closed set with adapted charts is a proper
  `2`-dimensional submanifold of the ball.
* `TopManifold.isPlanarAt_iff_of_adapted`: its points on the unit sphere are exactly its points
  without a neighbourhood homeomorphic to an open subset of the plane.
* `TopManifold.isSliceDisc_of_adapted`: if it is homeomorphic to the closed unit disc, it is a
  slice disc, bounded by its part on the unit sphere.
* `Knot.IsSliceSurface.isSliceDisc`, `Knot.IsSliceSurface.isTopologicallySlice_of_homeomorph`: a
  smooth slice surface of a knot that is homeomorphic to the closed unit disc is a slice disc
  bounded by the knot, so the knot is topologically slice.
* `Knot.IsSliceSurface.isTopologicallySlice`: a knot with a smooth slice surface of genus zero is
  topologically slice (smoothly slice knots are topologically slice).
-/

open Set Topology Metric
open scoped Manifold ContDiff

namespace TopManifold

variable {M : Type*} [TopologicalSpace M]

/-- Slice charts of embeddings give flat charts.  Let `e : C → M` be a topological embedding, `φ` a
chart of `C` at `z₀` with values in `ℝᵏ` and `ψ` a chart of `M` with values in `ℝᵏ × ℝᵐ` in which
`e` reads `u ↦ (u, 0)` on the domain of `φ`.  If a subset `S` of `M` agrees with the image of `e`
on a neighbourhood of `e z₀`, then `S` has a flat chart at `e z₀`. -/
theorem hasFlatChartAt_of_slice {C : Type*} [TopologicalSpace C] {k m n : ℕ} (hn : k + m = n)
    {e : C → M} (he : IsEmbedding e)
    (φ : OpenPartialHomeomorph C (EuclideanSpace ℝ (Fin k)))
    (ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)))
    {z₀ : C} (hz₀ : z₀ ∈ φ.source) (hsource : φ.source ⊆ e ⁻¹' ψ.source)
    (hslice : ∀ z ∈ φ.source, ψ (e z) = (φ z, 0))
    {S : Set M} (hS : ∃ W, IsOpen W ∧ e z₀ ∈ W ∧ S ∩ W = range e ∩ W) :
    HasFlatChartAt n k S (e z₀) := by
  subst hn
  obtain ⟨W₀, hW₀, hzW₀, hSW⟩ := hS
  obtain ⟨W₁, hW₁, hpre⟩ := he.isOpen_iff.1 φ.open_source
  set P : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) := Prod.fst ⁻¹' φ.target
    with hP
  have hPo : IsOpen P := φ.open_target.preimage continuous_fst
  have hs : IsOpen (W₀ ∩ W₁ ∩ (ψ.source ∩ ψ ⁻¹' P)) :=
    (hW₀.inter hW₁).inter (ψ.isOpen_inter_preimage hPo)
  refine ⟨(ψ.restrOpen _ hs).trans (euclideanAppend k m).toOpenPartialHomeomorph, ?_, ?_⟩
  · have h1 : z₀ ∈ e ⁻¹' W₁ := by rw [hpre]; exact hz₀
    have h2 : ψ (e z₀) ∈ P := by
      rw [hslice z₀ hz₀]
      exact φ.map_source hz₀
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ, mem_inter_iff,
      mem_preimage]
    exact ⟨hsource hz₀, ⟨hzW₀, h1⟩, hsource hz₀, h2⟩
  · ext v
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ, mem_image,
      mem_inter_iff, mem_preimage, OpenPartialHomeomorph.coe_trans,
      Homeomorph.toOpenPartialHomeomorph_apply, Function.comp_apply,
      OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target, univ_inter,
      Homeomorph.toOpenPartialHomeomorph_symm_apply]
    constructor
    · rintro ⟨x, ⟨⟨hxψ, ⟨hxW₀, hxW₁⟩, -, hxP⟩, hxS⟩, rfl⟩
      have hx : x ∈ range e ∩ W₀ := by rw [← hSW]; exact ⟨hxS, hxW₀⟩
      obtain ⟨z, rfl⟩ := hx.1
      have hz : z ∈ φ.source := by rw [← hpre]; exact hxW₁
      refine ⟨?_, ?_⟩
      · rw [Homeomorph.symm_apply_apply]
        exact (ψ.restrOpen _ hs).map_source ⟨hxψ, ⟨hxW₀, hxW₁⟩, hxψ, hxP⟩
      · have hval : (ψ.restrOpen _ hs) (e z) = ψ (e z) := rfl
        rw [hval, hslice z hz]
        exact (euclideanAppend_mem_coordPlane _ _).2 rfl
    · rintro ⟨hv, hvP⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := (euclideanAppend k m).surjective v
      rw [euclideanAppend_mem_coordPlane] at hvP
      subst hvP
      rw [Homeomorph.symm_apply_apply] at hv
      have hx := (ψ.restrOpen _ hs).map_target hv
      have hval : ψ ((ψ.restrOpen _ hs).symm (a, 0)) = (a, 0) := (ψ.restrOpen _ hs).right_inv hv
      set x := (ψ.restrOpen _ hs).symm (a, 0) with hxdef
      obtain ⟨hxψ, ⟨hxW₀, hxW₁⟩, -, hxP⟩ := hx
      have ha : a ∈ φ.target := by
        have : (ψ x).1 ∈ φ.target := hxP
        rwa [hval] at this
      have hz : φ.symm a ∈ φ.source := φ.map_target ha
      have hxe : x = e (φ.symm a) := by
        apply ψ.injOn hxψ (hsource hz)
        rw [hval, hslice _ hz, φ.right_inv ha]
      refine ⟨x, ⟨⟨hxψ, ⟨hxW₀, hxW₁⟩, hxψ, hxP⟩, ?_⟩, ?_⟩
      · have : x ∈ range e ∩ W₀ := ⟨⟨_, hxe.symm⟩, hxW₀⟩
        rw [← hSW] at this
        exact this.1
      · have hval' : (ψ.restrOpen _ hs) x = ψ x := rfl
        rw [hval', hval]

/-- **Smooth embeddings are locally flat.**  Let `e : C → M` be a smooth embedding of a manifold
modelled on `ℝᵏ` in a manifold modelled on `ℝⁿ` (both without boundary).  If a subset `S` of `M`
agrees with the image of `e` on a neighbourhood of `e z₀`, then `S` has a flat chart at `e z₀`. -/
theorem hasFlatChartAt_of_isSmoothEmbedding {k n : ℕ} {C : Type*} [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) C] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {e : C → M} (he : Manifold.IsSmoothEmbedding (𝓡 k) (𝓡 n) ∞ e) (z₀ : C) {S : Set M}
    (hS : ∃ W, IsOpen W ∧ e z₀ ∈ W ∧ S ∩ W = range e ∩ W) : HasFlatChartAt n k S (e z₀) := by
  have h := he.isImmersion.isImmersionOfComplement_complement z₀
  set F := he.isImmersion.complement with hF
  have hfd : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin k) × F) :=
    h.equiv.symm.toLinearEquiv.finiteDimensional
  have hfdF : FiniteDimensional ℝ F :=
    FiniteDimensional.of_injective (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin k)) F)
      LinearMap.inr_injective
  have hdim : k + Module.finrank ℝ F = n := by
    have h1 := h.equiv.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h1
    exact h1
  let c : F ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])
  let B : EuclideanSpace ℝ (Fin n) ≃ₜ
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
    h.equiv.symm.toHomeomorph.trans ((Homeomorph.refl _).prodCongr c.toHomeomorph)
  refine hasFlatChartAt_of_slice hdim he.isEmbedding h.domChart
    (h.codChart.trans B.toOpenPartialHomeomorph) h.mem_domChart_source ?_ ?_ hS
  · intro z hz
    simpa using h.source_subset_preimage_source hz
  · intro z hz
    have hmem : h.domChart z ∈ (h.domChart.extend (𝓡 k)).target := by
      simpa using h.domChart.map_source hz
    have hw := h.writtenInCharts hmem
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
      id_eq, OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm,
      h.domChart.left_inv hz] at hw
    simp only [OpenPartialHomeomorph.coe_trans, Homeomorph.toOpenPartialHomeomorph_apply,
      Function.comp_apply, hw, B]
    simp

/-- The image of a smooth embedding of a nonempty compact manifold modelled on `ℝᵏ` in a Hausdorff
manifold modelled on `ℝⁿ` (both without boundary) is a proper `k`-dimensional submanifold. -/
theorem isProperSubmanifold_range_of_isSmoothEmbedding {k n : ℕ} [NeZero n] {C : Type*}
    [TopologicalSpace C] [CompactSpace C] [Nonempty C]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) C] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [T2Space M] {e : C → M} (he : Manifold.IsSmoothEmbedding (𝓡 k) (𝓡 n) ∞ e) :
    IsProperSubmanifold n k (range e) := by
  have hflat : ∀ z : C, HasFlatChartAt n k (range e) (e z) := fun z =>
    hasFlatChartAt_of_isSmoothEmbedding he z ⟨univ, isOpen_univ, mem_univ _, rfl⟩
  refine ⟨?_, (isCompact_range he.isEmbedding.continuous).isClosed, ?_⟩
  · obtain ⟨z⟩ := ‹Nonempty C›
    have h := he.isImmersion.isImmersionOfComplement_complement z
    have hfd : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin k) × he.isImmersion.complement) :=
      h.equiv.symm.toLinearEquiv.finiteDimensional
    have hfdF : FiniteDimensional ℝ he.isImmersion.complement :=
      FiniteDimensional.of_injective
        (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin k)) he.isImmersion.complement)
        LinearMap.inr_injective
    have h1 := h.equiv.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h1
    omega
  · rintro _ ⟨z, rfl⟩
    exact Or.inl (hflat z)

/-- An interior point of the closed half-space `y₀ ≥ 0` of `ℝⁿ` has `y₀ > 0`. -/
theorem pos_of_mem_interior_halfSpace {n : ℕ} [NeZero n] {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ interior {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0}) : 0 < y 0 := by
  have h0 : y ∈ {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} := interior_subset hy
  refine lt_of_le_of_ne h0 fun h => ?_
  have hc : Continuous fun t : ℝ => y - t • EuclideanSpace.single (0 : Fin n) (1 : ℝ) := by
    fun_prop
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), y - t • EuclideanSpace.single (0 : Fin n) (1 : ℝ) ∈
      interior {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} := by
    refine hc.continuousAt.eventually (isOpen_interior.mem_nhds ?_)
    simpa using hy
  obtain ⟨t, ht, ht0⟩ := ((hmem.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h1 : y - t • EuclideanSpace.single (0 : Fin n) (1 : ℝ) ∈
      {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} := interior_subset ht
  have ht0' : (0 : ℝ) < t := ht0
  simp only [mem_ofPred_eq, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
    if_true, smul_eq_mul, mul_one, ← h] at h1
  linarith

/-- A chart carries planar points to planar points and back. -/
theorem isPlanarAt_openPartialHomeomorph_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (χ : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ χ.source) :
    Surface.IsPlanarAt (χ x) ↔ Surface.IsPlanarAt x := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨χ.trans e, by simp [hx, he]⟩
  · rintro ⟨e, he⟩
    exact ⟨χ.symm.trans e, by simp [χ.map_source hx, χ.left_inv hx, he]⟩

/-- In the closed half-plane `v₀ ≥ 0`, with the subspace topology, the planar points are the
points with `v₀ > 0`. -/
theorem isPlanarAt_halfPlane_iff (a : {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0}) :
    Surface.IsPlanarAt a ↔ 0 < (a : EuclideanSpace ℝ (Fin 2)) 0 := by
  constructor
  · intro h
    by_contra hne
    refine Surface.not_isPlanarAt_of_mem_closure_compl a.2 (Surface.isPlanarAt_euclideanSpace _)
      ?_ h
    rw [closure_compl]
    exact fun hi => hne (pos_of_mem_interior_halfSpace hi)
  · intro h
    have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 2) | 0 < v 0} :=
      isOpen_lt continuous_const (by fun_prop)
    have hint : (a : EuclideanSpace ℝ (Fin 2)) ∈
        interior {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0} :=
      interior_maximal (t := {v : EuclideanSpace ℝ (Fin 2) | 0 < v 0})
        (fun v (hv : 0 < v 0) => hv.le) hopen h
    exact (Surface.isPlanarAt_euclideanSpace _).of_mem_interior hint

/-- In the closed unit disc of the plane, with the subspace topology, the planar points are the
points of the open disc. -/
theorem isPlanarAt_closedBall_iff (p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Surface.IsPlanarAt p ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ < 1 := by
  constructor
  · intro h
    by_contra hne
    refine Surface.not_isPlanarAt_of_mem_closure_compl p.2 (Surface.isPlanarAt_euclideanSpace _)
      ?_ h
    rw [closure_compl, interior_closedBall _ one_ne_zero, mem_compl_iff, mem_ball_zero_iff]
    exact hne
  · intro h
    have hint : (p : EuclideanSpace ℝ (Fin 2)) ∈
        interior (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff]
      exact h
    exact (Surface.isPlanarAt_euclideanSpace _).of_mem_interior hint

/-! ### Charts adapted to the closed unit ball of `ℝ⁴` and to a surface in it -/

section Adapted

variable {S : Set (EuclideanSpace ℝ (Fin 4))}
  {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))}

/-- A chart of `ℝ⁴` that carries the closed unit ball onto the half-space `y₀ ≥ 0` carries the
unit sphere onto the hyperplane `y₀ = 0`. -/
theorem norm_eq_one_iff_of_adapted
    (hball : φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0})
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ φ.source) (hxb : x ∈ closedBall 0 1) :
    ‖x‖ = 1 ↔ φ x 0 = 0 := by
  have hmem : ∀ {z : EuclideanSpace ℝ (Fin 4)}, z ∈ φ.source →
      (z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔ 0 ≤ φ z 0) :=
    fun hz => mem_iff_of_image_source_inter_eq φ hball hz
  have h0 : 0 ≤ φ x 0 := (hmem hx).1 hxb
  have h1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hxb
  constructor
  · intro hnorm
    by_contra hne
    have hpos : 0 < φ x 0 := lt_of_le_of_ne h0 (Ne.symm hne)
    have hopen : IsOpen (φ.source ∩ φ ⁻¹' {y | 0 < y 0}) :=
      φ.isOpen_inter_preimage (isOpen_lt continuous_const (by fun_prop))
    have hsub : φ.source ∩ φ ⁻¹' {y | 0 < y 0} ⊆ closedBall 0 1 := fun z hz =>
      (hmem hz.1).2 (le_of_lt hz.2)
    have hint : x ∈ interior (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      interior_maximal hsub hopen ⟨hx, hpos⟩
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at hint
    exact hint.ne hnorm
  · intro hzero
    by_contra hne
    have hlt : ‖x‖ < 1 := lt_of_le_of_ne h1 hne
    have hopen : IsOpen (φ '' (φ.source ∩ ball 0 1)) :=
      φ.isOpen_image_of_subset_source (φ.open_source.inter isOpen_ball) inter_subset_left
    have hsub : φ '' (φ.source ∩ ball 0 1) ⊆ {y : EuclideanSpace ℝ (Fin 4) | 0 ≤ y 0} := by
      rintro _ ⟨z, ⟨hz, hzb⟩, rfl⟩
      exact (hmem hz).1 (ball_subset_closedBall hzb)
    have hint : φ x ∈ interior {y : EuclideanSpace ℝ (Fin 4) | 0 ≤ y 0} :=
      interior_maximal hsub hopen ⟨x, ⟨hx, mem_ball_zero_iff.2 hlt⟩, rfl⟩
    exact (pos_of_mem_interior_halfSpace hint).ne' hzero

/-- The coordinate plane `ℝ² × 0` of `ℝ⁴` is cut out by `y₂ = y₃ = 0`. -/
theorem mem_coordPlane_four_two {y : EuclideanSpace ℝ (Fin 4)} :
    y ∈ coordPlane 4 2 ↔ y 2 = 0 ∧ y 3 = 0 := by
  simp [coordPlane, Fin.forall_fin_succ]

/-- A chart of `ℝ⁴` adapted to the closed unit ball and to a surface `S` in it restricts, at a
point of `S` that it sends to the hyperplane `y₀ = 0`, to a submanifold chart of type (β) of the
part of `S` in the ball. -/
theorem hasBoundaryChartAt_of_adapted
    (hball : φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0})
    (hS : φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0})
    (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hx : (x : EuclideanSpace ℝ (Fin 4)) ∈ φ.source) (h0 : φ x 0 = 0) :
    HasBoundaryChartAt 4 2 {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (p : EuclideanSpace ℝ (Fin 4)) ∈ S} x := by
  have hmem : ∀ {z : EuclideanSpace ℝ (Fin 4)}, z ∈ φ.source →
      (z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔ 0 ≤ φ z 0) :=
    fun hz => mem_iff_of_image_source_inter_eq φ hball hz
  have hmemS : ∀ {z : EuclideanSpace ℝ (Fin 4)}, z ∈ φ.source →
      (z ∈ S ↔ 0 ≤ φ z 0 ∧ φ z 2 = 0 ∧ φ z 3 = 0) :=
    fun hz => mem_iff_of_image_source_inter_eq φ hS hz
  let Φ : OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (EuclideanHalfSpace 4) :=
    subtypeChart (p := fun z => z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (q := fun y : EuclideanSpace ℝ (Fin 4) => 0 ≤ y 0) φ φ.symm φ.source φ.target x
      ⟨0, by simp⟩ φ.open_source φ.open_target
      (fun z hz hzs => ⟨(hmem hzs).1 hz, φ.map_source hzs⟩)
      (fun y hy hyt => ⟨(hmem (φ.map_target hyt)).2 (by rwa [φ.right_inv hyt]),
        φ.map_target hyt⟩)
      (fun z _ hzs => φ.left_inv hzs) (fun y _ hyt => φ.right_inv hyt)
      (φ.continuousOn.mono inter_subset_right) (φ.continuousOn_symm.mono inter_subset_right)
  have hΦ : ∀ z : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (z : EuclideanSpace ℝ (Fin 4)) ∈ φ.source →
        (Φ z).1 = φ z :=
    fun z hz => subtypeChart_apply hz
  refine ⟨by norm_num, Φ, hx, ?_, image_source_inter_eq_of_mem_iff _ _ _ fun z hz => ?_⟩
  · rw [hΦ x hx]
    exact h0
  · have hz' : (z : EuclideanSpace ℝ (Fin 4)) ∈ φ.source := hz
    change (z : EuclideanSpace ℝ (Fin 4)) ∈ S ↔ (Φ z).1 ∈ coordPlane 4 2
    rw [hΦ z hz', hmemS hz', mem_coordPlane_four_two]
    exact and_iff_right ((hmem hz').1 z.2)

/-- A chart of `ℝ⁴` adapted to the closed unit ball and to a surface `S` in it restricts, at a
point of `S` that it sends off the hyperplane `y₀ = 0`, to a submanifold chart of type (α) of the
part of `S` in the ball. -/
theorem hasFlatChartAt_of_adapted
    (hball : φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0})
    (hS : φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0})
    (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hx : (x : EuclideanSpace ℝ (Fin 4)) ∈ φ.source) (h0 : φ x 0 ≠ 0) :
    HasFlatChartAt 4 2 {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (p : EuclideanSpace ℝ (Fin 4)) ∈ S} x := by
  have hmem : ∀ {z : EuclideanSpace ℝ (Fin 4)}, z ∈ φ.source →
      (z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔ 0 ≤ φ z 0) :=
    fun hz => mem_iff_of_image_source_inter_eq φ hball hz
  have hmemS : ∀ {z : EuclideanSpace ℝ (Fin 4)}, z ∈ φ.source →
      (z ∈ S ↔ 0 ≤ φ z 0 ∧ φ z 2 = 0 ∧ φ z 3 = 0) :=
    fun hz => mem_iff_of_image_source_inter_eq φ hS hz
  have hpos : 0 < φ x 0 := lt_of_le_of_ne ((hmem hx).1 x.2) (Ne.symm h0)
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 4) | 0 < y 0} :=
    isOpen_lt continuous_const (by fun_prop)
  let Φ : OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (EuclideanSpace ℝ (Fin 4)) :=
    subtypeChartTo (p := fun z => z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) φ φ.symm
      (φ.source ∩ φ ⁻¹' {y | 0 < y 0}) (φ.target ∩ {y | 0 < y 0}) x
      (φ.isOpen_inter_preimage hopen) (φ.open_target.inter hopen)
      (fun z _ hz => ⟨φ.map_source hz.1, hz.2⟩)
      (fun y hy => ⟨(hmem (φ.map_target hy.1)).2 (by rw [φ.right_inv hy.1]; exact le_of_lt hy.2),
        φ.map_target hy.1, by rw [mem_preimage, φ.right_inv hy.1]; exact hy.2⟩)
      (fun z _ hz => φ.left_inv hz.1) (fun y hy => φ.right_inv hy.1)
      (φ.continuousOn.mono fun z hz => hz.2.1) (φ.continuousOn_symm.mono inter_subset_left)
  refine ⟨Φ, ⟨hx, hpos⟩, image_source_inter_eq_of_mem_iff _ _ _ fun z hz => ?_⟩
  have hz' : (z : EuclideanSpace ℝ (Fin 4)) ∈ φ.source := hz.1
  change (z : EuclideanSpace ℝ (Fin 4)) ∈ S ↔ φ z ∈ coordPlane 4 2
  rw [hmemS hz', mem_coordPlane_four_two]
  exact and_iff_right ((hmem hz').1 z.2)

/-- A closed subset `S` of `ℝ⁴` that has, at each of its points, a chart of `ℝ⁴` adapted to the
closed unit ball and to `S` is a proper `2`-dimensional submanifold of the ball. -/
theorem isProperSubmanifold_of_adapted (hclosed : IsClosed S)
    (hchart : ∀ p ∈ S, ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4)), p ∈ φ.source ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0}) :
    IsProperSubmanifold 4 2 {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (p : EuclideanSpace ℝ (Fin 4)) ∈ S} := by
  refine ⟨by norm_num, hclosed.preimage continuous_subtype_val, fun x hx => ?_⟩
  obtain ⟨φ, hxs, hball, hS⟩ := hchart x hx
  by_cases h0 : φ x 0 = 0
  · exact Or.inr (hasBoundaryChartAt_of_adapted hball hS x hxs h0)
  · exact Or.inl (hasFlatChartAt_of_adapted hball hS x hxs h0)

/-- A subset `S` of `ℝ⁴` with charts of `ℝ⁴` adapted to the closed unit ball and to `S` lies in
the ball. -/
theorem subset_closedBall_of_adapted
    (hchart : ∀ p ∈ S, ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4)), p ∈ φ.source ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0}) :
    S ⊆ closedBall 0 1 := by
  intro p hp
  obtain ⟨φ, hps, hball, hS⟩ := hchart p hp
  exact (mem_iff_of_image_source_inter_eq φ hball hps).2
    ((mem_iff_of_image_source_inter_eq φ hS hps).1 hp).1

/-- Let `S` be a subset of `ℝ⁴` with charts of `ℝ⁴` adapted to the closed unit ball and to `S`.
With the subspace topology, `S` is planar exactly at its points off the unit sphere: the points
of `S` on the sphere are the boundary points of the surface `S`. -/
theorem isPlanarAt_iff_of_adapted
    (hchart : ∀ p ∈ S, ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4)), p ∈ φ.source ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0}) (s : S) :
    Surface.IsPlanarAt s ↔ ‖(s : EuclideanSpace ℝ (Fin 4))‖ < 1 := by
  obtain ⟨φ, hss, hball, hS⟩ := hchart s s.2
  have hmemS : ∀ {z : EuclideanSpace ℝ (Fin 4)}, z ∈ φ.source →
      (z ∈ S ↔ 0 ≤ φ z 0 ∧ φ z 2 = 0 ∧ φ z 3 = 0) :=
    fun hz => mem_iff_of_image_source_inter_eq φ hS hz
  have hsb : (s : EuclideanSpace ℝ (Fin 4)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    subset_closedBall_of_adapted hchart s.2
  have hincl : ∀ {z : EuclideanSpace ℝ (Fin 4)}, z ∈ φ.source → z ∈ S →
      planeIncl (planeProj (φ z)) = φ z := fun hz hzS =>
    planeIncl_planeProj ((hmemS hz).1 hzS).2.1 ((hmemS hz).1 hzS).2.2
  have hg : ∀ v : EuclideanSpace ℝ (Fin 2), v ∈ {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0} →
      v ∈ planeIncl ⁻¹' φ.target →
        φ.symm (planeIncl v) ∈ S ∧ φ.symm (planeIncl v) ∈ φ.source := by
    intro v hv hvt
    refine ⟨(hmemS (φ.map_target hvt)).2 ?_, φ.map_target hvt⟩
    rw [φ.right_inv hvt]
    refine ⟨?_, planeIncl_two v, planeIncl_three v⟩
    have : planeIncl v 0 = v 0 := by simp [planeIncl]
    rw [this]
    exact hv
  let χ : OpenPartialHomeomorph S {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0} :=
    subtypeChart (p := fun z => z ∈ S)
      (q := fun v : EuclideanSpace ℝ (Fin 2) => v ∈ {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0})
      (fun z => planeProj (φ z)) (fun v => φ.symm (planeIncl v)) φ.source
      (planeIncl ⁻¹' φ.target) s ⟨0, by simp⟩ φ.open_source
      (φ.open_target.preimage continuous_planeIncl)
      (fun z hz hzs => by
        refine ⟨?_, ?_⟩
        · have : planeProj (φ z) 0 = φ z 0 := by simp [planeProj]
          change 0 ≤ planeProj (φ z) 0
          rw [this]
          exact ((hmemS hzs).1 hz).1
        · rw [mem_preimage, hincl hzs hz]
          exact φ.map_source hzs)
      hg
      (fun z hz hzs => by rw [hincl hzs hz, φ.left_inv hzs])
      (fun v _ hvt => by rw [φ.right_inv hvt, planeProj_planeIncl])
      (continuous_planeProj.comp_continuousOn (φ.continuousOn.mono inter_subset_right))
      (φ.continuousOn_symm.comp continuous_planeIncl.continuousOn fun v hv => hv.2)
  have hχs : s ∈ χ.source := hss
  have hχ : ((χ s : {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0}) : EuclideanSpace ℝ (Fin 2)) =
      planeProj (φ s) := subtypeChart_apply hss
  have hcoord : planeProj (φ s) 0 = φ s 0 := by simp [planeProj]
  rw [← isPlanarAt_openPartialHomeomorph_iff χ hχs, isPlanarAt_halfPlane_iff, hχ, hcoord]
  have h1 := norm_eq_one_iff_of_adapted hball hss hsb
  have h0 : 0 ≤ φ s 0 := ((hmemS hss).1 s.2).1
  have hle : ‖(s : EuclideanSpace ℝ (Fin 4))‖ ≤ 1 := mem_closedBall_zero_iff.1 hsb
  constructor
  · intro hpos
    exact lt_of_le_of_ne hle fun h => hpos.ne' (h1.1 h)
  · intro hlt
    exact lt_of_le_of_ne h0 fun h => hlt.ne (h1.2 h.symm)

/-- **Adapted discs are slice discs.**  Let `S` be a subset of `ℝ⁴` that is homeomorphic to the
closed unit disc of the plane and has, at each of its points, a chart of `ℝ⁴` adapted to the
closed unit ball and to `S`.  Then the part of the ball in `S` is a slice disc, bounded by the
part of `S` on the unit sphere. -/
theorem isSliceDisc_of_adapted
    (hchart : ∀ p ∈ S, ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4)), p ∈ φ.source ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0})
    (e : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ S) :
    IsSliceDisc {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (p : EuclideanSpace ℝ (Fin 4)) ∈ S}
      {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (p : EuclideanSpace ℝ (Fin 4)) ∈ S ∧ ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1} := by
  have hsub : S ⊆ closedBall 0 1 := subset_closedBall_of_adapted hchart
  have hcompact : CompactSpace S := e.compactSpace
  have hclosed : IsClosed S := (isCompact_iff_compactSpace.2 hcompact).isClosed
  -- the boundary circle goes to the points of `S` on the sphere
  have hnorm : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1 ↔ ‖((e p : S) : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    intro p
    have h1 : ‖(p : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2
    have h2 : ‖((e p : S) : EuclideanSpace ℝ (Fin 4))‖ ≤ 1 :=
      mem_closedBall_zero_iff.1 (hsub (e p).2)
    have h3 : Surface.IsPlanarAt (e p) ↔ Surface.IsPlanarAt p :=
      Surface.isPlanarAt_homeomorph_iff e
    rw [isPlanarAt_iff_of_adapted hchart, isPlanarAt_closedBall_iff] at h3
    constructor
    · intro h
      by_contra hne
      exact (h3.1 (lt_of_le_of_ne h2 hne)).ne h
    · intro h
      by_contra hne
      exact (h3.2 (lt_of_le_of_ne h1 hne)).ne h
  -- the part of the ball in `S` is `S`
  let j : S ≃ₜ {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (p : EuclideanSpace ℝ (Fin 4)) ∈ S} :=
    { toFun := fun s => ⟨⟨s.1, hsub s.2⟩, s.2⟩
      invFun := fun d => ⟨d.1.1, d.2⟩
      left_inv := fun s => rfl
      right_inv := fun d => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨isProperSubmanifold_of_adapted hclosed hchart, e.trans j, ?_⟩
  ext b
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(e p).2, (hnorm p).1 hp⟩
  · rintro ⟨hbS, hb1⟩
    refine ⟨e.symm ⟨b.1, hbS⟩, ?_, ?_⟩
    · rw [mem_ofPred_eq, hnorm, e.apply_symm_apply]
      exact hb1
    · simp [j]

end Adapted

end TopManifold

namespace Knot.Link

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- **Smooth links are locally flat.**  The image of a parametrized link in a Hausdorff smooth
manifold modelled on `ℝⁿ` is a proper `1`-dimensional submanifold, in the topological sense: it
is closed and has a flat chart at each of its points. -/
theorem isProperSubmanifold_carrier {n : ℕ} [NeZero n]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {c : ℕ}
    (L : Knot.Link (𝓡 n) M c) : TopManifold.IsProperSubmanifold n 1 L.carrier := by
  have hcont : ∀ i, Continuous (L.toCircle i) := fun i => (L.contMDiff_toCircle i).continuous
  have hclosed : ∀ i, IsClosed (range (L.toCircle i)) := fun i =>
    (isCompact_range (hcont i)).isClosed
  refine ⟨Nat.one_le_iff_ne_zero.2 (NeZero.ne n), ?_, ?_⟩
  · rw [L.carrier_eq_iUnion_range_toCircle]
    exact isClosed_iUnion_of_finite hclosed
  · intro x hx
    rw [L.carrier_eq_iUnion_range_toCircle, mem_iUnion] at hx
    obtain ⟨i, z₀, rfl⟩ := hx
    refine Or.inl (TopManifold.hasFlatChartAt_of_isSmoothEmbedding
      (L.isSmoothEmbedding_toCircle i) z₀
      ⟨(⋃ j : {j // j ≠ i}, range (L.toCircle j))ᶜ, ?_, ?_, ?_⟩)
    · exact (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hclosed j).isOpen_compl
    · rw [mem_compl_iff, mem_iUnion]
      rintro ⟨⟨j, hj⟩, hz⟩
      exact Set.disjoint_left.1 (L.pairwise_disjoint_range_toCircle hj) hz (mem_range_self z₀)
    · rw [L.carrier_eq_iUnion_range_toCircle]
      ext y
      constructor
      · rintro ⟨hy, hyW⟩
        refine ⟨?_, hyW⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        by_cases hji : j = i
        · rwa [hji] at hj
        · exact absurd (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩) hyW
      · rintro ⟨hy, hyW⟩
        exact ⟨mem_iUnion.2 ⟨i, hy⟩, hyW⟩

omit [T2Space M] in
/-- The parametrization of a parametrized knot, read on the unit circle of `ℝ²`, has the image
of the knot as its range. -/
theorem range_toCircle_comp_homeomorphEuclideanSphere_symm {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (K : Knot.Link (𝓡 n) M 1) :
    range (K.toCircle 0 ∘ Circle.homeomorphEuclideanSphere.symm) = K.carrier := by
  have h : K.carrier = range (K.toCircle 0) := by
    rw [K.carrier_eq_iUnion_range_toCircle]
    exact iSup_unique _
  rw [range_comp, Circle.homeomorphEuclideanSphere.symm.surjective.range_eq, image_univ, h]

/-- **Smooth knots are knots in the topological category.**  The parametrization of a
parametrized knot in a Hausdorff smooth `3`-manifold, read on the unit circle of `ℝ²`, is a
locally flat knot: a homeomorphism onto its image, which is a proper `1`-dimensional
submanifold. -/
theorem isLocallyFlatKnot_toCircle [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (K : Knot.Link (𝓡 3) M 1) :
    TopManifold.IsLocallyFlatKnot (K.toCircle 0 ∘ Circle.homeomorphEuclideanSphere.symm) := by
  refine ⟨(K.isSmoothEmbedding_toCircle 0).isEmbedding.comp
    Circle.homeomorphEuclideanSphere.symm.isEmbedding, ?_⟩
  rw [K.range_toCircle_comp_homeomorphEuclideanSphere_symm]
  exact K.isProperSubmanifold_carrier

end Knot.Link

namespace Knot

/-- **Smooth slice discs are slice discs.**  Let `S` be a slice surface of the knot `K` in the
unit sphere of `ℝ⁴`, in the smooth sense of `Knot.IsSliceSurface`, and suppose that `S` is
homeomorphic to the closed unit disc of the plane.  Then `S`, as a subset of the closed unit
ball, is a slice disc in the topological category with boundary `K`. -/
theorem IsSliceSurface.isSliceDisc
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {S : Set (EuclideanSpace ℝ (Fin 4))} {g : ℕ} (h : IsSliceSurface K S g)
    (e : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ S) :
    TopManifold.IsSliceDisc
      {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 | (p : EuclideanSpace ℝ (Fin 4)) ∈ S}
      {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} := by
  obtain ⟨hchart, hK, -⟩ := h
  have hchart' : ∀ p ∈ S, ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4)), p ∈ φ.source ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
    intro p hp
    obtain ⟨φ, h1, -, -, h2, h3⟩ := hchart p hp
    exact ⟨φ, h1, h2, h3⟩
  have hset : {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} =
      {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (p : EuclideanSpace ℝ (Fin 4)) ∈ S ∧ ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1} := by
    ext p
    have h1 : (p : EuclideanSpace ℝ (Fin 4)) ∈ Subtype.val '' K.carrier ↔
        (p : EuclideanSpace ℝ (Fin 4)) ∈ S ∩ sphere 0 1 := by rw [hK]
    rw [mem_inter_iff, mem_sphere_zero_iff_norm] at h1
    rw [mem_ofPred_eq, mem_ofPred_eq, ← h1]
    constructor
    · rintro ⟨q, hq, hqp⟩
      exact ⟨q, hq, hqp⟩
    · rintro ⟨q, hq, hqp⟩
      exact ⟨q, hq, hqp⟩
  rw [hset]
  exact TopManifold.isSliceDisc_of_adapted hchart' e

/-- A knot in the unit sphere of `ℝ⁴` with a smooth slice surface homeomorphic to the closed unit
disc is topologically slice in the closed unit ball. -/
theorem IsSliceSurface.isTopologicallySlice_of_homeomorph
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {S : Set (EuclideanSpace ℝ (Fin 4))} {g : ℕ} (h : IsSliceSurface K S g)
    (e : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ S) :
    TopManifold.IsTopologicallySlice
      ({p | ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} :
        Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  ⟨_, h.isSliceDisc e⟩

/-- **Smoothly slice knots are topologically slice.**  A knot in the unit sphere of `ℝ⁴` with a
smooth slice surface of genus zero, that is, a smooth slice disc, is topologically slice in the
closed unit ball: the surface is a closed disc by the Schoenflies theorem, and its adapted smooth
charts are submanifold charts. -/
theorem IsSliceSurface.isTopologicallySlice
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {S : Set (EuclideanSpace ℝ (Fin 4))} (h : IsSliceSurface K S 0) :
    TopManifold.IsTopologicallySlice
      ({p | ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} :
        Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  obtain ⟨e⟩ := h.2.2.nonempty_homeomorph_closedBall
  exact h.isTopologicallySlice_of_homeomorph e.symm

end Knot
