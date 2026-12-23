import Canon.Lemmas.PL.PolyhedralAtlas
import Canon.StatementNotions.PLCompactManifold

/-!
# Compact piecewise-linear manifolds and atlases

A compact piecewise-linear manifold is a compact subset of some `ℝᴺ` that is near each of its points
a cube.  Such a subset has a piecewise-linear atlas on the half-space, and every compact Hausdorff
space with such an atlas is piecewise linearly homeomorphic to one of these subsets.  For the
embedding the coordinates of finitely many charts are cut off outside of boxes.

## Main results

* `PLBlob.Manifold.exists_atlas_isPLMap_iff`: the atlas of a compact piecewise-linear manifold.
* `PLBlob.exists_manifold_isPLMap_comp_iff`: the embedding.
-/

open Set Filter Topology PLTopology
open scoped Manifold

noncomputable section

namespace PLBlob

variable {n : ℕ} [NeZero n]

/-- The coordinates of a point of the half-space. -/
def halfCoord (z : EuclideanHalfSpace n) (i : Fin n) : ℝ := z.1 i

/-- The coordinates embed the half-space. -/
theorem isClosedEmbedding_halfCoord : IsClosedEmbedding (halfCoord (n := n)) :=
  (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isClosedEmbedding.comp
    (𝓡∂ n).isClosedEmbedding

/-! ### Coordinates that are cut off outside of a box -/

section Bump

variable (c : Fin n → ℝ) (r : ℝ)

/-- The height of a point over the complement of the box of radius `2 * r` around `c`. -/
def boxHeight (y : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => max 0 (2 * r - |y i - c i|)

/-- The coordinates of a point of the inner box around `c`, cut off outside of it. -/
def boxCoord (y : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => boxHeight c r y
  | some i => max (-boxHeight c r y) (min (boxHeight c r y) (y i - c i))

theorem isPLOn_boxHeight (s : Set (Fin n → ℝ)) : IsPLOn (boxHeight c r) s := by
  refine isPLOn_inf' _ fun i _ => (isPLOn_const 0 s).max ((isPLOn_const (2 * r) s).sub ?_)
  have h := (isPLOn_apply i s).sub (isPLOn_const (c i) s)
  exact (h.max ((isPLOn_const (0 : ℝ) s).sub h)).congr fun y _ => by
    simp [abs_eq_max_neg]

theorem isPLOn_boxCoord (s : Set (Fin n → ℝ)) : IsPLOn (boxCoord c r) s := by
  refine isPLOn_pi fun j => ?_
  rcases j with _ | i
  · exact isPLOn_boxHeight c r s
  · have h := isPLOn_boxHeight c r s
    exact (((isPLOn_const (0 : ℝ) s).sub h).max
      (h.min ((isPLOn_apply i s).sub (isPLOn_const (c i) s)))).congr fun y _ => by
        simp [boxCoord]

variable {c r}

theorem boxHeight_nonneg (y : Fin n → ℝ) : 0 ≤ boxHeight c r y :=
  Finset.le_inf' _ _ fun _ _ => le_max_left _ _

theorem boxHeight_eq_zero {y : Fin n → ℝ} {i : Fin n} (h : 2 * r ≤ |y i - c i|) :
    boxHeight c r y = 0 :=
  le_antisymm ((Finset.inf'_le _ (Finset.mem_univ i)).trans (max_le le_rfl (by linarith)))
    (boxHeight_nonneg y)

theorem boxCoord_eq_zero {y : Fin n → ℝ} {i : Fin n} (h : 2 * r ≤ |y i - c i|) :
    boxCoord c r y = 0 := by
  ext j
  rcases j with _ | j
  · exact boxHeight_eq_zero h
  · simp [boxCoord, boxHeight_eq_zero h]

theorem lt_boxHeight_iff {y : Fin n → ℝ} (hr : 0 < r) :
    r < boxHeight c r y ↔ ∀ i, |y i - c i| < r := by
  rw [boxHeight, Finset.lt_inf'_iff]
  refine ⟨fun h i => ?_, fun h i _ => lt_max_of_lt_right (by linarith [h i])⟩
  rcases lt_max_iff.1 (h i (Finset.mem_univ i)) with h | h
  · exact absurd h hr.not_gt
  · linarith

theorem boxCoord_some {y : Fin n → ℝ} (h : ∀ i, |y i - c i| ≤ r) (i : Fin n) :
    boxCoord c r y (some i) = y i - c i := by
  have h1 : r ≤ boxHeight c r y := Finset.le_inf' _ _ fun j _ =>
    le_max_of_le_right (by linarith [h j])
  have h2 := abs_le.1 ((h i).trans h1)
  show max _ (min _ _) = _
  rw [min_eq_right h2.2, max_eq_right h2.1]

end Bump

/-- A map to a finite product is a selection among affine maps if its components are. -/
theorem isAffineSelectionAt_pi {X V ι : Type*} [TopologicalSpace X] [AddCommGroup V] [Module ℝ V]
    [Finite ι] {κ : X → V} {f : X → ι → ℝ} {x : X}
    (h : ∀ i, PL.IsAffineSelectionAt κ (fun y => f y i) x) : PL.IsAffineSelectionAt κ f x := by
  classical
  have := Fintype.ofFinite ι
  choose u hu A hA using h
  refine ⟨⋂ i, u i, iInter_mem.2 hu, (Fintype.piFinset A).image fun a => AffineMap.pi a,
    fun y hy => ?_⟩
  choose a ha hfa using fun i => hA i y (mem_iInter.1 hy i)
  exact ⟨AffineMap.pi a, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 ha), funext hfa⟩

section Chart

variable {M : Type*} [TopologicalSpace M] (φ : OpenPartialHomeomorph M (EuclideanHalfSpace n))
  (c : Fin n → ℝ) (r : ℝ)

open Classical in
/-- The coordinates of a chart on the inner box around `c`, cut off outside of it. -/
def bumpCoord (q : M) : Option (Fin n) → ℝ :=
  if q ∈ φ.source then boxCoord c r (halfCoord (φ q)) else 0

variable {φ c r} (hB : ∀ z, (∀ i, |halfCoord z i - c i| ≤ 2 * r) → z ∈ φ.target)
include hB

theorem bumpCoord_eventuallyEq_zero [T2Space M] {q : M} (hq : q ∉ φ.source) :
    bumpCoord φ c r =ᶠ[𝓝 q] 0 := by
  let B : Set (EuclideanHalfSpace n) := {z | ∀ i, |halfCoord z i - c i| ≤ 2 * r}
  have hBc : IsCompact B := by
    have h : B = halfCoord ⁻¹' Icc (fun i => c i - 2 * r) fun i => c i + 2 * r := by
      ext z
      simp only [B, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, ← forall_and, abs_le]
      exact forall_congr' fun i => and_congr (by constructor <;> intro <;> linarith)
        (by constructor <;> intro <;> linarith)
    exact h ▸ isClosedEmbedding_halfCoord.isCompact_preimage isCompact_Icc
  have hK : IsClosed (φ.symm '' B) :=
    (hBc.image_of_continuousOn (φ.continuousOn_symm.mono hB)).isClosed
  have hqK : q ∉ φ.symm '' B := by
    rintro ⟨z, hz, rfl⟩
    exact hq (φ.map_target (hB z hz))
  filter_upwards [hK.isOpen_compl.mem_nhds hqK] with q' hq'
  by_cases h : q' ∈ φ.source
  · obtain ⟨i, hi⟩ : ∃ i, 2 * r < |halfCoord (φ q') i - c i| := by
      by_contra! h'
      exact hq' ⟨φ q', h', φ.left_inv h⟩
    exact (if_pos h).trans (boxCoord_eq_zero hi.le)
  · exact if_neg h

theorem continuous_bumpCoord [T2Space M] : Continuous (bumpCoord φ c r) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q ∈ φ.source
  · have h : ContinuousAt (fun q => boxCoord c r (halfCoord (φ q))) q :=
      ((isPLOn_boxCoord c r univ).1.continuousAt univ_mem).comp
        (isClosedEmbedding_halfCoord.continuous.continuousAt.comp (φ.continuousAt hq))
    refine h.congr ?_
    filter_upwards [φ.open_source.mem_nhds hq] with q' hq'
    exact (if_pos hq').symm
  · exact continuousAt_const.congr (bumpCoord_eventuallyEq_zero hB hq).symm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Set V}
  [ChartedSpace (EuclideanHalfSpace n) M] [HasGroupoid M (PL.plGroupoid (𝓡∂ n))]

theorem isAffineSelectionAt_bumpCoord [T2Space M]
    (hφ : φ ∈ (PL.plGroupoid (𝓡∂ n)).maximalAtlas M) {h : P → M} (hh : PL.IsPLMap (𝓡∂ n) h)
    (p : P) : PL.IsAffineSelectionAt Subtype.val (fun q => bumpCoord φ c r (h q)) p := by
  by_cases hp : h p ∈ φ.source
  · have h1 : PL.IsAffineSelectionAt Subtype.val (fun q => halfCoord (φ (h q))) p :=
      PL.IsAffineSelectionAt.comp (κ := 𝓡∂ n) (f' := fun q => φ (h q)) (g := halfCoord)
        (PL.isAffineSelectionAt_of_eventually_eq_affine
          (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap.toAffineMap (.of_forall fun _ => rfl))
        (hh.2 φ hφ p hp) ((φ.continuousAt hp).comp hh.1.continuousAt)
    obtain ⟨A, hA⟩ := (isPLOn_boxCoord c r univ).2
    refine (PL.IsAffineSelectionAt.comp (κ := id) (f' := fun q => halfCoord (φ (h q)))
      (g := boxCoord c r) ⟨univ, univ_mem, A, fun y _ => hA y (mem_univ y)⟩ h1
        (isClosedEmbedding_halfCoord.continuous.continuousAt.comp
          ((φ.continuousAt hp).comp hh.1.continuousAt))).congr_of_eventuallyEq ?_
    filter_upwards [hh.1.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hp)] with q hq
    exact if_pos hq
  · refine PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.const ℝ V 0) ?_
    exact hh.1.continuousAt.eventually (bumpCoord_eventuallyEq_zero hB hp)

end Chart

section Inverse

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  {φ : OpenPartialHomeomorph M (EuclideanHalfSpace n)}
  (hφ : φ ∈ (PL.plGroupoid (𝓡∂ n)).maximalAtlas M)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Set V}
include hφ

/-- A map is piecewise linear if it is so in a chart near every point. -/
theorem isAffineSelectionAt_of_chart {h : P → M} {p : P} (hc : ContinuousAt h p)
    (hp : h p ∈ φ.source)
    (hs : PL.IsAffineSelectionAt Subtype.val (fun q => halfCoord (φ (h q))) p)
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace n)}
    (he : e ∈ (PL.plGroupoid (𝓡∂ n)).maximalAtlas M) (hpe : h p ∈ e.source) :
    PL.IsAffineSelectionAt Subtype.val (fun q => (𝓡∂ n) (e (h q))) p := by
  have h1 : PL.IsAffineSelectionAt Subtype.val (fun q => (𝓡∂ n) (φ (h q))) p := by
    obtain ⟨u, hu, A, hA⟩ := hs
    classical
    refine ⟨u, hu, A.image fun a =>
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap.toAffineMap.comp a, fun y hy => ?_⟩
    obtain ⟨a, ha, hya⟩ := hA y hy
    refine ⟨_, Finset.mem_image_of_mem _ ha, ?_⟩
    show _ = (EuclideanSpace.equiv (Fin n) ℝ).symm (a y)
    rw [← hya]
    rfl
  have h2 := (StructureGroupoid.compatible_of_mem_maximalAtlas hφ he).1 (φ (h p))
    ⟨φ.map_source hp, mem_preimage.2 (mem_of_eq_of_mem (φ.left_inv hp) hpe)⟩
  refine (h2.comp (f' := fun q => φ (h q)) h1
    ((φ.continuousAt hp).comp hc)).congr_of_eventuallyEq ?_
  filter_upwards [hc.preimage_mem_nhds (φ.open_source.mem_nhds hp)] with q hq
  exact congrArg (fun z => (𝓡∂ n) (e z)) (φ.left_inv hq).symm

/-- The inverse of a chart, on a set of coordinates, is piecewise linear. -/
theorem isPLMap_symm [HasGroupoid M (PL.plGroupoid (𝓡∂ n))] {B : Set (Fin n → ℝ)}
    {z : B → EuclideanHalfSpace n} (hz : ∀ y, halfCoord (z y) = y) (hzφ : ∀ y, z y ∈ φ.target) :
    PL.IsPLMap (𝓡∂ n) fun y => φ.symm (z y) := by
  have hc : Continuous z := isClosedEmbedding_halfCoord.isInducing.continuous_iff.2
    (continuous_subtype_val.congr fun y => (hz y).symm)
  have hc' : Continuous fun y => φ.symm (z y) := φ.continuousOn_symm.comp_continuous hc hzφ
  refine ⟨hc', fun e he p hp => isAffineSelectionAt_of_chart hφ hc'.continuousAt
    (φ.map_target (hzφ p)) ?_ he hp⟩
  refine PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.id ℝ _) (.of_forall fun y => ?_)
  exact (congrArg halfCoord (φ.right_inv (hzφ y))).trans (hz y)

end Inverse

/-- A chart contains a box around each of its points. -/
theorem exists_box_subset_target {M : Type*} [TopologicalSpace M]
    (φ : OpenPartialHomeomorph M (EuclideanHalfSpace n)) {q : M} (hq : q ∈ φ.source) :
    ∃ r > 0, ∀ z, (∀ i, |halfCoord z i - halfCoord (φ q) i| ≤ 2 * r) → z ∈ φ.target := by
  have h := φ.open_target.mem_nhds (φ.map_source hq)
  rw [isClosedEmbedding_halfCoord.isInducing.nhds_eq_comap, mem_comap] at h
  obtain ⟨U, hU, hUφ⟩ := h
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  refine ⟨ε / 2, half_pos hε, fun z hz => hUφ (hεU ?_)⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff hε.le]
  intro i
  rw [Real.dist_eq]
  linarith [hz i]

/-! ### The embedding -/

section Embedding

variable {M : Type*} [TopologicalSpace M] {ι : Type*} [Fintype ι]
  (φ : ι → OpenPartialHomeomorph M (EuclideanHalfSpace n)) (c : ι → Fin n → ℝ) (r : ι → ℝ)

/-- The coordinates of finitely many charts, cut off outside of boxes. -/
def atlasMap (q : M) (j : Fin (Fintype.card (ι × Option (Fin n)))) : ℝ :=
  bumpCoord (φ ((Fintype.equivFin _).symm j).1) (c ((Fintype.equivFin _).symm j).1)
    (r ((Fintype.equivFin _).symm j).1) q ((Fintype.equivFin _).symm j).2

theorem atlasMap_equivFin (x : ι) (o : Option (Fin n)) (q : M) :
    atlasMap φ c r q (Fintype.equivFin _ (x, o)) = bumpCoord (φ x) (c x) (r x) q o := by
  simp [atlasMap]

variable {φ c r} (hB : ∀ x z, (∀ i, |halfCoord z i - c x i| ≤ 2 * r x) → z ∈ (φ x).target)

/-- On an inner box the map consists of the coordinates. -/
theorem atlasMap_some {x : ι} {q : M} (hq : q ∈ (φ x).source)
    (hq' : ∀ i, |halfCoord (φ x q) i - c x i| < r x) (i : Fin n) :
    atlasMap φ c r q (Fintype.equivFin _ (x, some i)) = halfCoord (φ x q) i - c x i := by
  rw [atlasMap_equivFin, bumpCoord, if_pos hq]
  exact boxCoord_some (fun j => (hq' j).le) i

include hB

theorem continuous_atlasMap [T2Space M] : Continuous (atlasMap φ c r) :=
  continuous_pi fun _ => (continuous_apply _).comp (continuous_bumpCoord (hB _))

theorem isPL_atlasMap [T2Space M] [ChartedSpace (EuclideanHalfSpace n) M]
    [HasGroupoid M (PL.plGroupoid (𝓡∂ n))]
    (hφ : ∀ x, φ x ∈ (PL.plGroupoid (𝓡∂ n)).maximalAtlas M) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {P : Set V} {h : P → M} (hh : PL.IsPLMap (𝓡∂ n) h) :
    IsPL fun p => (⟨atlasMap φ c r (h p), mem_range_self _⟩ : range (atlasMap φ c r)) :=
  isPL_iff.2 ⟨((continuous_atlasMap hB).comp hh.1).subtype_mk _, fun p =>
    isAffineSelectionAt_pi fun j => by
      obtain ⟨u, hu, A, hA⟩ := isAffineSelectionAt_bumpCoord (hB _) (hφ _) hh p
      classical
      refine ⟨u, hu, A.image fun a => (LinearMap.proj (R := ℝ) (φ := fun _ : Option (Fin n) => ℝ)
        ((Fintype.equivFin _).symm j).2).toAffineMap.comp a, fun y hy => ?_⟩
      obtain ⟨a, ha, hya⟩ := hA y hy
      exact ⟨_, Finset.mem_image_of_mem _ ha, congrFun hya _⟩⟩

end Embedding

/-- **Compact piecewise-linear manifolds have an atlas** on the half-space, in which the maps from
polyhedra are piecewise linear when they are so as maps to the ambient space. -/
theorem Manifold.exists_atlas_isPLMap_iff (X : Manifold n) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace n) X) (_ : PL.IsPLManifold (𝓡∂ n) X),
      ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Set V} (g : P → X),
        PL.IsPLMap (𝓡∂ n) g ↔ IsPL g :=
  have ⟨C, hG, h⟩ := PL.exists_isPLMap_iff_isPL fun x hx =>
    (Published2.PiecewiseLinear.exists_chart_iff hx).2 (X.isLocallyCube x hx)
  ⟨C, { toHasGroupoid := hG }, h⟩

/-- **Compact piecewise-linear manifolds embed.**  A compact Hausdorff space with a piecewise-linear
atlas on the half-space is piecewise linearly homeomorphic to a compact subset of some `ℝᴺ` that is
near each of its points a cube: the homeomorphism carries the piecewise-linear maps from polyhedra
to each other. -/
theorem exists_manifold_isPLMap_comp_iff (M : Type*) [TopologicalSpace M] [CompactSpace M]
    [T2Space M] [ChartedSpace (EuclideanHalfSpace n) M] [PL.IsPLManifold (𝓡∂ n) M] :
    ∃ (X : Manifold n) (e : X ≃ₜ M), ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {P : Set V} (g : P → X), PL.IsPLMap (𝓡∂ n) (e ∘ g) ↔ IsPL g := by
  let ψ (x : M) := chartAt (EuclideanHalfSpace n) x
  choose r' hr' hB' using fun x : M => exists_box_subset_target (ψ x) (mem_chart_source _ x)
  let U (x : M) : Set M := {q | q ∈ (ψ x).source ∧
    ∀ i, |halfCoord (ψ x q) i - halfCoord (ψ x x) i| < r' x}
  have hU (x : M) (q : M) (hq : q ∈ U x) : U x ∈ 𝓝 q := by
    have h1 : ContinuousAt (fun q => halfCoord (ψ x q)) q :=
      isClosedEmbedding_halfCoord.continuous.continuousAt.comp ((ψ x).continuousAt hq.1)
    have h2 : ∀ i, ∀ᶠ q' in 𝓝 q, |halfCoord (ψ x q') i - halfCoord (ψ x x) i| < r' x := fun i =>
      ((((continuous_apply i).continuousAt.comp h1).sub continuousAt_const).abs).eventually_lt
        continuousAt_const (hq.2 i)
    filter_upwards [(ψ x).open_source.mem_nhds hq.1, eventually_all.2 h2] with q' h h'
    exact ⟨h, h'⟩
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U fun x => hU x x
    ⟨mem_chart_source _ x, fun i => by simpa using hr' x⟩
  have ht' (q : M) : ∃ x : t, q ∈ U x := by
    have h : q ∈ ⋃ x ∈ t, U x := ht ▸ mem_univ q
    obtain ⟨x, hx, hq⟩ := mem_iUnion₂.1 h
    exact ⟨⟨x, hx⟩, hq⟩
  let φ (x : t) := ψ x
  let c (x : t) := halfCoord (φ x x)
  let r (x : t) := r' x
  have hφ (x : t) : φ x ∈ (PL.plGroupoid (𝓡∂ n)).maximalAtlas M :=
    StructureGroupoid.chart_mem_maximalAtlas _ _
  have hB (x : t) := hB' x
  have hr (x : t) := hr' x
  let F := atlasMap φ c r
  have hFc : Continuous F := continuous_atlasMap hB
  have hF (x : t) {q : M} (hq : q ∈ U x) (i : Fin n) :
      F q (Fintype.equivFin _ (x, some i)) = halfCoord (φ x q) i - c x i :=
    atlasMap_some (φ := φ) (c := c) (r := r) (x := x) hq.1 hq.2 i
  have hFi : Function.Injective F := fun q q' h => by
    obtain ⟨x, hx⟩ := ht' q
    have h1 : bumpCoord (φ x) (c x) (r x) q none = bumpCoord (φ x) (c x) (r x) q' none := by
      rw [← atlasMap_equivFin, ← atlasMap_equivFin]
      exact congrFun h _
    rw [bumpCoord, if_pos hx.1, bumpCoord] at h1
    have h2 : r x < boxHeight (c x) (r x) (halfCoord (φ x q)) := (lt_boxHeight_iff (hr x)).2 hx.2
    have hx' : q' ∈ U x := by
      by_cases hq' : q' ∈ (φ x).source
      · rw [if_pos hq'] at h1
        exact ⟨hq', (lt_boxHeight_iff (hr x)).1 (h2.trans_eq h1)⟩
      · rw [if_neg hq'] at h1
        exact absurd (h2.trans_eq h1) (hr x).not_gt
    refine (φ x).injOn hx.1 hx'.1 (isClosedEmbedding_halfCoord.injective (funext fun i => ?_))
    have h3 := (hF x hx i).symm.trans ((congrFun h _).trans (hF x hx' i))
    linarith
  have hFe := hFc.isClosedEmbedding hFi
  let a (x : t) : (Fin (Fintype.card (t × Option (Fin n))) → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
    AffineMap.pi fun i => (LinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (Fintype.card (t × Option (Fin n))) => ℝ)
        (Fintype.equivFin _ (x, some i))).toAffineMap + AffineMap.const ℝ _ (c x i)
  have ha (x : t) (q : M) (hq : q ∈ U x) : a x (F q) = halfCoord (φ x q) := funext fun i => by
    have := hF x hq i
    show F q _ + c x i = _
    linarith
  have hloc (q : M) : IsLocallyCube n (range F) (F q) := by
    obtain ⟨x, hx⟩ := ht' q
    let S : Set (Fin n → ℝ) := {y | ∀ i : Fin n, i.val = 0 → 0 ≤ y i}
    have hS (q' : M) : halfCoord (φ x q') ∈ S := fun i hi => (Fin.ext hi : i = 0) ▸ (φ x q').2
    have hN : {y : Fin n → ℝ | ∀ i, |y i - c x i| < r x} ∈ 𝓝[S] (halfCoord (φ x q)) := by
      refine mem_nhdsWithin_of_mem_nhds (eventually_all.2 fun i => ?_)
      exact ((continuous_apply i).continuousAt.sub continuousAt_const).abs.eventually_lt
        continuousAt_const (hx.2 i)
    obtain ⟨B, hBS, hBn, ⟨b⟩⟩ :=
      (Published2.PiecewiseLinear.isLocallyCube_halfSpace (hS q)).exists_subset (hS q) hN
    have hz' (y : B) : ∃ z : EuclideanHalfSpace n, halfCoord z = y :=
      ⟨⟨WithLp.toLp 2 y, (hBS y.2).1 0 rfl⟩, rfl⟩
    choose z hz using hz'
    have hzφ (y : B) : z y ∈ (φ x).target := hB x (z y) fun i => by
      rw [hz]
      have := (hBS y.2).2 i
      exact this.le.trans (by linarith [hr x])
    have hzU (y : B) : (φ x).symm (z y) ∈ U x :=
      ⟨(φ x).map_target (hzφ y), fun i => by
        have := (hBS y.2).2 i
        rw [← hz, ← (φ x).right_inv (hzφ y)] at this
        exact this⟩
    have haz (y : B) : a x (F ((φ x).symm (z y))) = y := by
      rw [ha x _ (hzU y), (φ x).right_inv (hzφ y), hz]
    have hψ := isPL_atlasMap hB hφ (isPLMap_symm (hφ x) hz hzφ)
    let G (y : B) : range fun y : B => F ((φ x).symm (z y)) := ⟨_, mem_range_self y⟩
    have hG : IsPL G := (isPL_iff_val fun _ => rfl).1 hψ
    have haB (v : range fun y : B => F ((φ x).symm (z y))) : a x v ∈ B := by
      obtain ⟨_, y, rfl⟩ := v
      exact (haz y).symm ▸ y.2
    have hac : Continuous fun v : range fun y : B => F ((φ x).symm (z y)) =>
        (⟨a x v, haB v⟩ : B) :=
      ((a x).continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
    let f : PLHomeo (range fun y : B => F ((φ x).symm (z y))) B :=
      { toFun := fun v => ⟨a x v, haB v⟩
        invFun := G
        left_inv := by
          rintro ⟨_, y, rfl⟩
          exact Subtype.ext (congrArg (fun y => F ((φ x).symm (z y))) (Subtype.ext (haz y)))
        right_inv := fun y => Subtype.ext (haz y)
        continuous_toFun := hac
        continuous_invFun := hG.continuous
        isPL_toFun := isPL_of_affine hac (a x) fun _ => rfl
        isPL_invFun := hG }
    refine ⟨_, ?_, ?_, ⟨f.trans b⟩⟩
    · rintro _ ⟨y, rfl⟩
      exact mem_range_self _
    · rw [← hFe.isEmbedding.map_nhds_eq, mem_map]
      have h1 : Tendsto (fun q' => halfCoord (φ x q')) (𝓝 q) (𝓝[S] (halfCoord (φ x q))) :=
        tendsto_nhdsWithin_iff.2 ⟨isClosedEmbedding_halfCoord.continuous.continuousAt.comp
          ((φ x).continuousAt hx.1), .of_forall hS⟩
      filter_upwards [(φ x).open_source.mem_nhds hx.1, h1 hBn] with q' h2 h3
      refine ⟨⟨_, h3⟩, congrArg F ?_⟩
      rw [isClosedEmbedding_halfCoord.injective (hz ⟨_, h3⟩)]
      exact (φ x).left_inv h2
  let X : Manifold n := ⟨_, range F, isCompact_range hFc, by rintro _ ⟨q, rfl⟩; exact hloc q⟩
  let e : X ≃ₜ M := hFe.isEmbedding.toHomeomorph.symm
  have he (x : X) : F (e x) = x := congrArg Subtype.val (e.symm_apply_apply x)
  refine ⟨X, e, fun {V _ _ P} g => ⟨fun h => ?_, fun h => ⟨e.continuous.comp h.continuous,
    fun e' he' p hp => ?_⟩⟩⟩
  · exact (isPL_iff_val fun p => he (g p)).1 (isPL_atlasMap hB hφ h)
  · obtain ⟨x, hx⟩ := ht' (e (g p))
    have hc := (e.continuous.comp h.continuous).continuousAt (x := p)
    refine isAffineSelectionAt_of_chart (hφ x) hc hx.1 ?_ he' hp
    classical
    obtain ⟨u, hu, A, hA⟩ := (isPL_iff.1 h).2 p
    refine ⟨u ∩ (fun q => e (g q)) ⁻¹' U x, inter_mem hu (hc.preimage_mem_nhds (hU x _ hx)),
      A.image (a x).comp, fun y hy => ?_⟩
    obtain ⟨a', ha', hya⟩ := hA y hy.1
    exact ⟨_, Finset.mem_image_of_mem _ ha', ((congrArg (a x) (hya.symm.trans
      (he (g y)).symm)).trans (ha x _ hy.2)).symm⟩

end PLBlob

end
