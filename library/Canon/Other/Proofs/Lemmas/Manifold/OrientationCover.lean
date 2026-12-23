import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.PullbackManifold

/-!
# The orientation double cover

The orientation cover of a manifold, with or without boundary, consists of its points with an
orientation of their tangent space. It is an oriented manifold, the projection is a two-sheeted
local diffeomorphism and exchanging the two orientations reverses the orientation.

## Main definitions

* `OrientationCover I M`, with the projection `OrientationCover.base`;
* `OrientationCover.flip`: the exchange of the sheets;
* `OrientationCover.orientation`: the orientation of the cover.

## Main results

* `OrientationCover.isLocalDiffeomorph_base`;
* `OrientationCover.isOrientationReversing_flip`;
* `OrientationCover.continuous_ofOrientation`: orientations of the manifold give sections.
-/

noncomputable section

open Module Set Filter Function
open scoped Manifold Topology ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- A point of a manifold with an orientation of its tangent space. -/
@[ext]
structure OrientationCover (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  /-- The point. -/
  base : M
  /-- The orientation of the tangent space at the point. -/
  orient : Orientation ℝ E (Fin (finrank ℝ E))

namespace OrientationCover

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {p q : OrientationCover I M} {y : M}

/-- The sheet through a point: over the chart about it, the orientations that the changes of
chart carry from it. -/
def sheet (q : OrientationCover I M) (y : M) : OrientationCover I M :=
  open scoped Classical in
  ⟨y, if h : Bijective (tangentCoordChange I q.base y y).toLinearMap then
    pushOrientation (LinearEquiv.ofBijective _ h) q.orient else q.orient⟩

omit [FiniteDimensional ℝ E] in
@[simp]
theorem base_sheet (q : OrientationCover I M) (y : M) : (q.sheet y).base = y := rfl

omit [FiniteDimensional ℝ E] in
theorem preservesOrientation_sheet (hy : y ∈ (chartAt H q.base).source) :
    PreservesOrientation (tangentCoordChange I q.base y y).toLinearMap q.orient
      (q.sheet y).orient := by
  have h : Bijective (tangentCoordChange I q.base y y).toLinearMap :=
    bijective_iff_has_inverse.2 ⟨tangentCoordChange I y q.base y,
      fun v => tangentCoordChange_symm (mem_chart_source H y) hy v,
      fun v => tangentCoordChange_symm hy (mem_chart_source H y) v⟩
  rw [sheet, dif_pos h]
  exact preservesOrientation_push (LinearEquiv.ofBijective _ h) q.orient

omit [FiniteDimensional ℝ E] in
theorem tangentCoordChange_comp_linearMap {w x z : M} (hw : z ∈ (chartAt H w).source)
    (hx : z ∈ (chartAt H x).source) :
    (tangentCoordChange I x z z).toLinearMap ∘ₗ (tangentCoordChange I w x z).toLinearMap =
      (tangentCoordChange I w z z).toLinearMap := by
  rw [← extChartAt_source I] at hw hx
  exact LinearMap.ext fun v => tangentCoordChange_comp ⟨⟨hw, hx⟩, mem_extChartAt_source z⟩

theorem sheet_eq_iff (hp : y ∈ (chartAt H p.base).source) (hq : y ∈ (chartAt H q.base).source) :
    p.sheet y = q.sheet y ↔
      PreservesOrientation (tangentCoordChange I p.base q.base y).toLinearMap p.orient
        q.orient := by
  have e := tangentCoordChange_comp_linearMap (I := I) hp hq
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (preservesOrientation_sheet hq).of_comp_left ?_
    rw [e, ← h]
    exact preservesOrientation_sheet hp
  · have h' := h.comp (preservesOrientation_sheet hq)
    rw [e] at h'
    exact OrientationCover.ext rfl ((preservesOrientation_sheet hp).unique h')

theorem sheet_self (q : OrientationCover I M) : q.sheet q.base = q := by
  refine OrientationCover.ext rfl ((preservesOrientation_sheet (mem_chart_source H _)).unique ?_)
  convert preservesOrientation_id q.orient using 1
  exact LinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source q.base)

instance : TopologicalSpace (OrientationCover I M) where
  IsOpen s := ∀ q : OrientationCover I M, IsOpen ((chartAt H q.base).source ∩ q.sheet ⁻¹' s)
  isOpen_univ q := by simpa using (chartAt H q.base).open_source
  isOpen_inter s t hs ht q := by
    rw [preimage_inter, inter_inter_distrib_left]
    exact (hs q).inter (ht q)
  isOpen_sUnion S hS q := by
    rw [preimage_sUnion, inter_iUnion₂]
    exact isOpen_biUnion fun s hs => hS s hs q

omit [FiniteDimensional ℝ E] in
theorem isOpen_iff {s : Set (OrientationCover I M)} :
    IsOpen s ↔ ∀ q : OrientationCover I M, IsOpen ((chartAt H q.base).source ∩ q.sheet ⁻¹' s) :=
  Iff.rfl

theorem isOpen_image_sheet {V : Set M} (hV : IsOpen V) (hp : V ⊆ (chartAt H p.base).source) :
    IsOpen (p.sheet '' V) := by
  refine isOpen_iff.2 fun q => ?_
  have he : (chartAt H q.base).source ∩ q.sheet ⁻¹' (p.sheet '' V) =
      (V ∩ (chartAt H q.base).source) ∩ {y | PreservesOrientation
        (tangentCoordChange I p.base q.base y).toLinearMap p.orient q.orient} := by
    ext y
    constructor
    · rintro ⟨hy, z, hz, hzy⟩
      obtain rfl : z = y := congrArg base hzy
      exact ⟨⟨hz, hy⟩, (sheet_eq_iff (hp hz) hy).1 hzy⟩
    · rintro ⟨⟨hy, hy'⟩, h⟩
      exact ⟨hy', y, hy, (sheet_eq_iff (hp hy) hy').2 h⟩
  rw [he]
  refine ((continuousOn_tangentCoordChange p.base q.base).mono ?_).isOpen_inter_preimage
    (hV.inter (chartAt H q.base).open_source) (isOpen_setOf_preservesOrientation p.orient q.orient)
  rw [extChartAt_source, extChartAt_source]
  exact inter_subset_inter_left _ hp

omit [FiniteDimensional ℝ E] in
theorem continuous_base : Continuous (base : OrientationCover I M → M) :=
  ⟨fun _ hU => isOpen_iff.2 fun q => (chartAt H q.base).open_source.inter hU⟩

omit [FiniteDimensional ℝ E] in
theorem continuousOn_sheet (q : OrientationCover I M) :
    ContinuousOn q.sheet (chartAt H q.base).source :=
  (continuousOn_open_iff (chartAt H q.base).open_source).2 fun _ ht => isOpen_iff.1 ht q

/-- The projection over the chart about a point, with the sheet through it as inverse. -/
def branch (q : OrientationCover I M) : OpenPartialHomeomorph (OrientationCover I M) M where
  toFun := base
  invFun := q.sheet
  source := q.sheet '' (chartAt H q.base).source
  target := (chartAt H q.base).source
  map_source' := by rintro _ ⟨y, hy, rfl⟩; exact hy
  map_target' _ hy := mem_image_of_mem _ hy
  left_inv' := by rintro _ ⟨y, -, rfl⟩; rfl
  right_inv' _ _ := rfl
  open_source := isOpen_image_sheet (chartAt H q.base).open_source subset_rfl
  open_target := (chartAt H q.base).open_source
  continuousOn_toFun := continuous_base.continuousOn
  continuousOn_invFun := q.continuousOn_sheet

theorem mem_branch_source (q : OrientationCover I M) : q ∈ (branch q).source :=
  ⟨q.base, mem_chart_source H _, sheet_self q⟩

theorem isLocalHomeomorph_base : IsLocalHomeomorph (base : OrientationCover I M → M) :=
  fun q => ⟨branch q, mem_branch_source q, rfl⟩

theorem eventually_eq_sheet (q : OrientationCover I M) :
    ∀ᶠ p in 𝓝 q, p = q.sheet p.base ∧ p.base ∈ (chartAt H q.base).source := by
  filter_upwards [(branch q).open_source.mem_nhds (mem_branch_source q)]
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨rfl, hy⟩

/-- The point with the opposite orientation. -/
def flip (q : OrientationCover I M) : OrientationCover I M := ⟨q.base, -q.orient⟩

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
@[simp]
theorem base_flip (q : OrientationCover I M) : (flip q).base = q.base := rfl

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
@[simp]
theorem flip_flip (q : OrientationCover I M) : flip (flip q) = q :=
  OrientationCover.ext rfl (neg_neg q.orient)

theorem orient_eq_or_eq_neg (o o' : Orientation ℝ E (Fin (finrank ℝ E))) : o = o' ∨ o = -o' :=
  o.eq_or_eq_neg o' (Fintype.card_fin _)

omit [IsManifold I 1 M] in
theorem eq_or_eq_flip (h : p.base = q.base) : p = q ∨ p = flip q :=
  (orient_eq_or_eq_neg p.orient q.orient).imp (fun e => OrientationCover.ext h e)
    fun e => OrientationCover.ext h e

theorem sheet_flip (hy : y ∈ (chartAt H q.base).source) :
    (flip q).sheet y = flip (q.sheet y) := by
  refine OrientationCover.ext rfl ((preservesOrientation_sheet (q := flip q) hy).unique ?_)
  exact preservesOrientation_neg_iff.2 (preservesOrientation_sheet hy)

omit [IsManifold I 1 M] in
theorem flip_ne (q : OrientationCover I M) : flip q ≠ q := fun h =>
  (preservesOrientation_id q.orient).not_neg
    (by
      have e : -q.orient = q.orient := congrArg orient h
      rw [e]
      exact preservesOrientation_id q.orient)

theorem continuous_flip : Continuous (flip : OrientationCover I M → OrientationCover I M) := by
  refine ⟨fun s hs => OrientationCover.isOpen_iff.2 fun q => ?_⟩
  convert OrientationCover.isOpen_iff.1 hs (flip q) using 1
  ext y
  exact and_congr_right fun hy => by simp only [mem_preimage]; rw [sheet_flip hy]

instance [T2Space M] : T2Space (OrientationCover I M) := by
  refine ⟨fun p q hpq => ?_⟩
  by_cases h : p.base = q.base
  · obtain rfl := (eq_or_eq_flip h).resolve_left hpq
    refine ⟨(branch (flip q)).source, (branch q).source, (branch _).open_source,
      (branch q).open_source, mem_branch_source _, mem_branch_source q, ?_⟩
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, e⟩
    obtain rfl : z = y := congrArg base e
    rw [sheet_flip hz] at e
    exact flip_ne _ e.symm
  · obtain ⟨U, V, hU, hV, hpU, hqV, hd⟩ := t2_separation h
    exact ⟨base ⁻¹' U, base ⁻¹' V, hU.preimage continuous_base, hV.preimage continuous_base,
      hpU, hqV, hd.preimage _⟩

instance [CompactSpace M] [T2Space M] : CompactSpace (OrientationCover I M) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  choose K hK hKx hKc using fun x : M =>
    local_compact_nhds ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover K fun x _ => hK x
  set o := (finBasis ℝ E).orientation
  have hc : ∀ x ∈ (↑t : Set M), IsCompact
      ((mk (I := I) x o).sheet '' K x ∪ (mk (I := I) x (-o)).sheet '' K x) :=
    fun x _ => ((hKc x).image_of_continuousOn ((continuousOn_sheet _).mono (hKx x))).union
      ((hKc x).image_of_continuousOn ((continuousOn_sheet _).mono (hKx x)))
  refine ⟨?_⟩
  convert t.finite_toSet.isCompact_biUnion hc
  refine (eq_univ_of_forall fun q => ?_).symm
  obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (ht.2 (mem_univ q.base))
  refine mem_iUnion₂.2 ⟨x, hx, ?_⟩
  rcases eq_or_eq_flip (p := q) (q := (mk (I := I) x o).sheet q.base) rfl with h | h
  · exact Or.inl ⟨q.base, hqx, h.symm⟩
  · rw [← sheet_flip (hKx x hqx)] at h
    exact Or.inr ⟨q.base, hqx, h.symm⟩

instance : ChartedSpace H (OrientationCover I M) := isLocalHomeomorph_base.pullbackChartedSpace_o

instance {n : ℕ∞ω} [IsManifold I n M] : IsManifold I n (OrientationCover I M) :=
  isLocalHomeomorph_base.isManifold_pullback

section Smooth

variable {n : ℕ∞ω} [IsManifold I n M]

theorem isLocalDiffeomorph_base :
    IsLocalDiffeomorph I I n (base : OrientationCover I M → M) :=
  isLocalHomeomorph_base.isLocalDiffeomorph_pullback

/-- A continuous map into the cover is smooth if its composite with the projection is. -/
theorem contMDiffAt_of_base {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] {f : N → OrientationCover I M} {x : N}
    (hf : ContinuousAt f x) (h : ContMDiffAt J I n (base ∘ f) x) : ContMDiffAt J I n f x :=
  (isLocalDiffeomorph_base (f x)).contMDiffAt_of_comp_o hf h

theorem contMDiff_flip :
    ContMDiff I I n (flip : OrientationCover I M → OrientationCover I M) := fun q =>
  contMDiffAt_of_base continuous_flip.continuousAt
    ((isLocalDiffeomorph_base (I := I) (M := M) q).contMDiffAt)

variable (I M n) in
/-- The exchange of the sheets, as a diffeomorphism. -/
def flipDiffeomorph : OrientationCover I M ≃ₘ^n⟮I, I⟯ OrientationCover I M where
  toFun := flip
  invFun := flip
  left_inv := flip_flip
  right_inv := flip_flip
  contMDiff_toFun := contMDiff_flip
  contMDiff_invFun := contMDiff_flip

end Smooth

theorem bijective_differential_base (q : OrientationCover I M) :
    Bijective (differential I I (base : OrientationCover I M → M) q) :=
  Canon.bijective_differential (isLocalDiffeomorph_base (n := 1) q) (by simp)

/-- The orientation of the cover: at each point the one carried by the projection to the
orientation that the point holds. -/
def orientation : ManifoldOrientation I (OrientationCover I M) where
  orient q := pushOrientation
    (LinearEquiv.ofBijective (differential I I base q).toLinearMap
      (bijective_differential_base q)).symm q.orient
  eventually_preserves q := by
    have hd : ∀ p : OrientationCover I M, PreservesOrientation
        (differential I I base p).toLinearMap
        (pushOrientation (LinearEquiv.ofBijective (differential I I base p).toLinearMap
          (bijective_differential_base p)).symm p.orient) p.orient := fun p =>
      (preservesOrientation_push _ _).symm fun v => LinearEquiv.symm_apply_apply _ v
    filter_upwards [eventually_preserves_mfderiv
        ((isLocalDiffeomorph_base (n := 1) q).contMDiffAt) (hd q),
      eventually_eq_sheet q, (chartAt H q).open_source.mem_nhds (mem_chart_source H q)]
      with p hA hp hpq
    have hC := (preservesOrientation_sheet (q := q) hp.2).symm
      (B := (tangentCoordChange I p.base q.base p.base).toLinearMap) fun v =>
        tangentCoordChange_symm hp.2 (mem_chart_source H p.base) v
    rw [← hp.1] at hC
    have h₂ : PreservesOrientation ((differential I I base p).toLinearMap ∘ₗ
        (tangentCoordChange I q p p).toLinearMap)
        (pushOrientation (LinearEquiv.ofBijective (differential I I base q).toLinearMap
          (bijective_differential_base q)).symm q.orient) p.orient :=
      hC.of_comp_left hA
    exact ((hd p).of_comp_left h₂).symm
      fun v => tangentCoordChange_symm hpq (mem_chart_source H p) v

theorem preservesOrientation_base (q : OrientationCover I M) :
    PreservesOrientation (differential I I base q).toLinearMap (orientation.orient q) q.orient :=
  (preservesOrientation_push _ _).symm fun v => LinearEquiv.symm_apply_apply _ v

theorem isOrientationReversing_flip :
    IsOrientationReversing orientation orientation
      (flip : OrientationCover I M → OrientationCover I M) := fun q => by
  have h₁ : PreservesOrientation (differential I I base (flip q)).toLinearMap
      ((-orientation).orient (flip q)) q.orient := by
    have := preservesOrientation_neg_iff.2 (preservesOrientation_base (flip q))
    rwa [show -(flip q).orient = q.orient from neg_neg q.orient] at this
  refine h₁.of_comp_left ?_
  rw [← ContinuousLinearMap.toLinearMap_comp, ← differential_comp
    ((isLocalDiffeomorph_base (n := 1) (flip q)).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_flip (n := 1) q).mdifferentiableAt (by simp))]
  exact preservesOrientation_base q

/-- An orientation of the manifold is a section of the cover. -/
theorem continuous_ofOrientation (o : ManifoldOrientation I M) :
    Continuous fun y => (⟨y, o.orient y⟩ : OrientationCover I M) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine ((continuousOn_sheet (mk (I := I) x (o.orient x))).continuousAt
    ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))).congr ?_
  filter_upwards [o.eventually_preserves' x,
    (chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy hyx
  exact OrientationCover.ext rfl ((preservesOrientation_sheet hyx).unique hy)

end OrientationCover

end Canon
