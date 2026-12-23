/-
A smooth arc across an interior edge of a smooth ideal triangulation, with its two lifts.
-/
import Canon.Lemmas.Surface.NormalCurvePieces
import Canon.Lemmas.Surface.Cut.Wall
import Canon.Lemmas.Skein.Wall.WallChart
import Canon.Lemmas.Surface.CircleImmersion

/-!
# Whiskers: short smooth arcs across an edge

Let `lam` be a smooth ideal triangulation of a surface `S` and `p` a point of an interior edge
`e`.  The two faces along `e` are smooth up to the edge, each from its side, but nothing relates
them across the edge.  So an arc which crosses the edge smoothly is taken from a chart of the
surface in which the edge is a line: the *whisker* of `p` is the preimage of the line through
the origin which is perpendicular to the edge.  This file constructs whiskers and lifts their two
halves to the triangles of the two faces along the edge; the lifts are smooth up to the edge and
leave it with positive speed.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.exists_crossingArc`: through every point of an interior
  edge there is a smooth regular arc which crosses the edges transversally and meets them only at
  that point, at the parameter `0`.
* `Surface.IdealTriangulation.IsSmooth.exists_lift_of_isEdgeTransverse`: the lift of the half
  `[0, 1]` of such an arc to the triangle of a face.
* `Surface.IdealTriangulation.IsSmooth.exists_whisker`: the whisker of a point of a side of a
  face which is glued to another side, with its lifts to the two faces.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A curve which crosses the edges of an ideal triangulation transversally does so when it is
run backwards. -/
theorem IsEdgeTransverse.comp_neg {w : ℝ → S} (ht : lam.IsEdgeTransverse w) :
    lam.IsEdgeTransverse fun x => w (-x) := by
  intro t e hte
  obtain ⟨U, hU, φ, hφ, hUφ, d, hd, hder⟩ := ht (-t) e hte
  refine ⟨U, hU, φ, hφ, hUφ, -d, neg_ne_zero.2 hd, ?_⟩
  have h1 : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
  have h2 := hder.scomp t h1
  simpa [Function.comp_def] using h2

/-- A real function which is non-negative on `[0, 1]` and vanishes at `0` has a non-negative
derivative at `0` within `[0, 1]`. -/
theorem derivWithin_nonneg_of_nonneg {g : ℝ → ℝ} (hg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x)
    (h0 : g 0 = 0) (hd : DifferentiableWithinAt ℝ g (Icc 0 1) 0) :
    0 ≤ derivWithin g (Icc 0 1) 0 := by
  have h1 := hasDerivWithinAt_iff_tendsto_slope.1 hd.hasDerivWithinAt
  have hne : (𝓝[Icc (0 : ℝ) 1 \ {0}] (0 : ℝ)).NeBot := by
    have hsub : Ioo (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 \ {0} := fun x hx =>
      ⟨Ioo_subset_Icc_self hx, fun h => hx.1.ne' h⟩
    have h2 : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact left_mem_Icc.2 zero_le_one
    exact h2.mono (nhdsWithin_mono _ hsub)
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_field, h0, sub_zero, sub_zero]
  have hx0 : 0 < x := lt_of_le_of_ne hx.1.1 fun h => hx.2 h.symm
  exact div_nonneg (hg x hx.1) hx0.le

/-- **A smooth arc across an interior edge.**  Through every point `p` of an interior edge of a
smooth ideal triangulation there is a smooth arc `w`, defined on the whole line, with nowhere
vanishing velocity, which is at `p` at the parameter `0`, crosses the edges transversally, and
meets no edge at another parameter. -/
theorem IsSmooth.exists_crossingArc {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {e : E} (he : ¬ lam.IsBoundaryEdge e) {p : S}
    (hp : p ∈ lam.edgeSet e) :
    ∃ w : ℝ → S, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ w ∧ (∀ x, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) w x ≠ 0) ∧
      w 0 = p ∧ lam.IsEdgeTransverse w ∧ ∀ x, x ≠ 0 → ∀ e', w x ∉ lam.edgeSet e' := by
  have hfin := lam.finite_edges
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  -- the other edges stay away from `p`
  set Z : Set S := ⋃ e' : {e' : E // e' ≠ e}, lam.edgeSet e'.1 with hZ
  have hZc : IsClosed Z := isClosed_iUnion_of_finite fun e' => lam.isClosed_edgeSet e'.1
  have hpZ : p ∉ Z := fun hz => by
    obtain ⟨e', he'⟩ := mem_iUnion.1 hz
    exact Set.disjoint_left.1 (lam.edgeSet_disjoint e'.2) he' hp
  obtain ⟨κ, hpκ, hκp, hκZ, hκt, hκs, hκsymm, -, hκW⟩ :=
    (h.isWallCurve_edgeSet he).exists_openPartialHomeomorph hE hp
      (hZc.isOpen_compl.mem_nhds hpZ)
  have hright : ∀ v, κ (κ.symm v) = v := fun v => κ.right_inv (by rw [hκt]; exact mem_univ v)
  have hsrc : ∀ v, κ.symm v ∈ κ.source := fun v => κ.map_target (by rw [hκt]; exact mem_univ v)
  -- the line through the origin, perpendicular to the edge
  set line : ℝ → EuclideanSpace ℝ (Fin 2) := fun x => x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    with hline
  have hline0 : ∀ x, line x 0 = x := fun x => by simp [hline]
  have hlsm : ContDiff ℝ ∞ line := contDiff_id.smul contDiff_const
  set w : ℝ → S := fun x => κ.symm (line x) with hw
  have hwsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ w := hκsymm.comp hlsm.contMDiff
  have hκw : ∀ x, κ (w x) = line x := fun x => hright _
  have hw0 : w 0 = p := by
    have : line 0 = κ p := by rw [hκp]; simp [hline]
    rw [hw]
    simp only [this]
    exact κ.left_inv hpκ
  -- the arc meets the edges only at `p`
  have hmeet : ∀ x e', w x ∈ lam.edgeSet e' → e' = e ∧ x = 0 := by
    intro x e' hx
    have hee : e' = e := by
      by_contra hne
      exact hκZ (hsrc _) (mem_iUnion.2 ⟨⟨e', hne⟩, hx⟩)
    refine ⟨hee, ?_⟩
    have h1 := (hκW (w x) (hsrc _)).1 (hee ▸ hx)
    rw [hκw, hline0] at h1
    exact h1
  -- the first coordinate of the chart is a local equation of the edge
  set φ : S → ℝ := fun z => κ z 0 with hφ
  have hφsm : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ) ∞ φ κ.source := by
    have hproj : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 0 := by fun_prop
    exact hproj.contMDiff.comp_contMDiffOn hκs
  have hφw : φ ∘ w = id := by
    funext x
    simp only [Function.comp_apply, hφ, hκw, hline0, id]
  refine ⟨w, hwsm, fun x h0 => ?_, hw0, fun t e' hte => ?_,
    fun x hx e' hxe => hx (hmeet x e' hxe).2⟩
  · -- the velocity does not vanish: the chart coordinate along the arc is the parameter
    have hκat : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ) φ (w x) :=
      (hφsm.contMDiffAt (κ.open_source.mem_nhds (hsrc _))).mdifferentiableAt (by simp)
    have hwat : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) w x := hwsm.mdifferentiableAt (by simp)
    have hc := mfderiv_comp x hκat hwat
    rw [h0, hφw] at hc
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x = ContinuousLinearMap.id ℝ ℝ := by
      rw [mfderiv_eq_fderiv]
      exact fderiv_id
    rw [h1] at hc
    have h2 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hc
    have h3 : (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) = 0 :=
      h2.trans (map_zero (mfderiv (𝓡∂ 2) 𝓘(ℝ) φ (w x)))
    exact one_ne_zero h3
  · obtain ⟨rfl, rfl⟩ := hmeet t e' hte
    refine ⟨κ.source, κ.open_source.mem_nhds (hsrc _), φ, hφsm, ?_, 1, one_ne_zero, ?_⟩
    · ext z
      constructor
      · rintro ⟨hz, hzs⟩
        exact ⟨hzs, (hκW z hzs).1 hz⟩
      · rintro ⟨hzs, hz⟩
        exact ⟨(hκW z hzs).2 hz, hzs⟩
    · rw [hφw]
      exact hasDerivAt_id 0

/-- **The lift of half an arc across an edge.**  Let the smooth curve `w` cross the edges of a
smooth ideal triangulation transversally, be on the edge `e` at the parameter `0` and meet no
edge at the parameters of `(0, 1]`.  Then its piece on `[0, 1]` is the image under the
characteristic map of a face `f` of a path `y` of the triangle which is smooth up to its ends,
starts on a side `k` of the triangle which lies on `e`, runs in the open triangle afterwards, and
leaves the side with positive speed: the derivative at `0` of the barycentric coordinate
vanishing on the side is positive. -/
theorem IsSmooth.exists_lift_of_isEdgeTransverse {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {w : ℝ → S} (hw : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ w)
    (ht : lam.IsEdgeTransverse w) {e : E} (h0 : w 0 ∈ lam.edgeSet e)
    (hoff : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ e', w x ∉ lam.edgeSet e') :
    ∃ (f : F) (k : Fin 3) (y : ℝ → Fin 3 → ℝ), lam.side f k = e ∧
      ContDiffOn ℝ ∞ y (Icc 0 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∃ hy : y x ∈ idealTriangle, lam.faceMap f ⟨y x, hy⟩ = w x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < y x i) ∧ y 0 (k + 2) = 0 ∧
      0 < derivWithin (fun x => y x (k + 2)) (Icc 0 1) 0 := by
  obtain ⟨f, y, hyc, hyl, hypos⟩ := lam.exists_continuousOn_lift_of_notMem_edgeSet
    (zero_lt_one' ℝ) hw.continuous.continuousOn hoff
  have hysm : ContDiffOn ℝ ∞ y (Icc 0 1) := h.contDiffOn_of_faceMap_eq hw.contMDiffOn hyc hyl
  have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨hy0, hy0w⟩ := hyl 0 hmem0
  -- the lift starts on a side
  obtain ⟨i, hi⟩ : ∃ i, y 0 i = 0 := by
    by_contra hcon
    push Not at hcon
    have hpos : ∀ i, 0 < (⟨y 0, hy0⟩ : idealTriangle).1 i := fun i =>
      lt_of_le_of_ne (idealTriangle_nonneg hy0 i) (hcon i).symm
    exact lam.faceMap_notMem_edgeSet_of_pos hpos e (hy0w ▸ h0)
  obtain ⟨k, hk⟩ := exists_side_of_eq_zero hi
  have hside : lam.side f k = e := by
    by_contra hne
    have h1 : w 0 ∈ lam.edgeSet (lam.side f k) :=
      hy0w ▸ lam.faceMap_mem_edgeSet (x := ⟨y 0, hy0⟩) hk
    exact Set.disjoint_left.1 (lam.edgeSet_disjoint hne) h1 h0
  refine ⟨f, k, y, hside, hysm, hyl, hypos, hk, ?_⟩
  have hne := h.derivWithin_ne_zero_of_isEdgeTransverse ht (zero_lt_one' ℝ) hysm hyl
    (Or.inl rfl) hk
  have hdiff : DifferentiableWithinAt ℝ (fun x => y x (k + 2)) (Icc 0 1) 0 := by
    have h1 : ContDiffOn ℝ ∞ (fun x => y x (k + 2)) (Icc 0 1) := contDiffOn_pi.1 hysm (k + 2)
    exact (h1 0 hmem0).differentiableWithinAt (by simp)
  have hge := derivWithin_nonneg_of_nonneg (g := fun x => y x (k + 2))
    (fun x hx => idealTriangle_nonneg (hyl x hx).1 (k + 2)) hk hdiff
  exact lt_of_le_of_ne hge hne.symm

/-- The curve `w` is a *crossing arc* of the ideal triangulation `lam`: it is smooth on the whole
line with nowhere vanishing velocity, crosses the edges transversally, and meets no edge at a
parameter other than `0`. -/
structure IsCrossingArc (lam : IdealTriangulation S F E) (w : ℝ → S) : Prop where
  /-- The arc is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ w
  /-- The velocity of the arc vanishes nowhere. -/
  mfderiv_ne_zero : ∀ x, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) w x ≠ 0
  /-- The arc crosses the edges transversally. -/
  isEdgeTransverse : lam.IsEdgeTransverse w
  /-- The arc meets no edge at a parameter other than `0`. -/
  notMem_edgeSet : ∀ x, x ≠ 0 → ∀ e, w x ∉ lam.edgeSet e

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A crossing arc run backwards is a crossing arc. -/
theorem IsCrossingArc.comp_neg {w : ℝ → S} (hw : lam.IsCrossingArc w) :
    lam.IsCrossingArc fun x => w (-x) := by
  have hneg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun x : ℝ => -x := contDiff_neg.contMDiff
  refine ⟨hw.contMDiff.comp hneg, fun x => ?_, hw.isEdgeTransverse.comp_neg,
    fun x hx e => hw.notMem_edgeSet (-x) (neg_ne_zero.2 hx) e⟩
  have h1 := CircleImmersion.mfderiv_comp_mul_ne_zero hw.contMDiff (c := -1) (by norm_num)
    (t := x) (by rw [neg_one_mul]; exact hw.mfderiv_ne_zero (-x))
  have h2 : (fun t : ℝ => w (-1 * t)) = fun x => w (-x) := by
    funext t
    rw [neg_one_mul]
  rwa [h2] at h1

/-- The path `y` of the triangle is the *lift of the half whisker* `w` at the point of the side
`k` of the face `f` with the parameter `τ`: it is smooth on `[0, 1]`, starts at that point of
the side, its image under the characteristic map of `f` is the curve `w` on `[0, 1]`, it runs in
the open triangle after its start, and it leaves the side with positive speed. -/
structure IsWhiskerLift (lam : IdealTriangulation S F E) (f : F) (k : Fin 3) (τ : ℝ) (w : ℝ → S)
    (y : ℝ → Fin 3 → ℝ) : Prop where
  /-- The lift is smooth up to its ends. -/
  contDiffOn : ContDiffOn ℝ ∞ y (Icc 0 1)
  /-- The lift starts at the point of the side with the parameter `τ`. -/
  zero : y 0 = sideAt k τ
  /-- The path lifts the curve. -/
  lift : ∀ x ∈ Icc (0 : ℝ) 1, ∃ hy : y x ∈ idealTriangle, lam.faceMap f ⟨y x, hy⟩ = w x
  /-- After its start the lift runs in the open triangle. -/
  pos : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < y x i
  /-- The lift leaves the side with positive speed. -/
  deriv_pos : 0 < derivWithin (fun x => y x (k + 2)) (Icc 0 1) 0

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A point of the side `k` of the triangle whose image under the characteristic map of the face
`f` is the point of that side of `f` with the parameter `τ` is the point `sideAt k τ`. -/
theorem eq_sideAt_of_isSidePoint {f : F} {k : Fin 3} {τ : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ idealTriangle) (hk : x (k + 2) = 0)
    (hp : lam.IsSidePoint f k τ (lam.faceMap f ⟨x, hx⟩)) : x = sideAt k τ := by
  have h1 : lam.IsSidePoint f k (x (k + 1)) (lam.faceMap f ⟨x, hx⟩) := ⟨⟨x, hx⟩, hk, rfl, rfl⟩
  rw [eq_sideAt hx hk, h1.param_eq hp]

/-- **The whisker of a point of a glued side.**  Let the side `k` of the face `f` of a smooth
ideal triangulation be glued to another side `l` of a face `f'`, and let `0 < τ < 1`.  Through
the point of the side `k` of `f` with the parameter `τ` there is a crossing arc `w` whose half
`[0, 1]` lifts to the triangle of `f`, starting at the point of the side `k` with the parameter
`τ`, and whose other half, run backwards, lifts to the triangle of `f'`, starting at the point
of the side `l` with the parameter `1 - τ`. -/
theorem IsSmooth.exists_whisker {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {f f' : F} {k l : Fin 3} (hne : (f, k) ≠ (f', l))
    (hs : lam.side f k = lam.side f' l) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    ∃ (w : ℝ → S) (y z : ℝ → Fin 3 → ℝ), lam.IsCrossingArc w ∧ lam.IsWhiskerLift f k τ w y ∧
      lam.IsWhiskerLift f' l (1 - τ) (fun x => w (-x)) z := by
  set e : E := lam.side f k with he
  have hnb : ¬ lam.IsBoundaryEdge e := by
    rintro ⟨q, -, hq⟩
    exact hne ((hq (f, k) rfl).trans (hq (f', l) hs.symm).symm)
  have hmem := sideAt_mem k h0 h1
  set p : S := lam.faceMap f ⟨sideAt k τ, hmem⟩ with hp
  have hpe : p ∈ lam.edgeSet e := lam.faceMap_mem_edgeSet (sideAt_add_two k τ)
  have hpf : lam.IsSidePoint f k τ p := lam.isSidePoint_faceMap_sideAt f k h0 h1
  have hpf' : lam.IsSidePoint f' l (1 - τ) p := hpf.opposite hne hs
  obtain ⟨w₀, hsm, hd, hw0, htr, hoff⟩ := h.exists_crossingArc hnb hpe
  have harc : lam.IsCrossingArc w₀ := ⟨hsm, hd, htr, hoff⟩
  have harc' := harc.comp_neg
  -- the lifts of the two halves
  obtain ⟨f₁, k₁, y₁, hside₁, hy₁sm, hy₁l, hy₁pos, hy₁k, hy₁d⟩ :=
    h.exists_lift_of_isEdgeTransverse hsm htr (hw0.symm ▸ hpe)
      fun x hx e' => hoff x hx.1.ne' e'
  obtain ⟨f₂, k₂, y₂, hside₂, hy₂sm, hy₂l, hy₂pos, hy₂k, hy₂d⟩ :=
    h.exists_lift_of_isEdgeTransverse harc'.contMDiff harc'.isEdgeTransverse
      (e := e) (by simpa [hw0] using hpe) fun x hx e' => harc'.notMem_edgeSet x hx.1.ne' e'
  -- they lie on the two different sides of the edge
  have hneg : ContinuousOn (fun x : ℝ => y₂ (-x)) (Icc (-1) 0) :=
    hy₂sm.continuousOn.comp continuous_neg.continuousOn fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hsides := htr.side_eq_and_ne (u := -1) (τ := 0) (v := 1) (by norm_num) (by norm_num)
    (f := f₂) (g := f₁) (y := fun x => y₂ (-x)) (z := y₁) (k := k₂) (l := k₁) hneg
    (fun s hs' => by
      obtain ⟨hy, hys⟩ := hy₂l (-s) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
      exact ⟨hy, by simpa using hys⟩)
    (fun s hs' => hy₂pos (-s) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩)
    hy₁sm.continuousOn hy₁l hy₁pos (by simpa using hy₂k) hy₁k
  have hcase : ∀ g j, lam.side g j = e → (g, j) = (f, k) ∨ (g, j) = (f', l) := by
    intro g j hgj
    rcases lam.side_le_two (f, k) (f', l) (g, j) hs (hs.symm.trans hgj.symm) with h | h | h
    · exact absurd h hne
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- the start of a lift
  have hstart : ∀ {g : F} {j : Fin 3} {σ : ℝ} {y : ℝ → Fin 3 → ℝ} {c : ℝ → S},
      lam.IsSidePoint g j σ p → c 0 = p →
      (∀ x ∈ Icc (0 : ℝ) 1, ∃ hy : y x ∈ idealTriangle, lam.faceMap g ⟨y x, hy⟩ = c x) →
      y 0 (j + 2) = 0 → y 0 = sideAt j σ := by
    intro g j σ y c hgp hc0 hyl hyj
    obtain ⟨hy0, hy0c⟩ := hyl 0 hmem0
    exact eq_sideAt_of_isSidePoint hy0 hyj (by rw [hy0c, hc0]; exact hgp)
  have hw0' : (fun x => w₀ (-x)) 0 = p := by simpa using hw0
  rcases hcase f₁ k₁ hside₁ with h₁ | h₁
  · -- the half `[0, 1]` lies on the side of `f`
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
    have h₂ : (f₂, k₂) = (f', l) := (hcase f₂ k₂ hside₂).resolve_left hsides.2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
    exact ⟨w₀, y₁, y₂, harc, ⟨hy₁sm, hstart hpf hw0 hy₁l hy₁k, hy₁l, hy₁pos, hy₁d⟩,
      ⟨hy₂sm, hstart hpf' hw0' hy₂l hy₂k, hy₂l, hy₂pos, hy₂d⟩⟩
  · -- the half `[0, 1]` lies on the side of `f'`: the arc is run backwards
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
    have h₂ : (f₂, k₂) = (f, k) := (hcase f₂ k₂ hside₂).resolve_right hsides.2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
    refine ⟨fun x => w₀ (-x), y₂, y₁, harc', ⟨hy₂sm, hstart hpf hw0' hy₂l hy₂k, hy₂l, hy₂pos,
      hy₂d⟩, ⟨hy₁sm, hstart hpf' hw0 hy₁l hy₁k, fun x hx => ?_, hy₁pos, hy₁d⟩⟩
    obtain ⟨hy, hyx⟩ := hy₁l x hx
    exact ⟨hy, by simpa using hyx⟩

end IdealTriangulation

end Surface
