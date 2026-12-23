/-
The ideal vertices of a glued space of ideal triangles are the points added by a
compactification to a surface.
-/
import Canon.Lemmas.Surface.IdealRealization.ClosedTriangles
import Canon.Lemmas.Surface.PuncturedBoundary
import Canon.Lemmas.Surface.PuncturedFiniteType

/-!
# The ideal vertices in a compactification

Let finitely many ideal triangles be glued along some of their sides, and let the glued space be
an open subset of a compact Hausdorff surface `K`, possibly with boundary, with finite complement
`P`.  The points of a triangle near one of its missing vertices converge to a point of `P`
(`Surface.IdealRealization.exists_tendsto_mk_of_isOpenEmbedding`).  This file shows that these
limits are the ideal vertices of the glued space: two corners of the triangles have the same
limit exactly when they are identified by the gluing, and every point of `P` is such a limit.

Nothing is asked of the way `K` was built.  Corners identified by the gluing have the same limit
because the two triangles share the points of a common side.  Every point of `P` is a limit
because the points of the triangles away from the corners form a compact set.  Two corners with
the same limit `p` are identified because `p` has small neighbourhoods which stay connected when
`p` is removed, while the points near the different ideal vertices form disjoint open sets.

## Main definitions

* `Surface.IdealRealization.vertexNhd side v`: the points of the glued space near the ideal
  vertex `v`.
* `Surface.IdealRealization.cornerLimit hP hj hr q`: the limit in the compactification of the
  points of a triangle near its corner `q`.

## Main statements

* `Surface.exists_mem_ne_and_mem_boundary_iff`: no point of a surface is isolated, and the
  boundary has no isolated point either.
* `Surface.dense_compl_of_finite`: the complement of a finite subset of a surface is dense.
* `Surface.IdealRealization.cornerLimit_eq_of_quot_eq`,
  `Surface.IdealRealization.quot_eq_of_cornerLimit_eq`: two corners have the same limit exactly
  when they are the same ideal vertex.
* `Surface.IdealRealization.exists_cornerLimit_eq`: every added point is the limit of a corner.
* `Surface.IdealRealization.ncard_eq_card_quot_cornerGlued`: there are as many added points as
  ideal vertices.
-/

open Filter Topology Set Function

open scoped Manifold

noncomputable section

namespace Surface

section Perfect

variable {K : Type*} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]

/-- No point of a surface charted over the half-plane is isolated: every neighbourhood of a
point `x` contains another point, which can be taken on the boundary when `x` is on the boundary
and off the boundary otherwise.  In a chart one moves along the direction of the bounding
line. -/
theorem exists_mem_ne_and_mem_boundary_iff (x : K) {W : Set K} (hW : W ∈ 𝓝 x) :
    ∃ y ∈ W, y ≠ x ∧ (y ∈ (𝓡∂ 2).boundary K ↔ x ∈ (𝓡∂ 2).boundary K) := by
  set Φ := chartAt (EuclideanHalfSpace 2) x with hΦ
  have hxs : x ∈ Φ.source := mem_chart_source _ x
  have hxt : Φ x ∈ Φ.target := Φ.map_source hxs
  have hmem : ∀ t : ℝ, 0 ≤ ((Φ x).1 + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 := by
    intro t
    have h := (Φ x).2
    simpa using h
  let γ : ℝ → EuclideanHalfSpace 2 := fun t =>
    ⟨(Φ x).1 + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ), hmem t⟩
  have hγc : Continuous γ :=
    Continuous.subtype_mk (continuous_const.add (continuous_id.smul continuous_const)) _
  have hγ0 : γ 0 = Φ x := Subtype.ext (by simp [γ])
  have hγ1 : ∀ t, (γ t).1 1 = (Φ x).1 1 + t := fun t => by simp [γ]
  have hγb : ∀ t, (γ t).1 0 = (Φ x).1 0 := fun t => by simp [γ]
  have hN : Φ.target ∩ Φ.symm ⁻¹' W ∈ 𝓝 (γ 0) := by
    rw [hγ0]
    refine inter_mem (Φ.open_target.mem_nhds hxt) ((Φ.continuousAt_symm hxt).preimage_mem_nhds ?_)
    rwa [Φ.left_inv hxs]
  have hev0 : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Φ.target ∩ Φ.symm ⁻¹' W :=
    hγc.continuousAt.preimage_mem_nhds hN
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), γ t ∈ Φ.target ∩ Φ.symm ⁻¹' W :=
    hev0.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨Φ.symm (γ t), ht.2, fun h => ?_, ?_⟩
  · have h1 : γ t = Φ x := by rw [← Φ.right_inv ht.1, h]
    have h2 := hγ1 t
    rw [h1] at h2
    exact ht0 (show t = 0 by linarith)
  · rw [mem_boundary_iff_chart Φ (Φ.map_target ht.1), Φ.right_inv ht.1,
      mem_boundary_iff_chart Φ hxs, hγb]

/-- The complement of a finite subset of a surface charted over the half-plane is dense. -/
theorem dense_compl_of_finite [T1Space K] {P : Set K} (hP : P.Finite) : Dense Pᶜ := by
  intro x
  rw [mem_closure_iff_nhds]
  intro W hW
  by_cases hx : x ∈ P
  · have hW' : W ∩ (P \ {x})ᶜ ∈ 𝓝 x :=
      inter_mem hW ((hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
    obtain ⟨y, ⟨hyW, hyP⟩, hyx, -⟩ := exists_mem_ne_and_mem_boundary_iff x hW'
    exact ⟨y, hyW, fun hy => hyP ⟨hy, hyx⟩⟩
  · exact ⟨x, mem_of_mem_nhds hW, hx⟩

end Perfect

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-! ### The points near an ideal vertex -/

/-- The points of the glued space near the ideal vertex `v`: the points of the triangles whose
barycentric coordinate at a corner of the class `v` is more than `1 / 2`. -/
def vertexNhd (side : F → Fin 3 → E) (v : Quot (CornerGlued side)) :
    Set (IdealRealization side) :=
  {z | ∃ (f : F) (i : Fin 3) (x : idealTriangle), mk side f x = z ∧
    1 / 2 < (x : Fin 3 → ℝ) i ∧ Quot.mk (CornerGlued side) (f, i) = v}

/-- The trace on the triangle `g` of the set of points near an ideal vertex `v`: the points near
the corners of `g` at `v`.  A point of a side near one of its ends is glued to a point near the
corresponding end of the partner side, and the two corners are the same ideal vertex. -/
theorem mk_mem_vertexNhd_iff (hs : SideLeTwo side) {v : Quot (CornerGlued side)} {g : F}
    {y : idealTriangle} :
    mk side g y ∈ vertexNhd side v ↔
      ∃ i, 1 / 2 < (y : Fin 3 → ℝ) i ∧ Quot.mk (CornerGlued side) (g, i) = v := by
  constructor
  · rintro ⟨f, i, x, hxy, hxi, rfl⟩
    rcases (mk_eq_mk_iff hs).1 hxy with ⟨rfl, rfl⟩ | ⟨k, l, hne, hside, hx0, -, h1, h2⟩
    · exact ⟨i, hxi, rfl⟩
    · change (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1) at h1
      change (y : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) k at h2
      change (x : Fin 3 → ℝ) (k + 2) = 0 at hx0
      rcases eq_or_eq_add_one_or_eq_add_two k i with rfl | rfl | rfl
      · refine ⟨l + 1, by rw [h2]; exact hxi, (Quot.sound ⟨?_, ?_⟩).symm⟩
        · change (f, i) ≠ (g, l + 1 + 2)
          rw [add_one_add_two]
          exact hne
        · change side f i = side g (l + 1 + 2)
          rw [add_one_add_two]
          exact hside
      · refine ⟨l, by rw [h1]; exact hxi, Quot.sound ⟨?_, ?_⟩⟩
        · change (g, l) ≠ (f, k + 1 + 2)
          rw [add_one_add_two]
          exact fun h => hne h.symm
        · change side g l = side f (k + 1 + 2)
          rw [add_one_add_two]
          exact hside.symm
      · rw [hx0] at hxi
        norm_num at hxi
  · rintro ⟨i, hi, hv⟩
    exact ⟨g, i, y, rfl, hi, hv⟩

/-- The set of points near an ideal vertex is open. -/
theorem isOpen_vertexNhd (hs : SideLeTwo side) (v : Quot (CornerGlued side)) :
    IsOpen (vertexNhd side v) := by
  rw [isOpen_iff]
  intro g
  have e : {y : idealTriangle | mk side g y ∈ vertexNhd side v} =
      ⋃ i ∈ {i : Fin 3 | Quot.mk (CornerGlued side) (g, i) = v},
        {y : idealTriangle | 1 / 2 < (y : Fin 3 → ℝ) i} := by
    ext y
    simp only [mem_ofPred_eq, mk_mem_vertexNhd_iff hs, mem_iUnion, exists_prop]
    exact ⟨fun ⟨i, hi, hv⟩ => ⟨i, hv, hi⟩, fun ⟨i, hv, hi⟩ => ⟨i, hi, hv⟩⟩
  rw [e]
  exact isOpen_biUnion fun i _ =>
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)

/-- A point of the glued space is near at most one ideal vertex. -/
theorem eq_of_mem_vertexNhd (hs : SideLeTwo side) {v w : Quot (CornerGlued side)}
    {z : IdealRealization side} (hv : z ∈ vertexNhd side v) (hw : z ∈ vertexNhd side w) :
    v = w := by
  obtain ⟨g, y, rfl⟩ := exists_rep z
  obtain ⟨i, hi, rfl⟩ := (mk_mem_vertexNhd_iff hs).1 hv
  obtain ⟨i', hi', rfl⟩ := (mk_mem_vertexNhd_iff hs).1 hw
  rw [eq_of_half_lt y.2 i hi hi']

/-- The points of the triangles all of whose barycentric coordinates are at most `1 / 2` form a
compact subset of the glued space. -/
theorem isCompact_iUnion_image_le_half [Finite F] :
    IsCompact (⋃ f : F, mk side f ''
      {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - 1 / 2}) :=
  isCompact_iUnion fun f =>
    (isCompact_truncated (by norm_num : (0 : ℝ) < 1 / 2)).image (continuous_mk side f)

/-- A point of the glued space is near an ideal vertex or lies in the compact set of the points
all of whose barycentric coordinates are at most `1 / 2`. -/
theorem exists_mem_vertexNhd_or_mem (z : IdealRealization side) :
    (∃ v, z ∈ vertexNhd side v) ∨
      z ∈ ⋃ f : F, mk side f '' {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - 1 / 2} := by
  obtain ⟨f, x, rfl⟩ := exists_rep z
  by_cases h : ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - 1 / 2
  · exact Or.inr (mem_iUnion.2 ⟨f, x, h, rfl⟩)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Or.inl ⟨_, f, i, x, rfl, by linarith, rfl⟩

/-! ### The limits of the corners -/

section Limit

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] {P : Set K}
  {j : IdealRealization side → K}

/-- The limit, in a compactification of the glued space by finitely many points, of the points
of the triangle `q.1` near its missing vertex `q.2`. -/
def cornerLimit (hP : P.Finite) (hj : IsOpenEmbedding j) (hr : range j = Pᶜ) (q : F × Fin 3) :
    K :=
  (exists_tendsto_mk_of_isOpenEmbedding hP hj hr q.1 q.2).choose

/-- The limit of a corner is one of the added points. -/
theorem cornerLimit_mem (hP : P.Finite) (hj : IsOpenEmbedding j) (hr : range j = Pᶜ)
    (q : F × Fin 3) : cornerLimit hP hj hr q ∈ P :=
  (exists_tendsto_mk_of_isOpenEmbedding hP hj hr q.1 q.2).choose_spec.1

/-- The points of a triangle near a missing vertex converge to the limit of that corner. -/
theorem tendsto_cornerLimit (hP : P.Finite) (hj : IsOpenEmbedding j) (hr : range j = Pᶜ)
    (q : F × Fin 3) :
    Tendsto (fun x => j (mk side q.1 x))
      (comap (fun x : idealTriangle => (x : Fin 3 → ℝ) q.2) (𝓝 1))
      (𝓝 (cornerLimit hP hj hr q)) :=
  (exists_tendsto_mk_of_isOpenEmbedding hP hj hr q.1 q.2).choose_spec.2

/-- Every neighbourhood of the limit of a corner contains the points of the triangle whose
coordinate at that corner is close enough to `1`. -/
theorem exists_pos_forall_mem_of_mem_nhds (hP : P.Finite) (hj : IsOpenEmbedding j)
    (hr : range j = Pᶜ) (q : F × Fin 3) {W : Set K} (hW : W ∈ 𝓝 (cornerLimit hP hj hr q)) :
    ∃ ε > 0, ∀ x : idealTriangle, 1 - ε < (x : Fin 3 → ℝ) q.2 → j (mk side q.1 x) ∈ W :=
  ((hasBasis_comap_apply_idealTriangle q.2).tendsto_left_iff.1
    (tendsto_cornerLimit hP hj hr q)) W hW

/-- The points of the side `k` of the triangle `f` at the parameters `1 / (2 (n + 1))` converge
to the limit of the corner `(f, k)`, at which the side starts. -/
theorem tendsto_sideAt_cornerLimit (hP : P.Finite) (hj : IsOpenEmbedding j) (hr : range j = Pᶜ)
    (f : F) (k : Fin 3) (a : ℕ → idealTriangle)
    (ha : ∀ n, (a n : Fin 3 → ℝ) k = 1 - 1 / ((n : ℝ) + 1) / 2) :
    Tendsto (fun n => j (mk side f (a n))) atTop (𝓝 (cornerLimit hP hj hr (f, k))) := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hval : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1) / 2) atTop (𝓝 1) := by
    have h1 := (h0.div_const 2).const_sub 1
    simpa using h1
  exact (tendsto_cornerLimit hP hj hr (f, k)).comp
    (tendsto_comap_iff.2 (hval.congr fun n => (ha n).symm))

/-- The parameter `1 / (2 (n + 1))` lies strictly between `0` and `1`. -/
theorem one_div_add_one_div_two_mem (n : ℕ) :
    0 < 1 / ((n : ℝ) + 1) / 2 ∧ 1 / ((n : ℝ) + 1) / 2 < 1 := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one h1]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact ⟨by positivity, by linarith⟩

/-- Two glued sides have the same ends in a compactification: the start of one side and the end
of the other have the same limit, because the two triangles share the points of the side. -/
theorem cornerLimit_eq_of_side_eq (hP : P.Finite) (hj : IsOpenEmbedding j) (hr : range j = Pᶜ)
    {f g : F} {k l : Fin 3} (hne : (f, k) ≠ (g, l)) (hside : side f k = side g l) :
    cornerLimit hP hj hr (f, k) = cornerLimit hP hj hr (g, l + 1) := by
  have ht := one_div_add_one_div_two_mem
  let a : ℕ → idealTriangle := fun n =>
    ⟨sideAt k (1 / ((n : ℝ) + 1) / 2), sideAt_mem k (ht n).1 (ht n).2⟩
  let b : ℕ → idealTriangle := fun n =>
    ⟨sideAt l (1 - 1 / ((n : ℝ) + 1) / 2),
      sideAt_mem l (by linarith [(ht n).2]) (by linarith [(ht n).1])⟩
  have ha := tendsto_sideAt_cornerLimit hP hj hr f k a fun n => sideAt_self k _
  have hb := tendsto_sideAt_cornerLimit hP hj hr g (l + 1) b fun n => sideAt_add_one l _
  have hab : ∀ n, mk side f (a n) = mk side g (b n) := fun n =>
    mk_eq_mk_of_glued ⟨k, l, hne, hside, sideAt_add_two k _, sideAt_add_two l _, by
      change sideAt l (1 - 1 / ((n : ℝ) + 1) / 2) l = sideAt k (1 / ((n : ℝ) + 1) / 2) (k + 1)
      rw [sideAt_self, sideAt_add_one]
      ring, by
      change sideAt l (1 - 1 / ((n : ℝ) + 1) / 2) (l + 1) = sideAt k (1 / ((n : ℝ) + 1) / 2) k
      rw [sideAt_self, sideAt_add_one]⟩
  exact tendsto_nhds_unique ha (hb.congr fun n => congrArg j (hab n).symm)

/-- Corners identified by the gluing have the same limit. -/
theorem cornerLimit_eq_of_cornerGlued (hP : P.Finite) (hj : IsOpenEmbedding j)
    (hr : range j = Pᶜ) {q q' : F × Fin 3} (h : CornerGlued side q q') :
    cornerLimit hP hj hr q = cornerLimit hP hj hr q' := by
  obtain ⟨f, k⟩ := q
  obtain ⟨g, m⟩ := q'
  have key := cornerLimit_eq_of_side_eq hP hj hr h.1 h.2
  rwa [add_two_add_one] at key

/-- Two corners which are the same ideal vertex have the same limit. -/
theorem cornerLimit_eq_of_quot_eq (hP : P.Finite) (hj : IsOpenEmbedding j) (hr : range j = Pᶜ)
    {q q' : F × Fin 3} (h : Quot.mk (CornerGlued side) q = Quot.mk (CornerGlued side) q') :
    cornerLimit hP hj hr q = cornerLimit hP hj hr q' := by
  have h' := Quot.eqvGen_exact h
  induction h' with
  | rel x y hxy => exact cornerLimit_eq_of_cornerGlued hP hj hr hxy
  | refl x => rfl
  | symm x y _ ih => exact (ih (Quot.eqvGen_sound ‹_›)).symm
  | trans x y z hxy hyz ih1 ih2 =>
    exact (ih1 (Quot.eqvGen_sound hxy)).trans (ih2 (Quot.eqvGen_sound hyz))

/-- **Every added point is the limit of a corner.**  The points of the triangles away from the
corners form a compact set, which is closed in the compactification and misses the added
points; so the points of the glued space near an added point are near corners. -/
theorem exists_cornerLimit_eq [Finite F] (hP : P.Finite) (hj : IsOpenEmbedding j)
    (hr : range j = Pᶜ) (hd : Dense (range j)) {p : K} (hp : p ∈ P) :
    ∃ q : F × Fin 3, cornerLimit hP hj hr q = p := by
  by_contra hne
  push Not at hne
  -- a neighbourhood of `p` that the points near each corner avoid
  have hsep : ∀ q : F × Fin 3, ∃ ε > 0, ∃ W ∈ 𝓝 p, ∀ x : idealTriangle,
      1 - ε < (x : Fin 3 → ℝ) q.2 → j (mk side q.1 x) ∉ W := by
    intro q
    obtain ⟨u, v, hu, hv, hcu, hpv, huv⟩ := t2_separation (hne q)
    obtain ⟨ε, hε, hεu⟩ := exists_pos_forall_mem_of_mem_nhds hP hj hr q (hu.mem_nhds hcu)
    exact ⟨ε, hε, v, hv.mem_nhds hpv, fun x hx hxv => disjoint_left.1 huv (hεu x hx) hxv⟩
  choose ε hε W hW hεW using hsep
  -- the rest of the triangles is compact
  have hcomp : ∀ f : F, IsCompact
      {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - ε (f, i)} := by
    intro f
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, ∀ i, δ ≤ ε (f, i) :=
      ⟨min (min (ε (f, 0)) (ε (f, 1))) (ε (f, 2)), lt_min (lt_min (hε _) (hε _)) (hε _),
        fun i => by
          fin_cases i
          · exact (min_le_left _ _).trans (min_le_left _ _)
          · exact (min_le_left _ _).trans (min_le_right _ _)
          · exact min_le_right _ _⟩
    refine (isCompact_truncated hδ).of_isClosed_subset ?_ fun x hx i => ?_
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i =>
        isClosed_le ((continuous_apply i).comp continuous_subtype_val) continuous_const
    · exact (hx i).trans (by linarith [hδε i])
  have hC : IsCompact (⋃ f : F, (fun x => j (mk side f x)) ''
      {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - ε (f, i)}) :=
    isCompact_iUnion fun f => (hcomp f).image (hj.continuous.comp (continuous_mk side f))
  have hpC : p ∉ ⋃ f : F, (fun x => j (mk side f x)) ''
      {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - ε (f, i)} := by
    intro h
    obtain ⟨f, x, -, hx⟩ := mem_iUnion.1 h
    have hmem : p ∈ range j := ⟨_, hx⟩
    rw [hr] at hmem
    exact hmem hp
  have hnhds : (⋂ q, W q) ∩ (⋃ f : F, (fun x => j (mk side f x)) ''
      {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - ε (f, i)})ᶜ ∈ 𝓝 p :=
    inter_mem (iInter_mem.2 hW) (hC.isClosed.isOpen_compl.mem_nhds hpC)
  obtain ⟨_, ⟨z, rfl⟩, hzW, hzC⟩ := hd.inter_nhds_nonempty hnhds
  obtain ⟨f, x, rfl⟩ := exists_rep z
  have hx : ¬ ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - ε (f, i) := fun hx =>
    hzC (mem_iUnion.2 ⟨f, x, hx, rfl⟩)
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  exact hεW (f, i) x hi (mem_iInter.1 hzW (f, i))

end Limit

/-! ### Corners with the same limit -/

section Surface

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [ChartedSpace (EuclideanHalfSpace 2) K] {P : Set K} {j : IdealRealization side → K}

/-- **Corners with the same limit are the same ideal vertex.**  Let the glued space of finitely
many ideal triangles be an open subset of a compact Hausdorff surface, with finite complement.
If the points near two corners of the triangles converge to the same point `p`, the two corners
are identified by the gluing: a small neighbourhood of `p` without `p` is connected and consists
of points near ideal vertices, and the points near different ideal vertices form disjoint open
sets. -/
theorem quot_eq_of_cornerLimit_eq [Finite F] (hs : SideLeTwo side) (hP : P.Finite)
    (hj : IsOpenEmbedding j) (hr : range j = Pᶜ) {q q' : F × Fin 3}
    (h : cornerLimit hP hj hr q = cornerLimit hP hj hr q') :
    Quot.mk (CornerGlued side) q = Quot.mk (CornerGlued side) q' := by
  set p := cornerLimit hP hj hr q with hp
  have hpP : p ∈ P := cornerLimit_mem hP hj hr q
  -- the compact part of the glued space, closed in the compactification
  set C : Set (IdealRealization side) :=
    ⋃ f : F, mk side f '' {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - 1 / 2} with hC
  have hCc : IsClosed (j '' C) := (isCompact_iUnion_image_le_half.image hj.continuous).isClosed
  have hpC : p ∉ j '' C := by
    rintro ⟨z, -, hz⟩
    have hmem : p ∈ range j := ⟨z, hz⟩
    rw [hr] at hmem
    exact hmem hpP
  have hO : (j '' C)ᶜ ∩ (P \ {p})ᶜ ∈ 𝓝 p :=
    inter_mem (hCc.isOpen_compl.mem_nhds hpC)
      ((hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  obtain ⟨D, hDo, hpD, hDO, hDconn⟩ := exists_isOpen_diff_singleton_isPreconnected p hO
  -- the punctured neighbourhood consists of points near ideal vertices
  have hcover : ∀ y ∈ D \ {p}, ∃ v, y ∈ j '' vertexNhd side v := by
    rintro y ⟨hyD, hyp⟩
    have hyP : y ∉ P := fun hy => (hDO hyD).2 ⟨hy, hyp⟩
    have hyr : y ∈ range j := by
      rw [hr]
      exact hyP
    obtain ⟨z, rfl⟩ := hyr
    rcases exists_mem_vertexNhd_or_mem z with ⟨v, hv⟩ | hz
    · exact ⟨v, z, hv, rfl⟩
    · exact absurd ⟨z, hz, rfl⟩ (hDO hyD).1
  -- the points near each of the two corners come into the punctured neighbourhood
  have hmeet : ∀ q₀ : F × Fin 3, cornerLimit hP hj hr q₀ = p →
      ((D \ {p}) ∩ j '' vertexNhd side (Quot.mk _ q₀)).Nonempty := by
    intro q₀ hq₀
    obtain ⟨ε, hε, hεD⟩ := exists_pos_forall_mem_of_mem_nhds hP hj hr q₀
      (hq₀ ▸ hDo.mem_nhds hpD)
    have ht0 : (0 : ℝ) < max (1 - ε / 2) (3 / 4) := lt_max_of_lt_right (by norm_num)
    have ht1 : max (1 - ε / 2) (3 / 4) < 1 := max_lt (by linarith) (by norm_num)
    set x := nearVertex q₀.2 (max (1 - ε / 2) (3 / 4)) ht0 ht1 with hx
    have hxv : (x : Fin 3 → ℝ) q₀.2 = max (1 - ε / 2) (3 / 4) := nearVertex_apply_self _ _ _ _
    have hx1 : 1 - ε < (x : Fin 3 → ℝ) q₀.2 := by
      rw [hxv]
      exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hx2 : 1 / 2 < (x : Fin 3 → ℝ) q₀.2 := by
      rw [hxv]
      exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    refine ⟨j (mk side q₀.1 x), ⟨hεD x hx1, fun hjp => ?_⟩,
      mk side q₀.1 x, ⟨q₀.1, q₀.2, x, rfl, hx2, rfl⟩, rfl⟩
    have hmem : p ∈ range j := ⟨_, hjp⟩
    rw [hr] at hmem
    exact hmem hpP
  by_contra hne
  -- the two open sets that would disconnect the punctured neighbourhood
  set u : Set K := j '' vertexNhd side (Quot.mk _ q) with hu
  set v : Set K := ⋃ w ∈ {w : Quot (CornerGlued side) | w ≠ Quot.mk _ q},
    j '' vertexNhd side w with hv
  have huo : IsOpen u := hj.isOpenMap _ (isOpen_vertexNhd hs _)
  have hvo : IsOpen v := isOpen_biUnion fun w _ => hj.isOpenMap _ (isOpen_vertexNhd hs w)
  have huv : D \ {p} ⊆ u ∪ v := by
    intro y hy
    obtain ⟨w, hw⟩ := hcover y hy
    by_cases hwq : w = Quot.mk _ q
    · subst hwq
      exact Or.inl hw
    · exact Or.inr (mem_biUnion hwq hw)
  have hnu : ((D \ {p}) ∩ u).Nonempty := hmeet q rfl
  have hnv : ((D \ {p}) ∩ v).Nonempty := by
    obtain ⟨y, hyD, hy⟩ := hmeet q' h.symm
    exact ⟨y, hyD, mem_biUnion (fun h' : Quot.mk _ q' = Quot.mk (CornerGlued side) q =>
      hne h'.symm) hy⟩
  obtain ⟨y, -, ⟨z, hz, rfl⟩, hyv⟩ := hDconn u v huo hvo huv hnu hnv
  obtain ⟨w, hw, z', hz', hzz'⟩ := mem_iUnion₂.1 hyv
  obtain rfl : z' = z := hj.injective hzz'
  exact hw (eq_of_mem_vertexNhd hs hz' hz)

/-- **The added points are the ideal vertices.**  A compactification of the glued space of
finitely many ideal triangles to a compact Hausdorff surface by finitely many points adds as
many points as the triangles have vertices after the gluing. -/
theorem ncard_eq_card_quot_cornerGlued [Finite F] (hs : SideLeTwo side) (hP : P.Finite)
    (hj : IsOpenEmbedding j) (hr : range j = Pᶜ) :
    P.ncard = Nat.card (Quot (CornerGlued side)) := by
  have hd : Dense (range j) := hr ▸ dense_compl_of_finite hP
  let c : Quot (CornerGlued side) → P :=
    Quot.lift (fun q => (⟨cornerLimit hP hj hr q, cornerLimit_mem hP hj hr q⟩ : P))
      fun a b hab => Subtype.ext (cornerLimit_eq_of_cornerGlued hP hj hr hab)
  have hc : Bijective c := by
    constructor
    · rintro ⟨a⟩ ⟨b⟩ hab
      exact quot_eq_of_cornerLimit_eq hs hP hj hr (congrArg Subtype.val hab)
    · rintro ⟨p, hp⟩
      obtain ⟨q, hq⟩ := exists_cornerLimit_eq hP hj hr hd hp
      exact ⟨Quot.mk _ q, Subtype.ext hq⟩
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective c hc)).symm

end Surface

end IdealRealization

end Surface
