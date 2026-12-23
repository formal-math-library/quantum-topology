import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.CrossingCover
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Cusps of the crossing coverings of an ideal triangulation

A cusp of a crossing covering is a class of sheets over corners, two sheets being identified when
they are joined across an edge near one of its ends. Every marked point has a neighbourhood such
that each point of the covering over it has a cusp, and the cusp is locally constant there.
-/

noncomputable section

open scoped Topology
open Set Filter

namespace Canon

/-- The coordinate at a vertex is one at this vertex and zero at the others. -/
lemma stdTriangleCoord_vertex (j n : Fin 3) :
    stdTriangleCoord j (stdTriangleVertex n) = if j = n then 1 else 0 := by
  have := stdTriangleCoord_sidePath j n 0
  simp [sidePath] at this
  simpa using this

/-- A point of the triangle has one coordinate at most above one half. -/
lemma eq_of_half_lt_stdTriangleCoord {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangle)
    {m n : Fin 3} (hm : 1 / 2 < stdTriangleCoord m z) (hn : 1 / 2 < stdTriangleCoord n z) :
    m = n := by
  obtain ⟨a, b, c⟩ := hz
  fin_cases m <;> fin_cases n <;> simp [stdTriangleCoord] at * <;> linarith

/-- A point of a closed sector with a coordinate above one half is near an end of the side. -/
lemma eq_or_eq_of_mem_closedSector {z : EuclideanSpace ℝ (Fin 2)} {n k : Fin 3}
    (hz : z ∈ stdTriangleClosedSector k) (hn : 1 / 2 < stdTriangleCoord n z) :
    n = k ∨ n = k + 1 := by
  obtain ⟨⟨a, b, c⟩, d, e⟩ := hz
  fin_cases k <;> fin_cases n <;> simp [Fin.add_def, stdTriangleCoord] at * <;> linarith

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- A parameter of the edge along a side of a face. -/
def sideParam (f : Fin T.numFaces) (k : Fin 3) : ℝ → ℝ := (T.exists_side_parameter f k).choose

/-- The parameter of the edge at the end `n` of the side `k` of a face. -/
def sideEnd (f : Fin T.numFaces) (k n : Fin 3) : ℝ :=
  T.sideParam f k (if n = k then 0 else 1)

/-- The parameter along a side is continuous. -/
lemma continuousOn_sideParam (f : Fin T.numFaces) (k : Fin 3) :
    ContinuousOn (T.sideParam f k) (Icc 0 1) := (T.exists_side_parameter f k).choose_spec.1

/-- The edge in the parameter along a side is the side of the face. -/
lemma edge_sideParam (f : Fin T.numFaces) (k : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    T.edge (T.side f k) (T.sideParam f k s) = T.face f (sidePath k s) :=
  (T.exists_side_parameter f k).choose_spec.2.2.2.2 s hs

/-- The end of a side is an end of the edge. -/
lemma sideEnd_eq_zero_or_one (f : Fin T.numFaces) (k n : Fin 3) :
    T.sideEnd f k n = 0 ∨ T.sideEnd f k n = 1 := by
  unfold sideEnd
  split_ifs
  exacts [(T.exists_side_parameter f k).choose_spec.2.2.1,
    (T.exists_side_parameter f k).choose_spec.2.2.2.1]

/-- A depth `δ` of the corners is small when it is less than one third and moves the parameters
along all sides by less than one half. -/
def IsSmallDepth (δ : ℝ) : Prop :=
  0 < δ ∧ δ < 1 / 3 ∧ ∀ f k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ δ →
    |T.sideParam f k s - T.sideParam f k t| < 1 / 2

/-- There is a small depth. -/
lemma exists_isSmallDepth : ∃ δ, T.IsSmallDepth δ := by
  have h : ∀ p : Fin T.numFaces × Fin 3, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ δ →
        |T.sideParam p.1 p.2 s - T.sideParam p.1 p.2 t| < 1 / 2 := fun p => by
    obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (T.continuousOn_sideParam p.1 p.2))
      (1 / 2) (by norm_num)
    filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ s hs t ht hst
    exact hd' s hs t ht (hst.trans_lt hδ.2)
  have h' : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo (0 : ℝ) (1 / 3) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨δ, hδ, hδ'⟩ := ((eventually_all.2 h).and h').exists
  exact ⟨δ, hδ'.1, hδ'.2, fun f k => hδ (f, k)⟩

variable {T}

/-- On a side near a corner the parameter is near the end of the edge there. -/
lemma abs_sideParam_sub_sideEnd_lt {δ : ℝ} (hδ : T.IsSmallDepth δ) {f : Fin T.numFaces}
    {k n : Fin 3} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hn : 1 - δ ≤ stdTriangleCoord n (sidePath k s)) :
    (n = k ∨ n = k + 1) ∧ |T.sideParam f k s - T.sideEnd f k n| < 1 / 2 := by
  have hne : ∀ j : Fin 3, j + 1 ≠ j := by decide
  obtain ⟨h₀, h₁, h₂⟩ := hδ
  rw [stdTriangleCoord_sidePath] at hn
  unfold sideEnd
  split_ifs at hn with a b
  · subst a
    rw [if_pos rfl]
    exact ⟨.inl rfl, h₂ f n s hs 0 (left_mem_Icc.2 zero_le_one)
      (by rw [sub_zero, abs_of_nonneg hs.1]; linarith)⟩
  · subst b
    rw [if_neg (hne k)]
    exact ⟨.inr rfl, h₂ f k s hs 1 (right_mem_Icc.2 zero_le_one)
      (by rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]; linarith)⟩
  · linarith

variable (T)

/-- The neighbourhood of a marked point at depth `δ`: the points, other than the other marked
points, all of whose preimages in the faces have a coordinate above `1 - δ` at a vertex sent to
the marked point. -/
def cuspNhd (δ : ℝ) (v : S.carrier) : Set S.carrier :=
  (((S.marked : Set S.carrier) \ {v}) ∪ ⋃ f, T.face f '' {z | z ∈ stdTriangle ∧
    ∀ n, T.face f (stdTriangleVertex n) = v → stdTriangleCoord n z ≤ 1 - δ})ᶜ

/-- The neighbourhood of a marked point is open. -/
lemma isOpen_cuspNhd (δ : ℝ) (v : S.carrier) : IsOpen (T.cuspNhd δ v) := by
  refine (IsClosed.union ((S.marked.finite_toSet.subset sdiff_subset).isClosed)
    (isClosed_iUnion_of_finite fun f => ?_)).isOpen_compl
  refine (IsCompact.image_of_continuousOn ?_
    ((T.face_continuousOn f).mono fun z hz => hz.1)).isClosed
  refine isCompact_stdTriangle.inter_right ?_
  show IsClosed {z | ∀ n, T.face f (stdTriangleVertex n) = v → stdTriangleCoord n z ≤ 1 - δ}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_le (continuous_stdTriangleCoord n) continuous_const

/-- A marked point lies in its neighbourhood. -/
lemma mem_cuspNhd {δ : ℝ} (hδ : 0 < δ) {v : S.carrier} (hv : v ∈ S.marked) :
    v ∈ T.cuspNhd δ v := by
  rintro (h | h)
  · exact h.2 rfl
  obtain ⟨f, z, ⟨hz, hle⟩, e⟩ := mem_iUnion.1 h
  rcases mem_stdTriangle_cases hz with hi | ⟨k, hk⟩ | ⟨n, rfl⟩
  · exact T.notMem_marked f z hi (e ▸ hv)
  · obtain ⟨t, ht, e'⟩ := (T.face_side f k).mapsTo hk
    exact (T.edge _).notMem_marked t ht (e'.trans e ▸ hv)
  · have := hle n e
    rw [stdTriangleCoord_vertex, if_pos rfl] at this
    linarith

variable {T}

/-- Every preimage of a point of the neighbourhood is near a corner at the marked point. -/
lemma exists_corner_of_mem_cuspNhd {δ : ℝ} {v : S.carrier} {f : Fin T.numFaces}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangle) (hx : T.face f z ∈ T.cuspNhd δ v) :
    ∃ n, T.face f (stdTriangleVertex n) = v ∧ 1 - δ < stdTriangleCoord n z := by
  by_contra h
  push Not at h
  exact hx (.inr (mem_iUnion.2 ⟨f, z, ⟨hz, h⟩, rfl⟩))

variable (T) {A : Type*} (w : Fin T.numFaces → Fin 3 → Equiv.Perm A)

/-- Two sheets over corners are joined across an edge at one of its ends: sides of the corners lie
on the same edge, the corners at the same end of it, and the two sheets are the same in its
star. -/
def CuspRel (p q : (Fin T.numFaces × Fin 3) × A) : Prop :=
  ∃ k l, (p.1.2 = k ∨ p.1.2 = k + 1) ∧ (q.1.2 = l ∨ q.1.2 = l + 1) ∧
    T.side p.1.1 k = T.side q.1.1 l ∧
    T.sideEnd p.1.1 k p.1.2 = T.sideEnd q.1.1 l q.1.2 ∧ w p.1.1 k p.2 = w q.1.1 l q.2

/-- The cusps of a crossing covering. -/
abbrev Cusp : Type _ := Quot (T.CuspRel w)

/-- The cusp of a sheet over a corner. -/
def cuspMk (f : Fin T.numFaces) (n : Fin 3) (a : A) : T.Cusp w := Quot.mk _ ((f, n), a)

variable [TopologicalSpace A] [DiscreteTopology A]

/-- The point `e` of the covering is in the corner `p` at depth `δ`: it lies over a point of the
face near the vertex, on the sheet of `p` read in the face or, on a side, in the star of its
edge. -/
def InCorner (δ : ℝ) (e : T.CrossingSpace w) (p : (Fin T.numFaces × Fin 3) × A) : Prop :=
  ∃ z, T.face p.1.1 z = (T.crossingProj w e).1 ∧ 1 - δ < stdTriangleCoord p.1.2 z ∧
    ((z ∈ stdTriangleInterior ∧ T.sheet w (.inl p.1.1) e = p.2) ∨
      ∃ k, z ∈ stdTriangleSide k ∧ T.sheet w (.inr (T.side p.1.1 k)) e = w p.1.1 k p.2)

open Classical in
/-- The cusp of a point of the covering near a marked point; over other points it is the cusp of
an arbitrary sheet. -/
def cuspAt (δ : ℝ) [Nonempty ((Fin T.numFaces × Fin 3) × A)] (e : T.CrossingSpace w) : T.Cusp w :=
  if h : ∃ p, T.InCorner w δ e p then Quot.mk _ h.choose else Quot.mk _ (Classical.arbitrary _)

variable {T w} {δ : ℝ} {v : S.carrier}

/-- A point of the covering over the neighbourhood of a marked point is in some corner. -/
lemma exists_inCorner {e : T.CrossingSpace w} (he : (T.crossingProj w e).1 ∈ T.cuspNhd δ v) :
    ∃ p, T.InCorner w δ e p := by
  obtain ⟨f, z, hz, hx⟩ :=
    (T.mem_marked_or_exists_face (T.crossingProj w e).1).resolve_left (T.crossingProj w e).2
  obtain ⟨n, -, hn⟩ := exists_corner_of_mem_cuspNhd hz (hx ▸ he)
  rcases mem_stdTriangle_cases hz with hi | ⟨k, hk⟩ | ⟨j, rfl⟩
  · exact ⟨((f, n), T.sheet w (.inl f) e), z, hx, hn, .inl ⟨hi, rfl⟩⟩
  · exact ⟨((f, n), (w f k)⁻¹ (T.sheet w (.inr (T.side f k)) e)), z, hx, hn,
      .inr ⟨k, hk, by simp⟩⟩
  · exact ((T.crossingProj w e).2 (hx ▸ T.face_vertex_mem_marked f j)).elim

/-- All corners containing a point have the same cusp. -/
lemma cuspMk_eq_of_inCorner (hδ : T.IsSmallDepth δ) {e : T.CrossingSpace w}
    {p q : (Fin T.numFaces × Fin 3) × A} (hp : T.InCorner w δ e p) (hq : T.InCorner w δ e q) :
    (Quot.mk _ p : T.Cusp w) = Quot.mk _ q := by
  obtain ⟨⟨f, n⟩, a⟩ := p
  obtain ⟨⟨g, m⟩, b⟩ := q
  obtain ⟨z, hz, hn, hzs⟩ := hp
  obtain ⟨y, hy, hm, hys⟩ := hq
  obtain ⟨hδ₀, hδ₁, -⟩ := id hδ
  dsimp only at hz hn hzs hy hm hys
  rcases hzs with ⟨hi, rfl⟩ | ⟨k, hk, ha⟩ <;> rcases hys with ⟨hi', rfl⟩ | ⟨l, hl, hb⟩
  · obtain ⟨rfl, rfl⟩ := T.eq_of_face_eq_interior (stdTriangleInterior_subset hi) hi'
      (hz.trans hy.symm)
    obtain rfl := eq_of_half_lt_stdTriangleCoord (stdTriangleInterior_subset hi)
      (show 1 / 2 < stdTriangleCoord n z by linarith)
      (show 1 / 2 < stdTriangleCoord m z by linarith)
    rfl
  · exact (disjoint_left.1 (T.edge_face_disjoint _ f) ((T.face_side g l).mapsTo hl)
      ⟨z, hi, hz.trans hy.symm⟩).elim
  · exact (disjoint_left.1 (T.edge_face_disjoint _ g) ((T.face_side f k).mapsTo hk)
      ⟨y, hi', hy.trans hz.symm⟩).elim
  · have hne : T.side f k = T.side g l := by_contra fun h =>
      disjoint_left.1 (T.edge_disjoint h) ((T.face_side f k).mapsTo hk)
        ((hz.trans hy.symm) ▸ (T.face_side g l).mapsTo hl)
    rw [← sidePath_image] at hk hl
    obtain ⟨s, hs, rfl⟩ := hk
    obtain ⟨t, ht, rfl⟩ := hl
    obtain ⟨hnk, h₁⟩ := abs_sideParam_sub_sideEnd_lt hδ (f := f) (Ioo_subset_Icc_self hs) hn.le
    obtain ⟨hml, h₂⟩ := abs_sideParam_sub_sideEnd_lt hδ (f := g) (Ioo_subset_Icc_self ht) hm.le
    have hpar : ∀ (c : Fin T.numFaces) (j : Fin 3) (r : ℝ), r ∈ Ioo (0 : ℝ) 1 →
        T.sideParam c j r ∈ Ioo (0 : ℝ) 1 := fun c j r hr => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc
        ((T.exists_side_parameter c j).choose_spec.2.1 (Ioo_subset_Icc_self hr)) with e₀ | e₀ | h
      · obtain ⟨u, hu, hu'⟩ := (T.face_side c j).mapsTo (sidePath_image j ▸ mem_image_of_mem _ hr)
        refine ((T.edge (T.side c j)).notMem_marked u hu ?_).elim
        rw [show T.edge (T.side c j) u = T.face c (sidePath j r) from hu',
          ← T.edge_sideParam c j (Ioo_subset_Icc_self hr),
          show T.sideParam c j r = 0 from e₀]
        exact (T.edge _).zero_mem
      · obtain ⟨u, hu, hu'⟩ := (T.face_side c j).mapsTo (sidePath_image j ▸ mem_image_of_mem _ hr)
        refine ((T.edge (T.side c j)).notMem_marked u hu ?_).elim
        rw [show T.edge (T.side c j) u = T.face c (sidePath j r) from hu',
          ← T.edge_sideParam c j (Ioo_subset_Icc_self hr),
          show T.sideParam c j r = 1 from e₀]
        exact (T.edge _).one_mem
      · exact h
    have hu : T.sideParam f k s = T.sideParam g l t := by
      refine (T.edge (T.side f k)).injOn (hpar f k s hs) (hpar g l t ht) ?_
      rw [T.edge_sideParam f k (Ioo_subset_Icc_self hs), hz, ← hy, hne,
        T.edge_sideParam g l (Ioo_subset_Icc_self ht)]
    refine Quot.sound ⟨k, l, hnk, hml, hne, ?_, ha.symm.trans (hne ▸ hb)⟩
    rw [abs_lt] at h₁ h₂
    rcases T.sideEnd_eq_zero_or_one f k n with a₁ | a₁ <;>
      rcases T.sideEnd_eq_zero_or_one g l m with a₂ | a₂ <;> rw [a₁] at h₁ ⊢ <;>
      rw [a₂] at h₂ ⊢ <;> first | rfl | linarith

/-- The cusp of a point in a corner is the cusp of this corner. -/
lemma cuspAt_eq (hδ : T.IsSmallDepth δ) [Nonempty ((Fin T.numFaces × Fin 3) × A)]
    {e : T.CrossingSpace w} {p : (Fin T.numFaces × Fin 3) × A} (hp : T.InCorner w δ e p) :
    T.cuspAt w δ e = Quot.mk _ p := by
  classical
  rw [cuspAt, dif_pos ⟨p, hp⟩]
  exact cuspMk_eq_of_inCorner hδ (Exists.choose_spec (⟨p, hp⟩ : ∃ p, T.InCorner w δ e p)) hp

/-- The cusp is locally constant over the neighbourhood of a marked point. -/
lemma eventually_cuspAt_eq (hδ : T.IsSmallDepth δ) [Nonempty ((Fin T.numFaces × Fin 3) × A)]
    {e : T.CrossingSpace w} (he : (T.crossingProj w e).1 ∈ T.cuspNhd δ v) :
    ∀ᶠ e' in 𝓝 e, T.cuspAt w δ e' = T.cuspAt w δ e := by
  obtain ⟨hδ₀, hδ₁, -⟩ := id hδ
  set x := T.crossingProj w e with hx
  have hproj : ∀ {U : Set S.carrier}, IsOpen U → x.1 ∈ U →
      ∀ᶠ e' in 𝓝 e, (T.crossingProj w e').1 ∈ U := fun hU hxU =>
    ((continuous_subtype_val.comp (T.isCoveringMap_crossingProj w).continuous).continuousAt
      (x := e)).preimage_mem_nhds (hU.mem_nhds hxU)
  obtain ⟨⟨⟨f, n⟩, a⟩, hp⟩ := exists_inCorner he
  rw [cuspAt_eq hδ hp]
  obtain ⟨z, hz, hn, hzs⟩ := hp
  dsimp only at hz hn hzs
  rcases hzs with ⟨hi, ha⟩ | ⟨k, hk, ha⟩
  · have hmem : x.1 ∈ T.openFace f := ⟨z, hi, hz⟩
    let C := T.face f '' {y | y ∈ stdTriangle ∧ stdTriangleCoord n y ≤ 1 - δ}
    have hC : IsClosed C := ((isCompact_stdTriangle.inter_right
      (isClosed_le (continuous_stdTriangleCoord n) continuous_const)).image_of_continuousOn
        ((T.face_continuousOn f).mono inter_subset_left)).isClosed
    have hxC : x.1 ∉ C := by
      rintro ⟨y, ⟨hy, hle⟩, e₁⟩
      obtain ⟨-, rfl⟩ := T.eq_of_face_eq_interior hy hi (e₁.trans hz.symm)
      exact absurd hle (not_le.2 hn)
    filter_upwards [hproj (T.isOpen_openFace f) hmem, hproj hC.isOpen_compl hxC,
      T.eventually_sheet_eq w (c := .inl f) (e := e) hmem] with e' hf' hC' hs'
    obtain ⟨y, hy, hyx⟩ := hf'
    exact cuspAt_eq hδ ⟨y, hyx, not_le.1 fun hle => hC' ⟨y, ⟨stdTriangleInterior_subset hy, hle⟩,
      hyx⟩, .inl ⟨hy, hs'.trans ha⟩⟩
  · set i := T.side f k
    have hxi : x.1 ∈ (T.edge i).inner := hz ▸ (T.face_side f k).mapsTo hk
    have hmem : x.1 ∈ T.edgeStar i := .inl hxi
    rw [← sidePath_image] at hk
    obtain ⟨s, hs, rfl⟩ := hk
    obtain ⟨hnk, hend⟩ := abs_sideParam_sub_sideEnd_lt hδ (f := f) (Ioo_subset_Icc_self hs) hn.le
    let C := ⋃ (g) (l) (m) (_ : T.side g l = i ∧ T.sideEnd g l m ≠ T.sideEnd f k n),
      T.face g '' {y | y ∈ stdTriangleClosedSector l ∧ 1 - δ ≤ stdTriangleCoord m y}
    have hC : IsClosed C := isClosed_iUnion_of_finite fun g => isClosed_iUnion_of_finite fun l =>
      isClosed_iUnion_of_finite fun m => isClosed_iUnion_of_finite fun _ =>
        (((isCompact_stdTriangleClosedSector l).inter_right
          (isClosed_le continuous_const (continuous_stdTriangleCoord m))).image_of_continuousOn
            ((T.face_continuousOn g).mono fun y hy => hy.1.1)).isClosed
    have hxC : x.1 ∉ C := by
      intro h
      simp only [C, mem_iUnion] at h
      obtain ⟨g, l, m, ⟨hgl, hne⟩, y, ⟨hy, hm⟩, e₁⟩ := h
      obtain ⟨j, hj, -⟩ := T.exists_side_of_face_mem_inner hy.1 (e₁ ▸ hxi)
      obtain rfl := eq_of_mem_side_of_mem_closedSector hj hy
      rw [← sidePath_image] at hj
      obtain ⟨t, ht, rfl⟩ := hj
      obtain ⟨-, hend'⟩ := abs_sideParam_sub_sideEnd_lt hδ (f := g) (Ioo_subset_Icc_self ht) hm
      obtain ⟨u, hu, hu'⟩ := hxi
      have key : ∀ c (j : Fin 3) r, r ∈ Ioo (0 : ℝ) 1 → T.side c j = i →
          T.face c (sidePath j r) = x.1 → T.sideParam c j r = u := fun c j r hr hc hcx => by
        have h₀ := T.edge_sideParam c j (Ioo_subset_Icc_self hr)
        rw [hc, hcx, ← hu'] at h₀
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc
          ((T.exists_side_parameter c j).choose_spec.2.1 (Ioo_subset_Icc_self hr)) with a₀ | a₀ | a₀
        · rw [show T.sideParam c j r = 0 from a₀] at h₀
          exact ((T.edge i).notMem_marked u hu (h₀ ▸ (T.edge i).zero_mem)).elim
        · rw [show T.sideParam c j r = 1 from a₀] at h₀
          exact ((T.edge i).notMem_marked u hu (h₀ ▸ (T.edge i).one_mem)).elim
        · exact (T.edge i).injOn a₀ hu h₀
      rw [key g j t ht hgl e₁] at hend'
      rw [key f k s hs rfl hz] at hend
      rw [abs_lt] at hend hend'
      rcases T.sideEnd_eq_zero_or_one f k n with b₁ | b₁ <;>
        rcases T.sideEnd_eq_zero_or_one g j m with b₂ | b₂ <;> rw [b₁] at hend <;>
        rw [b₂] at hend' <;> first | exact hne (b₂.trans b₁.symm) | linarith
    filter_upwards [hproj (T.isOpen_edgeStar i) hmem, hproj (T.isOpen_cuspNhd δ v) he,
      hproj hC.isOpen_compl hxC, T.eventually_sheet_eq w (c := .inr i) (e := e) hmem]
      with e' hi' hv' hC' hs'
    obtain ⟨⟨⟨g, m⟩, b⟩, hq⟩ := exists_inCorner hv'
    rw [cuspAt_eq hδ hq]
    obtain ⟨y, hy, hm, hys⟩ := hq
    dsimp only at hy hm hys
    obtain ⟨l, hl, hyl, hb⟩ : ∃ l, T.side g l = i ∧ y ∈ stdTriangleClosedSector l ∧
        w g l b = T.sheet w (.inr i) e' := by
      rcases hys with ⟨hyi, hb⟩ | ⟨l, hl, hb⟩
      · obtain ⟨l, hl, hxl⟩ := T.exists_sector_of_mem_edgeStar hi' ⟨y, hyi, hy⟩
        obtain ⟨y', hy', e₁⟩ := id hxl
        obtain ⟨-, rfl⟩ := T.eq_of_face_eq_interior (stdTriangleInterior_subset hy'.1) hyi
          (e₁.trans hy.symm)
        refine ⟨l, hl, stdTriangleSector_subset_closedSector l hy', ?_⟩
        rw [← hl, T.sheet_edgeStar w hxl, hb]
      · have hl' : T.side g l = i := by_contra fun hne => by
          have hin : T.face g y ∈ (T.edge (T.side g l)).inner := (T.face_side g l).mapsTo hl
          simp only [edgeStar, mem_union, mem_iUnion] at hi'
          rcases hi' with h' | ⟨⟨c, j⟩, -, y', hy', e₁⟩
          · exact disjoint_left.1 (T.edge_disjoint hne) hin (hy ▸ h')
          · exact disjoint_left.1 (T.edge_face_disjoint _ c) hin ⟨y', hy'.1, e₁.trans hy.symm⟩
        obtain ⟨j, hj⟩ := exists_mem_stdTriangleClosedSector (stdTriangleSide_subset l hl)
        obtain rfl := eq_of_mem_side_of_mem_closedSector hl hj
        exact ⟨l, hl', hj, hl' ▸ hb.symm⟩
    refine Quot.sound ⟨l, k, eq_or_eq_of_mem_closedSector hyl (show 1 / 2 < _ by linarith), hnk,
      hl, by_contra fun hne => hC' ?_, hb.trans (hs'.trans ha)⟩
    simp only [C, mem_iUnion]
    exact ⟨g, l, m, ⟨hl, hne⟩, y, ⟨hyl, hm.le⟩, hy⟩

/-- The cusp is constant along a connected piece of a lift near a marked point. -/
lemma cuspAt_eq_of_isPreconnected (hδ : T.IsSmallDepth δ)
    [Nonempty ((Fin T.numFaces × Fin 3) × A)] {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {g : X → T.CrossingSpace w} (hg : ContinuousOn g s)
    (hv : ∀ x ∈ s, (T.crossingProj w (g x)).1 ∈ T.cuspNhd δ v) {x y : X} (hx : x ∈ s)
    (hy : y ∈ s) : T.cuspAt w δ (g x) = T.cuspAt w δ (g y) := by
  let : TopologicalSpace (T.Cusp w) := ⊥
  have : DiscreteTopology (T.Cusp w) := ⟨rfl⟩
  refine hs.constant (f := fun x => T.cuspAt w δ (g x)) (fun z hz => ?_) hx hy
  refine (Filter.tendsto_congr' ?_).2 tendsto_const_nhds
  exact (hg z hz).eventually (eventually_cuspAt_eq hδ (hv z hz))

end IdealTriangulation

end Canon

end
