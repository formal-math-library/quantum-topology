import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.CubeFaces
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.PushedChains
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CubeBoxes

/-!
# The boundary of a cube of a realisation in singular chains

Up to a boundary and chains of the skeleton below, the boundary of the chain of a cube is the
cubical boundary of the cube: the face where the first time is zero becomes the sum of the cubes
over the boxes of the edge.
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace Canon.LinkHomology.RealizationCohomology

open ElementComplex

variable {n k : ℕ} {F : BurnsideCubeFunctor n} (r : SpatialRefinement F k)

/-- The singular chain of the cubes. -/
def cellChain (q : ℕ) : (CubeIndex F k q →₀ ℤ) →+ singularChains r.Realization q :=
  ofValues fun z => pushChain (cubeMap r z) q (cubeChain q)

theorem cellChain_single {q : ℕ} (z : CubeIndex F k q) :
    cellChain r q (Finsupp.single z 1) = pushChain (cubeMap r z) q (cubeChain q) := by
  rw [cellChain, ofValues_single, one_smul]

/-- The boundary of the fundamental chain, pushed by a map that takes the boundary of the cube
into a set, lies in that set. -/
theorem boundary_pushChain_cubeChain_mem {Y : Type} [TopologicalSpace Y] {q : ℕ}
    (φ : C(Fin q → ℝ, Y)) {A : Set Y} (h : ∀ y i, y i = 0 ∨ y i = 1 → φ y ∈ A) :
    (singularChainComplex Y).d q (q - 1) (pushChain φ q (cubeChain q)) ∈
      chainsWithin A (q - 1) := by
  cases q with
  | zero => simp
  | succ q =>
    show singularBoundary Y q _ ∈ _
    rw [← pushChain_singularBoundary, singularBoundary_cubeChain, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_zsmul, map_sub, ← pushChain_comp, ← pushChain_comp]
    exact zsmul_mem (sub_mem
      (pushChain_mem (φ.comp (facetMap q i 1))
        (fun (y : Fin q → ℝ) => h _ i (.inr (facetMap_apply_same q i 1 y))) _)
      (pushChain_mem (φ.comp (facetMap q i 0))
        (fun (y : Fin q → ℝ) => h _ i (.inl (facetMap_apply_same q i 0 y))) _)) _

variable {m q : ℕ} {v w : CubeVertex n}

/-- A constant on the first `m` coordinates and given values on the last `k`. -/
def extendCoords (_h : m + k = q) (ε : ℝ) (lo : Fin k → ℝ) : Fin q → ℝ :=
  fun i => if (i : ℕ) < m then ε else if hi : (i : ℕ) - m < k then lo ⟨i - m, hi⟩ else ε

theorem extendCoords_time (h : m + k = q) (ε : ℝ) (lo : Fin k → ℝ) {i : Fin q} (hi : (i : ℕ) < m) :
    extendCoords h ε lo i = ε :=
  if_pos hi

theorem extendCoords_sphere (h : m + k = q) (ε : ℝ) (lo : Fin k → ℝ) (j : Fin k) :
    extendCoords h ε lo ⟨m + j, by omega⟩ = lo j := by
  rw [extendCoords, if_neg (by simp), dif_pos (by simp)]
  exact congrArg lo (Fin.ext (by simp))

theorem coord_cases (h : m + k = q) (i : Fin q) :
    (i : ℕ) < m ∨ ∃ j : Fin k, i = ⟨m + j, by omega⟩ :=
  (lt_or_ge (i : ℕ) m).imp id fun hi => ⟨⟨i - m, by omega⟩, Fin.ext (by simp; omega)⟩

theorem extendCoords_bounds (h : m + k = q) (lo hi : Fin k → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (hlt : ∀ j, lo j < hi j) (hhi : ∀ j, hi j ≤ 1) (i : Fin q) :
    0 ≤ extendCoords h 0 lo i ∧ extendCoords h 0 lo i < extendCoords h 1 hi i ∧
      extendCoords h 1 hi i ≤ 1 := by
  rcases coord_cases h i with hi' | ⟨j, rfl⟩
  · simp [extendCoords_time h _ _ hi']
  · rw [extendCoords_sphere, extendCoords_sphere]
    exact ⟨hlo j, hlt j, hhi j⟩

section Drop

variable (hw : CubePlus.vertex w < CubePlus.vertex v) (c : Chain (CubePlus.vertex w) m)
  (x : F.obj v) (hq : m + k = q)

/-- The face of a cube where its first time is zero. -/
def dropMap : C(Fin q → ℝ, r.Realization) :=
  (cubeMap r (CubeIndex.mk (Chain.prepend hw c) x (show m + 1 + k = q + 1 by omega))).comp
    (facetMap q 0 0)

theorem dropMap_apply (y : Fin q → ℝ) : dropMap r hw c x hq y =
    Quot.mk _ (.inl ⟨chainOf c, (timesOf hq y,
      SphereWedge.boxMap F.tgt (edgeBoxes r (CubePlus.vertex_lt_vertex.1 hw))
        (SphereWedge.mk x (sphereOf hq y)))⟩) :=
  cubeMap_facetMap_drop r hw c x hq _ y

theorem mk_cases {q : ℕ} (hq : m + k = q) (t : Fin m → I) (z : SphereWedge k (F.obj w)) :
    (Quot.mk _ (.inl ⟨chainOf c, (t, z)⟩) : r.Realization) =
        SpatialRefinement.Realization.basePoint r ∨
      ∃ (x' : F.obj w) (p : Fin k → I), (Quot.mk _ (.inl ⟨chainOf c, (t, z)⟩) : r.Realization) =
        cubeMap r (CubeIndex.mk c x' hq) (cubeCoords hq t p) := by
  rcases SphereWedge.exists_mk_or_eq_base z with rfl | ⟨x', p, rfl⟩
  · exact .inl (mk_base_eq r (chainOf c) t)
  · exact .inr ⟨x', p, cellPoint_eq_cubeMap r c x' hq t p⟩

theorem dropMap_mem_skeleton (hk : 0 < q + 1) (y : Fin q → ℝ) :
    dropMap r hw c x hq y ∈ skeleton r (q + 1) := by
  rw [dropMap_apply]
  rcases mk_cases r c hq (timesOf hq y) _ with e | ⟨x', p, e⟩ <;> rw [e]
  · exact basePoint_mem_skeleton r hk
  · exact cubeMap_mem_skeleton r _ _

theorem dropMap_mem_skeleton_of_boundary {y : Fin q → ℝ} {i : Fin q} (hi : y i = 0 ∨ y i = 1) :
    dropMap r hw c x hq y ∈ skeleton r q := by
  rw [dropMap_apply]
  have hp : projIcc (0 : ℝ) 1 zero_le_one (y i) = 0 ∨ projIcc (0 : ℝ) 1 zero_le_one (y i) = 1 :=
    hi.imp (fun e => by rw [e]; exact projIcc_left _) fun e => by rw [e]; exact projIcc_right _
  rcases coord_cases hq i with him | ⟨j, rfl⟩
  · rcases mk_cases r c hq (timesOf hq y) _ with e | ⟨x', p, e⟩ <;> rw [e]
    · exact basePoint_mem_skeleton r (Fin.pos i)
    · refine cubeMap_mem_skeleton_of_boundary r _ (i := i) ?_
      rw [cubeCoords, dif_pos him]
      exact hp.imp (fun e => by rw [timesOf, e]; rfl) fun e => by rw [timesOf, e]; rfl
  · rw [SphereWedge.boxMap_mk, SphereWedge.boxMapAux_boundary F.tgt _ (⟨j, hp⟩ :
      ∃ i, sphereOf hq y i = 0 ∨ sphereOf hq y i = 1)]
    exact (mk_base_eq r (chainOf c) _).symm ▸ basePoint_mem_skeleton r (Nat.lt_of_le_of_lt
      (Nat.zero_le _) (Fin.isLt ⟨m + j, by omega⟩))

/-- The affine map onto the box of a label, keeping the times. -/
def labelEmbedding (a : F.hom v w (CubePlus.vertex_lt_vertex.1 hw)) : C(Fin q → ℝ, Fin q → ℝ) :=
  boxEmbedding
    (extendCoords hq 0 ((edgeBoxes r (CubePlus.vertex_lt_vertex.1 hw)).box a).lower)
    (extendCoords hq 1 ((edgeBoxes r (CubePlus.vertex_lt_vertex.1 hw)).box a).upper)

theorem labelEmbedding_time (a : F.hom v w (CubePlus.vertex_lt_vertex.1 hw)) (y : Fin q → ℝ)
    {i : Fin q} (hi : (i : ℕ) < m) : labelEmbedding r hw hq a y i = y i := by
  simp [labelEmbedding, boxEmbedding_apply, extendCoords_time hq _ _ hi]

theorem labelEmbedding_sphere (a : F.hom v w (CubePlus.vertex_lt_vertex.1 hw)) (y : Fin q → ℝ)
    (j : Fin k) : labelEmbedding r hw hq a y ⟨m + j, by omega⟩ =
      ((edgeBoxes r (CubePlus.vertex_lt_vertex.1 hw)).box a).lower j +
      (((edgeBoxes r (CubePlus.vertex_lt_vertex.1 hw)).box a).upper j -
        ((edgeBoxes r (CubePlus.vertex_lt_vertex.1 hw)).box a).lower j) * y ⟨m + j, by omega⟩ := by
  simp only [labelEmbedding, boxEmbedding_apply, extendCoords_sphere]

theorem labelEmbedding_sphere_mem (a : F.hom v w (CubePlus.vertex_lt_vertex.1 hw))
    {y : Fin q → ℝ} (hy : y ∈ Icc (0 : Fin q → ℝ) 1) :
    (fun j : Fin k => labelEmbedding r hw hq a y ⟨m + j, by omega⟩) ∈
      ((edgeBoxes r (CubePlus.vertex_lt_vertex.1 hw)).box a).toSet := fun j => by
  dsimp only
  rw [labelEmbedding_sphere]
  have h := ((edgeBoxes r (CubePlus.vertex_lt_vertex.1 hw)).box a).lower_lt_upper j
  have h0 : (0 : ℝ) ≤ y ⟨m + j, by omega⟩ := hy.1 _
  have h1 : y ⟨m + j, by omega⟩ ≤ 1 := hy.2 _
  constructor <;> nlinarith

theorem dropMap_labelEmbedding {a : F.hom v w (CubePlus.vertex_lt_vertex.1 hw)}
    (ha : F.src a = x) {y : Fin q → ℝ} (hy : y ∈ Icc (0 : Fin q → ℝ) 1) :
    dropMap r hw c x hq (labelEmbedding r hw hq a y) =
      cubeMap r (CubeIndex.mk c (F.tgt a) hq) y := by
  have hbox := labelEmbedding_sphere_mem r hw hq a hy
  have hB := ((edgeBoxes r (CubePlus.vertex_lt_vertex.1 hw)).subset_unit a)
  have hval : (fun j => (sphereOf hq (labelEmbedding r hw hq a y) j : ℝ)) =
      fun j : Fin k => labelEmbedding r hw hq a y ⟨m + j, by omega⟩ := funext fun j => by
    have := hB hbox j
    simp only [Box.unit, Pi.zero_apply, Pi.one_apply] at this
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one this)
  rw [dropMap_apply, SphereWedge.boxMap_mk, SphereWedge.boxMapAux_of_mem F.tgt _ ha (hval ▸ hbox),
    cubeMap_mk, show timesOf hq (labelEmbedding r hw hq a y) = timesOf hq y from funext fun i => by
      rw [timesOf, labelEmbedding_time r hw hq a y (by exact i.isLt)]; rfl, hval]
  refine congrArg (fun p => Quot.mk _ (cellPoint r c (F.tgt a) (timesOf hq y) p))
      (funext fun j => ?_)
  rw [sphereOf]
  refine congrArg (projIcc 0 1 zero_le_one) ?_
  simp only [Box.normalize, labelEmbedding_sphere]
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _
    (sub_ne_zero.2 (((edgeBoxes r (CubePlus.vertex_lt_vertex.1 hw)).box a).lower_lt_upper j).ne')]

theorem eq_of_projIcc_eq {s b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (h : (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) = b) : s = b := by
  rw [coe_projIcc] at h
  rcases le_total 1 s with h1 | h1
  · rw [min_eq_left h1] at h
    norm_num at h
    linarith
  rw [min_eq_right h1] at h
  rcases le_total s 0 with h0 | h0
  · rw [max_eq_left h0] at h
    linarith
  · rwa [max_eq_right h0] at h

theorem cellCenter_inl (z : CubeIndex F k q) :
    cellCenter (X := r.Realization) q (.inl z : RealizationCell F k q) =
      cubeMap r z (cubeCenter q) := by
  show cubeMap r z (toUnitCube q 0) = _
  refine congrArg _ (funext fun i => ?_)
  simp [toUnitCube, cubeCenter]

/-- Only the centres of the boxes of a face are sent to centres of cells. -/
theorem exists_eq_labelEmbedding_center (hk : 0 < k) {y : Fin q → ℝ}
    (a' : Cell r.Realization q) (e : dropMap r hw c x hq y = cellCenter q a') :
    ∃ a : {a : F.hom v w (CubePlus.vertex_lt_vertex.1 hw) // F.src a = x},
      labelEmbedding r hw hq a.1 (cubeCenter q) = y := by
  obtain ⟨z', rfl⟩ : ∃ z', a' = (.inl z' : RealizationCell F k q) := by
    rcases (a' : RealizationCell F k q) with z | hq0
    · exact ⟨z, rfl⟩
    · exact absurd hq0.down (by omega)
  rw [cellCenter_inl, dropMap_apply, SphereWedge.boxMap_mk] at e
  have hc : ∀ i, 0 < cubeCenter q i ∧ cubeCenter q i < 1 := fun i => by norm_num [cubeCenter]
  unfold SphereWedge.boxMapAux at e
  split_ifs at e with hex
  swap
  · exact absurd (((mk_base_eq r (chainOf c) _).symm.trans e).symm) (cubeMap_ne_base r z' hc)
  set a := hex.choose with ha_def
  obtain ⟨has, hap⟩ := hex.choose_spec
  set p' : Fin k → I := fun i => projIcc 0 1 zero_le_one
    (((edgeBoxes r (CubePlus.vertex_lt_vertex.1 hw)).box a).normalize
      (fun i => (sphereOf hq y i : ℝ)) i) with hp'
  rw [show (Quot.mk _ (.inl ⟨chainOf c, (timesOf hq y, SphereWedge.mk (F.tgt a) p')⟩) :
    r.Realization) = _ from cellPoint_eq_cubeMap r c (F.tgt a) hq _ p'] at e
  by_cases hint : ∀ i, 0 < cubeCoords hq (timesOf hq y) p' i ∧ cubeCoords hq (timesOf hq y) p' i < 1
  swap
  · obtain ⟨i, hi⟩ := not_forall.1 hint
    have hm := cubeCoords_mem hq (timesOf hq y) p'
    have hb : cubeCoords hq (timesOf hq y) p' i = 0 ∨ cubeCoords hq (timesOf hq y) p' i = 1 := by
      by_contra h
      rw [not_or] at h
      exact hi ⟨lt_of_le_of_ne (hm.1 i) fun e => h.1 e.symm, lt_of_le_of_ne (hm.2 i) h.2⟩
    exact absurd ((mem_skeleton_iff r).1 (e ▸ cubeMap_mem_skeleton_of_boundary r _ hb))
      (notMem_lowerCells r z' hc)
  have hcoord := eq_of_heq (cubeMap_injective r hint hc e).2.2
  refine ⟨⟨a, has⟩, funext fun i => ?_⟩
  rcases coord_cases hq i with hi | ⟨j, rfl⟩
  · have h2 := congrFun hcoord i
    rw [cubeCoords, dif_pos hi] at h2
    rw [labelEmbedding_time r hw hq a _ hi]
    exact (eq_of_projIcc_eq (by norm_num [cubeCenter]) (by norm_num [cubeCenter]) h2).symm
  · have h2 := congrFun hcoord ⟨m + j, by omega⟩
    rw [cubeCoords, dif_neg (by simp), hp',
      show (⟨(⟨m + (j : ℕ), by omega⟩ : Fin q) - m, by simp⟩ : Fin k) = j from
        Fin.ext (by simp)] at h2
    have h3 := eq_of_projIcc_eq (by norm_num [cubeCenter]) (by norm_num [cubeCenter]) h2
    rw [labelEmbedding_sphere]
    have hlt := ((edgeBoxes r (CubePlus.vertex_lt_vertex.1 hw)).box a).lower_lt_upper j
    simp only [Box.normalize, cubeCenter] at h3 ⊢
    rw [div_eq_iff (sub_ne_zero.2 hlt.ne')] at h3
    have hop := hap j
    have hsub := (edgeBoxes r (CubePlus.vertex_lt_vertex.1 hw)).subset_unit a
    have hl := (hsub (Box.lower_mem _) j).1
    have hu := (hsub (Box.upper_mem _) j).2
    simp only [Box.unit, Pi.zero_apply, Pi.one_apply] at hl hu
    dsimp only at hop
    have h4 : y ⟨m + j, by omega⟩ = (sphereOf hq y j : ℝ) :=
      eq_of_projIcc_eq (hl.trans_lt hop.1) (hop.2.trans_le hu) rfl
    rw [h4]
    linarith

/-- The sum of the cubes over the labels of an edge out of an element. -/
theorem cellChain_dropValue [Fintype {a : F.hom v w (CubePlus.vertex_lt_vertex.1 hw) //
    F.src a = x}] :
    cellChain r q (dropValue x hq hw c) =
      ∑ a : {a : F.hom v w (CubePlus.vertex_lt_vertex.1 hw) // F.src a = x},
        pushChain (cubeMap r (CubeIndex.mk c (F.tgt a.1) hq)) q (cubeChain q) := by
  classical
  have := Fintype.ofFinite (F.obj w)
  show cellChain r q (Finsupp.mapDomain _ _) = _
  rw [Finsupp.mapDomain, map_finsuppSum, Finsupp.sum_fintype _ _ (fun _ => by simp),
    ← Finset.sum_fiberwise Finset.univ (fun a : {a // F.src a = x} => F.tgt a.1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl
      (g := fun _ => pushChain (cubeMap r (CubeIndex.mk c y hq)) q (cubeChain q))
      fun a ha => by rw [(Finset.mem_filter.1 ha).2],
    Finset.sum_const, ← natCast_zsmul, ← Finsupp.smul_single_one, map_zsmul, cellChain_single,
    edgeImage_apply]
  congr 2
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun b => ⟨⟨b.1, b.2.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2.2⟩⟩
      invFun := fun b => ⟨b.1.1, b.1.2, (Finset.mem_filter.1 b.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The face where the first time is zero is the sum of the cubes over the boxes of the edge, up
to a boundary and chains of the skeleton below. -/
theorem exists_dropMap_sub_mem (hk : 0 < k) :
    ∃ b ∈ chainsWithin (skeleton r (q + 1)) (q + 1),
      pushChain (dropMap r hw c x hq) q (cubeChain q) - cellChain r q (dropValue x hq hw c) -
        singularBoundary r.Realization q b ∈ chainsWithin (skeleton r q) q := by
  classical
  have := Fintype.ofFinite {a : F.hom v w (CubePlus.vertex_lt_vertex.1 hw) // F.src a = x}
  let B := edgeBoxes r (CubePlus.vertex_lt_vertex.1 hw)
  have hsub : ∀ a j, 0 ≤ (B.box a).lower j ∧ (B.box a).upper j ≤ 1 := fun a j =>
    ⟨(B.subset_unit a (Box.lower_mem _) j).1, (B.subset_unit a (Box.upper_mem _) j).2⟩
  have hbd := fun (a : {a : F.hom v w (CubePlus.vertex_lt_vertex.1 hw) // F.src a = x}) i =>
    extendCoords_bounds hq (B.box a.1).lower (B.box a.1).upper (fun j => (hsub a.1 j).1)
      (B.box a.1).lower_lt_upper (fun j => (hsub a.1 j).2) i
  have hz := isNullAway_cubeChain_sub_sum
    (l := fun a : {a : F.hom v w (CubePlus.vertex_lt_vertex.1 hw) // F.src a = x} =>
      extendCoords hq 0 (B.box a.1).lower)
    (u := fun a => extendCoords hq 1 (B.box a.1).upper) (fun a i => (hbd a i).1)
    (fun a i => (hbd a i).2.1) (fun a i => (hbd a i).2.2) fun a b hab y hy e => by
      have e' : labelEmbedding r hw hq b.1 y = labelEmbedding r hw hq a.1 (cubeCenter q) := e
      have h1 := labelEmbedding_sphere_mem r hw hq b.1 hy
      have h2 := labelEmbedding_sphere_mem r hw hq a.1 (y := cubeCenter q)
        ⟨fun i => by norm_num [cubeCenter], fun i => by norm_num [cubeCenter]⟩
      rw [e'] at h1
      exact disjoint_left.1 (B.disjoint a.1 b.1 (fun h => hab (Subtype.ext h))
        (a.2.trans b.2.symm)) h2 h1
  have hval : ∀ a : {a : F.hom v w (CubePlus.vertex_lt_vertex.1 hw) // F.src a = x},
      pushChain (dropMap r hw c x hq) q (pushChain (labelEmbedding r hw hq a.1) q (cubeChain q)) =
        pushChain (cubeMap r (CubeIndex.mk c (F.tgt a.1) hq)) q (cubeChain q) := fun a => by
    rw [← pushChain_comp]
    exact pushChain_congr (fun y hy => dropMap_labelEmbedding r hw c x hq a.2 hy)
      (cubeChain_mem_chainsWithin q)
  obtain ⟨b, hb, hmem⟩ := exists_pushChain_sub_boundary_mem (X := r.Realization) (q := q)
    (dropMap r hw c x hq)
    (fun y => dropMap_mem_skeleton r hw c x hq q.succ_pos y) (fun y a' e => by
      obtain ⟨a, ha⟩ := exists_eq_labelEmbedding_center r hw c x hq hk a' e
      exact ⟨a, ha⟩) hz (by
      simp only [map_sub, map_sum]
      refine sub_mem (boundary_pushChain_cubeChain_mem _ fun y i hi =>
        dropMap_mem_skeleton_of_boundary r hw c x hq hi) (sum_mem fun a _ => ?_)
      exact (hval a).symm ▸ boundary_pushChain_cubeChain_mem _ fun y i hi =>
        cubeMap_mem_skeleton_of_boundary r _ hi)
  refine ⟨b, hb, ?_⟩
  rw [cellChain_dropValue]
  rw [map_sub, map_sum] at hmem
  simp only [← hval] at hmem ⊢
  exact hmem

end Drop

/-- The sum over the facets of a cube, when all but the first `m + 1` vanish. -/
theorem sum_facets {M : Type} [AddCommMonoid M] (_h : m + 1 + k = q + 1) (f : Fin (q + 1) → M)
    (hf : ∀ i : Fin (q + 1), m + 1 ≤ (i : ℕ) → f i = 0) :
    ∑ i, f i = ∑ j : Fin (m + 1), f ⟨j, by omega⟩ := by
  rw [show (fun j : Fin (m + 1) => f ⟨j, by omega⟩) = f ∘ Fin.castLE (show m + 1 ≤ q + 1 by omega)
    from rfl]
  refine (Finset.sum_of_injOn (Fin.castLE (show m + 1 ≤ q + 1 by omega))
    (fun a _ b _ e => Fin.castLE_injective _ e) (fun _ _ => by simp) (fun i _ hi => hf i ?_)
    fun _ _ => rfl).symm
  by_contra hlt
  exact hi ⟨⟨i, not_le.1 hlt⟩, by simp, Fin.ext rfl⟩

/-- The first face of a cube. -/
theorem exists_first_face_sub_mem (hk : 0 < k) {a : CubePlus n} (ha : a < CubePlus.vertex v)
    (c : Chain a m) (x : F.obj v) (hq : m + k = q) :
    ∃ b ∈ chainsWithin (skeleton r (q + 1)) (q + 1),
      pushChain ((cubeMap r
          (CubeIndex.mk (Chain.prepend ha c) x (show m + 1 + k = q + 1 by omega))).comp
          (facetMap q 0 0)) q (cubeChain q) -
        cellChain r q (dropValue x hq ha c) - singularBoundary r.Realization q b ∈
          chainsWithin (skeleton r q) q := by
  obtain rfl | ⟨w, rfl⟩ := eq_star_or_vertex a
  · refine ⟨0, zero_mem _, ?_⟩
    rw [show dropValue x hq ha c = 0 from rfl, map_zero, map_zero, sub_zero, sub_zero]
    refine pushChain_mem _ (fun y => ?_) _
    rw [ContinuousMap.comp_apply, cubeMap_facetMap_drop_star r ha c x _ y]
    exact basePoint_mem_skeleton r (by omega)
  · exact exists_dropMap_sub_mem r ha c x hq hk

/-- The boundary of the chain of a cube is the chain of its cubical boundary, up to a boundary
and chains of the skeleton below. -/
theorem exists_boundary_cellChain_sub_mem (hk : 0 < k) (z : CubeIndex F k (q + 1)) :
    ∃ b ∈ chainsWithin (skeleton r (q + 1)) (q + 1),
      singularBoundary r.Realization q (cellChain r (q + 1) (Finsupp.single z 1)) -
        cellChain r q (cubicalBoundary F k q (Finsupp.single z 1)) -
        singularBoundary r.Realization q b ∈ chainsWithin (skeleton r q) q := by
  obtain ⟨⟨v, m', c, x⟩, h⟩ := z
  dsimp only at h
  rw [cellChain_single, ← pushChain_singularBoundary, singularBoundary_cubeChain, map_sum,
    show (⟨⟨v, m', c, x⟩, h⟩ : CubeIndex F k (q + 1)) = CubeIndex.mk c x h from rfl]
  have hsphere : ∀ i : Fin (q + 1), m' ≤ (i : ℕ) →
      pushChain (cubeMap r (CubeIndex.mk c x h)) q ((-1 : ℤ) ^ (i : ℕ) •
        (pushChain (facetMap q i 1) q (cubeChain q) -
          pushChain (facetMap q i 0) q (cubeChain q))) = 0 := fun i hi => by
    rw [map_zsmul, map_sub, ← pushChain_comp, ← pushChain_comp,
      show (cubeMap r (CubeIndex.mk c x h)).comp (facetMap q i 1) =
        (cubeMap r (CubeIndex.mk c x h)).comp (facetMap q i 0) from ContinuousMap.ext fun y => by
          rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply,
            cubeMap_facetMap_sphere r c x h i hi (.inr rfl),
            cubeMap_facetMap_sphere r c x h i hi (.inl rfl)],
      sub_self]
    exact zsmul_zero _
  rcases m' with - | m
  · refine ⟨0, zero_mem _, ?_⟩
    rw [Finset.sum_eq_zero fun i _ => hsphere i (Nat.zero_le _), cubicalBoundary, ofValues_single,
      one_smul, show cubicalBoundaryValue q (CubeIndex.mk c x h) = (0 : CubeIndex F k q →₀ ℤ) from
          rfl,
      map_zero, map_zero, sub_zero, sub_zero]
    exact zero_mem _
  have hq : m + k = q := by omega
  obtain ⟨b, hb, hmem⟩ := exists_first_face_sub_mem r (m := m) (q := q) hk (c.2.1 0) c.tail x hq
  rw [Chain.prepend_tail] at hmem
  refine ⟨-b, neg_mem hb, ?_⟩
  rw [sum_facets h _ hsphere]
  rw [cubicalBoundary_single x hq h, map_sub (cellChain r q), dropHom_single, one_smul,
    faceSum_single, map_sum, map_sum]
  have hface : ∀ j : Fin (m + 1), pushChain (cubeMap r (CubeIndex.mk c x h)) q
      ((-1 : ℤ) ^ ((⟨j, by omega⟩ : Fin (q + 1)) : ℕ) •
        (pushChain (facetMap q ⟨j, by omega⟩ 1) q (cubeChain q) -
          pushChain (facetMap q ⟨j, by omega⟩ 0) q (cubeChain q))) -
      cellChain r q (cubesOver x hq ((-1 : ℤ) ^ (j : ℕ) • Finsupp.single (c.erase j) 1)) =
        -((-1 : ℤ) ^ (j : ℕ) • pushChain ((cubeMap r (CubeIndex.mk c x h)).comp
          (facetMap q ⟨j, by omega⟩ 0)) q (cubeChain q)) := fun j => by
    rw [map_zsmul, map_sub, ← pushChain_comp, ← pushChain_comp, map_zsmul, map_zsmul,
      cubesOver_single, cellChain_single, cubeMap_facetMap_one r c x hq h j, zsmul_sub]
    abel
  have hrest : ∀ j : Fin m, (-1 : ℤ) ^ ((j.succ : Fin (m + 1)) : ℕ) •
      pushChain ((cubeMap r (CubeIndex.mk c x h)).comp
        (facetMap q ⟨(j.succ : Fin (m + 1)), by omega⟩ 0)) q (cubeChain q) ∈
          chainsWithin (skeleton r q) q := fun j =>
    zsmul_mem (pushChain_mem _ (fun y => cubeMap_facetMap_zero_mem r c x hq h j.succ
      (by simp) y) _) _
  rw [← sub_add, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => hface j,
    Finset.sum_neg_distrib, Fin.sum_univ_succ, map_neg,
    sub_neg_eq_add, neg_add_rev, add_assoc, add_assoc]
  refine add_mem (neg_mem (sum_mem fun j _ => hrest j)) ?_
  have e : ∀ A D B : singularChains r.Realization q, -A + (D + B) = -(A - D - B) := fun A D B => by
    abel
  rw [e, neg_mem_iff]
  show (-1 : ℤ) ^ 0 • pushChain ((cubeMap r (CubeIndex.mk c x h)).comp (facetMap q 0 0)) q
    (cubeChain q) - _ - _ ∈ _
  rw [pow_zero, one_smul]
  exact hmem

end Canon.LinkHomology.RealizationCohomology

end
