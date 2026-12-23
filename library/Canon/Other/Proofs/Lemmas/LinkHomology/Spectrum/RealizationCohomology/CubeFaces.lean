import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.Cells

/-!
# The faces of the cubes of a realisation

On a face where a time is one a cube is the cube of the shorter chain, where the first time is
zero it is pushed along the boxes of the edge to the first object of its chain, and all other
faces lie in the skeleton below.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon.LinkHomology.RealizationCohomology

variable {n k : ℕ} {F : BurnsideCubeFunctor n} (r : SpatialRefinement F k)

/-- The union of the cells of dimension less than `q`. -/
abbrev skeleton (q : ℕ) : Set r.Realization :=
  (RelCWComplex.skeletonLT (univ : Set r.Realization) (q : ℕ) : Set r.Realization)

theorem mem_skeleton_iff {q : ℕ} {w : r.Realization} : w ∈ skeleton r q ↔ w ∈ lowerCells r q :=
  Set.ext_iff.1 (skeletonLT_eq_lowerCells r q) w

theorem basePoint_mem_skeleton {q : ℕ} (hq : 0 < q) :
    SpatialRefinement.Realization.basePoint r ∈ skeleton r q :=
  (mem_skeleton_iff r).2 (basePoint_mem_lowerCells r hq)

theorem skeleton_mono {q q' : ℕ} (h : q ≤ q') : skeleton r q ⊆ skeleton r q' := fun _ hw =>
  (mem_skeleton_iff r).2 (lowerCells_mono r h ((mem_skeleton_iff r).1 hw))

theorem cubeMap_mem_skeleton {q : ℕ} (z : CubeIndex F k q) (y : Fin q → ℝ) :
    cubeMap r z y ∈ skeleton r (q + 1) := by
  obtain ⟨⟨v, m, c, x⟩, h⟩ := z
  refine (mem_skeleton_iff r).2 (Set.mem_of_eq_of_mem (cellPoint_eq_cubeMap r c x h _ _) ?_)
  exact cubeMap_mem_lowerCells r (Nat.lt_succ_self q) _ (cubeCoords_mem _ _ _)

theorem cubeMap_mem_skeleton_of_boundary {q : ℕ} (z : CubeIndex F k q) {y : Fin q → ℝ}
    {i : Fin q} (hi : y i = 0 ∨ y i = 1) : cubeMap r z y ∈ skeleton r q :=
  (mem_skeleton_iff r).2 (cubeMap_mem_lowerCells_of_boundary r z hi)

theorem mk_base_eq (C : ChainBelow (CubePlus n)) (t : Fin C.length → I) :
    (Quot.mk _ (.inl ⟨C, (t, r.diagram.base C.top)⟩) : r.Realization) =
      SpatialRefinement.Realization.basePoint r :=
  Quot.sound (.inr (.inr ⟨C, t, rfl, rfl⟩))

/-- Where a sphere coordinate is on the boundary a cube is at the base point. -/
theorem cubeMap_eq_base {v : CubeVertex n} {m q : ℕ} (c : Chain (CubePlus.vertex v) m)
    (x : F.obj v) (h : m + k = q) {y : Fin q → ℝ} {j : Fin k}
    (hj : sphereOf h y j = 0 ∨ sphereOf h y j = 1) :
    cubeMap r (CubeIndex.mk c x h) y = SpatialRefinement.Realization.basePoint r := by
  refine Eq.trans ?_ (mk_base_eq r (chainOf c) (timesOf h y))
  exact congrArg (fun w : SphereWedge k (F.obj v) =>
    (Quot.mk r.diagram.CellRel (Sum.inl ⟨chainOf c, (timesOf h y, w)⟩) : r.Realization))
    (SphereWedge.mk_eq_base ⟨j, hj⟩)

variable {m q : ℕ}

theorem coord_succAbove (i : Fin (m + 1)) (j : Fin m) (hq : m + k = q) :
    (⟨(i.succAbove j : ℕ), by omega⟩ : Fin (q + 1)) =
      (⟨i, by omega⟩ : Fin (q + 1)).succAbove ⟨j, by omega⟩ := by
  refine Fin.ext ?_
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

theorem coord_sphere (i : Fin (m + 1)) (j : Fin k) (hq : m + k = q) :
    (⟨m + 1 + j, by omega⟩ : Fin (q + 1)) =
      (⟨i, by omega⟩ : Fin (q + 1)).succAbove ⟨m + j, by omega⟩ := by
  refine Fin.ext ?_
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp <;> omega

theorem facetMap_apply_succAbove (N : ℕ) (i : Fin (N + 1)) (ε : ℝ) (y : Fin N → ℝ) (j : Fin N) :
    facetMap N i ε y (i.succAbove j) = y j := by
  simp [facetMap]

theorem timesOf_facetMap (hq : m + k = q) (h : m + 1 + k = q + 1) (i : Fin (m + 1)) (ε : ℝ)
    (y : Fin q → ℝ) :
    timesOf h (facetMap q ⟨i, by omega⟩ ε y) ∘ i.succAbove = timesOf hq y := funext fun j => by
  rw [Function.comp_apply, timesOf, coord_succAbove i j hq, facetMap_apply_succAbove]
  rfl

theorem sphereOf_facetMap (hq : m + k = q) (h : m + 1 + k = q + 1) (i : Fin (m + 1)) (ε : ℝ)
    (y : Fin q → ℝ) : sphereOf h (facetMap q ⟨i, by omega⟩ ε y) = sphereOf hq y :=
  funext fun j => by
    rw [sphereOf, coord_sphere i j hq, facetMap_apply_succAbove]
    rfl

theorem timesOf_facetMap_self (h : m + 1 + k = q + 1) (i : Fin (m + 1)) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) 1) (y : Fin q → ℝ) :
    timesOf h (facetMap q ⟨i, by omega⟩ ε y) i = ⟨ε, hε⟩ := by
  rw [timesOf, facetMap_apply_same]
  exact projIcc_of_mem _ hε

variable {v : CubeVertex n}

/-- On a face where a time is one a cube is the cube of the chain without that object. -/
theorem cubeMap_facetMap_one (c : Chain (CubePlus.vertex v) (m + 1)) (x : F.obj v)
    (hq : m + k = q) (h : m + 1 + k = q + 1) (i : Fin (m + 1)) :
    (cubeMap r (CubeIndex.mk c x h)).comp (facetMap q ⟨i, by omega⟩ 1) =
      cubeMap r (CubeIndex.mk (c.erase i) x hq) := ContinuousMap.ext fun y => by
  refine (Quot.sound (.inl ⟨_, m, c.1, c.2.1, c.2.2, i, _, _,
    (timesOf_facetMap_self h i ⟨zero_le_one, le_rfl⟩ y).trans (Subtype.ext rfl), rfl, rfl⟩)).trans
        ?_
  exact congrArg (Quot.mk _) (congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Prod.ext
    (timesOf_facetMap hq h i 1 y) (congrArg (SphereWedge.mk x) (sphereOf_facetMap hq h i 1 y))))))

/-- On a face where a time other than the first is zero a cube lies in the skeleton below. -/
theorem cubeMap_facetMap_zero_mem (c : Chain (CubePlus.vertex v) (m + 1)) (x : F.obj v)
    (hq : m + k = q) (h : m + 1 + k = q + 1) (i : Fin (m + 1)) (hi : (i : ℕ) ≠ 0)
    (y : Fin q → ℝ) :
    cubeMap r (CubeIndex.mk c x h) (facetMap q ⟨i, by omega⟩ 0 y) ∈ skeleton r q := by
  refine (mem_skeleton_iff r).2 (Set.mem_of_eq_of_mem
    (Quot.sound (.inr (.inl ⟨chainOf c, i, _, _,
      (timesOf_facetMap_self h i ⟨le_rfl, zero_le_one⟩ y).trans (Subtype.ext rfl), rfl, rfl⟩)))
    (mk_mem_lowerCells r (a := c.1 i) ⟨_, fun _ => ?_, fun _ _ hjl => ?_⟩ ?_ _ _))
  · exact c.2.2 _ _ (by simp only [Fin.lt_def]; omega)
  · exact c.2.2 _ _ (by simp only [Fin.lt_def] at hjl ⊢; omega)
  · show m + 1 - (i + 1) + k < q
    omega

/-- On a face of the sphere coordinates a cube is at the base point. -/
theorem cubeMap_facetMap_sphere (c : Chain (CubePlus.vertex v) m) (x : F.obj v)
    (h : m + k = q + 1) (i : Fin (q + 1)) (hi : m ≤ (i : ℕ)) {ε : ℝ} (hε : ε = 0 ∨ ε = 1)
    (y : Fin q → ℝ) :
    cubeMap r (CubeIndex.mk c x h) (facetMap q i ε y) =
      SpatialRefinement.Realization.basePoint r := by
  refine cubeMap_eq_base r c x h (j := ⟨i - m, by omega⟩) ?_
  rw [sphereOf, show (⟨m + (i - m), _⟩ : Fin (q + 1)) = i from Fin.ext (Nat.add_sub_cancel' hi),
    facetMap_apply_same]
  exact hε.imp (fun e => by rw [e]; exact projIcc_left _) fun e => by rw [e]; exact projIcc_right _

theorem isChainBetween_edge {u w : CubeVertex n} (hw : w < u) :
    IsChainBetween u (Fin.elim0 : Fin 0 → CubeVertex n) w :=
  ⟨hw, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- The boxes of an edge. -/
def edgeBoxes {u w : CubeVertex n} (hw : w < u) : BoxSpace k (F.src : F.hom u w hw → F.obj u) :=
  r.boxes (isChainBetween_edge hw) Fin.elim0

theorem boxes_edge {u w : CubeVertex n} {c : Fin 0 → CubeVertex n} (hc : IsChainBetween u c w)
    (t : Fin 0 → I) : r.boxes hc t = edgeBoxes r hc.1 := by
  obtain rfl : c = Fin.elim0 := funext fun i => i.elim0
  rw [show t = Fin.elim0 from funext fun i => i.elim0]
  rfl

/-- The face where the first time is zero, pushed along the boxes of the edge. -/
theorem cubeMap_facetMap_drop {w : CubeVertex n} (hw : CubePlus.vertex w < CubePlus.vertex v)
    (c : Chain (CubePlus.vertex w) m) (x : F.obj v) (hq : m + k = q) (h : m + 1 + k = q + 1)
    (y : Fin q → ℝ) :
    cubeMap r (CubeIndex.mk (Chain.prepend hw c) x h) (facetMap q 0 0 y) =
      Quot.mk _ (.inl ⟨chainOf c, (timesOf hq y,
        SphereWedge.boxMap F.tgt (edgeBoxes r (CubePlus.vertex_lt_vertex.1 hw))
          (SphereWedge.mk x (sphereOf hq y)))⟩) := by
  have ht : timesOf h (facetMap q 0 0 y) 0 = 0 :=
    (timesOf_facetMap_self h 0 ⟨le_rfl, zero_le_one⟩ y).trans (Subtype.ext rfl)
  refine (Quot.sound (.inr (.inl ⟨chainOf (Chain.prepend hw c), 0, _, _, ht, rfl, rfl⟩))).trans ?_
  have htime : ∀ j : Fin m, timesOf h (facetMap q 0 0 y) ⟨0 + 1 + j, by omega⟩ = timesOf hq y j :=
    fun j => by
      rw [← timesOf_facetMap hq h 0 0 y, Function.comp_apply, Fin.succAbove_zero]
      exact congrArg _ (Fin.ext (show 0 + 1 + (j : ℕ) = j + 1 by omega))
  have hsphere : sphereOf h (facetMap q 0 0 y) = sphereOf hq y := sphereOf_facetMap hq h 0 0 y
  have hchain : (chainOf (Chain.prepend hw c)).drop 0 = chainOf c := by
    refine congrArg (fun z : {c : Fin m → CubePlus n // (∀ i, c i < CubePlus.vertex w) ∧
      ∀ i j, i < j → c j < c i} => (⟨CubePlus.vertex w, m, z⟩ : ChainBelow (CubePlus n)))
      (Subtype.ext (funext fun (j : Fin m) => ?_))
    exact (congrArg (Fin.cons (α := fun _ => CubePlus n) (CubePlus.vertex w) c.1)
      (Fin.ext (show 0 + 1 + (j : ℕ) = j + 1 by omega) :
        (⟨0 + 1 + (j : ℕ), by omega⟩ : Fin (m + 1)) = j.succ)).trans (Fin.cons_succ _ _ j)
  refine congrArg (Quot.mk _) (congrArg Sum.inl (Sigma.ext hchain (heq_of_eq ?_)))
  refine Prod.ext (funext htime) ?_
  show SphereWedge.boxMap F.tgt (r.boxes _ _) (SphereWedge.mk x (sphereOf h (facetMap q 0 0 y))) = _
  rw [hsphere]
  exact congrArg (SphereWedge.boxMap F.tgt · _) (boxes_edge r _ _)

/-- The face where the first time is zero of a cube whose first object is the added one. -/
theorem cubeMap_facetMap_drop_star (hs : (CubePlus.star : CubePlus n) < CubePlus.vertex v)
    (c : Chain (CubePlus.star : CubePlus n) m) (x : F.obj v) (h : m + 1 + k = q + 1)
    (y : Fin q → ℝ) :
    cubeMap r (CubeIndex.mk (Chain.prepend hs c) x h) (facetMap q 0 0 y) =
      SpatialRefinement.Realization.basePoint r :=
  (Quot.sound (.inr (.inl ⟨chainOf (Chain.prepend hs c), 0, _, _,
    (timesOf_facetMap_self h 0 ⟨le_rfl, zero_le_one⟩ y).trans (Subtype.ext rfl), rfl, rfl⟩))).trans
      (mk_base_eq r ((chainOf (Chain.prepend hs c)).drop 0) _)

end Canon.LinkHomology.RealizationCohomology

end
