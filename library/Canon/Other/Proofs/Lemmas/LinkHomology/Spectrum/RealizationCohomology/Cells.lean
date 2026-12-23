import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.HocolimNormalForm
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.CubicalComplex
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SphereWedgeTopology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CubeChain
import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# The cells of a realisation

A realisation is a finite CW complex with the base point and one cell for each cube of its
cubical complex, whose characteristic map reads the first coordinates as times and the last `k`
as coordinates in the sphere.
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace Canon.LinkHomology.RealizationCohomology

variable {n k : ℕ} {F : BurnsideCubeFunctor n} (r : SpatialRefinement F k)

instance compactSpace_diagramSpace :
    ∀ x : CubePlus n, CompactSpace (SpatialRefinement.diagramSpace F k x)
  | some v => inferInstanceAs (CompactSpace (SphereWedge k (F.obj v)))
  | none => inferInstanceAs (CompactSpace PUnit)

instance t2Space_diagramSpace :
    ∀ x : CubePlus n, T2Space (SpatialRefinement.diagramSpace F k x)
  | some _ => SphereWedge.t2Space
  | none => inferInstanceAs (T2Space PUnit)

instance t2Space_realization : T2Space r.Realization :=
  haveI : ∀ x, CompactSpace (r.diagram.space x) := compactSpace_diagramSpace (k := k) (F := F)
  haveI : ∀ x, T2Space (r.diagram.space x) := t2Space_diagramSpace (k := k) (F := F)
  r.diagram.t2Space_hocolim

instance compactSpace_realization : CompactSpace r.Realization :=
  haveI : ∀ x, CompactSpace (r.diagram.space x) := compactSpace_diagramSpace (k := k) (F := F)
  r.diagram.compactSpace_hocolim

/-- The chain below a vertex as a chain of the enlarged cube. -/
abbrev chainOf {v : CubeVertex n} {m : ℕ} (c : Chain (CubePlus.vertex v) m) :
    ChainBelow (CubePlus n) :=
  ⟨CubePlus.vertex v, m, c⟩

/-- The cell point with given times and coordinates in a sphere. -/
def cellPoint {v : CubeVertex n} {m : ℕ} (c : Chain (CubePlus.vertex v) m) (x : F.obj v)
    (t : Fin m → I) (p : Fin k → I) : r.diagram.Cells :=
  .inl ⟨chainOf c, (t, SphereWedge.mk x p)⟩

theorem continuous_cellPoint {v : CubeVertex n} {m : ℕ} (c : Chain (CubePlus.vertex v) m)
    (x : F.obj v) : Continuous fun w : (Fin m → I) × (Fin k → I) => cellPoint r c x w.1 w.2 :=
  (continuous_inl.comp (continuous_sigmaMk (i := chainOf c))).comp
    (continuous_fst.prodMk ((SphereWedge.continuous_mk x).comp continuous_snd))

/-- The times of a point of a cube. -/
def timesOf {m q : ℕ} (h : m + k = q) (y : Fin q → ℝ) (i : Fin m) : I :=
  projIcc 0 1 zero_le_one (y ⟨i, by omega⟩)

/-- The coordinates in the sphere of a point of a cube. -/
def sphereOf {m q : ℕ} (h : m + k = q) (y : Fin q → ℝ) (j : Fin k) : I :=
  projIcc 0 1 zero_le_one (y ⟨m + j, by omega⟩)

/-- The map of a cube onto its cell in the realisation. -/
def cubeMap {q : ℕ} (z : CubeIndex F k q) : C(Fin q → ℝ, r.Realization) :=
  ⟨fun y => Quot.mk _ (cellPoint r z.1.2.2.1 z.1.2.2.2 (timesOf z.2 y) (sphereOf z.2 y)),
    continuous_quot_mk.comp ((continuous_cellPoint r _ _).comp
      ((continuous_pi fun i : Fin z.1.2.1 => (continuous_projIcc (h := zero_le_one)).comp
          (continuous_apply (⟨i, by have := z.2; omega⟩ : Fin q))).prodMk
        (continuous_pi fun j : Fin k => (continuous_projIcc (h := zero_le_one)).comp
          (continuous_apply (⟨z.1.2.1 + j, by have := z.2; omega⟩ : Fin q)))))⟩

theorem cubeMap_mk {v : CubeVertex n} {m q : ℕ} (c : Chain (CubePlus.vertex v) m) (x : F.obj v)
    (h : m + k = q) (y : Fin q → ℝ) : cubeMap r (CubeIndex.mk c x h) y =
      Quot.mk _ (cellPoint r c x (timesOf h y) (sphereOf h y)) :=
  rfl

/-- The cells of dimension `q`: the cubes of that dimension, and the base point if `q = 0`. -/
abbrev RealizationCell (F : BurnsideCubeFunctor n) (k q : ℕ) : Type :=
  CubeIndex F k q ⊕ PLift (q = 0)

/-- The map of the cube of a cell. -/
def cellCubeMap {q : ℕ} : RealizationCell F k q → C(Fin q → ℝ, r.Realization)
  | .inl z => cubeMap r z
  | .inr _ => ContinuousMap.const _ (SpatialRefinement.Realization.basePoint r)

/-- The affine bijection from the ball of the maximum norm to the cube, on all of space. -/
def toUnitCube (q : ℕ) : C(Fin q → ℝ, Fin q → ℝ) :=
  ⟨fun v i => (v i + 1) / 2, continuous_pi fun i =>
    ((continuous_apply i).add continuous_const).div_const 2⟩

theorem toUnitCube_mem_ball_iff {q : ℕ} {v : Fin q → ℝ} :
    v ∈ ball (0 : Fin q → ℝ) 1 ↔ ∀ i, 0 < toUnitCube q v i ∧ toUnitCube q v i < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
  refine forall_congr' fun i => ?_
  simp only [toUnitCube, ContinuousMap.coe_mk, Real.norm_eq_abs, abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem toUnitCube_mem_closedBall_iff {q : ℕ} {v : Fin q → ℝ} :
    v ∈ closedBall (0 : Fin q → ℝ) 1 ↔ ∀ i, 0 ≤ toUnitCube q v i ∧ toUnitCube q v i ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  refine forall_congr' fun i => ?_
  simp only [toUnitCube, ContinuousMap.coe_mk, Real.norm_eq_abs, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- The characteristic map of a cell on all of space. -/
def charMap {q : ℕ} (a : RealizationCell F k q) : C(Fin q → ℝ, r.Realization) :=
  (cellCubeMap r a).comp (toUnitCube q)

theorem timesOf_interior {m q : ℕ} (h : m + k = q) {y : Fin q → ℝ}
    (hy : ∀ i, 0 < y i ∧ y i < 1) (i : Fin m) : timesOf h y i ≠ 0 ∧ timesOf h y i ≠ 1 := by
  have h' := hy ⟨i, by omega⟩
  rw [timesOf, projIcc_of_mem _ ⟨h'.1.le, h'.2.le⟩]
  exact ⟨fun e => h'.1.ne' (congrArg Subtype.val e), fun e => h'.2.ne (congrArg Subtype.val e)⟩

theorem isReduced_cellPoint {v : CubeVertex n} {m q : ℕ} (c : Chain (CubePlus.vertex v) m)
    (x : F.obj v) (h : m + k = q) {y : Fin q → ℝ} (hy : ∀ i, 0 < y i ∧ y i < 1) :
    r.diagram.IsReduced (cellPoint r c x (timesOf h y) (sphereOf h y)) := by
  refine ⟨timesOf_interior h hy, fun e => ?_⟩
  obtain ⟨j, hj⟩ := SphereWedge.mk_eq_base_iff.1 e
  have h' := hy ⟨m + j, by omega⟩
  rw [sphereOf, projIcc_of_mem _ ⟨h'.1.le, h'.2.le⟩] at hj
  exact hj.elim (fun e => h'.1.ne' (congrArg Subtype.val e))
    fun e => h'.2.ne (congrArg Subtype.val e)

theorem cubeMap_ne_base {q : ℕ} (z : CubeIndex F k q) {y : Fin q → ℝ}
    (hy : ∀ i, 0 < y i ∧ y i < 1) :
    cubeMap r z y ≠ SpatialRefinement.Realization.basePoint r := fun e => by
  obtain ⟨⟨v, m, c, x⟩, h⟩ := z
  exact nomatch r.diagram.eq_of_mk_eq (isReduced_cellPoint r c x h hy)
    (show r.diagram.IsReduced (.inr PUnit.unit) from trivial) e

theorem eq_of_cellPoint_eq {v v' : CubeVertex n} {m m' : ℕ} {c : Chain (CubePlus.vertex v) m}
    {c' : Chain (CubePlus.vertex v') m'} {x : F.obj v} {x' : F.obj v'} {t : Fin m → I}
    {t' : Fin m' → I} {p p' : Fin k → I}
    (hp : SphereWedge.mk x p ≠ (SphereWedge.base : SphereWedge k (F.obj v)))
    (e : cellPoint r c x t p = cellPoint r c' x' t' p') :
    (⟨v, m, c, x⟩ : Σ (v : CubeVertex n) (m : ℕ), Chain (CubePlus.vertex v) m × F.obj v) =
      ⟨v', m', c', x'⟩ ∧ HEq t t' ∧ p = p' := by
  obtain ⟨e₁, e₂⟩ := Sigma.mk.inj (Sum.inl.inj e)
  obtain ⟨rfl, e₁'⟩ : v = v' ∧ HEq (⟨m, c⟩ : Σ m, Chain (CubePlus.vertex v) m)
      (⟨m', c'⟩ : Σ m, Chain (CubePlus.vertex v') m) := by
    obtain ⟨hv, hh⟩ := Sigma.mk.inj e₁
    exact ⟨Option.some.inj hv, hh⟩
  obtain ⟨rfl, hc⟩ := Sigma.mk.inj (eq_of_heq e₁')
  obtain rfl : c = c' := eq_of_heq hc
  obtain ⟨rfl, hw⟩ := Prod.mk.inj (eq_of_heq e₂)
  obtain ⟨rfl, rfl⟩ := SphereWedge.eq_of_mk_eq hw hp
  exact ⟨rfl, HEq.rfl, rfl⟩

theorem cubeMap_injective {q q' : ℕ} {z : CubeIndex F k q} {z' : CubeIndex F k q'}
    {y : Fin q → ℝ} {y' : Fin q' → ℝ} (hy : ∀ i, 0 < y i ∧ y i < 1)
    (hy' : ∀ i, 0 < y' i ∧ y' i < 1) (e : cubeMap r z y = cubeMap r z' y') :
    q = q' ∧ HEq z z' ∧ HEq y y' := by
  obtain ⟨⟨v, m, c, x⟩, h⟩ := z
  obtain ⟨⟨v', m', c', x'⟩, h'⟩ := z'
  have e' := r.diagram.eq_of_mk_eq (isReduced_cellPoint r c x h hy)
    (isReduced_cellPoint r c' x' h' hy') e
  obtain ⟨hz, ht, hp⟩ := eq_of_cellPoint_eq r (isReduced_cellPoint r c x h hy).2 e'
  cases hz
  have hq : q = q' := h.symm.trans h'
  subst hq
  refine ⟨rfl, HEq.rfl, heq_of_eq (funext fun i => ?_)⟩
  by_cases hi : (i : ℕ) < m
  · have := congrArg Subtype.val (congrFun (eq_of_heq ht) ⟨i, hi⟩)
    rwa [timesOf, timesOf, projIcc_of_mem _ ⟨(hy _).1.le, (hy _).2.le⟩,
      projIcc_of_mem _ ⟨(hy' _).1.le, (hy' _).2.le⟩] at this
  · have := congrArg Subtype.val (congrFun hp (⟨i - m, by dsimp only at h; omega⟩ : Fin k))
    rw [sphereOf, sphereOf, projIcc_of_mem _ ⟨(hy _).1.le, (hy _).2.le⟩,
      projIcc_of_mem _ ⟨(hy' _).1.le, (hy' _).2.le⟩] at this
    convert this using 2 <;> exact Fin.ext (by dsimp only; omega)

theorem injOn_charMap {q : ℕ} (a : RealizationCell F k q) : InjOn (charMap r a) (ball 0 1) := by
  intro v hv w hw e
  rcases a with z | hq
  · obtain ⟨-, -, h⟩ := cubeMap_injective r (toUnitCube_mem_ball_iff.1 hv)
      (toUnitCube_mem_ball_iff.1 hw) e
    funext i
    have h2 : (v i + 1) / 2 = (w i + 1) / 2 := congrFun (eq_of_heq h) i
    linarith
  · obtain rfl : q = 0 := hq.down
    exact Subsingleton.elim _ _

/-- The characteristic map of a cell, with its inverse on the open cell. -/
def cellMapEquiv {q : ℕ} (a : RealizationCell F k q) : PartialEquiv (Fin q → ℝ) r.Realization :=
  haveI : Nonempty (Fin q → ℝ) := ⟨0⟩
  (injOn_charMap r a).toPartialEquiv (charMap r a) (ball 0 1)

/-- The points of a cube with a coordinate on its boundary. -/
theorem exists_coord_of_mem_sphere {q : ℕ} {v : Fin q → ℝ} (hv : v ∈ sphere (0 : Fin q → ℝ) 1) :
    ∃ i, toUnitCube q v i = 0 ∨ toUnitCube q v i = 1 := by
  by_contra h
  push Not at h
  have hc := toUnitCube_mem_closedBall_iff.1 (sphere_subset_closedBall hv)
  have hb : v ∈ ball (0 : Fin q → ℝ) 1 := toUnitCube_mem_ball_iff.2 fun i =>
    ⟨lt_of_le_of_ne (hc i).1 (h i).1.symm, lt_of_le_of_ne (hc i).2 (h i).2⟩
  exact (mem_sphere_zero_iff_norm.1 hv).not_lt (mem_ball_zero_iff.1 hb)

/-- The point of the cube with given times and coordinates in the sphere. -/
def cubeCoords {m q : ℕ} (h : m + k = q) (t : Fin m → I) (p : Fin k → I) : Fin q → ℝ :=
  fun i => if hi : (i : ℕ) < m then t ⟨i, hi⟩ else p ⟨i - m, by omega⟩

theorem timesOf_cubeCoords {m q : ℕ} (h : m + k = q) (t : Fin m → I) (p : Fin k → I) :
    timesOf h (cubeCoords h t p) = t := funext fun i => by
  rw [timesOf, cubeCoords, dif_pos i.isLt]
  exact projIcc_val _ _

theorem sphereOf_cubeCoords {m q : ℕ} (h : m + k = q) (t : Fin m → I) (p : Fin k → I) :
    sphereOf h (cubeCoords h t p) = p := funext fun j => by
  rw [sphereOf, cubeCoords, dif_neg (by dsimp only; omega), projIcc_val]
  exact congrArg p (Fin.ext (by simp))

theorem cubeCoords_mem {m q : ℕ} (h : m + k = q) (t : Fin m → I) (p : Fin k → I) :
    cubeCoords h t p ∈ Icc (0 : Fin q → ℝ) 1 := by
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> dsimp only [cubeCoords, Pi.zero_apply, Pi.one_apply] <;>
    split_ifs
  exacts [(t _).2.1, (p _).2.1, (t _).2.2, (p _).2.2]

/-- The image of the closed cube of a cell. -/
theorem charMap_image_closedBall {q : ℕ} (a : RealizationCell F k q) :
    charMap r a '' closedBall 0 1 = cellCubeMap r a '' Icc (0 : Fin q → ℝ) 1 := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h := toUnitCube_mem_closedBall_iff.1 hv
    exact ⟨toUnitCube q v, ⟨fun i => (h i).1, fun i => (h i).2⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun i => 2 * y i - 1, toUnitCube_mem_closedBall_iff.2 fun i => ?_, ?_⟩
    · have : toUnitCube q (fun i => 2 * y i - 1) i = y i := by simp [toUnitCube]
      rw [this]
      exact ⟨hy.1 i, hy.2 i⟩
    · refine congrArg (cellCubeMap r a) (funext fun i => ?_)
      simp [toUnitCube]

theorem cellPoint_eq_cubeMap {v : CubeVertex n} {m q : ℕ} (c : Chain (CubePlus.vertex v) m)
    (x : F.obj v) (h : m + k = q) (t : Fin m → I) (p : Fin k → I) :
    (Quot.mk _ (cellPoint r c x t p) : r.Realization) =
      cubeMap r (CubeIndex.mk c x h) (cubeCoords h t p) := by
  rw [cubeMap_mk, timesOf_cubeCoords, sphereOf_cubeCoords]

/-- The base point and the closed cells of dimension less than `q`. -/
def lowerCells (q : ℕ) : Set r.Realization :=
  ⋃ (j < q) (a : RealizationCell F k j), charMap r a '' closedBall 0 1

theorem basePoint_mem_lowerCells {q : ℕ} (hq : 0 < q) :
    SpatialRefinement.Realization.basePoint r ∈ lowerCells r q :=
  mem_iUnion₂.2 ⟨0, hq, mem_iUnion.2 ⟨.inr ⟨rfl⟩, 0, mem_closedBall_self zero_le_one, rfl⟩⟩

theorem cubeMap_mem_lowerCells {j q : ℕ} (hj : j < q) (z : CubeIndex F k j) {y : Fin j → ℝ}
    (hy : y ∈ Icc (0 : Fin j → ℝ) 1) : cubeMap r z y ∈ lowerCells r q :=
  mem_iUnion₂.2 ⟨j, hj, mem_iUnion.2 ⟨.inl z,
    (charMap_image_closedBall r (.inl z)).symm ▸ mem_image_of_mem _ hy⟩⟩

theorem lowerCells_mono {q q' : ℕ} (h : q ≤ q') : lowerCells r q ⊆ lowerCells r q' :=
  iUnion₂_subset fun j hj => subset_iUnion₂ (s := fun j (_ : j < q') =>
    ⋃ a : RealizationCell F k j, charMap r a '' closedBall 0 1) j (hj.trans_le h)

/-- A point of the space at an object, put in front of a chain below it, lies in the lower
cells. -/
theorem mk_mem_lowerCells {a : CubePlus n} {m q : ℕ}
    (c : Chain a m) (hm : m + k < q) (t : Fin m → I) (p : r.diagram.space a) :
    (Quot.mk _ (.inl ⟨⟨a, m, c⟩, (t, p)⟩) : r.Realization) ∈ lowerCells r q := by
  have hbase : ∀ p', p' = r.diagram.base a →
      (Quot.mk _ (.inl ⟨⟨a, m, c⟩, (t, p')⟩) : r.Realization) ∈ lowerCells r q := by
    rintro _ rfl
    rw [show (Quot.mk _ _ : r.Realization) = SpatialRefinement.Realization.basePoint r from
      Quot.sound (.inr (.inr ⟨⟨a, m, c⟩, t, rfl, rfl⟩))]
    exact basePoint_mem_lowerCells r (by omega)
  obtain rfl | ⟨w, rfl⟩ := eq_star_or_vertex a
  · exact hbase p rfl
  rcases SphereWedge.exists_mk_or_eq_base p with hp | ⟨x, p', rfl⟩
  · exact hbase p hp
  · exact (cellPoint_eq_cubeMap r c x rfl t p').symm ▸
      cubeMap_mem_lowerCells r hm _ (cubeCoords_mem _ _ _)

/-- The faces of a cube lie in the lower cells. -/
theorem cubeMap_mem_lowerCells_of_boundary {q : ℕ} (z : CubeIndex F k q) {y : Fin q → ℝ}
    {i : Fin q} (hi : y i = 0 ∨ y i = 1) : cubeMap r z y ∈ lowerCells r q := by
  obtain ⟨⟨v, m, c, x⟩, h⟩ := z
  dsimp only at h
  have hp : projIcc (0 : ℝ) 1 zero_le_one (y i) = 0 ∨ projIcc (0 : ℝ) 1 zero_le_one (y i) = 1 :=
    hi.imp (fun e => by rw [e]; exact projIcc_left _) fun e => by rw [e]; exact projIcc_right _
  by_cases him : (i : ℕ) < m
  swap
  · have hb : SphereWedge.mk x (sphereOf h y) = (SphereWedge.base : SphereWedge k (F.obj v)) :=
      SphereWedge.mk_eq_base ⟨⟨i - m, by omega⟩, by
        rw [sphereOf, show (⟨m + (i - m), _⟩ : Fin q) = i from Fin.ext (Nat.add_sub_cancel'
          (not_lt.1 him))]
        exact hp⟩
    have e : cubeMap r ⟨⟨v, m, c, x⟩, h⟩ y = SpatialRefinement.Realization.basePoint r := by
      refine Eq.trans ?_ (Quot.sound (.inr (.inr ⟨chainOf c, timesOf h y, rfl, rfl⟩)))
      exact congrArg (fun w : SphereWedge k (F.obj v) =>
        (Quot.mk r.diagram.CellRel (Sum.inl ⟨chainOf c, (timesOf h y, w)⟩) : r.Realization)) hb
    rw [e]
    exact basePoint_mem_lowerCells r (Fin.pos i)
  obtain ⟨i', hi'⟩ : ∃ i' : Fin m, i = ⟨i', by omega⟩ := ⟨⟨i, him⟩, rfl⟩
  rw [hi'] at hp
  rcases hp with hp | hp
  · refine Set.mem_of_eq_of_mem
      (Quot.sound (.inr (.inl ⟨chainOf c, i', _, _, hp, rfl, rfl⟩)))
      (mk_mem_lowerCells r (a := c.1 i') ⟨_, fun _ => ?_, fun _ _ hjl => ?_⟩ ?_ _ _)
    · exact c.2.2 _ _ (by simp only [Fin.lt_def]; omega)
    · exact c.2.2 _ _ (by simp only [Fin.lt_def] at hjl ⊢; omega)
    · show m - (i' + 1) + k < q
      omega
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact Set.mem_of_eq_of_mem
      (Quot.sound (.inl ⟨_, m, c.1, c.2.1, c.2.2, i', _, _, hp, rfl, rfl⟩))
      (mk_mem_lowerCells r (c.erase i') (by omega) _ _)

/-- The points of the lower cells are the base point and the interior points of the cubes of lower
dimension. -/
theorem exists_interior_of_mem_lowerCells : ∀ {q : ℕ} {w : r.Realization}, w ∈ lowerCells r q →
    w = SpatialRefinement.Realization.basePoint r ∨
      ∃ j < q, ∃ (z : CubeIndex F k j) (y : Fin j → ℝ),
        (∀ i, 0 < y i ∧ y i < 1) ∧ w = cubeMap r z y := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro w hw
    obtain ⟨j, hj, hw⟩ := mem_iUnion₂.1 hw
    obtain ⟨a, hw⟩ := mem_iUnion.1 hw
    rw [charMap_image_closedBall] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    rcases a with z | hq
    swap
    · exact .inl rfl
    by_cases hint : ∀ i, 0 < y i ∧ y i < 1
    · exact .inr ⟨j, hj, z, y, hint, rfl⟩
    obtain ⟨i, hi⟩ := not_forall.1 hint
    have hi' : y i = 0 ∨ y i = 1 := by
      by_contra h
      rw [not_or] at h
      exact hi ⟨lt_of_le_of_ne (hy.1 i) fun e => h.1 e.symm, lt_of_le_of_ne (hy.2 i) h.2⟩
    obtain h | ⟨j', hj', h⟩ := ih j hj (cubeMap_mem_lowerCells_of_boundary r z hi')
    · exact .inl h
    · exact .inr ⟨j', hj'.trans hj, h⟩

theorem notMem_lowerCells {q : ℕ} (z : CubeIndex F k q) {y : Fin q → ℝ}
    (hy : ∀ i, 0 < y i ∧ y i < 1) : cubeMap r z y ∉ lowerCells r q := fun h => by
  obtain e | ⟨j, hj, z', y', hy', e⟩ := exists_interior_of_mem_lowerCells r h
  · exact cubeMap_ne_base r z hy e
  · exact hj.ne' (cubeMap_injective r hy hy' e).1

theorem finite_cubeIndex (F : BurnsideCubeFunctor n) (k q : ℕ) : Finite (CubeIndex F k q) := by
  refine Finite.of_injective
    (β := Σ v : CubeVertex n, Σ m : Fin (q + 1), Chain (CubePlus.vertex v) m × F.obj v)
    (fun z => ⟨z.1.1, ⟨z.1.2.1, by have := z.2; omega⟩, z.1.2.2⟩) ?_
  rintro ⟨⟨v, m, z⟩, h⟩ ⟨⟨v', m', z'⟩, h'⟩ e
  simp only [Sigma.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  rw [heq_eq_eq, Sigma.mk.injEq] at e
  obtain rfl : m = m' := congrArg Fin.val e.1
  obtain rfl : z = z' := eq_of_heq e.2
  rfl

theorem continuousOn_cellMapEquiv_symm {q : ℕ} (a : RealizationCell F k q) :
    ContinuousOn (cellMapEquiv r a).symm (cellMapEquiv r a).target := by
  rw [continuousOn_iff_isClosed]
  intro K hK
  refine ⟨charMap r a '' (K ∩ closedBall 0 1),
    (((isCompact_closedBall _ _).inter_left hK).image (charMap r a).continuous).isClosed, ?_⟩
  ext w
  constructor
  · rintro ⟨hw, hwt⟩
    refine ⟨⟨_, ⟨hw, ball_subset_closedBall ((cellMapEquiv r a).map_target hwt)⟩, ?_⟩, hwt⟩
    exact (cellMapEquiv r a).right_inv hwt
  · rintro ⟨⟨v, ⟨hvK, hv⟩, rfl⟩, hwt⟩
    refine ⟨?_, hwt⟩
    obtain ⟨u, hu, he⟩ := hwt
    rw [mem_preimage, show charMap r a v = cellMapEquiv r a u from he.symm,
      (cellMapEquiv r a).left_inv hu]
    rcases a with z | hq
    swap
    · obtain rfl : q = 0 := hq.down
      rwa [Subsingleton.elim u v]
    by_cases hvb : v ∈ ball (0 : Fin q → ℝ) 1
    · rwa [injOn_charMap r _ hu hvb he]
    exfalso
    obtain ⟨i, hi⟩ := exists_coord_of_mem_sphere (q := q)
      (mem_sphere.2 (le_antisymm (mem_closedBall.1 hv) (not_lt.1 fun h => hvb (mem_ball.2 h))))
    exact notMem_lowerCells r z (toUnitCube_mem_ball_iff.1 hu)
      (Set.mem_of_eq_of_mem he (cubeMap_mem_lowerCells_of_boundary r z hi))

theorem length_le {q : ℕ} (z : CubeIndex F k q) : z.1.2.1 ≤ n :=
  z.1.2.2.1.length_le.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))

theorem isEmpty_realizationCell {q : ℕ} (hq : n + k < q) : IsEmpty (RealizationCell F k q) :=
  ⟨fun a => a.elim (fun z => by have := length_le z; have := z.2; omega)
    fun h => by have := h.down; omega⟩

theorem finite_realizationCell (F : BurnsideCubeFunctor n) (k q : ℕ) :
    Finite (RealizationCell F k q) :=
  haveI := finite_cubeIndex F k q
  inferInstance

theorem pairwiseDisjoint_cells :
    (univ : Set (Σ q, RealizationCell F k q)).PairwiseDisjoint
      fun a => cellMapEquiv r a.2 '' ball 0 1 := by
  rintro ⟨q, a⟩ - ⟨q', a'⟩ - hne
  refine disjoint_left.2 ?_
  rintro _ ⟨v, hv, rfl⟩ ⟨v', hv', e⟩
  rcases a with z | hq <;> rcases a' with z' | hq'
  · obtain ⟨rfl, hz, -⟩ := cubeMap_injective r (toUnitCube_mem_ball_iff.1 hv')
      (toUnitCube_mem_ball_iff.1 hv) e
    exact hne (by rw [eq_of_heq hz])
  · exact cubeMap_ne_base r z (toUnitCube_mem_ball_iff.1 hv) e.symm
  · exact cubeMap_ne_base r z' (toUnitCube_mem_ball_iff.1 hv') e
  · obtain rfl : q = 0 := hq.down
    obtain rfl : q' = 0 := hq'.down
    obtain ⟨_⟩ := hq
    obtain ⟨_⟩ := hq'
    exact hne rfl

theorem exists_mem_closedCell (w : r.Realization) :
    ∃ (q : ℕ) (a : RealizationCell F k q), w ∈ charMap r a '' closedBall 0 1 := by
  have := Fintype.ofFinite (CubePlus n)
  induction w using Quot.ind with
  | mk b =>
    obtain ⟨b', hb, hr⟩ := r.diagram.exists_reaches_isReduced b
    rw [hb.mk_eq]
    rcases b' with ⟨⟨a, m, c⟩, t, p⟩ | u
    · have hp := hr.2
      obtain rfl | ⟨v, rfl⟩ := eq_star_or_vertex a
      · exact absurd rfl hp
      rcases SphereWedge.exists_mk_or_eq_base p with h | ⟨x, p', rfl⟩
      · exact absurd h hp
      · exact ⟨m + k, .inl (CubeIndex.mk c x rfl), (charMap_image_closedBall r _).symm ▸
          ⟨_, cubeCoords_mem rfl t p', (cellPoint_eq_cubeMap r c x rfl t p').symm⟩⟩
    · exact ⟨0, .inr ⟨rfl⟩, 0, mem_closedBall_self zero_le_one, rfl⟩

theorem mapsTo_cellMapEquiv (q : ℕ) (a : RealizationCell F k q) :
    MapsTo (cellMapEquiv r a) (sphere 0 1)
      (⋃ (j < q) (b : RealizationCell F k j), cellMapEquiv r b '' closedBall 0 1) := by
  intro v hv
  obtain ⟨i, hi⟩ := exists_coord_of_mem_sphere hv
  rcases a with z | hq
  · exact cubeMap_mem_lowerCells_of_boundary r z hi
  · exact absurd hq.down (Fin.pos i).ne'

/-- The realisation as a finite CW complex. -/
instance instCWComplex : CWComplex (univ : Set r.Realization) :=
  CWComplex.mkFinite univ (RealizationCell F k) (fun _ a => cellMapEquiv r a)
    (Filter.eventually_atTop.2 ⟨n + k + 1, fun _ hq => isEmpty_realizationCell hq⟩)
    (fun q => finite_realizationCell F k q) (fun _ _ => rfl)
    (fun _ a => (charMap r a).continuous.continuousOn)
    (fun _ a => continuousOn_cellMapEquiv_symm r a) (pairwiseDisjoint_cells r)
    (mapsTo_cellMapEquiv r)
    (eq_univ_of_forall fun w => by
      obtain ⟨q, a, h⟩ := exists_mem_closedCell r w
      exact mem_iUnion₂.2 ⟨q, a, h⟩)

instance instFinite : RelCWComplex.Finite (univ : Set r.Realization) :=
  CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _

/-- The skeleta are the unions of the closed cells of lower dimension. -/
theorem skeletonLT_eq_lowerCells (q : ℕ) :
    (RelCWComplex.skeletonLT (univ : Set r.Realization) (q : ℕ) : Set r.Realization) =
      lowerCells r q := by
  show RelCWComplex.skeletonLT (univ : Set r.Realization) ((q : ℕ∞)) = lowerCells r q
  rw [CWComplex.coe_skeletonLT]
  ext w
  simp only [mem_iUnion, lowerCells, mem_union, mem_empty_iff_false, false_or]
  exact ⟨fun ⟨j, hj, a, h⟩ => ⟨j, by exact_mod_cast hj, a, h⟩,
    fun ⟨j, hj, a, h⟩ => ⟨j, by exact_mod_cast hj, a, h⟩⟩

end Canon.LinkHomology.RealizationCohomology

end
