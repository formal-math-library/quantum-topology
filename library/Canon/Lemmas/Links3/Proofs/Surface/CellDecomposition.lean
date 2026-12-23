import Canon.Other.Proofs.Manifold.Surface.CellDecomposition
import Canon.Published2.PolygonalPresentation.Cells
import Canon.Topology.PiecewiseLinear.PolytopeDecomposition
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# Cell decompositions of surfaces by polygons are cell decompositions

A `Canon.CellDecomposition` of a closed oriented surface consists of vertices, edges and polygons
with characteristic maps.  These are the cells of a CW decomposition of the surface, which is what
`Topology.CellDecomposition` says of any space.

The surface is the realisation of a `Published2.PolygonalPresentation`: its words list the sides of
the polygons, and every signed letter is on one side. The cells are those of its CW complex.
Conversely, a closed oriented surface that is the realisation of such a presentation is decomposed
into its polygons.

## Main definitions

* `Published3.Links.cellDecomposition`: the CW decomposition.
* `Published3.Links.PolygonDecomposition.homeomorph`: the surface is the realisation of the
  polygonal presentation.
* `Published3.Links.PolygonDecomposition.ofHomeomorph`: the decomposition of the realisation into
  its polygons.

## Main results

* `Published3.Links.PolygonDecomposition.homeomorph_ofHomeomorph`,
  `Published3.Links.PolygonDecomposition.ofHomeomorph_homeomorph`: these two are inverse to each
  other.
* `Published3.Links.PolygonDecomposition.exists_cells_eq_iff`: which CW decompositions of a closed
  oriented surface are decompositions by polygons.
-/

open Metric Set Topology

universe u

noncomputable section

namespace Published3.Links

/-- A homeomorphism of the plane onto the complex numbers takes the open and the closed unit square
to the open and the closed unit disc. -/
theorem exists_homeomorph_square_disc : ∃ h : (Fin 2 → ℝ) ≃ₜ ℂ,
    h '' ball 0 1 = ball 0 1 ∧ h '' closedBall 0 1 = closedBall 0 1 ∧
      h '' sphere 0 1 = sphere 0 1 := by
  let L : (Fin 2 → ℝ) ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq
    (by rw [Module.finrank_fin_fun, Complex.finrank_real_complex])
  have ho : IsOpen (L '' ball 0 1) := L.toHomeomorph.isOpenMap _ isOpen_ball
  obtain ⟨h, h1, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    ((convex_ball (0 : Fin 2 → ℝ) 1).linear_image L.toLinearEquiv.toLinearMap)
    (by
      change (interior (L '' ball 0 1)).Nonempty
      rw [ho.interior_eq]
      exact (nonempty_ball.2 one_pos).image L)
    ((isBounded_ball (x := (0 : Fin 2 → ℝ)) (r := 1)).image L.toContinuousLinearMap)
  have e1 : (L.toHomeomorph.trans h) '' ball 0 1 = ball 0 1 := by
    rw [← h1]
    change (fun x => h (L x)) '' _ = h '' interior (L '' ball 0 1)
    rw [ho.interior_eq, image_image]
  have e2 : (L.toHomeomorph.trans h) '' closedBall 0 1 = closedBall 0 1 := by
    rw [← h2, ← closure_ball _ one_ne_zero]
    change (fun x => h (L x)) '' _ = h '' closure (L '' ball 0 1)
    rw [show closure (L '' ball 0 1) = L '' closure (ball 0 1) from
      (L.toHomeomorph.image_closure _).symm, image_image]
  refine ⟨L.toHomeomorph.trans h, e1, e2, ?_⟩
  rw [← closedBall_sdiff_ball, image_sdiff (Homeomorph.injective _), e1, e2, closedBall_sdiff_ball]

/-- The homeomorphism of the unit square with the unit disc. -/
def squareDisc : (Fin 2 → ℝ) ≃ₜ ℂ := exists_homeomorph_square_disc.choose

theorem squareDisc_image_ball : squareDisc '' ball 0 1 = ball 0 1 :=
  exists_homeomorph_square_disc.choose_spec.1

theorem squareDisc_image_closedBall : squareDisc '' closedBall 0 1 = closedBall 0 1 :=
  exists_homeomorph_square_disc.choose_spec.2.1

theorem squareDisc_image_sphere : squareDisc '' sphere 0 1 = sphere 0 1 :=
  exists_homeomorph_square_disc.choose_spec.2.2

/-- A continuous map of the closed cube to a Hausdorff space which is injective on the open cube and
takes the boundary to other points has a continuous inverse on the image of the open cube. -/
theorem continuousOn_symm_toPartialEquiv {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    {f : (Fin n → ℝ) → X} (hf : ContinuousOn f (closedBall 0 1)) (hi : InjOn f (ball 0 1))
    (hd : Disjoint (f '' sphere 0 1) (f '' ball 0 1)) :
    ContinuousOn (hi.toPartialEquiv f (ball 0 1)).symm
      (hi.toPartialEquiv f (ball 0 1)).target := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' (t ∩ closedBall 0 1), (((isCompact_closedBall _ _).inter_left
    ht).image_of_continuousOn (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  refine ⟨fun ⟨hy, hyt⟩ => ⟨⟨_, ⟨hy, ?_⟩, (hi.toPartialEquiv f (ball 0 1)).right_inv hyt⟩, hyt⟩,
    fun ⟨⟨x, hx, hxy⟩, hyt⟩ => ⟨?_, hyt⟩⟩
  · exact ball_subset_closedBall ((hi.toPartialEquiv f (ball 0 1)).map_target hyt)
  · have hxb : x ∈ ball 0 1 := by
      rw [← closedBall_sdiff_sphere]
      exact ⟨hx.2, fun hs => hd.le_bot ⟨⟨x, hs, hxy⟩, hyt⟩⟩
    rw [mem_preimage, ← hxy]
    exact (congrArg (· ∈ t) ((hi.toPartialEquiv f (ball 0 1)).left_inv hxb)).mpr hx.1

/-- Every point of the unit circle lies on a side of the standard polygon. -/
theorem exists_polygonSidePoint_eq {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ∃ i : Fin n, ∃ t ∈ Ico (0 : ℝ) 1, Canon.polygonSidePoint n i t = z := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  set x : ℝ := Int.fract (Complex.arg z / (2 * Real.pi)) with hx
  have hx0 : 0 ≤ x := Int.fract_nonneg _
  have hx1 : x < 1 := Int.fract_lt_one _
  have hi : ⌊n * x⌋₊ < n := by
    rw [Nat.floor_lt (by positivity)]
    nlinarith
  refine ⟨⟨_, hi⟩, n * x - ⌊n * x⌋₊, ⟨sub_nonneg.2 (Nat.floor_le (by positivity)), by
    linarith [Nat.lt_floor_add_one (n * x)]⟩, ?_⟩
  have e : (⌊n * x⌋₊ + (n * x - ⌊n * x⌋₊)) / n = x := by field_simp; ring
  rw [Canon.polygonSidePoint, Fin.val_mk, e]
  have ha : 2 * Real.pi * x = Complex.arg z - 2 * Real.pi * ⌊Complex.arg z / (2 * Real.pi)⌋ := by
    rw [hx, Int.fract]
    field_simp
  rw [ha]
  have hz' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  have h1 := Complex.norm_mul_exp_arg_mul_I z
  rw [hz', Complex.ofReal_one, one_mul] at h1
  push_cast
  rw [sub_mul, Complex.exp_sub, h1, show (2 * (Real.pi : ℂ) *
    (⌊Complex.arg z / (2 * Real.pi)⌋ : ℂ)) * Complex.I =
      (⌊Complex.arg z / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, div_one]

variable {S : Type u} [TopologicalSpace S] {o : Canon.SurfaceOrientation S}
  (Δ : Canon.CellDecomposition o)

/-- The cells of a decomposition of a surface by polygons: vertices, edges and polygons. -/
abbrev Cell : ℕ → Type u
  | 0 => ULift Δ.gluing.Vertex
  | 1 => ULift Δ.gluing.Edge
  | 2 => ULift Δ.gluing.Face
  | _ + 3 => PEmpty

/-- The characteristic maps of these cells, on cubes. -/
def cellMap : (n : ℕ) → Cell Δ n → (Fin n → ℝ) → S
  | 0, v, _ => Δ.vertex v.down
  | 1, e, x => Δ.edge e.down ((x 0 + 1) / 2)
  | 2, p, x => Δ.face p.down (squareDisc x)
  | _ + 3, i, _ => i.elim

variable {Δ}

/-- The interval of parameters of an edge, as a cube. -/
theorem image_half_ball : (fun x : Fin 1 → ℝ => (x 0 + 1) / 2) '' ball 0 1 = Ioo 0 1 := by
  ext t
  simp only [mem_image, mem_ball_zero_iff, pi_norm_lt_iff one_pos, Fin.forall_fin_one,
    Real.norm_eq_abs, abs_lt, mem_Ioo]
  exact ⟨fun ⟨x, hx, hxt⟩ => ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun ht =>
    ⟨fun _ => 2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩⟩

/-- The closed interval of parameters of an edge, as a cube. -/
theorem image_half_closedBall :
    (fun x : Fin 1 → ℝ => (x 0 + 1) / 2) '' closedBall 0 1 = Icc 0 1 := by
  ext t
  simp only [mem_image, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one,
    Fin.forall_fin_one, Real.norm_eq_abs, abs_le, mem_Icc]
  exact ⟨fun ⟨x, hx, hxt⟩ => ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun ht =>
    ⟨fun _ => 2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩⟩

/-- The ends of the interval of parameters of an edge, as the boundary of a cube. -/
theorem image_half_sphere : (fun x : Fin 1 → ℝ => (x 0 + 1) / 2) '' sphere 0 1 = {0, 1} := by
  have hi : Function.Injective fun x : Fin 1 → ℝ => (x 0 + 1) / 2 := fun x y h =>
    funext fun i => by
      have h' : (x 0 + 1) / 2 = (y 0 + 1) / 2 := h
      rw [Subsingleton.elim i 0]
      linarith
  rw [← closedBall_sdiff_ball, image_sdiff hi, image_half_closedBall, image_half_ball,
    Icc_sdiff_Ioo_same zero_le_one]

theorem image_cellMap_zero (v : Cell Δ 0) :
    cellMap Δ 0 v '' ball 0 1 = {Δ.vertex v.down} :=
  (nonempty_ball.2 one_pos).image_const _

theorem image_cellMap_one (e : Cell Δ 1) (A : Set (Fin 1 → ℝ)) :
    cellMap Δ 1 e '' A = Δ.edge e.down '' ((fun x : Fin 1 → ℝ => (x 0 + 1) / 2) '' A) := by
  rw [image_image]
  rfl

theorem image_cellMap_two (p : Cell Δ 2) (A : Set (Fin 2 → ℝ)) :
    cellMap Δ 2 p '' A = Δ.face p.down '' (squareDisc '' A) := by
  rw [image_image]
  rfl

/-- The open cells of a decomposition by polygons. -/
theorem image_cellMap_ball : ∀ (n : ℕ) (i : Cell Δ n), cellMap Δ n i '' ball 0 1 =
    match n, i with
    | 0, v => {Δ.vertex v.down}
    | 1, e => Δ.edge e.down '' Ioo 0 1
    | 2, p => Δ.face p.down '' ball 0 1
    | _ + 3, i => i.elim
  | 0, v => image_cellMap_zero v
  | 1, e => by rw [image_cellMap_one, image_half_ball]
  | 2, p => by rw [image_cellMap_two, squareDisc_image_ball]
  | _ + 3, i => i.elim

/-- The points of an edge, its ends included, are vertices or points of the open edge. -/
theorem edge_mem {e : Δ.gluing.Edge} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Δ.edge e t ∈ range Δ.vertex ∪ Δ.edge e '' Ioo 0 1 := by
  rcases ht.1.eq_or_lt with rfl | h0
  · exact Or.inl ⟨_, (Δ.edge_zero e).symm⟩
  rcases ht.2.eq_or_lt with rfl | h1
  · exact Or.inl ⟨_, (Δ.edge_one e).symm⟩
  exact Or.inr ⟨t, ⟨h0, h1⟩, rfl⟩

/-- The boundary of a polygon runs along edges. -/
theorem exists_face_eq_edge (p : Δ.gluing.Face) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ∃ e, ∃ t ∈ Icc (0 : ℝ) 1, Δ.face p z = Δ.edge e t := by
  obtain ⟨i, t, ht, rfl⟩ := exists_polygonSidePoint_eq (Δ.gluing.numSides_pos p) hz
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  refine ⟨_, _, ?_, Δ.face_side p i t ht'⟩
  cases (Δ.gluing.side ⟨p, i⟩).2
  exacts [⟨by simpa using ht'.2, by simpa using ht'.1⟩, ht']

/-- The boundary of a cell does not meet the open cell. -/
theorem disjoint_image_sphere : ∀ (n : ℕ) (i : Cell Δ n),
    Disjoint (cellMap Δ n i '' sphere 0 1) (cellMap Δ n i '' ball 0 1)
  | 0, v => by
    rw [sphere_eq_empty_of_subsingleton one_ne_zero, image_empty]
    exact disjoint_bot_left
  | 1, e => by
    rw [image_cellMap_one, image_cellMap_one, image_half_sphere, image_half_ball,
      Set.disjoint_left]
    rintro _ ⟨t, rfl | rfl, rfl⟩
    · rw [Δ.edge_zero]
      exact Δ.vertex_notMem_edge _ _
    · rw [Δ.edge_one]
      exact Δ.vertex_notMem_edge _ _
  | 2, p => by
    rw [image_cellMap_two, image_cellMap_two, squareDisc_image_ball, squareDisc_image_sphere,
      Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ h
    obtain ⟨e, t, ht, he⟩ := exists_face_eq_edge p.down hz
    rw [he] at h
    rcases edge_mem (Δ := Δ) (e := e) ht with ⟨v, hv⟩ | hv
    · exact Δ.vertex_notMem_face v p.down (hv ▸ h)
    · exact (Δ.edge_disjoint_face e p.down).le_bot ⟨hv, h⟩
  | _ + 3, i => PEmpty.elim i

/-- The characteristic maps are continuous on closed cubes. -/
theorem continuousOn_cellMap : ∀ (n : ℕ) (i : Cell Δ n),
    ContinuousOn (cellMap Δ n i) (closedBall 0 1)
  | 0, _ => continuousOn_const
  | 1, e => (Δ.continuousOn_edge e.down).comp (by fun_prop) fun x hx =>
    image_half_closedBall ▸ mem_image_of_mem _ hx
  | 2, p => (Δ.continuousOn_face p.down).comp squareDisc.continuous.continuousOn fun x hx =>
    squareDisc_image_closedBall ▸ mem_image_of_mem _ hx
  | _ + 3, i => i.elim

/-- The characteristic maps are injective on open cubes. -/
theorem injOn_cellMap : ∀ (n : ℕ) (i : Cell Δ n), InjOn (cellMap Δ n i) (ball 0 1)
  | 0, _ => fun _ _ _ _ _ => Subsingleton.elim _ _
  | 1, e => (Δ.edge_injOn e.down).comp
    (fun x _ y _ h => funext fun i => by
      have h' : (x 0 + 1) / 2 = (y 0 + 1) / 2 := h
      rw [Subsingleton.elim i 0]
      linarith)
    fun x hx => image_half_ball ▸ mem_image_of_mem _ hx
  | 2, p => (Δ.face_injOn p.down).comp squareDisc.injective.injOn fun x hx =>
    squareDisc_image_ball ▸ mem_image_of_mem _ hx
  | _ + 3, i => i.elim

/-- The open cells are pairwise disjoint. -/
theorem disjoint_image_cellMap {a b : Σ n, Cell Δ n} (hab : a ≠ b) :
    Disjoint (cellMap Δ a.1 a.2 '' ball 0 1) (cellMap Δ b.1 b.2 '' ball 0 1) := by
  rw [image_cellMap_ball, image_cellMap_ball]
  match a, b with
  | ⟨0, v⟩, ⟨0, w⟩ =>
    exact disjoint_singleton.2 fun h =>
      hab (congrArg (Sigma.mk 0) (ULift.down_injective (Δ.vertex_injective h)))
  | ⟨0, v⟩, ⟨1, e⟩ => exact disjoint_singleton_left.2 (Δ.vertex_notMem_edge _ _)
  | ⟨0, v⟩, ⟨2, p⟩ => exact disjoint_singleton_left.2 (Δ.vertex_notMem_face _ _)
  | ⟨1, e⟩, ⟨0, v⟩ => exact disjoint_singleton_right.2 (Δ.vertex_notMem_edge _ _)
  | ⟨1, e⟩, ⟨1, e'⟩ =>
    exact Δ.edge_disjoint _ _ fun h => hab (congrArg (Sigma.mk 1) (ULift.down_injective h))
  | ⟨1, e⟩, ⟨2, p⟩ => exact Δ.edge_disjoint_face _ _
  | ⟨2, p⟩, ⟨0, v⟩ => exact disjoint_singleton_right.2 (Δ.vertex_notMem_face _ _)
  | ⟨2, p⟩, ⟨1, e⟩ => exact (Δ.edge_disjoint_face _ _).symm
  | ⟨2, p⟩, ⟨2, p'⟩ =>
    exact Δ.face_disjoint _ _ fun h => hab (congrArg (Sigma.mk 2) (ULift.down_injective h))
  | ⟨_ + 3, i⟩, _ => exact i.elim
  | _, ⟨_ + 3, i⟩ => exact i.elim

/-- The boundary of a cell lies in cells of lower dimension. -/
theorem mapsTo_cellMap : ∀ (n : ℕ) (i : Cell Δ n), MapsTo (cellMap Δ n i) (sphere 0 1)
    (⋃ (m < n) (j : Cell Δ m), cellMap Δ m j '' closedBall 0 1)
  | 0, v => by
    rw [sphere_eq_empty_of_subsingleton one_ne_zero]
    exact mapsTo_empty _ _
  | 1, e => fun x hx => by
    have h : cellMap Δ 1 e x ∈ Δ.edge e.down '' {0, 1} := by
      rw [← image_half_sphere, ← image_cellMap_one]
      exact mem_image_of_mem _ hx
    obtain ⟨v, hv⟩ : ∃ v, cellMap Δ 1 e x = Δ.vertex v := by
      obtain ⟨t, rfl | rfl, ht⟩ := h
      exacts [⟨_, ht.symm.trans (Δ.edge_zero _)⟩, ⟨_, ht.symm.trans (Δ.edge_one _)⟩]
    exact mem_iUnion₂.2 ⟨0, one_pos, mem_iUnion.2 ⟨⟨v⟩, 0, mem_closedBall_self zero_le_one,
      hv.symm⟩⟩
  | 2, p => fun x hx => by
    obtain ⟨e, t, ht, he⟩ := exists_face_eq_edge p.down
      (squareDisc_image_sphere ▸ mem_image_of_mem _ hx)
    refine mem_iUnion₂.2 ⟨1, one_lt_two, mem_iUnion.2 ⟨⟨e⟩, ?_⟩⟩
    rw [image_cellMap_one, image_half_closedBall]
    exact ⟨t, ht, he.symm⟩
  | _ + 3, i => i.elim

variable (Δ)

/-- Every point lies in an open cell. -/
theorem exists_mem_image_cellMap (x : S) :
    ∃ (n : ℕ) (i : Cell Δ n), x ∈ cellMap Δ n i '' ball 0 1 := by
  rcases Δ.covers x with (⟨v, rfl⟩ | h) | h
  · exact ⟨0, ⟨v⟩, (image_cellMap_ball 0 ⟨v⟩).ge rfl⟩
  · obtain ⟨e, he⟩ := mem_iUnion.1 h
    exact ⟨1, ⟨e⟩, (image_cellMap_ball 1 ⟨e⟩).ge he⟩
  · obtain ⟨p, hp⟩ := mem_iUnion.1 h
    exact ⟨2, ⟨p⟩, (image_cellMap_ball 2 ⟨p⟩).ge hp⟩

/-- **A decomposition of a closed oriented surface by polygons is a cell decomposition**, with the
same vertices, edges and polygons as cells. -/
@[instance_reducible]
def cellDecomposition : Topology.CellDecomposition S :=
  haveI := Δ.isClosedSurface.t2Space
  CWComplex.mkFinite (univ : Set S) (Cell Δ)
    (fun n i => (injOn_cellMap n i).toPartialEquiv (cellMap Δ n i) (ball 0 1))
    (Filter.eventually_atTop.2 ⟨3, fun n hn => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact ⟨fun i => i.elim⟩⟩)
    (fun n => match n with
      | 0 => inferInstanceAs (Finite (ULift Δ.gluing.Vertex))
      | 1 => inferInstanceAs (Finite (ULift Δ.gluing.Edge))
      | 2 => inferInstanceAs (Finite (ULift Δ.gluing.Face))
      | _ + 3 => inferInstanceAs (Finite PEmpty))
    (fun _ _ => rfl) continuousOn_cellMap
    (fun n i => continuousOn_symm_toPartialEquiv (continuousOn_cellMap n i) (injOn_cellMap n i)
      (disjoint_image_sphere n i))
    (fun _ _ _ _ hab => disjoint_image_cellMap hab) mapsTo_cellMap
    (eq_univ_of_forall fun x => by
      obtain ⟨n, i, h⟩ := exists_mem_image_cellMap Δ x
      exact mem_iUnion₂.2 ⟨n, i, image_mono ball_subset_closedBall h⟩)

/-- The cells of the cell decomposition are the vertices, the open edges and the open polygons. -/
theorem mem_cells_cellDecomposition_iff {n : ℕ} {A : Set S} :
    (n, A) ∈ Topology.CellDecomposition.cells (cellDecomposition Δ) ↔
      (n = 0 ∧ ∃ v, {Δ.vertex v} = A) ∨ (n = 1 ∧ ∃ e, Δ.edge e '' Ioo 0 1 = A) ∨
        (n = 2 ∧ ∃ p, Δ.face p '' ball 0 1 = A) := by
  have h : (n, A) ∈ Topology.CellDecomposition.cells (cellDecomposition Δ) ↔
      ∃ i : Cell Δ n, cellMap Δ n i '' ball 0 1 = A := Iff.rfl
  simp only [h, image_cellMap_ball]
  match n with
  | 0 => simp [ULift.exists]
  | 1 => simp [ULift.exists]
  | 2 => simp [ULift.exists]
  | n + 3 => simp

namespace PolygonDecomposition

open Published2 Published2.PolygonalPresentation Surface

section Gluing

variable (G : Canon.PolygonGluing)

/-- The official polygonal presentation of a gluing: the letters are the edges. -/
def presentation : PolygonalPresentation G.Face G.Edge where
  word p := List.ofFn fun i => G.side ⟨p, i⟩
  word_ne_nil p h := by
    have h1 := congrArg List.length h
    rw [List.length_ofFn, List.length_nil] at h1
    exact (G.numSides_pos p).ne' h1

variable {G}

/-- The sides of the official presentation are the sides of the polygons. -/
def sideEquiv : (presentation G).Side ≃ Σ p : G.Face, Fin (G.numSides p) :=
  Equiv.sigmaCongrRight fun _ => finCongr List.length_ofFn

/-- The signed letter of a side is its oriented edge. -/
theorem label_eq (s : (presentation G).Side) : s.label = G.side (sideEquiv s) :=
  List.getElem_ofFn _

/-- Every signed letter is on one side. -/
def labelEquiv : (presentation G).Side ≃ G.Edge × Bool := sideEquiv.trans G.side

/-- This bijection gives the signed letter. -/
theorem labelEquiv_apply (s : (presentation G).Side) : labelEquiv s = s.label := (label_eq s).symm

/-- The side with a given signed letter. -/
theorem label_symm (d : G.Edge × Bool) : (labelEquiv.symm d).label = d := by
  rw [← labelEquiv_apply, Equiv.apply_symm_apply]

/-- The points of a side. -/
theorem polygonSidePoint_eq (s : (presentation G).Side) (t : ℝ) :
    Canon.polygonSidePoint (G.numSides s.1) (sideEquiv s).2 t = (s.point t).2 := by
  have hn : ((presentation G).word s.1).length = G.numSides s.1 := List.length_ofFn
  rw [Canon.polygonSidePoint, ← hn, ← Circle.coe_exp]
  rfl

/-- The side that follows a side begins where the side ends. -/
theorem point_one (s : (presentation G).Side) :
    s.point 1 = (labelEquiv.symm (G.next s.label)).point 0 := by
  obtain ⟨p, i⟩ := s
  have hn : ((presentation G).word p).length = G.numSides p := List.length_ofFn
  have h : labelEquiv.symm (G.next (Side.label (P := presentation G) ⟨p, i⟩)) =
      ⟨p, (finRotate _ (i.cast hn)).cast hn.symm⟩ := by
    rw [Equiv.symm_apply_eq, labelEquiv_apply, label_eq, label_eq, sideEquiv]
    exact G.next_side p (i.cast hn)
  rw [h]
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  rw [coe_point, coe_point]
  have : NeZero (G.numSides p) := ⟨(G.numSides_pos p).ne'⟩
  have h1 : ((finRotate _ (i.cast hn)).cast hn.symm : ℕ) =
      ((i : ℕ) + 1) % ((presentation G).word p).length := by
    rw [Fin.val_cast, finRotate_apply, Fin.val_add, Fin.val_cast]
    refine Eq.trans ?_ (congrArg (((i : ℕ) + 1) % ·) hn.symm)
    simp
  change rim _ ((i : ℕ) + 1) = rim _ (((finRotate _ (i.cast hn)).cast hn.symm : ℕ) + 0)
  rw [h1, rim_mod_add (by rw [hn]; exact (G.numSides_pos p).ne'), Nat.cast_succ, add_zero]

/-- The corner at which an oriented edge begins, in its polygon. -/
def corner (d : G.Edge × Bool) : Σ _ : G.Face, closedBall (0 : ℂ) 1 := (labelEquiv.symm d).point 0

/-- A side begins at the corner of its signed letter. -/
theorem point_zero (s : (presentation G).Side) : s.point 0 = corner s.label := by
  rw [corner, ← labelEquiv_apply, Equiv.symm_apply_apply]

/-- The ends of a side that is run in the direction of its letter. -/
theorem exists_along_eq_corner (s : (presentation G).Side) (b : Bool) :
    ∃ d, s.along (cond b 0 1) = corner d ∧ G.origin d = G.origin (s.label.1, b) := by
  have h : ∀ c : Bool, s.label.2 = c → s.label = (s.label.1, c) := fun c hc => Prod.ext rfl hc
  have h1 : G.origin (G.next s.label) = G.origin (s.label.1, !s.label.2) :=
    (G.origin_reverse _).symm
  rcases hs : s.label.2 with _ | _ <;> rw [hs] at h1 <;> cases b
  · exact ⟨s.label, by simp [Side.along, hs, point_zero], by rw [← h _ hs]⟩
  · exact ⟨_, by simp [Side.along, hs, point_one, corner], h1⟩
  · exact ⟨_, by simp [Side.along, hs, point_one, corner], h1⟩
  · exact ⟨s.label, by simp [Side.along, hs, point_zero], by rw [← h _ hs]⟩

/-- Different oriented edges begin at different corners. -/
theorem corner_injective : Function.Injective (corner (G := G)) := by
  intro d e h
  obtain ⟨⟨p, i⟩, rfl⟩ := labelEquiv.surjective d
  obtain ⟨⟨q, j⟩, rfl⟩ := labelEquiv.surjective e
  rw [corner, corner, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  obtain rfl : p = q := congrArg Sigma.fst h
  have h' := congrArg (fun x => (x.2 : ℂ)) h
  rw [coe_point, coe_point, add_zero, add_zero] at h'
  obtain ⟨m, hm⟩ := (rim_eq_rim_iff i.pos.ne').1 h'
  have hi := i.2
  have hj := j.2
  dsimp only at hm
  have : ((i : ℕ) : ℤ) = (j : ℕ) + m * (((presentation G).word p).length : ℤ) := by
    exact_mod_cast hm
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  rw [hm0, zero_mul, add_zero] at this
  rw [Fin.ext (by exact_mod_cast this : (i : ℕ) = j)]

/-- A point of a side is a corner exactly if it is an end, and then the oriented edges that begin
there have the initial point of the letter, run in the direction away from this end. -/
theorem along_eq_corner_iff (s : (presentation G).Side) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (v : G.Vertex) : (∃ d, s.along t = corner d ∧ G.origin d = v) ↔
      ∃ b, t = cond b 0 1 ∧ G.origin (s.label.1, b) = v := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    have h01 : t = 0 ∨ t = 1 := by
      by_contra! h
      obtain ⟨u, hu, h0⟩ := exists_point_eq_along (labelEquiv.symm d)
      obtain ⟨-, rfl⟩ := eq_of_along_eq ⟨ht.1.lt_of_ne' h.1, ht.2.lt_of_ne h.2⟩
        (by rcases hu with rfl | rfl <;> simp) (hd.trans h0)
      tauto
    obtain ⟨b, rfl⟩ : ∃ b : Bool, t = cond b 0 1 := by
      rcases h01 with rfl | rfl
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    obtain ⟨e, he, he'⟩ := exists_along_eq_corner s b
    exact ⟨b, rfl, by rw [← he', corner_injective (he.symm.trans hd)]⟩
  · rintro ⟨b, rfl, rfl⟩
    exact exists_along_eq_corner s b

/-- **The vertices of a gluing are those of the official surface**: two corners are glued exactly if
the oriented edges that begin there have the same initial point. -/
theorem mk_corner_eq_iff {d e : G.Edge × Bool} :
    Quot.mk (presentation G).Glue (corner d) = Quot.mk _ (corner e) ↔ G.origin d = G.origin e := by
  constructor
  · intro h
    let f : (presentation G).Realisation → Set G.Vertex :=
      Quot.lift (fun x => {v | ∃ d, x = corner d ∧ G.origin d = v}) (by
        intro x y hxy
        obtain ⟨s, s', hs, t, ht, rfl, rfl⟩ := glue_iff.1 hxy
        ext v
        simp only [mem_ofPred_eq, along_eq_corner_iff _ ht, hs])
    have hf : ∀ d : G.Edge × Bool, f (Quot.mk _ (corner d)) = {G.origin d} := fun d =>
      eq_singleton_iff_unique_mem.2 ⟨⟨d, rfl, rfl⟩, by
        rintro _ ⟨e, he, rfl⟩
        rw [corner_injective he]⟩
    exact singleton_injective ((hf d).symm.trans ((congrArg f h).trans (hf e)))
  · intro h
    have h1 : ∀ d : G.Edge × Bool, Quot.mk (presentation G).Glue (corner (G.aroundVertex d)) =
        Quot.mk _ (corner d) := fun d => by
      refine (Quot.sound ?_).symm
      have := Glue.inverse (labelEquiv.symm d) (labelEquiv.symm (G.reverse d))
        (by simp [label_symm]) 0 ⟨le_rfl, zero_le_one⟩
      rw [sub_zero, point_one, label_symm] at this
      exact this
    have h2 : G.aroundVertex.SameCycle d e := Quotient.exact h
    clear h
    obtain ⟨n, rfl⟩ := h2
    induction n with
    | zero => rfl
    | succ n ih => rwa [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, h1]
    | pred n ih =>
      rwa [← h1 ((G.aroundVertex ^ (-(n : ℤ) - 1)) d), ← Equiv.Perm.mul_apply, ← zpow_one_add,
        add_sub_cancel]

end Gluing

section Surface

variable {S : Type u} [TopologicalSpace S] {o : Canon.SurfaceOrientation S}
  (Δ : Canon.CellDecomposition o)

variable {Δ} in
/-- The polygons run along the edges in the direction of the letters. -/
theorem face_along (s : (presentation Δ.gluing).Side) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Δ.face (s.along t).1 (s.along t).2 = Δ.edge s.label.1 t := by
  have hs := Δ.face_side s.1 (sideEquiv s).2 (if s.label.2 then t else 1 - t) (by
    split_ifs
    exacts [ht, ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩])
  rw [polygonSidePoint_eq] at hs
  refine hs.trans ?_
  have h2 : Δ.gluing.side ⟨s.1, (sideEquiv s).2⟩ = s.label := (label_eq s).symm
  rw [h2]
  cases s.label.2 <;> simp

/-- The map from the official surface that the polygons induce. -/
def toSurface : (presentation Δ.gluing).Realisation → S :=
  Quot.lift (fun x => Δ.face x.1 x.2) fun _ _ h => by
    obtain ⟨s, s', hs, t, ht, rfl, rfl⟩ := glue_iff.1 h
    rw [face_along s ht, face_along s' ht, hs]

variable {Δ} in
/-- This map is continuous. -/
theorem continuous_toSurface : Continuous (toSurface Δ) :=
  continuous_quot_lift _ <| continuous_sigma fun p =>
    continuousOn_iff_continuous_domRestrict.1 (Δ.continuousOn_face p)

variable {Δ} in
/-- It takes the corners to the vertices. -/
theorem toSurface_corner (d : Δ.gluing.Edge × Bool) :
    toSurface Δ (Quot.mk _ (corner d)) = Δ.vertex (Δ.gluing.origin d) := by
  obtain ⟨e, he, he'⟩ := exists_along_eq_corner (labelEquiv.symm d) d.2
  rw [label_symm] at he'
  rw [mk_corner_eq_iff.2 he'.symm, ← he]
  refine (face_along _ (by cases d.2 <;> simp)).trans ?_
  rw [label_symm]
  obtain ⟨a, b⟩ := d
  cases b
  · exact Δ.edge_one a
  · exact Δ.edge_zero a

variable {Δ} in
/-- It is injective: the cells of a decomposition are disjoint. -/
theorem injective_toSurface : Function.Injective (toSurface Δ) := by
  have hb : ∀ {x : Σ _ : Δ.gluing.Face, closedBall (0 : ℂ) 1}, ¬ ‖(x.2 : ℂ)‖ < 1 →
      ∃ s : (presentation Δ.gluing).Side, ∃ t ∈ Icc (0 : ℝ) 1, x = s.along t := fun {x} hx =>
    exists_along_eq ((mem_closedBall_zero_iff.1 x.2.2).antisymm (not_lt.1 hx))
  -- A point inside a polygon is not on an edge.
  have h1 : ∀ (x : Σ _ : Δ.gluing.Face, closedBall (0 : ℂ) 1)
      (s : (presentation Δ.gluing).Side) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ‖(x.2 : ℂ)‖ < 1 →
      Δ.face x.1 x.2 ≠ Δ.edge s.label.1 t := fun x s t ht hx h => by
    have hx' : Δ.face x.1 x.2 ∈ Δ.face x.1 '' ball 0 1 :=
      mem_image_of_mem _ (mem_ball_zero_iff.2 hx)
    rcases edge_mem (Δ := Δ) (e := s.label.1) ht with ⟨v, hv⟩ | hv
    · exact Δ.vertex_notMem_face v x.1 (by rwa [hv, ← h])
    · exact (Δ.edge_disjoint_face _ _).le_bot ⟨hv, h ▸ hx'⟩
  rintro ⟨x⟩ ⟨y⟩ (h : Δ.face x.1 x.2 = Δ.face y.1 y.2)
  by_cases hx : ‖(x.2 : ℂ)‖ < 1 <;> by_cases hy : ‖(y.2 : ℂ)‖ < 1
  · obtain ⟨p, z⟩ := x
    obtain ⟨q, w⟩ := y
    rw [← mem_ball_zero_iff] at hx hy
    obtain rfl : p = q := by
      by_contra hpq
      exact (Δ.face_disjoint p q hpq).ne_of_mem (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) h
    obtain rfl : z = w := Subtype.ext (Δ.face_injOn p hx hy h)
    rfl
  · obtain ⟨s, t, ht, rfl⟩ := hb hy
    exact absurd (h.trans (face_along s ht)) (h1 x s t ht hx)
  · obtain ⟨s, t, ht, rfl⟩ := hb hx
    exact absurd (h.symm.trans (face_along s ht)) (h1 y s t ht hy)
  · obtain ⟨s, t, ht, rfl⟩ := hb hx
    obtain ⟨r, u, hu, rfl⟩ := hb hy
    have he : ∀ (s : (presentation Δ.gluing).Side) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        t ∈ Ioo (0 : ℝ) 1 ∨ ∃ d, s.along t = corner d := fun s t ht => by
      rcases ht.1.eq_or_lt with rfl | h0
      · exact .inr ((exists_along_eq_corner s true).imp fun _ h => h.1)
      rcases ht.2.eq_or_lt with rfl | h1
      · exact .inr ((exists_along_eq_corner s false).imp fun _ h => h.1)
      exact .inl ⟨h0, h1⟩
    -- An end of a side is not inside another one.
    have h2 : ∀ (s : (presentation Δ.gluing).Side) {t : ℝ} (d : Δ.gluing.Edge × Bool),
        t ∈ Ioo (0 : ℝ) 1 → Δ.face (s.along t).1 (s.along t).2 ≠ Δ.face (corner d).1 (corner d).2 :=
      fun s t d ht h => Δ.vertex_notMem_edge (Δ.gluing.origin d) s.label.1
        ⟨t, ht, (face_along s (Ioo_subset_Icc_self ht)).symm.trans (h.trans (toSurface_corner d))⟩
    rcases he s ht with ht' | ⟨d, hd⟩ <;> rcases he r hu with hu' | ⟨e, he⟩
    · rw [face_along s ht, face_along r hu] at h
      have hl : s.label.1 = r.label.1 := by
        by_contra hl
        exact (Δ.edge_disjoint _ _ hl).ne_of_mem (mem_image_of_mem _ ht') (mem_image_of_mem _ hu') h
      rw [hl] at h
      obtain rfl := Δ.edge_injOn _ ht' hu' h
      exact Quot.sound (glue_iff.2 ⟨s, r, hl, t, ht, rfl, rfl⟩)
    · rw [he] at h
      exact absurd h (h2 s e ht')
    · rw [hd] at h
      exact absurd h.symm (h2 r d hu')
    · rw [hd, he] at h ⊢
      exact mk_corner_eq_iff.2 (Δ.vertex_injective
        ((toSurface_corner d).symm.trans (h.trans (toSurface_corner e))))

variable {Δ} in
/-- It is surjective: the cells of a decomposition cover the surface. -/
theorem surjective_toSurface : Function.Surjective (toSurface Δ) := fun x => by
  rcases Δ.covers x with (⟨v, rfl⟩ | h) | h
  · obtain ⟨d, rfl⟩ := Quotient.exists_rep v
    exact ⟨_, toSurface_corner d⟩
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
    exact ⟨Quot.mk _ ((labelEquiv.symm (e, true)).along t),
      (face_along _ (Ioo_subset_Icc_self ht)).trans (by rw [label_symm])⟩
  · obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 h
    exact ⟨Quot.mk _ ⟨p, z, ball_subset_closedBall hz⟩, rfl⟩

/-- **The surface is the official one**: the polygons of a decomposition give a homeomorphism from
the realisation of its polygonal presentation. -/
def homeomorph : (presentation Δ.gluing).Realisation ≃ₜ S :=
  haveI := Δ.isClosedSurface.t2Space
  have : CompactSpace (presentation Δ.gluing).Realisation :=
    inferInstanceAs (CompactSpace (Quot (presentation Δ.gluing).Glue))
  Continuous.homeoOfEquivCompactToT2
    (f := .ofBijective (toSurface Δ) ⟨injective_toSurface, surjective_toSurface⟩)
    continuous_toSurface

end Surface

section Converse

variable {S : Type u} [TopologicalSpace S] {o : Canon.SurfaceOrientation S}

/-- The map of a polygon to a space onto which the official surface is mapped. -/
def polygonMap {ι L : Type*} {P : PolygonalPresentation ι L} (φ : P.Realisation → S) (i : ι)
    (z : ℂ) : S :=
  open Classical in
  φ (Quot.mk _ ⟨i, if h : z ∈ closedBall (0 : ℂ) 1 then ⟨z, h⟩ else ⟨0, by simp⟩⟩)

omit [TopologicalSpace S] in
/-- The points of the polygon. -/
theorem polygonMap_of_mem {ι L : Type*} {P : PolygonalPresentation ι L} (φ : P.Realisation → S)
    (i : ι) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    polygonMap φ i z = φ (Quot.mk _ ⟨i, z, hz⟩) := by
  rw [polygonMap, dif_pos hz]

variable {G : Canon.PolygonGluing} (hS : Canon.IsClosedTopologicalManifold 2 S)
  (φ : (presentation G).Realisation ≃ₜ S)
  (hφ : ∀ p, ∀ z ∈ ball (0 : ℂ) 1, o.IsPositiveAt (polygonMap φ p) z)

/-- **Every official closed oriented surface has the decomposition into its polygons.** -/
def ofHomeomorph : Canon.CellDecomposition o where
  isClosedSurface := hS
  gluing := G
  vertex := Quotient.lift (fun d => φ (Quot.mk _ (corner d)))
    fun _ _ h => congrArg φ (mk_corner_eq_iff.2 (Quotient.sound h))
  edge e t := φ (Quot.mk _ ((labelEquiv.symm (e, true)).along t))
  face := polygonMap φ
  vertex_injective v w h := by
    induction v, w using Quotient.inductionOn₂ with | _ d e
    exact mk_corner_eq_iff.1 (φ.injective h)
  continuousOn_edge e :=
    (φ.continuous.comp (continuous_quot_mk.comp (continuous_along _))).continuousOn
  edge_zero e := by
    obtain ⟨d, hd, hd'⟩ := exists_along_eq_corner (labelEquiv.symm (e, true)) true
    rw [label_symm] at hd'
    rw [← hd']
    exact congrArg (fun x => φ (Quot.mk _ x)) hd
  edge_one e := by
    obtain ⟨d, hd, hd'⟩ := exists_along_eq_corner (labelEquiv.symm (e, true)) false
    rw [label_symm] at hd'
    rw [← hd']
    exact congrArg (fun x => φ (Quot.mk _ x)) hd
  edge_injOn e t ht u hu h := by
    obtain ⟨r, -, hr⟩ := (mk_along_eq_mk_iff ht).1 (φ.injective h)
    exact (eq_of_along_eq hu (Ioo_subset_Icc_self ht) hr).2.symm
  continuousOn_face p := by
    refine continuousOn_iff_continuous_domRestrict.2 (Continuous.congr (φ.continuous.comp
      (continuous_quot_mk.comp (continuous_sigmaMk
        (σ := fun _ : G.Face => closedBall (0 : ℂ) 1) (i := p)))) fun z => ?_)
    exact (polygonMap_of_mem φ p z.2).symm
  face_injOn p z hz w hw h := by
    rw [polygonMap_of_mem φ p (ball_subset_closedBall hz),
      polygonMap_of_mem φ p (ball_subset_closedBall hw)] at h
    have := (mk_eq_mk_iff_of_norm_lt (mem_ball_zero_iff.1 hz)).1 (φ.injective h)
    exact congrArg (fun x => (x.2 : ℂ)) this
  face_positive := hφ
  face_side p i t ht := by
    let s : (presentation G).Side := sideEquiv.symm ⟨p, i⟩
    have hp : Canon.polygonSidePoint (G.numSides p) i t = (s.point t).2 := polygonSidePoint_eq s t
    have hl : G.side ⟨p, i⟩ = s.label := (label_eq s).symm
    rw [hl, hp, polygonMap_of_mem φ _ (s.point t).2.2]
    refine congrArg φ (Quot.sound (glue_iff.2 ⟨s, labelEquiv.symm (s.label.1, true),
      by rw [label_symm], _, ?_, ?_, rfl⟩))
    · cases s.label.2
      exacts [⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, ht]
    · unfold Side.along
      cases s.label.2 <;> simp <;> rfl
  covers x := by
    obtain ⟨⟨p, z⟩, rfl⟩ := φ.surjective x
    by_cases hz : ‖(z : ℂ)‖ < 1
    · exact .inr (mem_iUnion.2 ⟨p, z, mem_ball_zero_iff.2 hz, polygonMap_of_mem φ p z.2⟩)
    obtain ⟨s, t, ht, h⟩ := exists_along_eq (P := presentation G) (x := ⟨p, z⟩)
      ((mem_closedBall_zero_iff.1 z.2).antisymm (not_lt.1 hz))
    rw [h]
    by_cases h01 : ∃ b, t = cond b 0 1
    · obtain ⟨b, rfl⟩ := h01
      obtain ⟨d, hd, -⟩ := exists_along_eq_corner s b
      exact .inl (.inl ⟨G.origin d, congrArg (fun x => φ (Quot.mk _ x)) hd.symm⟩)
    · refine .inl (.inr (mem_iUnion.2 ⟨s.label.1, t, ⟨ht.1.lt_of_ne' fun h => h01 ⟨true, h⟩,
        ht.2.lt_of_ne fun h => h01 ⟨false, h⟩⟩, congrArg φ (Quot.sound (glue_iff.2
          ⟨labelEquiv.symm (s.label.1, true), s, by rw [label_symm], t, ht, rfl, rfl⟩))⟩))
  vertex_notMem_edge v e := by
    induction v using Quotient.inductionOn with | _ d
    rintro ⟨t, ht, h⟩
    exact mk_along_ne_mk_point ht (φ.injective h)
  vertex_notMem_face v p := by
    induction v using Quotient.inductionOn with | _ d
    rintro ⟨z, hz, h⟩
    rw [polygonMap_of_mem φ p (ball_subset_closedBall hz)] at h
    have := (mk_eq_mk_iff_of_norm_lt (mem_ball_zero_iff.1 hz)).1 (φ.injective h)
    refine (mem_ball_zero_iff.1 hz).ne ((congrArg (fun x => ‖(x.2 : ℂ)‖) this).trans ?_)
    exact Circle.norm_coe _
  edge_disjoint e e' h := by
    refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, h'⟩
    obtain ⟨r, hr, hr'⟩ := (mk_along_eq_mk_iff hu).1 (φ.injective h')
    obtain ⟨rfl, -⟩ := eq_of_along_eq ht (Ioo_subset_Icc_self hu) hr'
    rw [label_symm, label_symm] at hr
    exact h hr
  edge_disjoint_face e p := by
    refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨z, hz, h⟩
    rw [polygonMap_of_mem φ p (ball_subset_closedBall hz)] at h
    have := (mk_eq_mk_iff_of_norm_lt (mem_ball_zero_iff.1 hz)).1 (φ.injective h)
    exact (mem_ball_zero_iff.1 hz).ne ((congrArg (fun x => ‖(x.2 : ℂ)‖) this).trans
      (norm_along _ _))
  face_disjoint p q h := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h'⟩
    rw [polygonMap_of_mem φ p (ball_subset_closedBall hz),
      polygonMap_of_mem φ q (ball_subset_closedBall hw)] at h'
    exact h (congrArg Sigma.fst
      ((mk_eq_mk_iff_of_norm_lt (mem_ball_zero_iff.1 hw)).1 (φ.injective h'))).symm

/-- The official surface of this decomposition is the given one. -/
theorem homeomorph_ofHomeomorph : homeomorph (ofHomeomorph hS φ hφ) = φ := by
  ext ⟨p, z⟩
  exact polygonMap_of_mem φ p z.2

end Converse

section Gluing

variable {ι L : Type} [Finite ι] (P : PolygonalPresentation ι L)
  (hP : Function.Bijective (Side.label (P := P)))

/-- The gluing of an official polygonal presentation with one side for every signed letter. -/
def gluing : Canon.PolygonGluing :=
  have : Finite L := .of_surjective (fun s : P.Side => s.label.1) fun a =>
    (hP.2 (a, true)).imp fun _ h => congrArg Prod.fst h
  { Face := ι
    Edge := L
    fintypeFace := Fintype.ofFinite ι
    fintypeEdge := Fintype.ofFinite L
    decEqEdge := Classical.decEq L
    numSides := fun i => (P.word i).length
    numSides_pos := fun i => List.length_pos_iff.2 (P.word_ne_nil i)
    side := .ofBijective _ hP }

/-- The official presentation of this gluing is the given one. -/
theorem presentation_gluing : presentation (gluing P hP) = P := by
  have h {w w' : ι → List (L × Bool)} (hw hw') (e : w = w') :
      PolygonalPresentation.mk w hw = ⟨w', hw'⟩ := by
    subst e
    rfl
  exact h _ _ (funext fun i => List.ofFn_getElem (xs := P.word i))

include hP in
/-- The official polygonal presentations with one side for every signed letter are those of the
gluings. -/
theorem of_presentation {p : ∀ {ι L : Type}, PolygonalPresentation ι L → Prop}
    (h : ∀ G : Canon.PolygonGluing, p (presentation G)) : p P :=
  presentation_gluing P hP ▸ (h (gluing P hP) : p (ι := ι) (L := L) _)

end Gluing

section Cells

variable {ι L : Type u} {P : PolygonalPresentation ι L}

/-- The cells of the official surface: the corners, the open sides and the open polygons. -/
theorem mem_cells_iff {n : ℕ} {A : Set P.Realisation} :
    (n, A) ∈ Topology.CellDecomposition.cells P.cwComplex ↔
      (n = 0 ∧ ∃ s : P.Side, {Quot.mk _ (s.point 0)} = A) ∨
        (n = 1 ∧ ∃ s : P.Side, (fun t => Quot.mk P.Glue (s.along t)) '' Ioo 0 1 = A) ∨
          (n = 2 ∧ ∃ i, polygonMap (P := P) id i '' ball 0 1 = A) := by
  have h : (n, A) ∈ Topology.CellDecomposition.cells P.cwComplex ↔
      ∃ i : P.CellIndex n, Published2.PolygonalPresentation.cellMap n i '' ball 0 1 = A := Iff.rfl
  rw [h]
  match n with
  | 0 =>
    have h0 : ∀ v : P.CellIndex 0, Published2.PolygonalPresentation.cellMap 0 v '' ball 0 1 =
        {v.1} := fun v => (nonempty_ball.2 one_pos).image_const _
    simp only [h0, zero_ne_one, OfNat.zero_ne_ofNat, false_and, or_false, true_and]
    exact ⟨fun ⟨⟨_, s, rfl⟩, hv⟩ => ⟨s, hv⟩, fun ⟨s, hs⟩ => ⟨⟨_, s, rfl⟩, hs⟩⟩
  | 1 =>
    have h1 : ∀ (s : P.Side) (a : P.CellIndex 1), s.label.1 = a.1 →
        Published2.PolygonalPresentation.cellMap 1 a '' ball 0 1 =
          (fun t => Quot.mk P.Glue (s.along t)) '' Ioo 0 1 := fun s a hs => by
      rw [← image_half_ball, image_image]
      exact image_congr fun y hy => edgeMap_eq hs (ball_subset_closedBall hy)
    simp only [one_ne_zero, OfNat.one_ne_ofNat, false_and, or_false, true_and, false_or]
    exact ⟨fun ⟨⟨_, s, rfl⟩, hv⟩ => ⟨s, (h1 s _ rfl).symm.trans hv⟩,
      fun ⟨s, hs⟩ => ⟨⟨_, s, rfl⟩, (h1 s _ rfl).trans hs⟩⟩
  | 2 =>
    have h2 : ∀ i : P.CellIndex 2, Published2.PolygonalPresentation.cellMap 2 i '' ball 0 1 =
        polygonMap (P := P) id i '' ball 0 1 := fun i => by
      rw [← Canon.CubeBall.image_cubeToDisc_ball, image_image]
      rfl
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, false_and, true_and, false_or]
    exact exists_congr fun i => by rw [h2]
  | n + 3 =>
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, false_and, false_or,
      Nat.reduceEqDiff]
    exact ⟨fun ⟨i, _⟩ => i.elim, by rintro (⟨⟨⟩, -⟩ | ⟨⟨⟩, -⟩)⟩

end Cells

section Comparison

variable {S : Type u} [TopologicalSpace S] {o : Canon.SurfaceOrientation S}

/-- The polygons of the official surface are positive. -/
theorem isPositiveAt_polygonMap (Δ : Canon.CellDecomposition o) (p : Δ.gluing.Face) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : o.IsPositiveAt (polygonMap (homeomorph Δ) p) z := by
  have h : Δ.face p =ᶠ[𝓝 z] polygonMap (homeomorph Δ) p := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (polygonMap_of_mem (homeomorph Δ) p (ball_subset_closedBall hw)).symm
  obtain ⟨h1, h2, h3⟩ := Δ.face_positive p z hz
  refine ⟨h.self_of_nhds ▸ h1, h2.congr h, fun e he hx => ?_⟩
  refine Canon.HasLocalClass.congr (h3 e he (h.self_of_nhds.symm ▸ hx)) ?_
  exact ((h.fun_comp e).comp_tendsto (Complex.orthonormalBasisOneI.repr.symm.continuous.tendsto' _ _
    (Complex.orthonormalBasisOneI.repr.symm_apply_apply z))).fun_comp
      Complex.orthonormalBasisOneI.repr

/-- A decomposition is the one that its official surface gives: the vertices, the edges and the
polygons are the same. -/
theorem ofHomeomorph_homeomorph (Δ : Canon.CellDecomposition o) :
    letI Δ' := ofHomeomorph Δ.isClosedSurface (homeomorph Δ) fun p _ => isPositiveAt_polygonMap Δ p
    Δ'.vertex = Δ.vertex ∧ (∀ e, EqOn (Δ'.edge e) (Δ.edge e) (Icc 0 1)) ∧
      ∀ p, EqOn (Δ'.face p) (Δ.face p) (closedBall 0 1) := by
  refine ⟨funext fun v => ?_, fun e t ht => ?_, fun p z hz =>
    polygonMap_of_mem (homeomorph Δ) p hz⟩
  · obtain ⟨d, rfl⟩ := Quotient.exists_rep v
    exact toSurface_corner (Δ := Δ) d
  · exact (face_along _ ht).trans (by rw [label_symm])

/-- **The cells of a decomposition are those of the official surface.** -/
theorem mem_cells_homeomorph_iff (Δ : Canon.CellDecomposition o) {n : ℕ}
    {A : Set (presentation Δ.gluing).Realisation} :
    (n, homeomorph Δ '' A) ∈ Topology.CellDecomposition.cells (cellDecomposition Δ) ↔
      (n, A) ∈ Topology.CellDecomposition.cells (presentation Δ.gluing).cwComplex := by
  have hi : ∀ B, homeomorph Δ '' B = homeomorph Δ '' A ↔ B = A :=
    fun B => (homeomorph Δ).injective.image_injective.eq_iff
  rw [mem_cells_cellDecomposition_iff, mem_cells_iff]
  refine or_congr (and_congr_right fun _ => ?_) (or_congr (and_congr_right fun _ => ?_)
    (and_congr_right fun _ => exists_congr fun p => ?_))
  · have h : ∀ d, {Δ.vertex (Δ.gluing.origin d)} = homeomorph Δ '' {Quot.mk _ (corner d)} :=
      fun d => (congrArg singleton (toSurface_corner d).symm).trans image_singleton.symm
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨d, rfl⟩ := Quotient.exists_rep v
      exact ⟨labelEquiv.symm d, (hi _).1 ((h d).symm.trans hv)⟩
    · rintro ⟨s, rfl⟩
      exact ⟨_, (h s.label).trans (by rw [point_zero])⟩
  · have h : ∀ s : (presentation Δ.gluing).Side, Δ.edge s.label.1 '' Ioo 0 1 =
        homeomorph Δ '' ((fun t => Quot.mk _ (s.along t)) '' Ioo 0 1) := fun s =>
      (image_congr fun t ht => (face_along s (Ioo_subset_Icc_self ht)).symm).trans
        (image_image (homeomorph Δ) (fun t => Quot.mk _ (s.along t)) _).symm
    constructor
    · rintro ⟨e, he⟩
      have h' := h (labelEquiv.symm (e, true))
      rw [label_symm] at h'
      exact ⟨_, (hi _).1 (h'.symm.trans he)⟩
    · rintro ⟨s, rfl⟩
      exact ⟨_, h s⟩
  · rw [← hi, image_image]
    refine Eq.congr_left (image_congr fun z hz => ?_)
    rw [polygonMap_of_mem _ _ (ball_subset_closedBall hz)]
    rfl

/-- The cells of the decomposition that an official surface gives. -/
theorem mem_cells_ofHomeomorph_iff {G : Canon.PolygonGluing}
    (hS : Canon.IsClosedTopologicalManifold 2 S) (φ : (presentation G).Realisation ≃ₜ S)
    (hφ : ∀ p, ∀ z ∈ ball (0 : ℂ) 1, o.IsPositiveAt (polygonMap φ p) z) {n : ℕ}
    {A : Set (presentation G).Realisation} :
    (n, φ '' A) ∈ Topology.CellDecomposition.cells (cellDecomposition (ofHomeomorph hS φ hφ)) ↔
      (n, A) ∈ Topology.CellDecomposition.cells (presentation G).cwComplex := by
  have h := mem_cells_homeomorph_iff (ofHomeomorph hS φ hφ) (n := n) (A := A)
  rwa [homeomorph_ofHomeomorph] at h

/-- **The decompositions of a closed oriented surface by polygons** are the cell decompositions that
a homeomorphism from the realisation of a polygonal presentation gives, if every signed letter is on
one side and the open polygons are positive. -/
theorem exists_cells_eq_iff (hS : Canon.IsClosedTopologicalManifold 2 S)
    (C : Topology.CellDecomposition S) :
    (∃ Δ : Canon.CellDecomposition o, Topology.CellDecomposition.cells (cellDecomposition Δ) =
        Topology.CellDecomposition.cells C) ↔
      ∃ (ι L : Type) (_ : Finite ι) (P : PolygonalPresentation ι L) (φ : P.Realisation ≃ₜ S),
        Function.Bijective (Side.label (P := P)) ∧
          (∀ i, ∀ z ∈ ball (0 : ℂ) 1, o.IsPositiveAt (polygonMap φ i) z) ∧
            ∀ n A, (n, φ '' A) ∈ Topology.CellDecomposition.cells C ↔
              (n, A) ∈ Topology.CellDecomposition.cells P.cwComplex := by
  constructor
  · rintro ⟨Δ, hΔ⟩
    exact ⟨_, _, inferInstance, presentation Δ.gluing, homeomorph Δ,
      (funext labelEquiv_apply : ⇑labelEquiv = _) ▸ labelEquiv.bijective,
      fun p z => isPositiveAt_polygonMap Δ p, fun n A => hΔ ▸ mem_cells_homeomorph_iff Δ⟩
  · rintro ⟨ι, L, _, P, φ, hP, hφ, hC⟩
    refine of_presentation P hP (p := @fun _ _ P => ∀ φ : P.Realisation ≃ₜ S,
      (∀ i, ∀ z ∈ ball (0 : ℂ) 1, o.IsPositiveAt (polygonMap φ i) z) →
        (∀ n A, (n, φ '' A) ∈ Topology.CellDecomposition.cells C ↔
          (n, A) ∈ Topology.CellDecomposition.cells P.cwComplex) → _)
      (fun G φ hφ hC => ⟨ofHomeomorph hS φ hφ, Set.ext fun ⟨n, A⟩ => ?_⟩) φ hφ hC
    rw [← image_preimage_eq A φ.surjective, hC]
    exact mem_cells_ofHomeomorph_iff hS φ hφ

end Comparison

end PolygonDecomposition

end Published3.Links
