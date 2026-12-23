/-
The fat graph dual to an ideal triangulation under a lifted triangulation, in terms of corners.
-/
import Canon.Lemmas.FareySet.IsotopyInvariance
import Canon.Lemmas.FareySet.LiftRigid
import Canon.Lemmas.Surface.FatGraph.LiftHomotopy
import Canon.Lemmas.Surface.FatGraph.Triangulation
import Canon.Lemmas.Surface.IdealRealization.Chart

/-!
# Dual graphs and corners

An ideal triangulation on a Farey set is under an ideal triangulation of the surface without
boundary edges.  The darts of the dual fat graph of the latter are the orbits of the corners,
the dart of a corner `(v, x, y)` leaving its face through the side `v x`.

* `FareySet.IdealTriangulation.Realisation`: the triangulation of the surface with its map of
  corners and the lifts of its faces.
* `FareySet.IdealTriangulation.Realisation.graph`, `graphMap`, `dart`, `centre`: the dual graph,
  its map to the surface, the dart of a corner and the centre of the lifted face of a corner.
* `FareySet.IdealTriangulation.Realisation.isPathLift_dart`: a dart lifts to a path between the
  centres of two neighbouring lifted faces.
-/

noncomputable section

open Filter Topology unitInterval

namespace Surface

namespace FatGraph

/-- The point at the parameter `s` of the segment from the centre of the ideal triangle to the
midpoint of its side `k`. -/
def axisPoint (k : Fin 3) (s : ℝ) : idealTriangle :=
  ⟨triangleCoord k k (Set.projIcc 0 1 zero_le_one s : ℝ) 0,
    triangleCoord_mem k k (Set.projIcc 0 1 zero_le_one s).2 ⟨le_rfl, zero_lt_one⟩⟩

/-- The segment is continuous. -/
theorem continuous_axisPoint (k : Fin 3) : Continuous (axisPoint k) :=
  (continuous_pi fun i => by unfold triangleCoord; split_ifs <;> fun_prop).subtype_mk _

/-- The segment starts at the centre. -/
theorem axisPoint_zero (k : Fin 3) : axisPoint k 0 = IdealRealization.centre := by
  refine Subtype.ext (funext fun i => ?_)
  simp [axisPoint, triangleCoord, IdealRealization.centre]

/-- The points of the strips at height zero are on the segments. -/
theorem axisPoint_eq (k j : Fin 3) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    axisPoint k s = ⟨triangleCoord k j s (vertexFraction 0),
      triangleCoord_mem k j hs (vertexFraction_mem 0)⟩ := by
  refine Subtype.ext (funext fun i => ?_)
  simp [axisPoint, triangleCoord, vertexFraction, Set.projIcc_of_mem zero_le_one hs]

end FatGraph

end Surface

namespace FareySet

namespace IdealTriangulation

open Surface Surface.FatGraph

variable {S : Type*} [TopologicalSpace S] {Γ : Type*} {C : Type*} [Group Γ] [CircularOrder C]
  [MulAction Γ C] {E : Type*} [TopologicalSpace E] [MulAction Γ E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- An ideal triangulation of the surface without boundary edges under the lifted triangulation
`U`: a map of corners onto its corners and lifts of its faces. -/
structure Realisation (U : IdealTriangulation Γ p cusp ι) where
  /-- The number of faces. -/
  size : ℕ
  /-- The triangulation of the surface. -/
  triangulation : Surface.IdealTriangulation S (Fin size) ι
  /-- The map of corners. -/
  cornerMap : C × C × C → Fin size × Fin 3
  /-- It has the four properties of a map of corners. -/
  isCornerMap : IsCornerMap Γ U.label triangulation.side cornerMap
  /-- The lifted faces lift the faces. -/
  hasFaceLifts : HasFaceLifts p cusp U.label triangulation cornerMap
  /-- There are no boundary edges. -/
  not_isBoundaryEdge : ∀ e, ¬ triangulation.IsBoundaryEdge e

namespace Realisation

variable {U : IdealTriangulation Γ p cusp ι} (R : Realisation U)

/-- The dual fat graph. -/
def graph : FatGraph :=
  ofTriangulation R.triangulation R.not_isBoundaryEdge

/-- The dual graph in the surface. -/
def graphMap : C(R.graph.Space, S) :=
  (⟨triangulationHomeomorph R.triangulation R.not_isBoundaryEdge, Homeomorph.continuous _⟩ :
    C(R.graph.Thickening, S)).comp R.graph.toThickening

/-- The dart of a corner. -/
def dart (v x y : C) : R.graph.Dart :=
  R.cornerMap (v, x, y)

open Classical in
/-- The lift of the face of a corner. -/
def lift (v x y : C) : idealTriangle → E :=
  if h : IsCorner U.label v x y then (R.hasFaceLifts v x y h).choose
  else fun _ => Nonempty.some (inferInstance : Nonempty E)

/-- The centre of the lifted face of a corner. -/
def centre (v x y : C) : E :=
  R.lift v x y IdealRealization.centre

variable {v x y z : C}

/-- The properties of the lift of a face. -/
theorem lift_spec (v x y : C) (h : IsCorner U.label v x y) :
    Continuous (R.lift v x y) ∧
      (∀ w, p (R.lift v x y w) = R.triangulation.faceMap (R.cornerMap (v, x, y)).1 w) ∧
      Tendsto (R.lift v x y)
        (comap (fun w : idealTriangle => (w : Fin 3 → ℝ) (R.cornerMap (v, x, y)).2) (𝓝 (1 : ℝ)))
        (cusp v) ∧
      Tendsto (R.lift v x y)
        (comap (fun w : idealTriangle => (w : Fin 3 → ℝ) ((R.cornerMap (v, x, y)).2 + 1))
          (𝓝 (1 : ℝ))) (cusp x) ∧
      Tendsto (R.lift v x y)
        (comap (fun w : idealTriangle => (w : Fin 3 → ℝ) ((R.cornerMap (v, x, y)).2 + 2))
          (𝓝 (1 : ℝ))) (cusp y) := by
  rw [lift, dif_pos h]
  exact (R.hasFaceLifts v x y h).choose_spec

/-- The rotation at a vertex takes the dart of a corner to that of the corner before it. -/
theorem σ_dart (h : IsCorner U.label v x y) :
    R.graph.σ (R.dart v x y) = R.dart y v x := by
  have h₁ := R.isCornerMap.rotate v x y h
  have h₂ := R.isCornerMap.rotate x y v (isCorner_next h)
  rw [h₁] at h₂
  refine (ofTriangulation_σ _ _).trans (Eq.trans ?_ h₂.symm)
  rw [show (2 : Fin 3) = 1 + 1 from rfl, ← add_assoc]

/-- The darts of the corners of one face start at one vertex. -/
theorem sameVertex_dart (h : IsCorner U.label v x y) :
    R.graph.SameVertex (R.dart v x y) (R.dart x y v) := by
  refine ofTriangulation_sameVertex.2 ?_
  rw [dart, dart, R.isCornerMap.rotate v x y h]

/-- Every dart is the dart of a corner. -/
theorem exists_eq_dart (d : R.graph.Dart) :
    ∃ v x y, IsCorner U.label v x y ∧ R.dart v x y = d :=
  R.isCornerMap.surj d

/-- Two corners have one dart exactly when they are translates. -/
theorem dart_eq_iff {v' x' y' : C} (h : IsCorner U.label v x y)
    (h' : IsCorner U.label v' x' y') :
    R.dart v x y = R.dart v' x' y' ↔ ∃ g : Γ, g • (v, x, y) = (v', x', y') :=
  R.isCornerMap.eq_iff v x y v' x' y' h h'

/-- A corner is determined by its first side. -/
theorem eq_of_isCorner {y' : C} (h : IsCorner U.label v x y) (h' : IsCorner U.label v x y') :
    y = y' :=
  h.unique U.not_crosses h'

/-- The reversed dart is the dart of the corner across the first side. -/
theorem exists_across (h : IsCorner U.label v x y) :
    ∃ z, IsCorner U.label x v z ∧ R.dart x v z = R.graph.τ (R.dart v x y) := by
  have := U.isFareyAction
  obtain ⟨v', x', y', h', hd⟩ := R.isCornerMap.surj (R.graph.τ (R.dart v x y))
  have hl : U.label s(v', x') = U.label s(v, x) := by
    rw [R.isCornerMap.label_eq v' x' y' h', R.isCornerMap.label_eq v x y h, hd]
    exact congrArg some (R.triangulation.side_otherSide R.not_isBoundaryEdge _)
  obtain ⟨g, ⟨hv, hx⟩ | ⟨hv, hx⟩⟩ :=
    U.exists_smul_eq_mk (R.isCornerMap.label_eq v' x' y' h')
      (hl ▸ R.isCornerMap.label_eq v' x' y' h')
  · have hg := isCorner_smul U.label_smul g h'
    rw [hv, hx] at hg
    have he := eq_of_isCorner hg h
    refine absurd ?_ (R.graph.τ_ne (R.dart v x y))
    rw [← hd]
    exact ((R.isCornerMap.eq_iff v' x' y' v x y h' h).2 ⟨g, by simp [hv, hx, he]⟩)
  · have hg := isCorner_smul U.label_smul g h'
    rw [hv, hx] at hg
    refine ⟨g • y', hg, Eq.trans ?_ hd⟩
    exact ((R.isCornerMap.eq_iff v' x' y' _ _ _ h' hg).2 ⟨g, by simp [hv, hx]⟩).symm

/-- The corner across the first side has the reversed dart. -/
theorem τ_dart (h : IsCorner U.label v x y) (h' : IsCorner U.label x v z) :
    R.graph.τ (R.dart v x y) = R.dart x v z := by
  obtain ⟨z', hz, he⟩ := R.exists_across h
  rw [← he, eq_of_isCorner hz h']

/-- The corners of one face have one centre. -/
theorem centre_next (h : IsCorner U.label v x y) : R.centre x y v = R.centre v x y := by
  have := U.isFareyAction
  exact congrFun (lift_next_eq (ψ := fun f w => R.triangulation.faceMap f w) (Λ := R.lift)
    U.isQuotientCoveringMap U.disjoint_cusp U.map_smul_cusp R.lift_spec R.isCornerMap.rotate h) _

/-- The centre moves with the corner. -/
theorem centre_smul (g : Γ) (h : IsCorner U.label v x y) :
    R.centre (g • v) (g • x) (g • y) = g • R.centre v x y := by
  have := U.isFareyAction
  exact lift_smul_eq (ψ := fun f w => R.triangulation.faceMap f w) (Λ := R.lift)
    U.isQuotientCoveringMap U.disjoint_cusp U.map_smul_cusp R.lift_spec U.label_smul
    R.isCornerMap.eq_iff g h _

/-- A dart lifts to a path from the centre of the face of its corner to that of the face across
the first side. -/
theorem isPathLift_dart (h : IsCorner U.label v x y) (h' : IsCorner U.label x v z)
    (u : R.graph.Dart) :
    IsPathLift p R.graphMap u [R.dart v x y] (R.centre v x y) (R.centre x v z) := by
  have := U.isFareyAction
  obtain ⟨c₁, p₁, -⟩ := R.lift_spec v x y h
  obtain ⟨c₂, p₂, -⟩ := R.lift_spec x v z h'
  set k := (R.cornerMap (v, x, y)).2 with hk
  set k' := (R.cornerMap (x, v, z)).2 with hk'
  have hmid : R.lift v x y (axisPoint k 1) = R.lift x v z (axisPoint k' 1) := by
    have hne : ∀ j : Fin 3, j ≠ j + 2 ∧ j + 1 ≠ j + 2 := by decide
    exact lift_adjacent_eq (side := R.triangulation.side)
      (ψ := fun f w => R.triangulation.faceMap f w) (Λ := R.lift) U.isQuotientCoveringMap
      U.disjoint_cusp U.map_smul_cusp R.lift_spec R.isCornerMap.label_eq R.isCornerMap.eq_iff
      (fun f f' i j a b hne hs ha hb e₁ e₂ =>
        congrArg R.triangulation.toHomeomorph (Quot.sound ⟨i, j, hne, hs, ha, hb, e₁, e₂⟩))
      h h' _ _
      (by simp [axisPoint, triangleCoord, ← hk]) (by simp [axisPoint, triangleCoord, ← hk'])
      (by simp [axisPoint, triangleCoord, ← hk, ← hk', hne])
      (by simp [axisPoint, triangleCoord, ← hk, ← hk', hne])
  have hc : ∀ t : I, (t : ℝ) = 1 / 2 → R.lift v x y (axisPoint k (2 * (t : ℝ))) =
      R.lift x v z (axisPoint k' (2 * (1 - (t : ℝ)))) := fun t ht => by
    rw [ht]
    norm_num [hmid]
  let γ : C(I, E) := ⟨fun t => if (t : ℝ) ≤ 1 / 2 then R.lift v x y (axisPoint k (2 * (t : ℝ)))
      else R.lift x v z (axisPoint k' (2 * (1 - (t : ℝ)))),
    Continuous.if_le (c₁.comp ((continuous_axisPoint k).comp (by fun_prop)))
      (c₂.comp ((continuous_axisPoint k').comp (by fun_prop))) continuous_subtype_val
      continuous_const hc⟩
  have h₀ : γ 0 = R.centre v x y := by
    show (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [if_pos (by norm_num)]
    simp [centre, axisPoint_zero]
  have h₁ : γ 1 = R.centre x v z := by
    show (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [if_neg (by norm_num)]
    simp [centre, axisPoint_zero]
  rw [← h₀, ← h₁]
  refine isPathLift_singleton γ fun t => ?_
  show p (if (t : ℝ) ≤ 1 / 2 then _ else _) = triangulationHomeomorph R.triangulation
    R.not_isBoundaryEdge (Thickening.mk (R.dart v x y) t 0)
  split_ifs with ht
  · rw [p₁, axisPoint_eq k (k + 1) (FaceStrip.two_mul_mem ht)]
    exact (triangulationHomeomorph_mk_left R.triangulation R.not_isBoundaryEdge _ _ ht 0).symm
  · have ht' : 1 / 2 ≤ (t : ℝ) := le_of_not_ge ht
    rw [p₂, axisPoint_eq k' k' (FaceStrip.two_mul_one_sub_mem ht'),
      show R.dart v x y = R.graph.τ (R.dart x v z) from (R.τ_dart h' h).symm]
    exact (triangulationHomeomorph_mk_right R.triangulation R.not_isBoundaryEdge _ _ ht' 0).symm

end Realisation

end IdealTriangulation

end FareySet

end
