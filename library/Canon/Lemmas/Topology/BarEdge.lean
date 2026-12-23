import Canon.Lemmas.Topology.BarCells
import Mathlib.Topology.Homotopy.Path

/-!
# The edge loops of the classifying space of a topological monoid

An element `m` of a topological monoid `M` gives the loop `Monoid.classifyingSpace.edge m` at
the base point of the classifying space: the image of the `1`-simplex of the chain `(m)`. The
loop of the unit is constant, the loops of two elements joined by a path in `M` are homotopic,
and the map `Bf` of a continuous homomorphism `f` sends the loop of `m` to the loop of `f m`.
-/

universe u

noncomputable section

open CategoryTheory Simplicial unitInterval

namespace Monoid

variable {M N : Type u} [Monoid M] [Monoid N] [TopologicalSpace M] [TopologicalSpace N]

namespace BarSimplex

omit [TopologicalSpace M] in
/-- For `i ≤ j` the entry of a chain between `i` and `j` is the value of the chain on the morphism
`i ⟶ j`. -/
theorem entry_of_le {n : ℕ} (x : BarSimplex M n) {i j : Fin (n + 1)} (h : i ≤ j) :
    x.entry i j = MulOpposite.unop (x.map (homOfLE h)) :=
  congrArg MulOpposite.unop
    (chainComposites_congr x min_le_max h (min_eq_left h) (max_eq_right h))

omit [TopologicalSpace M] in
/-- The entries of a chain multiply along consecutive positions. -/
theorem entry_mul_entry {n : ℕ} (x : BarSimplex M n) {i j k : Fin (n + 1)} (hij : i ≤ j)
    (hjk : j ≤ k) : x.entry i j * x.entry j k = x.entry i k := by
  rw [entry_of_le x hij, entry_of_le x hjk, entry_of_le x (hij.trans hjk),
    ← MulOpposite.unop_mul]
  exact congrArg MulOpposite.unop (x.map_comp (homOfLE hij) (homOfLE hjk)).symm

/-- The chain `(m)` depends continuously on `m`. -/
theorem continuous_single : Continuous (single : M → BarSimplex M 1) := by
  refine continuous_induced_rng.2 (continuous_pi fun p => ?_)
  obtain ⟨⟨i, j⟩, hij⟩ := p
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact MulOpposite.continuous_op
  · exact absurd hij (by decide)
  · exact continuous_const

omit [TopologicalSpace M] in
/-- The chain `(1)` is degenerate: it is pulled back from the empty chain. -/
theorem single_one : single (1 : M) = pull (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) nil :=
  ComposableArrows.ext₁ rfl rfl (by
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact (nil.map_id 0).symm)

end BarSimplex

namespace classifyingSpace

open BarSimplex

/-- The point `(1 - r, r)` of the `1`-simplex. -/
def edgePoint (r : I) : SimplexCategory.toTop.{u}.obj ⦋1⦌ :=
  ULift.up (show stdSimplex ℝ (Fin 2) from
    ⟨![1 - r, r], ⟨fun i => by fin_cases i <;> simp [r.2.1, r.2.2], by simp [Fin.sum_univ_two]⟩⟩)

/-- The first coordinate of `edgePoint r` is `1 - r`. -/
theorem coord_edgePoint_zero (r : I) : coord (edgePoint.{u} r) 0 = 1 - r :=
  rfl

/-- The second coordinate of `edgePoint r` is `r`. -/
theorem coord_edgePoint_one (r : I) : coord (edgePoint.{u} r) 1 = r :=
  rfl

/-- The map `edgePoint` is continuous. -/
theorem continuous_edgePoint : Continuous edgePoint.{u} :=
  continuous_uliftUp.comp (Continuous.subtype_mk (continuous_pi fun i => by
    fin_cases i
    · exact continuous_const.sub continuous_subtype_val
    · exact continuous_subtype_val) _)

/-- The vertex `i` of the `n`-simplex, as the image of the point of the `0`-simplex. -/
theorem toTop_map_const_default {n : ℕ} (i : Fin (n + 1)) :
    (SimplexCategory.toTop.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom default =
      ULift.up (_root_.stdSimplex.vertex i) := by
  have h4 : (default : SimplexCategory.toTop.{u}.obj ⦋0⦌) =
      ULift.up (_root_.stdSimplex.vertex (0 : Fin 1)) :=
    Subsingleton.elim _ _
  rw [h4]
  exact congrArg ULift.up (_root_.stdSimplex.map_vertex _ _)

/-- The point `edgePoint 0` is the first vertex of the `1`-simplex. -/
theorem edgePoint_zero : edgePoint.{u} 0 = ULift.up (_root_.stdSimplex.vertex (0 : Fin 2)) := by
  refine congrArg ULift.up (Subtype.ext (funext fun i => ?_))
  fin_cases i <;> simp

/-- The point `edgePoint 1` is the second vertex of the `1`-simplex. -/
theorem edgePoint_one : edgePoint.{u} 1 = ULift.up (_root_.stdSimplex.vertex (1 : Fin 2)) := by
  refine congrArg ULift.up (Subtype.ext (funext fun i => ?_))
  fin_cases i <;> simp

/-- The first vertex of every `1`-simplex of the classifying space is the base point. -/
theorem cell_edgePoint_zero (x : BarSimplex M 1) : cell x (edgePoint 0) = base := by
  rw [edgePoint_zero, ← toTop_map_const_default]
  exact cell_vertex x 0 default

/-- The second vertex of every `1`-simplex of the classifying space is the base point. -/
theorem cell_edgePoint_one (x : BarSimplex M 1) : cell x (edgePoint 1) = base := by
  rw [edgePoint_one, ← toTop_map_const_default]
  exact cell_vertex x 1 default

/-- The loop of an element `m` of the monoid in the classifying space: the `1`-simplex of the
chain `(m)`, run from its first vertex to its last. -/
def edge (m : M) : Path (base : classifyingSpace M) base where
  toFun r := cell (single m) (edgePoint r)
  continuous_toFun :=
    continuous_cell.comp (continuous_const.prodMk continuous_edgePoint)
  source' := cell_edgePoint_zero _
  target' := cell_edgePoint_one _

/-- The loop of `m` at the time `r` is the point `cell (single m) (edgePoint r)`. -/
theorem edge_apply (m : M) (r : I) : edge m r = cell (single m) (edgePoint r) :=
  rfl

/-- The loop of the unit is constant. -/
theorem edge_one : edge (1 : M) = Path.refl base := by
  ext r
  rw [edge_apply, single_one]
  exact (cell_map _ _ _).trans (cell_zero _ _)

/-- The loops of two elements joined by a path in the monoid are homotopic. -/
theorem edge_homotopic_of_joined {m m' : M} (h : Joined m m') :
    (edge m).Homotopic (edge m') := by
  obtain ⟨δ⟩ := h
  exact ⟨{  toFun := fun q => cell (single (δ q.1)) (edgePoint q.2)
            continuous_toFun := continuous_cell.comp
              ((Continuous.comp BarSimplex.continuous_single
                (δ.continuous.comp continuous_fst)).prodMk
                (continuous_edgePoint.comp continuous_snd))
            map_zero_left := fun r => by
              show cell (single (δ 0)) (edgePoint r) = _
              rw [δ.source]
              rfl
            map_one_left := fun r => by
              show cell (single (δ 1)) (edgePoint r) = _
              rw [δ.target]
              rfl
            prop' := fun s r hr => by
              rcases hr with rfl | rfl
              · exact (cell_edgePoint_zero _).trans (edge m).source.symm
              · exact (cell_edgePoint_one _).trans (edge m).target.symm }⟩

/-- In the classifying space of a path-connected monoid every edge loop is null-homotopic. -/
theorem edge_homotopic_refl [PathConnectedSpace M] (m : M) :
    (edge m).Homotopic (Path.refl base) :=
  edge_one (M := M) ▸ edge_homotopic_of_joined (PathConnectedSpace.joined m 1)

end classifyingSpace

open classifyingSpace BarSimplex

/-- The map `Bf` sends the loop of `m` to the loop of `f m`. -/
theorem classifyingSpaceMap_edge (f : M →* N) (hf : Continuous f) (m : M) (r : I) :
    (classifyingSpaceMap f hf).hom (edge m r) = edge (f m) r :=
  (classifyingSpaceMap_cell f hf _ _).trans (by rw [push_single]; rfl)

end Monoid

end
