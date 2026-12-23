import Canon.Lemmas.Topology.BarEdge
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The loop of a product in the classifying space of a monoid

In the classifying space of a topological monoid the loop of a product `m₁ m₂` is homotopic to
the loop of `m₁` followed by the loop of `m₂`: the three loops are the edges of the
`2`-simplex of the chain `(m₁, m₂)`.
-/

universe u

noncomputable section

open CategoryTheory Simplicial unitInterval

namespace Monoid

variable {M : Type u} [Monoid M]

namespace BarSimplex

/-- The chain `(m₁, m₂)` of length two. -/
def pair (m₁ m₂ : M) : BarSimplex M 2 :=
  ComposableArrows.mk₂ (C := SingleObj Mᵐᵒᵖ) (X₀ := SingleObj.star _) (X₁ := SingleObj.star _)
    (X₂ := SingleObj.star _) (MulOpposite.op m₁) (MulOpposite.op m₂)

/-- A chain of length one is the chain of its entry. -/
theorem eq_single (x : BarSimplex M 1) : x = single (x.entry 0 1) :=
  ComposableArrows.ext₁ rfl rfl (by
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine Eq.trans ?_ (Category.comp_id _).symm
    rfl)

/-- The chain `pair m₁ m₂` has the entry `m₁` between the positions `0` and `1`. -/
theorem entry_pair_zero_one (m₁ m₂ : M) : (pair m₁ m₂).entry 0 1 = m₁ :=
  rfl

/-- The chain `pair m₁ m₂` has the entry `m₂` between the positions `1` and `2`. -/
theorem entry_pair_one_two (m₁ m₂ : M) : (pair m₁ m₂).entry 1 2 = m₂ :=
  rfl

/-- The chain `pair m₁ m₂` has the entry `m₁ * m₂` between the positions `0` and `2`. -/
theorem entry_pair_zero_two (m₁ m₂ : M) : (pair m₁ m₂).entry 0 2 = m₁ * m₂ := by
  rw [← entry_mul_entry (pair m₁ m₂) (j := 1) (by decide) (by decide), entry_pair_zero_one,
    entry_pair_one_two]


/-- The face of the chain `(m₁, m₂)` opposite the last vertex is the chain `(m₁)`. -/
theorem pull_δ_two_pair (m₁ m₂ : M) :
    pull (SimplexCategory.δ (2 : Fin 3)) (pair m₁ m₂) = single m₁ :=
  (eq_single _).trans (congrArg single ((entry_pull _ _ 0 1).trans (entry_pair_zero_one m₁ m₂)))

/-- The face of the chain `(m₁, m₂)` opposite the first vertex is the chain `(m₂)`. -/
theorem pull_δ_zero_pair (m₁ m₂ : M) :
    pull (SimplexCategory.δ (0 : Fin 3)) (pair m₁ m₂) = single m₂ :=
  (eq_single _).trans (congrArg single ((entry_pull _ _ 0 1).trans (entry_pair_one_two m₁ m₂)))

/-- The face of the chain `(m₁, m₂)` opposite the middle vertex is the chain `(m₁ m₂)`. -/
theorem pull_δ_one_pair (m₁ m₂ : M) :
    pull (SimplexCategory.δ (1 : Fin 3)) (pair m₁ m₂) = single (m₁ * m₂) :=
  (eq_single _).trans (congrArg single ((entry_pull _ _ 0 1).trans (entry_pair_zero_two m₁ m₂)))

end BarSimplex

namespace classifyingSpace

open BarSimplex

variable [TopologicalSpace M]

/-- The vertex `j` of the `2`-simplex. -/
def vertexTwo (j : Fin 3) : SimplexCategory.toTop.{u}.obj ⦋2⦌ :=
  ULift.up (_root_.stdSimplex.vertex j)

/-- The realisation of a simplex is contractible. -/
instance (n : ℕ) : ContractibleSpace (SimplexCategory.toTop.{u}.obj ⦋n⦌) :=
  haveI : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
      ⟨_, (_root_.stdSimplex.vertex (0 : Fin (n + 1))).2⟩
  (Homeomorph.ulift (X := stdSimplex ℝ (Fin (n + 1)))).contractibleSpace

/-- The edge of the `2`-simplex opposite the vertex `i`, as the image of the `1`-simplex. -/
def faceMap (i : Fin 3) (r : I) : SimplexCategory.toTop.{u}.obj ⦋2⦌ :=
  (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i)).hom (edgePoint r)

/-- Each of the three maps `faceMap i` is continuous. -/
theorem continuous_faceMap (i : Fin 3) : Continuous (faceMap.{u} i) :=
  (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i)).hom.continuous.comp continuous_edgePoint

/-- The edge `faceMap i` of the `2`-simplex starts at the vertex that is the image of `0` under the
face map `SimplexCategory.δ i`. -/
theorem faceMap_zero (i : Fin 3) :
    faceMap.{u} i 0 = vertexTwo ((SimplexCategory.δ i).toOrderHom 0) := by
  unfold faceMap
  rw [edgePoint_zero]
  exact congrArg ULift.up (_root_.stdSimplex.map_vertex _ _)

/-- The edge `faceMap i` of the `2`-simplex ends at the vertex that is the image of `1` under the
face map `SimplexCategory.δ i`. -/
theorem faceMap_one (i : Fin 3) :
    faceMap.{u} i 1 = vertexTwo ((SimplexCategory.δ i).toOrderHom 1) := by
  unfold faceMap
  rw [edgePoint_one]
  exact congrArg ULift.up (_root_.stdSimplex.map_vertex _ _)

/-- The edge of the `2`-simplex from the vertex `0` to the vertex `1`. -/
def facePathTwo : Path (vertexTwo.{u} 0) (vertexTwo 1) :=
  ⟨⟨faceMap 2, continuous_faceMap 2⟩, faceMap_zero 2, faceMap_one 2⟩

/-- The edge of the `2`-simplex from the vertex `1` to the vertex `2`. -/
def facePathZero : Path (vertexTwo.{u} 1) (vertexTwo 2) :=
  ⟨⟨faceMap 0, continuous_faceMap 0⟩, faceMap_zero 0, faceMap_one 0⟩

/-- The edge of the `2`-simplex from the vertex `0` to the vertex `2`. -/
def facePathOne : Path (vertexTwo.{u} 0) (vertexTwo 2) :=
  ⟨⟨faceMap 1, continuous_faceMap 1⟩, faceMap_zero 1, faceMap_one 1⟩

/-- The edge opposite the vertex `2` of the `2`-simplex of the chain `pair m₁ m₂` is the loop of
`m₁`. -/
theorem cell_pair_faceMap_two (m₁ m₂ : M) (r : I) :
    cell (pair m₁ m₂) (faceMap 2 r) = edge m₁ r :=
  (cell_map _ _ _).symm.trans (by rw [pull_δ_two_pair]; rfl)

/-- The edge opposite the vertex `0` of the `2`-simplex of the chain `pair m₁ m₂` is the loop of
`m₂`. -/
theorem cell_pair_faceMap_zero (m₁ m₂ : M) (r : I) :
    cell (pair m₁ m₂) (faceMap 0 r) = edge m₂ r :=
  (cell_map _ _ _).symm.trans (by rw [pull_δ_zero_pair]; rfl)

/-- The edge opposite the vertex `1` of the `2`-simplex of the chain `pair m₁ m₂` is the loop of the
product `m₁ * m₂`. -/
theorem cell_pair_faceMap_one (m₁ m₂ : M) (r : I) :
    cell (pair m₁ m₂) (faceMap 1 r) = edge (m₁ * m₂) r :=
  (cell_map _ _ _).symm.trans (by rw [pull_δ_one_pair]; rfl)

/-- The loop of a product is homotopic to the loop of the first factor followed by the loop of
the second: the `2`-simplex of the chain `(m₁, m₂)` fills the triangle. -/
theorem edge_mul_homotopic (m₁ m₂ : M) :
    (edge (m₁ * m₂)).Homotopic ((edge m₁).trans (edge m₂)) := by
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic facePathOne.{u}
    (facePathTwo.trans facePathZero)
  have hc : Continuous fun t : SimplexCategory.toTop.{u}.obj ⦋2⦌ => cell (pair m₁ m₂) t :=
    continuous_cell.comp (Continuous.prodMk continuous_const continuous_id)
  refine ⟨{ toFun := fun q => cell (pair m₁ m₂) (F q)
            continuous_toFun := hc.comp F.continuous
            map_zero_left := fun r => ?_
            map_one_left := fun r => ?_
            prop' := fun s r hr => ?_ }⟩
  · show cell (pair m₁ m₂) (F (0, r)) = _
    rw [F.apply_zero]
    exact cell_pair_faceMap_one m₁ m₂ r
  · show cell (pair m₁ m₂) (F (1, r)) = _
    rw [F.apply_one]
    show cell (pair m₁ m₂) ((facePathTwo.trans facePathZero) r) = ((edge m₁).trans (edge m₂)) r
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact cell_pair_faceMap_two m₁ m₂ _
    · exact cell_pair_faceMap_zero m₁ m₂ _
  · show cell (pair m₁ m₂) (F (s, r)) = edge (m₁ * m₂) r
    rcases hr with rfl | rfl
    · rw [F.source, (edge (m₁ * m₂)).source]
      exact (congrArg _ (faceMap_zero 1).symm).trans
        ((cell_pair_faceMap_one m₁ m₂ 0).trans (edge (m₁ * m₂)).source)
    · rw [F.target, (edge (m₁ * m₂)).target]
      exact (congrArg _ (faceMap_one 1).symm).trans
        ((cell_pair_faceMap_one m₁ m₂ 1).trans (edge (m₁ * m₂)).target)

end classifyingSpace

end Monoid

end
