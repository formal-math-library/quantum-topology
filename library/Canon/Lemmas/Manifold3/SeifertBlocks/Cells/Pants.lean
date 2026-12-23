/-
The cubes of the pants of Seifert blocks times the circle.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Product
import Canon.Lemmas.Manifold3.SeifertBlocks.Cells.PlanarCells

/-!
# The cells of the pants times the circle

The cells of the compact pants times those of a polygon with as many edges as the boundary
circles have arcs are cells of the part of the manifold over the compact pants.  On the boundary
tori they are the points, steps and squares of the grids, and the entries of the boundary
matrices of the product sit at cells on the boundary.

* `Manifold3.SeifertBlocks.pantsCircle`: the pants times the circle in the manifold.
* `Manifold3.SeifertBlocks.productCellMap`, with
  `Manifold3.SeifertBlocks.isCellPartition_productCellMap`: the cells.
* `Manifold3.SeifertBlocks.productNode`, `Manifold3.SeifertBlocks.productEdge`,
  `Manifold3.SeifertBlocks.productFace`, `Manifold3.SeifertBlocks.productPrism`: their numbering
  by dimension.
* `Manifold3.SeifertBlocks.image_ball_subset_of_productBoundaryOne_ne_zero` and its companions:
  the matrices respect the boundaries.
-/

open Set Metric Real
open scoped Manifold ContDiff
open Gauge.SeifertTorsion (PantsNode PantsEdge PantsFace ProductEdge ProductFace nodeRep
  pantsEdgeBoundary pantsFaceBoundary polygonBoundary tensorMatrix)

noncomputable section

namespace Manifold3.SeifertBlocks

section Planar

variable {n : ℕ} {A : Type*} [Ring A] {P : Fin 3 → A} {mid : Fin (n + 1)}

/-- The open part of an arc in the grid of its circle. -/
theorem image_arc_ball (p : PantsNode n) :
    pantsCellMap (.inl (.inr (.inl p))) '' ball 0 1 =
      gridCircle (n + 1) p.1 '' Ioo (nodeRep p.2 : ℝ) (nodeRep p.2 + 1) := by
  refine (image_interval fun t => gridCircle (n + 1) p.1 (nodeRep p.2 + t)).1.trans ?_
  rw [← image_image (gridCircle (n + 1) p.1) ((nodeRep p.2 : ℝ) + ·), image_const_add_Ioo,
    add_zero]

/-- The open part of an edge of the polygon in the steps of the circle. -/
theorem image_polygonEdge_ball (y : Fin (n + 1)) :
    polygonCellMap (.inr y) '' ball 0 1 =
      polygonPoint (n + 1) '' Ioo ((y : ℕ) : ℝ) ((y : ℕ) + 1) := by
  rw [image_polygonEdge, ← image_image (polygonPoint (n + 1)) (((y : ℕ) : ℝ) + ·),
    image_const_add_Ioo, add_zero]

/-- The successor of a node is one step further, up to whole turns. -/
theorem exists_val_add_one (j : Fin (n + 1)) :
    ∃ k : ℤ, (((j + 1 : Fin (n + 1)) : ℕ) : ℝ) = (j : ℕ) + 1 + k * ((n + 1 : ℕ) : ℝ) := by
  rw [Fin.val_add_one]
  split_ifs with h
  · exact ⟨-1, by subst h; push_cast [Fin.val_last]; ring⟩
  · exact ⟨0, by push_cast; ring⟩

/-- The node after `j` on a circle is one step further. -/
theorem gridCircle_nodeRep_add_one (i : Fin 3) (j : Fin (n + 1)) :
    gridCircle (n + 1) i (nodeRep (j + 1)) = gridCircle (n + 1) i (nodeRep j + 1) := by
  obtain ⟨k, hk⟩ := exists_val_add_one j
  obtain ⟨-, e, he⟩ := nodeRep_mem j
  obtain ⟨-, e', he'⟩ := nodeRep_mem (j + 1)
  refine (gridCircle_eq_iff n.succ_ne_zero).2 ⟨e' + k - e, ?_⟩
  rw [he, he']
  push_cast at hk ⊢
  linear_combination hk

/-- A node on a circle at its number. -/
theorem gridCircle_nodeRep (i : Fin 3) (j : Fin (n + 1)) :
    gridCircle (n + 1) i (nodeRep j) = gridCircle (n + 1) i ((j : ℕ) : ℤ) := by
  obtain ⟨-, e, he⟩ := nodeRep_mem j
  refine (gridCircle_eq_iff n.succ_ne_zero).2 ⟨e, ?_⟩
  rw [he]
  push_cast
  ring

/-- The nodes in the boundary of an edge of the pants are on its boundary. -/
theorem image_ball_subset_of_pantsEdgeBoundary_ne_zero (hN : n + 1 = 2 * (mid : ℕ))
    {x : PantsNode n} {e : PantsEdge n} (h : pantsEdgeBoundary P mid x e ≠ 0) :
    pantsCellMap (.inl (.inl x)) '' ball 0 1 ⊆
      pantsCellMap (.inl (.inr e) : PantsCell n) '' sphere 0 1 := by
  rw [image_node, singleton_subset_iff]
  rcases e with ⟨i, j⟩ | i
  · refine (image_interval fun t => gridCircle (n + 1) i (nodeRep j + t)).2.symm.subset ?_
    simp only [pantsEdgeBoundary, Matrix.of_apply] at h
    by_cases h1 : x = (i, j + 1)
    · subst h1
      exact Or.inr (gridCircle_nodeRep_add_one i j)
    · by_cases h2 : x = (i, j)
      · subst h2
        exact Or.inl (by rw [add_zero])
      · simp [h1, h2] at h
  · refine (image_interval (seamPoint i)).2.symm.subset ?_
    rw [(seamPoint_ends hN i).1, (seamPoint_ends hN i).2]
    simp only [pantsEdgeBoundary, Matrix.of_apply] at h
    by_cases h1 : x = (i - 1, mid)
    · subst h1
      exact Or.inr (gridCircle_nodeRep (i - 1) mid)
    · by_cases h2 : x = (i, 0)
      · subst h2
        exact Or.inl (by simpa using gridCircle_nodeRep i 0)
      · simp [h1, h2] at h

/-- The edges in the boundary of a face of the pants are on its boundary. -/
theorem image_ball_subset_of_pantsFaceBoundary_ne_zero (hN : n + 1 = 2 * (mid : ℕ))
    {e : PantsEdge n} {b : PantsFace} (h : pantsFaceBoundary P mid e b ≠ 0) :
    pantsCellMap (.inl (.inr e) : PantsCell n) '' ball 0 1 ⊆
      pantsCellMap (.inr b : PantsCell n) '' sphere 0 1 := by
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases e with ⟨i, j⟩ | i
  · refine (isCellPartition_pantsCellMap hN).image_ball_subset
      (x := gridCircle (n + 1) i (nodeRep j + 1 / 2)) ?_ (mem_image_faceMap_sphere b _
        (onEnd_gridCircle _ _ _).mem_holedPants ?_ (.inr ⟨i, onEnd_gridCircle _ _ _⟩))
    · exact (image_interval fun t => gridCircle (n + 1) i (nodeRep j + t)).1.symm.subset
        ⟨1 / 2, hh, rfl⟩
    · cases b
      · have hj : ¬mid ≤ j := fun hj => h (by simp [pantsFaceBoundary, hj])
        simpa using ((im_arc hN i j).2 (not_le.1 hj) _ hh).le
      · have hj : mid ≤ j := by_contra fun hj => h (by simp [pantsFaceBoundary, hj])
        simpa using ((im_arc hN i j).1 hj _ hh).le
  · refine (isCellPartition_pantsCellMap hN).image_ball_subset
      (x := seamPoint i (1 / 2)) ?_ (mem_image_faceMap_sphere b _
        (seamPoint_mem (Ioo_subset_Icc_self hh)).1 ?_ (.inl (Complex.ofReal_im _)))
    · exact (image_interval (seamPoint i)).1.symm.subset ⟨1 / 2, hh, rfl⟩
    · cases b <;> simp [seamPoint]

/-- The nodes in the boundary of an edge of the polygon are on its boundary. -/
theorem image_ball_subset_of_polygonBoundary_ne_zero {x k : Fin (n + 1)}
    (h : polygonBoundary n x k ≠ 0) :
    polygonCellMap (.inl x) '' ball 0 1 ⊆ polygonCellMap (.inr k) '' sphere 0 1 := by
  rw [image_polygonNode, singleton_subset_iff]
  simp only [polygonBoundary, Matrix.of_apply] at h
  by_cases h1 : x = k + 1
  · subst h1
    refine ⟨fun _ => 2 * 1 - 1, unitParam_mem.2.2.2 (.inr (unitParam_const 1)), ?_⟩
    obtain ⟨e, he⟩ := exists_val_add_one k
    simp only [polygonCellMap, unitParam_const]
    refine ((polygonPoint_eq_iff n.succ_ne_zero).2 ⟨e, ?_⟩).symm
    push_cast at he ⊢
    linear_combination he
  · by_cases h2 : x = k
    · subst h2
      exact ⟨fun _ => 2 * 0 - 1, unitParam_mem.2.2.2 (.inl (unitParam_const 0)),
        by simp only [polygonCellMap, unitParam_const, add_zero]⟩
    · simp [h1, h2] at h

end Planar

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {n : ℕ}

/-- The pants times the circle in the manifold. -/
def pantsCircle (p : ℂ × Circle) : M := B.pants (Complex.arg p.2, p.1)

/-- The pants times the circle in the real coordinate. -/
theorem pantsCircle_exp {z : ℂ} (hz : z ∈ domain) (φ : ℝ) :
    B.pantsCircle (z, Circle.exp φ) = B.pants (φ, z) :=
  (B.pants_eq_iff _ _ _ _ hz hz).2 ⟨rfl, by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp φ))
    exact ⟨k, by simpa using sub_eq_iff_eq_add'.2 hk⟩⟩

/-- The pants times the circle are injective over the compact pants. -/
theorem injOn_pantsCircle : InjOn B.pantsCircle (holedPants ×ˢ univ) := by
  rintro ⟨z, w⟩ ⟨hz, -⟩ ⟨z', w'⟩ ⟨hz', -⟩ h
  obtain ⟨rfl, hk⟩ := (B.pants_eq_iff _ _ _ _ (holedPants_subset_domain hz)
    (holedPants_subset_domain hz')).1 h
  obtain ⟨k, hk⟩ := hk
  refine Prod.ext rfl ?_
  rw [← Circle.exp_arg w, ← Circle.exp_arg w']
  exact Circle.exp_eq_exp.2 ⟨k, sub_eq_iff_eq_add'.1 hk⟩

/-- The pants times the circle are continuous over the compact pants. -/
theorem continuousOn_pantsCircle : ContinuousOn B.pantsCircle (holedPants ×ˢ univ) := by
  rintro ⟨z₀, w₀⟩ ⟨hz₀, -⟩
  have hg : ContinuousAt
      (fun p : ℂ × Circle => B.pants (Complex.arg w₀ + Complex.arg ((p.2 * w₀⁻¹ : Circle) : ℂ),
        p.1))
      (z₀, w₀) := by
    refine ContinuousAt.comp' (B.continuousAt_pants (x := (_, z₀))
      (holedPants_subset_domain hz₀)) ((continuousAt_const.add ?_).prodMk continuousAt_fst)
    exact ContinuousAt.comp' (Complex.continuousAt_arg (by simp))
      (((continuous_subtype_val : Continuous fun w : Circle => (w : ℂ)).comp
        (continuous_snd.mul continuous_const)).continuousAt)
  refine hg.continuousWithinAt.congr (fun p hp => ?_) ?_ <;>
    refine (B.pantsCircle_exp (holedPants_subset_domain ?_) _ ▸ ?_)
  · exact hp.1
  · rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg, mul_left_comm,
      mul_inv_cancel, mul_one]
  · exact hz₀
  · rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg, mul_left_comm,
      mul_inv_cancel, mul_one]

/-- The pants times the circle fill the part over the compact pants. -/
theorem image_pantsCircle :
    B.pantsCircle '' (holedPants ×ˢ univ) = B.pants '' (univ ×ˢ holedPants) := by
  ext y
  constructor
  · rintro ⟨⟨z, w⟩, ⟨hz, -⟩, rfl⟩
    exact ⟨(_, z), ⟨mem_univ _, hz⟩, rfl⟩
  · rintro ⟨⟨φ, z⟩, ⟨-, hz⟩, rfl⟩
    exact ⟨(z, Circle.exp φ), ⟨hz, mem_univ _⟩, B.pantsCircle_exp (holedPants_subset_domain hz) φ⟩

/-- The grid in the pants times the circle. -/
theorem gridPoint_eq_pantsCircle (N : ℕ) (i : Fin 3) (x : ℝ × ℝ) :
    B.gridPoint N i x = B.pantsCircle (gridCircle N i x.1, polygonPoint N x.2) :=
  (B.pantsCircle_exp (holedPants_subset_domain (onEnd_gridCircle _ _ _).mem_holedPants) _).symm

/-- Products of sets of circles and steps are parts of the grids. -/
theorem image_pantsCircle_grid (N : ℕ) (i : Fin 3) (S T : Set ℝ) :
    B.pantsCircle '' ((gridCircle N i '' S) ×ˢ (polygonPoint N '' T)) =
      B.gridPoint N i '' (S ×ˢ T) := by
  rw [prod_image_image_eq, image_image]
  exact (image_congr fun x _ => B.gridPoint_eq_pantsCircle N i x).symm

/-- The cells of the pants times the polygon. -/
abbrev ProductCell (n : ℕ) : Type := PantsCell n × PolygonCell n

/-- The dimension of a cell of the product. -/
abbrev productDim (c : ProductCell n) : ℕ := pantsDim c.1 + polygonDim c.2

/-- The characteristic maps of the cells of the product. -/
def productCellMap (c : ProductCell n) : (Fin (productDim c) → ℝ) → M :=
  B.pantsCircle ∘ fun v =>
    (pantsCellMap c.1 (v ∘ Fin.castAdd _), polygonCellMap c.2 (v ∘ Fin.natAdd _))

/-- The cells partition the part over the compact pants. -/
theorem isCellPartition_productCellMap {mid : ℕ} (hN : n + 1 = 2 * mid) :
    Topology.IsCellPartition (B.pants '' (univ ×ˢ holedPants)) productDim
      (B.productCellMap (n := n)) := by
  rw [← image_pantsCircle]
  exact ((isCellPartition_pantsCellMap hN).prod (isCellPartition_polygonCellMap (by omega))).image
    B.continuousOn_pantsCircle B.injOn_pantsCircle

/-- The open cells of the product. -/
theorem image_productCellMap_ball (c : ProductCell n) :
    B.productCellMap c '' ball 0 1 = B.pantsCircle ''
      ((pantsCellMap c.1 '' ball 0 1) ×ˢ (polygonCellMap c.2 '' ball 0 1)) := by
  rw [productCellMap, image_comp, Topology.IsCellPartition.image_ball_prod]

/-- The nodes of the product. -/
abbrev productNode (p : PantsNode n × Fin (n + 1)) : ProductCell n := (.inl (.inl p.1), .inl p.2)

/-- The edges of the product. -/
abbrev productEdge : ProductEdge n n → ProductCell n
  | .inl (e, y) => (.inl (.inr e), .inl y)
  | .inr (p, y) => (.inl (.inl p), .inr y)

/-- The faces of the product. -/
abbrev productFace : ProductFace n n → ProductCell n
  | .inl (b, y) => (.inr b, .inl y)
  | .inr (e, y) => (.inl (.inr e), .inr y)

/-- The prisms of the product. -/
abbrev productPrism (p : PantsFace × Fin (n + 1)) : ProductCell n := (.inr p.1, .inr p.2)

/-- A node of a boundary torus is a point of its grid. -/
theorem image_productNode_ball (p : PantsNode n × Fin (n + 1)) :
    B.productCellMap (productNode p) '' ball 0 1 =
      {B.gridPoint (n + 1) p.1.1 (nodeRep p.1.2, (p.2 : ℕ))} := by
  rw [image_productCellMap_ball, image_node, image_polygonNode, singleton_prod_singleton,
    image_singleton, gridPoint_eq_pantsCircle]

/-- An arc at a node of the polygon is a step of a grid along the circle. -/
theorem image_productArc_ball (p : PantsNode n) (y : Fin (n + 1)) :
    B.productCellMap (productEdge (.inl (.inl p, y))) '' ball 0 1 =
      B.gridPoint (n + 1) p.1 ''
        (Ioo (nodeRep p.2 : ℝ) (nodeRep p.2 + 1) ×ˢ {((y : ℕ) : ℝ)}) := by
  rw [image_productCellMap_ball, image_arc_ball, image_polygonNode, ← image_singleton,
    image_pantsCircle_grid]

/-- A node of a circle along an edge of the polygon is a step of a grid along the fibre. -/
theorem image_productFibre_ball (p : PantsNode n) (y : Fin (n + 1)) :
    B.productCellMap (productEdge (.inr (p, y))) '' ball 0 1 =
      B.gridPoint (n + 1) p.1 ''
        ({(nodeRep p.2 : ℝ)} ×ˢ Ioo ((y : ℕ) : ℝ) ((y : ℕ) + 1)) := by
  rw [image_productCellMap_ball, image_node, image_polygonEdge_ball, ← image_singleton,
    image_pantsCircle_grid]

/-- An arc along an edge of the polygon is a square of a grid. -/
theorem image_productSquare_ball (p : PantsNode n) (y : Fin (n + 1)) :
    B.productCellMap (productFace (.inr (.inl p, y))) '' ball 0 1 =
      B.gridPoint (n + 1) p.1 ''
        (Ioo (nodeRep p.2 : ℝ) (nodeRep p.2 + 1) ×ˢ Ioo ((y : ℕ) : ℝ) ((y : ℕ) + 1)) := by
  rw [image_productCellMap_ball, image_arc_ball, image_polygonEdge_ball, image_pantsCircle_grid]

/-- A non-zero entry of a tensor product has non-zero factors. -/
theorem tensorMatrix_factors_ne_zero {A α α' γ γ' : Type*} [Ring A] {F : Matrix α γ A}
    {G : Matrix α' γ' ℤ} {x : α × α'} {y : γ × γ'} (h : tensorMatrix F G x y ≠ 0) :
    F x.1 y.1 ≠ 0 ∧ G x.2 y.2 ≠ 0 :=
  ⟨fun e => h (by simp [tensorMatrix, e]), fun e => h (by simp [tensorMatrix, e])⟩

/-- A non-zero entry of an identity is on the diagonal. -/
theorem eq_of_one_apply_ne_zero {A α : Type*} [Zero A] [One A] [DecidableEq α] {i j : α}
    (h : (1 : Matrix α α A) i j ≠ 0) : i = j :=
  by_contra fun hij => h (Matrix.one_apply_ne hij)

/-- An open cell on the boundary of another gives one on the boundary of the product. -/
theorem image_productCellMap_subset_left {f c : PantsCell n} {d : PolygonCell n}
    (h : pantsCellMap f '' ball 0 1 ⊆ pantsCellMap c '' sphere 0 1) :
    B.productCellMap (f, d) '' ball 0 1 ⊆ B.productCellMap (c, d) '' sphere 0 1 := by
  simp only [productCellMap, image_comp]
  exact image_mono (Topology.IsCellPartition.image_ball_prod_subset_left h)

/-- A cell times an open cell on the boundary of another is on the boundary of the product. -/
theorem image_productCellMap_subset_right {c : PantsCell n} {g d : PolygonCell n}
    (h : polygonCellMap g '' ball 0 1 ⊆ polygonCellMap d '' sphere 0 1) :
    B.productCellMap (c, g) '' ball 0 1 ⊆ B.productCellMap (c, d) '' sphere 0 1 := by
  simp only [productCellMap, image_comp]
  exact image_mono (Topology.IsCellPartition.image_ball_prod_subset_right h)

variable {A : Type*} [Ring A] {P : Fin 3 → A} {mid : Fin (n + 1)}
  (hN : n + 1 = 2 * (mid : ℕ))
include hN

/-- The entries of the boundary of the edges of the product are on their boundaries. -/
theorem image_ball_subset_of_productBoundaryOne_ne_zero {x : PantsNode n × Fin (n + 1)}
    {e : ProductEdge n n} (h : Gauge.SeifertTorsion.productBoundaryOne P mid n x e ≠ 0) :
    B.productCellMap (productNode x) '' ball 0 1 ⊆
      B.productCellMap (productEdge e) '' sphere 0 1 := by
  rcases e with ⟨e, y⟩ | ⟨p, y⟩ <;>
    simp only [Gauge.SeifertTorsion.productBoundaryOne, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr] at h <;>
    obtain ⟨h1, h2⟩ := tensorMatrix_factors_ne_zero h
  · obtain rfl : x.2 = y := eq_of_one_apply_ne_zero h2
    exact B.image_productCellMap_subset_left (image_ball_subset_of_pantsEdgeBoundary_ne_zero hN h1)
  · obtain rfl : x.1 = p := eq_of_one_apply_ne_zero h1
    exact B.image_productCellMap_subset_right (image_ball_subset_of_polygonBoundary_ne_zero h2)

/-- The entries of the boundary of the faces of the product are on their boundaries. -/
theorem image_ball_subset_of_productBoundaryTwo_ne_zero {e : ProductEdge n n}
    {f : ProductFace n n} (h : Gauge.SeifertTorsion.productBoundaryTwo P mid n e f ≠ 0) :
    B.productCellMap (productEdge e) '' ball 0 1 ⊆
      B.productCellMap (productFace f) '' sphere 0 1 := by
  rcases e with ⟨e, y⟩ | ⟨p, y⟩ <;> rcases f with ⟨c, z⟩ | ⟨c, z⟩ <;>
    simp only [Gauge.SeifertTorsion.productBoundaryTwo, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.neg_apply, neg_ne_zero, Matrix.zero_apply, ne_eq, not_true_eq_false] at h
  · obtain ⟨h1, h2⟩ := tensorMatrix_factors_ne_zero h
    obtain rfl : y = z := eq_of_one_apply_ne_zero h2
    exact B.image_productCellMap_subset_left (image_ball_subset_of_pantsFaceBoundary_ne_zero hN h1)
  · obtain ⟨h1, h2⟩ := tensorMatrix_factors_ne_zero h
    obtain rfl : e = c := eq_of_one_apply_ne_zero h1
    exact B.image_productCellMap_subset_right (image_ball_subset_of_polygonBoundary_ne_zero h2)
  · obtain ⟨h1, h2⟩ := tensorMatrix_factors_ne_zero h
    obtain rfl : y = z := eq_of_one_apply_ne_zero h2
    exact B.image_productCellMap_subset_left (image_ball_subset_of_pantsEdgeBoundary_ne_zero hN h1)

/-- The entries of the boundary of the prisms of the product are on their boundaries. -/
theorem image_ball_subset_of_productBoundaryThree_ne_zero {f : ProductFace n n}
    {p : PantsFace × Fin (n + 1)}
    (h : Gauge.SeifertTorsion.productBoundaryThree P mid n f p ≠ 0) :
    B.productCellMap (productFace f) '' ball 0 1 ⊆
      B.productCellMap (productPrism p) '' sphere 0 1 := by
  rcases f with ⟨c, z⟩ | ⟨c, z⟩ <;>
    simp only [Gauge.SeifertTorsion.productBoundaryThree, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr] at h <;>
    obtain ⟨h1, h2⟩ := tensorMatrix_factors_ne_zero h
  · obtain rfl : c = p.1 := eq_of_one_apply_ne_zero h1
    exact B.image_productCellMap_subset_right (image_ball_subset_of_polygonBoundary_ne_zero h2)
  · obtain rfl : z = p.2 := eq_of_one_apply_ne_zero h2
    exact B.image_productCellMap_subset_left (image_ball_subset_of_pantsFaceBoundary_ne_zero hN h1)

end Manifold3.SeifertBlocks
