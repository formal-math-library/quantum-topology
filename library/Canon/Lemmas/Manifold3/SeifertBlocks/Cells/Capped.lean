/-
The regular cells of a manifold with Seifert blocks named by the capped cells.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Incidence
import Canon.Lemmas.Manifold3.SeifertBlocks.Cells.Pants
import Canon.Lemmas.Manifold3.SeifertBlocks.Cells.Regular

/-!
# The cells of a manifold with Seifert blocks

The cells of the pants times the polygon, two discs and two balls in each solid torus are regular
cells of the manifold.  In each dimension they are the capped cells, and the staircase boundaries
of those are supported on the cells below.

* `Manifold3.SeifertBlocks.blockCells`: the regular cells.
* `Manifold3.SeifertBlocks.blockCellEquiv`: their names in each dimension.
* `Manifold3.SeifertBlocks.below_of_integerBoundary_ne_zero`: the support of the boundaries.
* `Manifold3.SeifertBlocks.endSlope_le_mid`: the hypothesis on the slopes at the counts.
-/

open Metric Set
open scoped Manifold ContDiff
open Gauge.SeifertTorsion (Cap CappedCells nodeRep integerBoundary side)

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i) {n : ℕ}

/-- The cells of the manifold. -/
abbrev BlockCell (n : ℕ) : Type := ProductCell n ⊕ (Cap ⊕ Cap)

/-- The cell of the product at a cell of a grid, by its two sides. -/
def gridCell (i : Fin 3) (f g : Bool) (j y : Fin (n + 1)) : ProductCell n :=
  (bif f then .inl (.inr (.inl (i, j))) else .inl (.inl (i, j)), bif g then .inr y else .inl y)

/-- Its dimension. -/
theorem productDim_gridCell (i : Fin 3) (f g : Bool) (j y : Fin (n + 1)) :
    productDim (gridCell i f g j y) = f.toNat + g.toNat := by
  cases f <;> cases g <;> rfl

/-- Its open cell is that of the grid. -/
theorem image_gridCell_ball (i : Fin 3) (f g : Bool) (j y : Fin (n + 1)) :
    B.productCellMap (gridCell i f g j y) '' ball 0 1 =
      B.openGridCell (n + 1) i f g (nodeRep j, ((y : ℕ) : ℤ)) := by
  cases f <;> cases g
  · refine (B.image_productNode_ball ((i, j), y)).trans ?_
    simp [openGridCell, side]
  · refine (B.image_productFibre_ball (i, j) y).trans ?_
    simp [openGridCell, side]
  · refine (B.image_productArc_ball (i, j) y).trans ?_
    simp [openGridCell, side]
  · refine (B.image_productSquare_ball (i, j) y).trans ?_
    simp [openGridCell, side]

variable {mid : Fin (n + 1)} (hmid : 2 * (mid : ℕ) = n + 1)
  (hw : ∀ i, (B.endSlope hβ i).width ≤ ((mid : ℕ) : ℤ))

/-- **The regular cells of the manifold.** -/
def blockCells : Topology.RegularCells M (BlockCell n) :=
  B.cappedCells hβ (B.isCellPartition_productCellMap hmid.symm) gridCell productDim_gridCell
    B.image_gridCell_ball hmid hw

/-- The cell with the name of a capped cell. -/
def blockCell : ∀ q, CappedCells n n q → BlockCell n
  | 0, p => .inl (productNode p)
  | 1, e => .inl (productEdge e)
  | 2, x => x.elim (fun f => .inl (productFace f)) fun c => .inr (.inl c)
  | 3, x => x.elim (fun p => .inl (productPrism p)) fun c => .inr (.inr c)
  | _ + 4, x => x.elim

/-- Its dimension. -/
theorem dim_blockCell : ∀ q x, (B.blockCells hβ hmid hw).dim (blockCell q x) = q
  | 0, _ => rfl
  | 1, .inl (_, _) => rfl
  | 1, .inr (_, _) => rfl
  | 2, .inl (.inl (_, _)) => rfl
  | 2, .inl (.inr (_, _)) => rfl
  | 2, .inr _ => rfl
  | 3, .inl _ => rfl
  | 3, .inr _ => rfl
  | _ + 4, x => x.elim

/-- The names are not repeated. -/
theorem injective_blockCell : ∀ q, Function.Injective (blockCell (n := n) q)
  | 0, ⟨_, _⟩, ⟨_, _⟩, h => by simpa [blockCell, productNode] using h
  | 1, x, y, h => by
    rcases x with ⟨x, k⟩ | ⟨x, k⟩ <;> rcases y with ⟨y, l⟩ | ⟨y, l⟩ <;>
      simp [blockCell, productEdge] at h ⊢ <;> exact h
  | 2, x, y, h => by
    rcases x with (⟨x, k⟩ | ⟨x, k⟩) | x <;> rcases y with (⟨y, l⟩ | ⟨y, l⟩) | y <;>
      simp [blockCell, productFace] at h ⊢ <;> exact h
  | 3, x, y, h => by
    rcases x with ⟨x, k⟩ | x <;> rcases y with ⟨y, l⟩ | y <;>
      simp [blockCell, productPrism] at h ⊢ <;> exact h
  | _ + 4, x, _, _ => x.elim

/-- Every cell has a name. -/
theorem exists_blockCell_eq (c : BlockCell n) :
    ∃ x, blockCell ((B.blockCells hβ hmid hw).dim c) x = c := by
  rcases c with ⟨(p | e) | f, y | y⟩ | c | c
  · exact ⟨(p, y), rfl⟩
  · exact ⟨.inr (p, y), rfl⟩
  · exact ⟨.inl (e, y), rfl⟩
  · exact ⟨.inl (.inr (e, y)), rfl⟩
  · exact ⟨.inl (.inl (f, y)), rfl⟩
  · exact ⟨.inl (f, y), rfl⟩
  · exact ⟨.inr c, rfl⟩
  · exact ⟨.inr c, rfl⟩

/-- **The capped cells name the cells in each dimension.** -/
def blockCellEquiv (q : ℕ) :
    CappedCells n n q ≃ {c // (B.blockCells hβ hmid hw).dim c = q} :=
  Equiv.ofBijective (fun x => ⟨blockCell q x, B.dim_blockCell hβ hmid hw q x⟩)
    ⟨fun x y h => injective_blockCell q (congrArg Subtype.val h), fun ⟨c, hc⟩ => by
      subst hc
      obtain ⟨x, hx⟩ := B.exists_blockCell_eq hβ hmid hw c
      exact ⟨x, Subtype.ext hx⟩⟩

/-- **The staircase boundaries are supported on the cells below.** -/
theorem below_of_integerBoundary_ne_zero :
    ∀ q x y, integerBoundary (B.endSlope hβ) mid q x y ≠ 0 →
      (B.blockCells hβ hmid hw).Below (B.blockCellEquiv hβ hmid hw q x).1
        (B.blockCellEquiv hβ hmid hw (q + 1) y).1
  | 0, _, _, h => B.image_ball_subset_of_productBoundaryOne_ne_zero hmid.symm h
  | 1, _, .inl _, h => B.image_ball_subset_of_productBoundaryTwo_ne_zero hmid.symm h
  | 1, e, .inr c, h => by
    simp only [integerBoundary, Matrix.fromCols_apply_inr] at h
    rcases e with ⟨⟨i, j⟩ | i, y⟩ | ⟨⟨i, j⟩, y⟩
    · exact (B.below_disc_of_meridians hβ (B.isCellPartition_productCellMap hmid.symm) gridCell
        productDim_gridCell B.image_gridCell_ball hmid hw i j y c).1 h
    · simp [Gauge.SeifertTorsion.meridians] at h
    · exact (B.below_disc_of_meridians hβ (B.isCellPartition_productCellMap hmid.symm) gridCell
        productDim_gridCell B.image_gridCell_ball hmid hw i j y c).2 h
  | 2, .inl _, .inl _, h => B.image_ball_subset_of_productBoundaryThree_ne_zero hmid.symm h
  | 2, .inl f, .inr c, h => by
    simp only [integerBoundary, Matrix.fromBlocks_apply₁₂] at h
    rcases f with ⟨f, y⟩ | ⟨⟨i, j⟩ | i, y⟩
    · simp [Gauge.SeifertTorsion.bands] at h
    · exact B.below_ball_of_bands hβ (B.isCellPartition_productCellMap hmid.symm) gridCell
        productDim_gridCell B.image_gridCell_ball hmid hw i j y c h
    · simp [Gauge.SeifertTorsion.bands] at h
  | 2, .inr _, .inl _, h => by simp [integerBoundary] at h
  | 2, .inr (i, d), .inr (i', e), h => by
    obtain rfl : i = i' := by
      by_contra hne
      simp [integerBoundary, Gauge.SeifertTorsion.ballSign, hne] at h
    exact B.below_disc_ball hβ (B.isCellPartition_productCellMap hmid.symm) gridCell
      productDim_gridCell B.image_gridCell_ball hmid hw i d e
  | _ + 3, _, y, _ => y.elim

include hw in
/-- The counts bound both numbers of each slope. -/
theorem endSlope_le_mid (i : Fin 3) :
    (B.endSlope hβ i).β ≤ (mid : ℕ) ∧ |(B.endSlope hβ i).α| ≤ (mid : ℕ) := by
  have h := hw i
  have h1 := (B.endSlope hβ i).β_pos
  have h2 := abs_nonneg (B.endSlope hβ i).α
  simp only [Gauge.SeifertTorsion.Slope.width] at h
  exact ⟨by linarith, by linarith⟩

end Manifold3.SeifertBlocks
