import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.NormalCell
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarCellPath
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarContractible

/-!
# Cells of framed bordisms have adjoints

A normal cell gives two maps from planar grids to framed bordisms, one for each orientation, which
send the falling, respectively the rising, steep step to the cell up to a path. Among the types of
planar grids the falling step has a right adjoint and the rising one a left adjoint. As every cell
is joined to a normal one, in an injectively fibrant space the image of every `k`-morphism of
framed bordisms, `1 ≤ k < n`, has both adjoints.

## Main results

* `Canon.Bordism.hasAdjointsAt_map_of_isNormalCell`: normal cells.
* `Canon.Bordism.hasAdjointsAt_map_pBordFr`: all cells.
-/

open CategoryTheory Opposite Simplicial

namespace Canon.Bordism

open MultiSimplicialSpace

/-- A property of the steep step among the types of planar grids passes to the image of a normal
cell, when it passes to images and pairs. -/
theorem holdsAt_map_of_isNormalCell
    {P : ∀ {m : ℕ} {X : MultiSimplicialSpace.{0} (m + 2)} {x y : X.Object},
      (Hom x y).Object → Prop}
    (hP : IsPairStable P) {j r : ℕ} {e : ℝ} (he : e = 1 ∨ e = -1)
    (h : HoldsAt P (j + 1) (planarTypes j r) (stepCell j r e he))
    {R : MultiSimplicialSpace.{0} (r + 2 + j)} (hR : IsInjectivelyFibrant R)
    (Φ : (PBordFr (r + 2 + j)).level 1 ⟶ R)
    {σ : StructuredFamily (framingStructure (r + 2 + j)) 1
      (fun i ↦ (MultiSimplex.cell (j + 1) (r + 2 + j) i).len) ⦋0⦌}
    (hσ : IsNormalCell (j + 1) σ) :
    HoldsAt P (j + 1) R ((Φ.app (op (MultiSimplex.cell (j + 1) (r + 2 + j)))).app _ σ) := by
  have hε : -e * -e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hk : ∀ i : Fin (r + 2 + j), (i : ℕ) ≤ j →
      (MultiSimplex.cell (j + 1) (r + 2 + j) i).len ≠ 0 :=
    fun i hi ↦ by simp [MultiSimplex.cell_len, Nat.lt_succ_of_le hi]
  refine HoldsAt.congr ?_ (HoldsAt.of_rectification hP (isHomotopyDiscrete_planarGrids j r) hR
    (planarCell (-e) hε hσ ≫ Φ) (w := bandStep j r hk e he) h)
  refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ (Φ.app _))
    (π₀_mk_planarCell_bandStep hσ hk he hε)).trans
      (SSet.mapπ₀_mk (Φ.app (op (MultiSimplex.cell (j + 1) (r + 2 + j)))) σ))
  exact (SSet.mapπ₀_mk (Φ.app _) _).symm

/-- The image of a normal cell at level `j + 1` has both adjoints. -/
theorem hasAdjointsAt_map_of_isNormalCell {j r : ℕ} {R : MultiSimplicialSpace.{0} (r + 2 + j)}
    (hR : IsInjectivelyFibrant R) (Φ : (PBordFr (r + 2 + j)).level 1 ⟶ R)
    {σ : StructuredFamily (framingStructure (r + 2 + j)) 1
      (fun i ↦ (MultiSimplex.cell (j + 1) (r + 2 + j) i).len) ⦋0⦌}
    (hσ : IsNormalCell (j + 1) σ) :
    HasAdjointsAt (j + 1) R ((Φ.app (op (MultiSimplex.cell (j + 1) (r + 2 + j)))).app _ σ) :=
  ⟨holdsAt_map_of_isNormalCell isPairStable_right (Or.inr rfl) (hasRightAdjointAt_stepCell j r)
      hR Φ hσ,
    holdsAt_map_of_isNormalCell isPairStable_left (Or.inl rfl) (hasLeftAdjointAt_stepCell j r)
      hR Φ hσ⟩

/-- In an injectively fibrant space the image of every `k`-morphism of framed bordisms of dimension
`n` has both adjoints, for `1 ≤ k < n`. -/
theorem hasAdjointsAt_map_pBordFr {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {R : MultiSimplicialSpace.{0} n} (hR : IsInjectivelyFibrant R)
    (Φ : (PBordFr n).level 1 ⟶ R)
    (c : (((PBordFr n).level 1).obj (op (MultiSimplex.cell k n))) _⦋0⦌) :
    HasAdjointsAt k R ((Φ.app (op (MultiSimplex.cell k n))).app _ c) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 + j := ⟨n - 2 - j, by omega⟩
  obtain ⟨σ, hσ, e⟩ := exists_isNormalCell (j + 1) _ c
  have e' := (SSet.mapπ₀_mk (Φ.app (op (MultiSimplex.cell (j + 1) (r + 2 + j)))) σ).symm.trans
    ((congrArg (SSet.mapπ₀ (Φ.app _)) e).trans (SSet.mapπ₀_mk (Φ.app _) c))
  have h := hasAdjointsAt_map_of_isNormalCell hR Φ hσ
  exact ⟨h.1.congr e', h.2.congr e'⟩

end Canon.Bordism
