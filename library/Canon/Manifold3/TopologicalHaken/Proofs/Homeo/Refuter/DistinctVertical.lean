/-
Vertical vertices are of a kind of their own.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Horizontal.Distinct
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.DistinctValues
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VerticalKindTest

/-!
# Vertical vertices against the other kinds

A vertical vertex is rigid, its fibre is an axis, which a lattice vertex has not, and the fibre
commutes with the reflections, which an axis of a horizontal vertex does not.

## Main results

* `LowDimensionalTopology.Refuter.areDistinct_small_vertical`,
  `LowDimensionalTopology.Refuter.areDistinct_lattice_vertical`,
  `LowDimensionalTopology.Refuter.areDistinct_vertical_horizontal`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred

noncomputable section

-- The types of descriptions and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

variable {c : PieceCode}
  {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
  {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}
  {v : Fin c.1.toGraphCode.numVertices}

/-- A passing vertical vertex is not small. -/
theorem isSmall_eq_false_of_verticalKind {c : PieceCode} {v : ℕ} {κ : VerticalCert}
    (h : verticalKind.test c v κ = true) : c.isSmall v = false := by
  simp only [verticalKind, verticalKindTest, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp only [h]

/-- The fibre of a certified vertical vertex is even and is not the identity. -/
theorem fibre_ne_one_vertical {κ : VerticalCert} (h : verticalKind.Certifies c χ m v κ) :
    (c.markedVertex χ m v).fibre ≠ 1 ∧
      (c.markedVertex χ m v).parity (c.markedVertex χ m v).fibre = 1 := by
  obtain ⟨e, hX, hfib, -⟩ :=
    isVerticalModel_of_verticalKindTest h.isCodeParity h.hasMarks h.passes
  have hne : e (vIncl SeifertBordered.fibre) ≠ 1 := fun h1 => one_ne_zero
    (vIncl_fibre_zpow_eq_one (k := 1) hX.valid.shape.bordered hX.valid.shape.ne_zero (by
      rw [zpow_one]
      exact e.injective (h1.trans e.map_one.symm)))
  have hev : (c.markedVertex χ m v).parity (e (vIncl SeifertBordered.fibre)) = 1 := by
    rw [hX.parity, MirrorGroup.parity_incl]
  rcases hfib with hf | hf <;> rw [hf]
  exacts [⟨hne, hev⟩, ⟨inv_ne_one.2 hne, by rw [map_inv, hev, inv_one]⟩]

/-- **Small and vertical vertices are of distinct kinds.** -/
theorem areDistinct_small_vertical : AreDistinct smallKind verticalKind :=
  areDistinct_smallKind fun _ _ _ => isSmall_eq_false_of_verticalKind

/-- **Lattice and vertical vertices are of distinct kinds.** -/
theorem areDistinct_lattice_vertical : AreDistinct latticeKind verticalKind :=
  AreDistinct.of_fibre (fun _ _ _ _ _ h _ hne ht hinv => hne (eq_one_of_axis_lattice h ht hinv))
    fun _ _ _ _ _ => fibre_ne_one_vertical

/-- **Vertical and horizontal vertices are of distinct kinds.** -/
theorem areDistinct_vertical_horizontal : AreDistinct verticalKind horizontalKind := by
  intro c c' χ χ' m m' v w κ κ' h h' ψ hψ
  obtain ⟨e, hX, -, -⟩ :=
    isVerticalModel_of_verticalKindTest h.isCodeParity h.hasMarks h.passes
  obtain ⟨-, -, -, e', he'⟩ :=
    isHorizontalVertex_of_test h'.isCodeParity h'.hasMarks h'.passes
  exact (he'.not_keepsParity_vertical hX.valid.shape.bordered hX.valid.shape.ne_zero
    hX.valid.shape.coprime e hX.parity).2 ψ hψ

end LowDimensionalTopology.Refuter
