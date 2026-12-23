/-
The pairs of distinct kinds among small, horizontal and lattice vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.LatticeMembers
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.DistinctKinds
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.HorizontalKind
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.LatticeKind

/-!
# Small, horizontal and lattice vertices are of distinct kinds

Horizontal and lattice vertices are rigid, and a lattice vertex has no even element other than
the identity that all conjugations keep or invert, while the fibre of a horizontal vertex is one.

## Main results

* `LowDimensionalTopology.Refuter.areDistinct_small_horizontal`,
  `LowDimensionalTopology.Refuter.areDistinct_small_lattice`,
  `LowDimensionalTopology.Refuter.areDistinct_lattice_horizontal`.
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

/-- A passing horizontal vertex is not small. -/
theorem isSmall_eq_false_of_horizontalKind {c : PieceCode} {v : ℕ} {κ : HorizontalCert}
    (h : horizontalKind.test c v κ = true) : c.isSmall v = false := by
  simp only [horizontalKind, horizontalTest, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp only [h]

/-- A passing lattice vertex is not small. -/
theorem isSmall_eq_false_of_latticeKind {c : PieceCode} {v : ℕ}
    {κ : Exact.LatticeVertexCert} (h : latticeKind.test c v κ = true) : c.isSmall v = false :=
  (latticeKindTest_iff.1 h).1

/-- **A certified lattice vertex has no axis.** -/
theorem eq_one_of_axis_lattice {κ : Exact.LatticeVertexCert}
    (h : latticeKind.Certifies c χ m v κ) {t : listedGroup (c.1.toGraphCode.vertex v)}
    (ht : (c.markedVertex χ m v).parity t = 1)
    (hinv : ∀ g, g * t * g⁻¹ = t ∨ g * t * g⁻¹ = t⁻¹) : t = 1 := by
  obtain ⟨θ, ρ, hD, -⟩ :=
    exists_certificate_of_latticeKindTest h.isCodeParity h.hasMarks h.passes
  by_contra hne
  exact hD.not_keepsParity_fibred (X := c.markedVertex χ m v) (X' := c.markedVertex χ m v)
    (fun g hg => (h.tested v).standard.torsionFree g hg) hne ht hinv (MulEquiv.refl _)
    fun _ => rfl

/-- The fibre of a certified horizontal vertex is even and is not the identity. -/
theorem fibre_ne_one_horizontal {κ : HorizontalCert} (h : horizontalKind.Certifies c χ m v κ) :
    (c.markedVertex χ m v).fibre ≠ 1 ∧
      (c.markedVertex χ m v).parity (c.markedVertex χ m v).fibre = 1 := by
  obtain ⟨-, -, -, e, he⟩ := isHorizontalVertex_of_test h.isCodeParity h.hasMarks h.passes
  refine ⟨fun h1 => ?_, ?_⟩
  · have h2 := he.fibre
    rw [h1, map_one, horizontalFibre] at h2
    exact absurd (congrArg (fun x => x.left) h2.symm) (by simp [← DihedralGroup.r_zero])
  · rw [he.parity, he.fibre, horizontalParity_apply, horizontalFibre, SemidirectProduct.left_inl]
    rfl

/-- **Small and horizontal vertices are of distinct kinds.** -/
theorem areDistinct_small_horizontal : AreDistinct smallKind horizontalKind :=
  areDistinct_smallKind fun _ _ _ => isSmall_eq_false_of_horizontalKind

/-- **Small and lattice vertices are of distinct kinds.** -/
theorem areDistinct_small_lattice : AreDistinct smallKind latticeKind :=
  areDistinct_smallKind fun _ _ _ => isSmall_eq_false_of_latticeKind

/-- **Lattice and horizontal vertices are of distinct kinds.** -/
theorem areDistinct_lattice_horizontal : AreDistinct latticeKind horizontalKind :=
  AreDistinct.of_fibre (fun _ _ _ _ _ h _ hne ht hinv => hne (eq_one_of_axis_lattice h ht hinv))
    fun _ _ _ _ _ => fibre_ne_one_horizontal

end LowDimensionalTopology.Refuter
