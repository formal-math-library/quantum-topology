/-
The exponent `2 * D` of the invariant of Witten, Reshetikhin and Turaev at `ξ = ζ ^ (2 * D)`.
-/
import Canon.QuantumInvariant.WRT
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Canon.Lemmas.RootSystem.FiniteTypeExamples
import Canon.Lemmas.RootSystem.TypeD4

/-!
# The integer `D` in `ξ = ζ ^ (2 * D)`

The invariant `τ_M (ξ)` is read at the levels `ζ` with `ζ ^ (2 * D) = ξ`.  Here `D = C.index` is
the order of the weight lattice modulo the root lattice, so `D • X ⊆ Y`, and it has the values
of the table of constants of Habiro and Lê: `2` for `B_n` and `C_n`, `4` for `D_n`, of either
parity of `n`, `3` for `E₆`, `1` for `F₄` and `G₂`.  The exponent differs from the least
denominator of the invariant form, which is `1` for `B₂` and `C₃`.

## Main results

* `QuantumGroup.CartanDatum.index_smul_mem_closure`: `D • μ` is in the root lattice.
* `WRT.Lie.isValueAt_iff_latticeIndex`: the exponent is twice the index of the root lattice in
  the weight lattice.
* `WRT.Lie.isValueAt_rootLengths_iff`, `WRT.Lie.isValueAt_typeD_iff`: the exponents `4`, `2` and
  `8` of the types with two lengths of roots and of type `D`.
* `WRT.Lie.IsValueAt.exists_box_eq`: the box of the Kirby colour is fixed by `ξ` and `D`.
-/

open scoped Manifold ContDiff

namespace QuantumGroup

namespace CartanDatum

section Lattice

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- `D • X ⊆ Y`: the multiple by `D` of every weight lies in the root lattice, for a datum of
finite type. -/
theorem index_smul_mem_closure (hC : C.IsFiniteType) (μ : I → ℤ) :
    C.index • μ ∈ AddSubgroup.closure (Set.range C.simpleRoot) := by
  rw [← C.index_closure_range_simpleRoot hC, natCast_zsmul]
  exact AddSubgroup.nsmul_index_mem _ μ

end Lattice

open FiniteTypes

/-- `D = 2` in type `B₂`, in both numberings. -/
theorem index_typeB_two_eq : (typeB 2).index = 2 ∧ typeB2.index = 2 :=
  ⟨by decide, by decide⟩

/-- `D = 2` in the types `B₃`, `B₄`, `C₃` and `C₄`. -/
theorem index_typeB_typeC :
    (typeB 3).index = 2 ∧ (typeC 3).index = 2 ∧ (typeB 4).index = 2 ∧ (typeC 4).index = 2 :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

/-- `D = 4` in the types `D₄`, `D₅` and `D₆`, of even and odd rank. -/
theorem index_typeD : (typeD 4).index = 4 ∧ (typeD 5).index = 4 ∧ (typeD 6).index = 4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `D = 3` in type `E₆`, and `D = 1` in the types `F₄` and `G₂`. -/
theorem index_exceptional : typeE6.index = 3 ∧ typeF4.index = 1 ∧ typeG2.index = 1 :=
  ⟨by decide +kernel, by decide +kernel, by decide⟩

end CartanDatum

end QuantumGroup

namespace WRT

namespace Lie

open QuantumGroup QuantumGroup.CartanDatum

universe u

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {ξ z : ℂ}

/-- The exponent of the levels read at `ξ` is twice the index of the root lattice in the weight
lattice, `2 * |X / Y|`, for every simple Lie algebra. -/
theorem isValueAt_iff_latticeIndex (hC : C.IsFiniteType) :
    IsValueAt C ξ M o z ↔ ∃ ζ : ℂ,
      ζ ^ (2 * (AddSubgroup.closure (Set.range C.simpleRoot)).index) = ξ ∧
        IsValue C ζ M o z := by
  have h : ∀ ζ : ℂ, ζ ^ (2 * C.index) =
      ζ ^ (2 * (AddSubgroup.closure (Set.range C.simpleRoot)).index) := fun ζ => by
    rw [← C.index_closure_range_simpleRoot hC]
    exact_mod_cast zpow_natCast ζ (2 * (AddSubgroup.closure (Set.range C.simpleRoot)).index)
  simp only [IsValueAt, IsValueAt.levelRoot, h]

/-- The exponents of the types with two lengths of roots: the fourth roots of `ξ` for `B₂` and
`C₃`, and the square roots for `F₄` and `G₂`. -/
theorem isValueAt_rootLengths_iff :
    (IsValueAt typeB2 ξ M o z ↔ ∃ ζ : ℂ, ζ ^ 4 = ξ ∧ IsValue typeB2 ζ M o z) ∧
    (IsValueAt (FiniteTypes.typeC 3) ξ M o z ↔
      ∃ ζ : ℂ, ζ ^ 4 = ξ ∧ IsValue (FiniteTypes.typeC 3) ζ M o z) ∧
    (IsValueAt FiniteTypes.typeF4 ξ M o z ↔
      ∃ ζ : ℂ, ζ ^ 2 = ξ ∧ IsValue FiniteTypes.typeF4 ζ M o z) ∧
    (IsValueAt typeG2 ξ M o z ↔ ∃ ζ : ℂ, ζ ^ 2 = ξ ∧ IsValue typeG2 ζ M o z) := by
  simp only [IsValueAt, IsValueAt.levelRoot, index_typeB_two_eq.2, index_typeB_typeC.2.1,
    index_exceptional.2.1, index_exceptional.2.2]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- The exponent of type `D` in even and odd rank: the eighth roots of `ξ`. -/
theorem isValueAt_typeD_iff :
    (IsValueAt (FiniteTypes.typeD 4) ξ M o z ↔
      ∃ ζ : ℂ, ζ ^ 8 = ξ ∧ IsValue (FiniteTypes.typeD 4) ζ M o z) ∧
    (IsValueAt (FiniteTypes.typeD 5) ξ M o z ↔
      ∃ ζ : ℂ, ζ ^ 8 = ξ ∧ IsValue (FiniteTypes.typeD 5) ζ M o z) := by
  simp only [IsValueAt, IsValueAt.levelRoot, index_typeD.1, index_typeD.2.1]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- An invariant at `ξ` is the invariant at a level whose Kirby colour runs over the weights with
coordinates in `[0, 2 r D)`, where `r` is the order of `ξ`. -/
theorem IsValueAt.exists_box_eq (h : IsValueAt C ξ M o z) :
    ∃ ζ : ℂ, IsValue C ζ M o z ∧
      IsStrongKirbyLevel.box C ζ =
        {μ | ∀ i, 0 ≤ μ i ∧ μ i < 2 * (orderOf ξ : ℤ) * C.index} := by
  obtain ⟨ζ, rfl, hz⟩ := h
  exact ⟨ζ, hz, rfl⟩

end Lie

end WRT
