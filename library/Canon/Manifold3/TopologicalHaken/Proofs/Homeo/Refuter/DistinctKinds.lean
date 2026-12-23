/-
Criteria for two kinds of vertices to be distinct.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.PairKinds
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SmallKindTest

/-!
# Distinct kinds of vertices

A small vertex has commuting even squares and a rigid one has not, so a kind of small vertices is
distinct from a kind of rigid ones.  A kind without an axis, an even element other than the
identity that all conjugations keep or invert, is distinct from a kind whose fibre is one.

## Main results

* `LowDimensionalTopology.Refuter.AreDistinct.of_isSmall`, `LowDimensionalTopology.Refuter.AreDistinct.of_fibre`.
* `LowDimensionalTopology.Refuter.areDistinct_smallKind`.
-/

open LowDimensionalTopology.GraphSystems

noncomputable section

-- The types of descriptions and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

variable {τ τ' : Type} [Primcodable τ] [Primcodable τ'] {T : KindTest τ} {U : KindTest τ'}

/-- **A kind of small vertices and a kind of rigid ones are distinct.** -/
theorem AreDistinct.of_isSmall (hT : ∀ c v κ, T.test c v κ = true → c.isSmall v = true)
    (hU : ∀ c v κ, U.test c v κ = true → c.isSmall v = false) : AreDistinct T U := by
  intro c c' χ χ' m m' v w κ κ' hc hc' ψ hψ
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ :=
    ((hc'.tested w).standard.rigid (by simp [hU _ _ _ hc'.passes])).1
  have hev : ∀ x, (c'.markedVertex χ' m' w).parity x = 1 →
      (c.markedVertex χ m v).parity (ψ.symm x) = 1 := fun x hx => by
    rw [← hψ, ψ.apply_symm_apply, hx]
  have h := ((hc.tested v).standard.small_squares (hT _ _ _ hc.passes) (ψ.symm a) (ψ.symm b)
    (hev a ha) (hev b hb)).map ψ
  simp only [map_mul, ψ.apply_symm_apply] at h
  exact hab (Subtype.ext h)

/-- **A kind without axes and a kind with an even fibre are distinct.** -/
theorem AreDistinct.of_fibre
    (hT : ∀ c χ m v κ, T.Certifies c χ m v κ → ∀ t, t ≠ 1 →
      (c.markedVertex χ m v).parity t = 1 → (∀ g, g * t * g⁻¹ = t ∨ g * t * g⁻¹ = t⁻¹) → False)
    (hU : ∀ c χ m v κ, U.Certifies c χ m v κ → (c.markedVertex χ m v).fibre ≠ 1 ∧
      (c.markedVertex χ m v).parity (c.markedVertex χ m v).fibre = 1) :
    AreDistinct T U := by
  intro c c' χ χ' m m' v w κ κ' hc hc' ψ hψ
  obtain ⟨hne, hev⟩ := hU c' χ' m' w κ' hc'
  refine hT c χ m v κ hc (ψ.symm (c'.markedVertex χ' m' w).fibre) (by simpa using hne)
    (by rw [← hψ, ψ.apply_symm_apply, hev]) fun g => ?_
  exact ((hc'.tested w).standard.fibre_conj (ψ g)).imp
    (fun e => ψ.injective (by simpa [PieceCode.gluedVertex] using e))
    fun e => ψ.injective (by simpa [PieceCode.gluedVertex] using e)

/-- A passing small vertex is small. -/
theorem isSmall_of_smallKind {c : PieceCode} {v : ℕ} {κ : SmallCert}
    (h : smallKind.test c v κ = true) : c.isSmall v = true := by
  simp only [smallKind, smallKindTest, Bool.and_eq_true] at h
  exact h.1.1.1

/-- **The kind of small vertices is distinct from every kind of rigid vertices.** -/
theorem areDistinct_smallKind (hU : ∀ c v κ, U.test c v κ = true → c.isSmall v = false) :
    AreDistinct smallKind U :=
  AreDistinct.of_isSmall (fun _ _ _ => isSmall_of_smallKind) hU

end LowDimensionalTopology.Refuter
