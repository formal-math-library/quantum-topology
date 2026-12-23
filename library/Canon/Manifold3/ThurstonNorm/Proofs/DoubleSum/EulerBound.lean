/-
Bounds on the negative part of the Euler characteristic of the parts of a set.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.DisjointUnion
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerCover
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerGluing

/-!
# Bounds on the Euler characteristic of the parts of a set

A set has Euler bound `n` when each closed and relatively open part has an Euler characteristic
not below `-n`. For a surface this says that the negative parts of the Euler characteristics of
the components add up to at most `n`.

## Main definitions

* `Manifold3.DoubleSum.EulerBound`

## Main results

* `Manifold3.DoubleSum.EulerBound.of_homeomorph`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Manifold3.DoubleSum

open Canon

variable {N : Type} [TopologicalSpace N]

/-- Every closed and relatively open part has an Euler characteristic of at least `-n`. -/
def EulerBound (X : Set N) (n : ℕ) : Prop :=
  ∀ Z : Set N, IsClosed Z → (∃ W, IsOpen W ∧ Z = X ∩ W) → ∃ χ, HasEulerChar Z χ ∧ -χ ≤ n

theorem EulerBound.mono {X : Set N} {m n : ℕ} (h : EulerBound X m) (hmn : m ≤ n) :
    EulerBound X n := fun Z hZ hW => by
  obtain ⟨χ, hχ, hle⟩ := h Z hZ hW
  exact ⟨χ, hχ, hle.trans (by exact_mod_cast hmn)⟩

/-- The bound passes along homeomorphisms of compact sets. -/
theorem EulerBound.of_homeomorph [T2Space N] {X Y : Set N} {n : ℕ} (h : EulerBound X n)
    (hX : IsCompact X) (e : X ≃ₜ Y) : EulerBound Y n := by
  rintro Z hZ ⟨W, hW, rfl⟩
  set P : Set X := e ⁻¹' (Subtype.val ⁻¹' W)
  have hPo : IsOpen P := (hW.preimage continuous_subtype_val).preimage e.continuous
  have hPc : IsClosed P := by
    have : P = e ⁻¹' (Subtype.val ⁻¹' (Y ∩ W)) := by
      ext x
      exact ⟨fun hx => ⟨(e x).2, hx⟩, fun hx => hx.2⟩
    rw [this]
    exact (hZ.preimage continuous_subtype_val).preimage e.continuous
  have := isCompact_iff_compactSpace.1 hX
  obtain ⟨V, hV, hVP⟩ := isOpen_induced_iff.1 hPo
  have himg : Subtype.val '' P = X ∩ V := by rw [← hVP, Subtype.image_preimage_coe]
  obtain ⟨χ, hχ, hle⟩ := h _ (hPc.isCompact.image continuous_subtype_val).isClosed ⟨V, hV, himg⟩
  refine ⟨χ, ((hχ.of_homeomorph (IsEmbedding.subtypeVal.homeomorphImage P).symm).of_homeomorph
    (preimageHomeomorph e (Subtype.val ⁻¹' W))).of_homeomorph ?_, hle⟩
  exact
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

end Manifold3.DoubleSum

end
