/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Canon.Lemmas.NormalSurfaces.SeifertClass.DiscChart
import Canon.Manifold3.SeifertInvariants.Proofs.MarkedPresentation.NonorientableBase
import Canon.Manifold3.SeifertInvariants.Proofs.MarkedPresentation.OfStrips

/-!
# A marked presentation from Seifert invariants

A Seifert fibration with given invariants has the group of its symbol, with the cones, the fibre
and the character of the base in place.

## Main results

* `NormalSurfaces.SeifertClass.hasSignedBases_of_hasInvariants`
* `NormalSurfaces.SeifertClass.exists_markedPresentation`
-/

open Set Topology Manifold3
open scoped Manifold

universe u

namespace NormalSurfaces.SeifertClass

variable {M : Type u} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}

/-- **The bases of a fibration with invariants are signed.** -/
theorem hasSignedBases_of_hasInvariants {I : SeifertSymbol} (h : S.HasInvariants o I) :
    HasSignedBases S I.orientableBase I.genus := by
  have hB := h.1
  cases hb : I.orientableBase
  · rw [hb, if_neg Bool.false_ne_true] at hB
    have := S.t2Space
    have := S.t2Space_fibreSpace
    obtain ⟨_⟩ := S.nonempty_chartedSpace_fibreSpace
      (TopManifold.boundary_eq_empty_of_chartedSpace (n := 3))
    exact hasSignedBases_of_hasCrosscapBasis o fun D hD =>
      hasCrosscapBasis hB isPlanarAt_of_charted hD
  · rw [hb, if_pos rfl] at hB
    exact hasSignedBases_of_isOfType o hB

/-- **A marked presentation from Seifert invariants**, for the reversed orientation. -/
theorem exists_markedPresentation {I : SeifertSymbol} (h : S.HasInvariants o I) :
    ∃ (r : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ),
      I.pairs = Finset.univ.val.map (fun i => (α i, β i)) ∧
        Nonempty (MarkedPresentation (-o) S I.orientableBase I.genus α β I.b) :=
  exists_markedPresentation_of_hasSignedBases h (hasSignedBases_of_hasInvariants h)

end NormalSurfaces.SeifertClass
