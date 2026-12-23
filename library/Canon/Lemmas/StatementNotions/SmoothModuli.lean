/-
The moduli space of flat connections as a smooth manifold.
-/
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.QuantumRep.SUn.Prequantum
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The moduli space as a smooth manifold

## Main results

* `StatementNotions.exists_isLocalDiffeomorph_val`: if all classes are irreducible, the smooth
  structure of the irreducible locus is one of the moduli space.
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff

namespace StatementNotions

/-- If all classes are irreducible, the moduli space is a smooth manifold, with the smooth structure
of the irreducible locus. -/
theorem exists_isLocalDiffeomorph_val {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)
    (hirr : irreducibleModuli g n d = Set.univ) :
    letI := Q.charted
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (SpecialUnitaryModuli g n d),
      IsManifold (𝓡 (moduliDim g n)) ∞ (SpecialUnitaryModuli g n d) ∧
      IsLocalDiffeomorph (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) ∞
        (Subtype.val : irreducibleModuli g n d → SpecialUnitaryModuli g n d) := by
  let := Q.charted
  have := Q.isManifold
  let e : SpecialUnitaryModuli g n d ≃ₜ irreducibleModuli g n d :=
    ((Homeomorph.setCongr hirr).trans (Homeomorph.Set.univ _)).symm
  let := e.chartedSpacePullback (H := EuclideanSpace ℝ (Fin (moduliDim g n)))
  exact ⟨inferInstance, e.isManifold_pullback _ ∞,
    (e.diffeomorphPullback (𝓡 (moduliDim g n)) ∞).symm.isLocalDiffeomorph⟩

end StatementNotions
