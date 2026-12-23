/-
The universal construction of an admissible invariant is the state space of `θ_p`.
-/
import Canon.Bridge.Proofs.BHMV.ExtendedValue
import Canon.Export.TQFT.ClosedInvariant

/-!
# The universal construction of `θ_p` and of the function of its values

The library has two universal constructions.  `WRT.StateSpace` reads the invariant `θ_p` as a
relation, `Export.invariantSpace` starts from a function of closed 3-manifolds.  A function that
takes values of `θ_p` gives the same spaces, as `θ_p` has one value everywhere.

## Main results

* `SharedLemmasB.ClosedInvariantSpace.isInvariantGluedValue_iff`: both read the same numbers from a
  gluing.
* `SharedLemmasB.ClosedInvariantSpace.exists_linearEquiv`: the spaces are one, with the same vectors.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace SharedLemmasB.ClosedInvariantSpace

variable {p : ℕ} {A : ℂˣ} {θ : Export.LinkedClosedManifold → ℂ} {hp : 3 ≤ p}
  {hA : IsPrimitiveRoot (A : ℂ) (2 * p)}

/-- The values of an admissible function on the gluings of a filling and a bordism are the values
of `θ_p` on them. -/
theorem isInvariantGluedValue_iff (h : Export.IsAdmissibleInvariant p hp A hA θ)
    {S : ExtendedSurface} (M : WRT.Filling S)
    {E' : {E : ExtendedSurface // IsEmpty E.surface.carrier}} (N : ExtendedBordismB S E'.1)
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier) (z : ℂ) :
    Export.IsInvariantGluedValue θ M N K z ↔ WRT.IsGluedValue p A M.2.1 M.2.2 N K z := by
  have := M.1.2
  have := E'.2
  refine exists_congr fun X => exists_congr fun LX => exists_congr fun j₁ =>
    exists_congr fun j₂ => and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun hz => ?_⟩
  · rintro rfl
    exact h.2 _ _ X LX
  · exact (WRT.existsUnique_isExtendedValue hp hA X LX).unique (h.2 _ _ X LX) hz

/-- **The universal construction of an admissible function is the state space of `θ_p`**, with the
vector of a 3-manifold with a framed link going to its vector. -/
theorem exists_linearEquiv (h : Export.IsAdmissibleInvariant p hp A hA θ) (S : ExtendedSurface) :
    ∃ e : WRT.StateSpace p A S ≃ₗ[ℂ] Export.invariantSpace θ S,
      ∀ (E : ExtendedSurface) [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
        (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier),
        e (WRT.StateSpace.mk p A M L) = Export.invariantVector θ M L := by
  have hk : WRT.stateKernel p A S = Export.invariantKernel θ S := by
    refine le_antisymm ?_ ?_ <;>
      refine le_iInf fun E' => le_iInf fun N => le_iInf fun K => le_iInf fun z =>
        iInf_le_of_le E' (iInf_le_of_le N (iInf_le_of_le K
          (iInf_le_of_le ⟨z.1, fun M => ?_⟩ le_rfl)))
    · simpa only [isInvariantGluedValue_iff h] using z.2 M
    · simpa only [isInvariantGluedValue_iff h] using z.2 M
  exact ⟨Submodule.quotEquivOfEq _ _ hk, fun _ _ _ _ => rfl⟩

end SharedLemmasB.ClosedInvariantSpace
