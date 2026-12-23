import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Exists
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.GoodSheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Exists

/-!
# Good sheets exist

A taut piece with connected edge in which a class vanishes on the filled sutures without
vanishing has a good sheet of a class that is not zero, unless some part of its edge caps to a
sphere: the step sheet among the shifts of a normal sheet.

## Main results

* `Canon.Sutured.exists_isGoodSheet`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N]
  {P : Piece N}

/-- A taut piece with connected edge, a class off its filled sutures and no filled sphere has a
good sheet whose class is not zero. -/
theorem exists_isGoodSheet (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hE : IsConnected P.edge) (hf : P.filled.Nonempty) (hc : HasClassOffFilled P)
    (hs : ¬ P.HasFilledSphere) : ∃ φ, IsGoodSheet P φ ∧ ¬ IsNullSheet P φ := by
  obtain ⟨φ₀, δ, o, h₀, hst, ho, hno, hnormal⟩ := Piece.exists_normal_sheet hN hP hf hc hs
  obtain ⟨k, φ, -, hφ, hstep⟩ := Piece.exists_isStepSheet hN hP hE.isPreconnected h₀ hst ho 0
    fun k _ φ hφ hsh => (hnormal k φ hφ hsh).2.2
  obtain ⟨hn, hrim, -⟩ := hnormal k φ hφ.isSheet hφ.isShifted
  refine ⟨φ, ⟨hφ.isSheet, hstep.1, hrim, hn.hasBandRim, .inl ⟨hstep, hn,
    hf.mono P.filled_subset⟩⟩, fun hnull => hno ?_⟩
  obtain ⟨θ, hθ, he⟩ := hnull
  obtain ⟨θ', hθ', he'⟩ := hφ.isShifted.hasLift_iff.1
    ⟨θ, hθ, fun x hx => by rw [Circle.coe_exp]; exact he x hx⟩
  exact ⟨θ', hθ', fun x hx => by rw [← Circle.coe_exp]; exact he' x hx⟩

end Canon.Sutured

end
