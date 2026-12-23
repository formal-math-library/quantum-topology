import Canon.Lemmas.SeibergWitten.MonopoleMap.Algebra
import Canon.SeibergWitten.Linearization
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The linearised operator as the derivative of the Seiberg-Witten map

On triples with vanishing function the spinor and the one-form of the linearised operator are the
derivative of the perturbed Seiberg-Witten map.

## Main results

* `SeibergWitten.hasDerivAt_seibergWittenAt_of_linearization`
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Filter

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The linearised operator is the derivative of the Seiberg-Witten map.**  Let `J` be the triple
of the direction `δ` with vanishing function, and let `g` represent its image under the linearised
operator of the configuration `c`.  At almost every point the perturbed Seiberg-Witten map along the
line `c + t δ` has the spinor and the one-form of `g` as derivative at `t = 0`. -/
theorem hasDerivAt_seibergWittenAt_of_linearization (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (c δ : Configuration he) {J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
    (hJ : ∀ᵐ x ∂frameVolume e, J.1 x = pairJetToTriple (δ.1 x)) {g : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (hg : linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) J =
      (g : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))) :
    ∀ᵐ x ∂frameVolume e, HasDerivAt (fun t : ℝ => seibergWittenAt he u η x (c.1 x + t • δ.1 x))
      ((g x).1, (g x).2.1) 0 := by
  filter_upwards [hJ, Germ.coe_eq.1 hg] with x hx hgx
  have hgx' : linearizationAt he u x (c.1 x).1.1 (c.1 x).1.2 (pairJetToTriple (δ.1 x)) = g x :=
    (congrArg _ hx.symm).trans hgx
  let B := linearizationCross (direction he u x) (δ.1 x).1 (pairToTriple (δ.1 x).1)
  have key (t : ℝ) : seibergWittenAt he u η x (c.1 x + t • δ.1 x) =
      seibergWittenAt he u η x (c.1 x) + t • tripleToPair (g x) +
        t ^ 2 • (1 / 2 : ℝ) • tripleToPair B := by
    refine (seibergWittenAt_add he u η x (c.1 x) (t • δ.1 x)).trans ?_
    have h₁ : linearizationSymbol he u x (c.1 x).1.1 (c.1 x).1.2 (pairJetToTriple (t • δ.1 x)) =
        t • g x := by
      rw [map_smul, ← hgx']
      exact (linearizationAt he u x (c.1 x).1.1 (c.1 x).1.2).map_smul t _
    have h₂ : linearizationCross (direction he u x) (t • δ.1 x).1 (pairToTriple (t • δ.1 x).1) =
        t ^ 2 • B := by
      rw [Prod.smul_fst, map_smul, map_smul, smul_apply, map_smul, smul_smul, sq]
    rw [h₁, h₂, map_smul, map_smul, smul_comm]
  refine ((((hasDerivAt_id (0 : ℝ)).smul_const (tripleToPair (g x))).const_add
    (seibergWittenAt he u η x (c.1 x))).add ((hasDerivAt_pow 2 (0 : ℝ)).smul_const
      ((1 / 2 : ℝ) • tripleToPair B))).congr_deriv (by simp) |>.congr_of_eventuallyEq
        (.of_forall key)

end SeibergWitten
