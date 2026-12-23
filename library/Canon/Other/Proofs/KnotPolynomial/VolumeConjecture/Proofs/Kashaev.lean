import Canon.Other.Proofs.Analysis.IrrationalityMeasure
import Canon.Other.Proofs.Braid.Closure
import Canon.Other.Proofs.KnotPolynomial.ColoredJones
import Canon.Other.Proofs.KnotPolynomial.KashaevInvariant
import Canon.Other.Proofs.CharacterVariety.GeometricBranch
import Canon.Other.Proofs.Knot.Families.FigureEight
import Canon.Other.Proofs.Knot.ConnectedSum
import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Knot.Families.TorusKnot
import Canon.Other.Proofs.Knot.Families.TwoBridge
import Canon.Other.Proofs.Knot.Sphere.UntwistedDouble
import Canon.Other.Proofs.Manifold.Hyperbolic.DeformedVolume
import Canon.Other.Proofs.Manifold.Hyperbolic.JSJVolume
import Canon.Other.Proofs.Manifold.Hyperbolic.Knot
import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.Volume
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.KashaevReduction
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.KnotVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient

/-!
# Kashaev's conjecture implies the volume conjecture for hyperbolic knots and their sums
-/

noncomputable section

open Filter Topology Real

namespace Canon.KnotPolynomial

/-- Kashaev's conjecture for hyperbolic knots gives the simplicial volume as the growth rate for
hyperbolic knots and for their connected sums.

Route: Kashaev's invariant is the reduced coloured Jones value at the root of unity
(`Kashaev.kashaevInvariant_eq_reducedColoredJonesValue`), so the conjecture gives the rate for
hyperbolic knots (`Knot.tendsto_log_norm_of_kashaev_of_isHyperbolicKnot`) and, as these values
multiply (`Knot.IsConnectedSum.reducedColoredJonesValue_mul`), for their sums
(`Knot.IsConnectedSumList.tendsto_log_norm_of_kashaev`). The simplicial volume is additive: the
exterior of a sum is cut into the exteriors of the summands and a circle bundle over a disc with
holes, and this is a minimal decomposition (`Knot.IsConnectedSumList.hasJSJVolume`). Departure:
additivity is proved from a decomposition built by hand, with the simplicial volume read through
it as defined, in place of a citation of the general theorems. -/
theorem volume_conjecture_of_kashaev_conjecture_proved
    (hKashaev : ∀ (K : Knot) (v : ℝ), IsHyperbolicKnot K.1.sphereImage →
      HasHyperbolicVolume ↥(K.1.sphereImage)ᶜ v →
        ∀ (n : ℕ) (w : BraidWord (n + 1)), w.closureDiagram.Represents K.1 →
          Tendsto (fun N : ℕ => 2 * π * (log ‖w.kashaevInvariant N‖ / N)) atTop (𝓝 v))
    (K : Knot)
    (hK : IsHyperbolicKnot K.1.sphereImage ∨ ∃ Ks : List Knot, Ks ≠ [] ∧
      (∀ P ∈ Ks, IsHyperbolicKnot P.1.sphereImage) ∧ Knot.IsConnectedSumList Ks K) :
    ∃ s : ℝ, HasSimplicialVolume ↥(K.1.sphereImage)ᶜ s ∧
      ∀ D : LinkDiagram, D.Represents K.1 →
        (∀ᶠ N : ℕ in atTop, D.reducedColoredJonesValue N (2 * π * Complex.I / N) ≠ 0) ∧
        Tendsto (fun N : ℕ => log ‖D.reducedColoredJonesValue N (2 * π * Complex.I / N)‖ / N)
          atTop (𝓝 (regularIdealTetrahedronVolume * s / (2 * π))) := by
  have hv₃ : regularIdealTetrahedronVolume ≠ 0 := (mul_pos three_pos (lobachevsky_pos
    (θ := π / 3) (by positivity) (by linarith [pi_pos]))).ne'
  suffices h : ∃ v : ℝ, HasJSJVolume ↥(K.1.sphereImage)ᶜ v ∧
      ∀ D : LinkDiagram, D.Represents K.1 →
        (∀ᶠ N : ℕ in atTop, D.reducedColoredJonesValue N (2 * π * Complex.I / N) ≠ 0) ∧
        Tendsto (fun N : ℕ => log ‖D.reducedColoredJonesValue N (2 * π * Complex.I / N)‖ / N)
          atTop (𝓝 (v / (2 * π))) by
    obtain ⟨v, hv, hD⟩ := h
    refine ⟨v / regularIdealTetrahedronVolume, ?_, ?_⟩
    · rwa [HasSimplicialVolume, mul_div_cancel₀ v hv₃]
    · rwa [mul_div_cancel₀ v hv₃]
  rcases hK with hK | ⟨Ks, hne, hP, hKs⟩
  · obtain ⟨v, hv⟩ := hK.2
    exact ⟨v, hv.hasJSJVolume_iff.2 hv,
      Knot.tendsto_log_norm_of_kashaev_of_isHyperbolicKnot hKashaev hK hv⟩
  · have hvol : ∀ P : Knot, ∃ v : ℝ, P ∈ Ks → HasHyperbolicVolume ↥(P.1.sphereImage)ᶜ v := by
      intro P
      by_cases hPm : P ∈ Ks
      · exact (hP P hPm).2.imp fun _ h _ => h
      · exact ⟨0, fun h => absurd h hPm⟩
    choose vol hvol using hvol
    refine ⟨(Ks.map vol).sum, ?_, hKs.tendsto_log_norm_of_kashaev hKashaev hP hvol⟩
    match Ks, hne, hKs with
    | [P], _, hKs =>
      obtain ⟨e⟩ := hKs.nonempty_compl_homeomorph_singleton
      have hv := (hvol P List.mem_cons_self).congr e
      simpa using hv.hasJSJVolume_iff.2 hv
    | _ :: _ :: _, _, hKs => exact hKs.hasJSJVolume (by simp) hvol

end Canon.KnotPolynomial

end
