import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.Bridge
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.Ends
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.Letter

/-!
# The integral of the model of a closed braid

Between the solutions collapsed along the nested cups below and above, the transport through the
band of the letters is the product of the values of the letters. So the term of the integral of a
small model is the glued
series that the KZ associator gives to the braid.

## Main results

* `Canon.Kontsevich.ClosedBraid.IsBandSmall.exists_band_wordOperator`: the value of the band.
* `Canon.Kontsevich.ClosedBraid.eventually_hasTerm_eq_glue`: the integral of a small model is the
  glued series of the braid.
-/

noncomputable section

open Set Filter Topology

namespace Canon.Kontsevich.ClosedBraid

open NilpotentODE FiniteType.CupTree

variable {n k : ℕ} {w : BraidWord n} {ε : ℝ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
  [CompleteSpace 𝔸] {I : Submodule ℂ 𝔸} {T : Fin (n + n) → Fin (n + n) → 𝔸}

/-- The band carries the collapsed solution below to the collapsed solution above times the
product of the values of the letters. -/
theorem IsBandSmall.exists_band_wordOperator (hb : IsBandSmall w ε) (hI : I ^ (k + 1) = ⊥)
    (hT : IsInfinitesimalBraidFamily T) (hmem : ∀ a b, T a b ∈ I) :
    ∃ (W : 𝔸) (H₀ H₁ : (Fin (n + n) → ℝ) → 𝔸),
      IsPathTransport T Finset.univ (modelConfig w ε) (-(3 / 4)) (3 / 4) W ∧
      IsCollapseChain (permFamily Fin.revPerm T) H₀ (cupTreeChain n) ∧
      IsCollapseChain (permFamily (BraidGroup.toPerm (BraidGroup.ofWord w) * Fin.revPerm) T) H₁
        (cupTreeChain n) ∧
      W * cupSolution H₀ (levelConfig n ε (-(3 / 4))) =
        cupSolution H₁ (levelConfig n ε (3 / 4)) * wordOperator T 1 w := by
  obtain ⟨J, hle, hJ⟩ := exists_isNilpotentSpace hI
  exact hb.exists_band_value hI hT hmem
    (V := fun σ l => letterOperator (permFamily σ T) l.1 l.2)
    (fun σ l H H' hH hH' y hy W hW =>
      letter_apply hJ hT (fun a b => hle (hmem a b)) σ l hH hH' hy hW)
    (fun _ => rfl) fun _ _ _ => rfl

set_option maxSynthPendingDepth 3 in
/-- For all small factors the terms of the integral of the model are the glued series that the KZ
associator gives to the braid. -/
theorem eventually_hasTerm_eq_glue (w : BraidWord n) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ m x, HasTerm (modelCurves w ε) m x →
      x = FiniteType.ChordSpace.ofFramed ℂ (FiniteType.FramedChordSpace.glue
        (isGluing_closureGluing w) (FiniteType.ChordSeries.component ℂ (n + n) m
          (braidValue FiniteType.kzAssociator w))) := by
  filter_upwards [eventually_isSmall w, eventually_isBandSmall w] with ε h hb m x hx
  obtain ⟨W, H₀, H₁, hW, hH₀, hH₁, hV⟩ := hb.exists_band_wordOperator
    ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).letters_pow_eq_bot
    Mesh.isInfinitesimalBraidFamily_scaledFamily Mesh.scaledFamily_mem
    (T := (modelMesh w).scaledFamily ((modelMesh w).GoesUp (modelCurves w ε)) m (strandArc w)
      (2 * Real.pi * Complex.I : ℂ)⁻¹)
  rw [h.term_eq_readOff hx rfl hW hH₀ hH₁ hV, readOff_wordOperator_eq_glue]

end Canon.Kontsevich.ClosedBraid
