import Canon.Lemmas.Soergel.Singular.Base.SplitLocal
import Canon.Lemmas.Soergel.Singular.Base.UnitModel
import Canon.Lemmas.Soergel.Singular.Hochschild.Series
import Canon.Lemmas.Soergel.Singular.Split.Induction
import Canon.Lemmas.Soergel.Singular.Step.Retraction

/-!
# Coloured words are modelled by their cables

The complex of singular Soergel bimodules of a word with positive colours, extended to all
polynomials, is the Rouquier complex of its cable restricted to the blocks: a crossing of colours
one is that of a generator, and larger crossings split by the two steps.  So the coloured homology
of a closable word has the series of its cable.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.isCableModel`, `Soergel.Singular.hasCabledSeries`.
-/

noncomputable section

namespace Soergel.Singular

variable (K : Type) [Field K] {n : ℕ} (μ : Fin n → ℕ)

/-- **Every word with positive colours is modelled by its cable.** -/
theorem isCableModel (hμ : ∀ s, 1 ≤ μ s) {N : ℕ} (hN : ∑ a, μ a = N)
    (w : List (Fin (n - 1) × Bool)) : IsCableModel K μ hN w :=
  isCableModel_of_letters K μ hN (fun κ hM hκ l => Split.isCableModel_letter (μ := κ) l.1 K
    (fun _ κ i e _ ha hb _ hN => isCableModel_singleton_of_one K κ hN i e ha hb)
    (fun e a c ha hc => isStrictRetract_hi e a c ha hc)
    (fun e y hy => Split.isStrictRetract_lo e y hy) hκ hM l.2) hμ w

/-- **The coloured homology of a closable word has the series of its cable.** -/
theorem hasCabledSeries (hμ : ∀ s, 1 ≤ μ s) (w : List (Fin (n - 1) × Bool))
    (h : endColours w μ = μ) : HasCabledSeries K μ w h :=
  hasCabledSeries_of_isCableModel rfl K h (isCableModel K μ hμ rfl w)

end Soergel.Singular
