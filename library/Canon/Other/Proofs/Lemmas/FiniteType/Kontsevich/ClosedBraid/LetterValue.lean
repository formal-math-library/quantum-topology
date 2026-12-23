import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.ChordRealisation
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.LetterOperator

/-!
# The value of a letter realises its series

The value of a letter at a family divided by `2 π i` is the value at the family of the series that
the KZ associator gives to the letter.

## Main results

* `Canon.Kontsevich.ClosedBraid.realizes_letterOperator`: it realises the series of the letter.
-/

noncomputable section

namespace Canon.Kontsevich.ClosedBraid

open FiniteType FiniteType.CupTree NilpotentODE
open IsInfinitesimalBraidFamily (merge)

variable {m : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

omit [CompleteSpace 𝔸] in
/-- The merged elements of a multiple are multiples. -/
theorem merge_smul {N k : ℕ} (f : Fin N → Fin k) (c : ℂ) (R : Fin N → Fin N → 𝔸) (a b : Fin k) :
    merge f (fun u v => c • R u v) a b = c • merge f R a b := by
  simp only [merge]
  split_ifs <;> simp [Finset.smul_sum]

/-- The value of a letter at the normalised family realises its series of the KZ associator. -/
theorem realizes_letterOperator {I : Submodule ℂ 𝔸} (hN : IsNilpotentSpace I (m + 1)) :
    ∀ {n : ℕ} {R : Fin (n + n) → Fin (n + n) → 𝔸}, (∀ a b, R a b ∈ I) →
      ∀ (i : Fin (n - 1)) (b : Bool), ChordSeries.Realizes m R
        (letterOperator (fun a b => (2 * Real.pi * Complex.I : ℂ)⁻¹ • R a b) i b)
        (letterValue kzAssociator i b)
  | 0, _, _, i, _ => i.elim0
  | 1, _, _, i, _ => i.elim0
  | n + 2, R, hR, i, b => by
    induction i using Fin.cases with
    | zero =>
      have hΦ : ∀ f : Fin ((n + 2) + (n + 2)) → Fin 4, ChordSeries.Realizes m R
          (clusterPhi f fun a b => (2 * Real.pi * Complex.I : ℂ)⁻¹ • R a b)
          (ChordSeries.onClusters f kzAssociator) := fun f => by
        rw [clusterPhi, merge_smul, merge_smul]
        exact ChordSeries.Realizes.kzAssociator_clusters hN hR f
      have hh : ChordSeries.Realizes m R (NormedSpace.exp
          ((((if b then Real.pi else -Real.pi : ℝ) : ℂ) * Complex.I) •
            (2 * Real.pi * Complex.I : ℂ)⁻¹ • R (rightStrand 0) (rightStrand 1)))
          (if b then ChordSeries.expHalfChord (rightStrand 0) (rightStrand 1)
            else ChordSeries.expNegHalfChord (rightStrand 0) (rightStrand 1)) := by
        have hne : rightStrand (0 : Fin (n + 2)) ≠ rightStrand 1 := by
          simp [rightStrand, Fin.ext_iff]
        have hc : (Real.pi * Complex.I : ℂ) * (2 * Real.pi * Complex.I)⁻¹ = 1 / 2 := by
          field_simp
        rw [smul_smul]
        cases b
        · simp only [Bool.false_eq_true, if_false, Complex.ofReal_neg, neg_mul, hc]
          exact ChordSeries.Realizes.expNegHalfChord hN hne (hR _ _)
        · simp only [if_true, hc]
          exact ChordSeries.Realizes.expHalfChord hN hne (hR _ _)
      show ChordSeries.Realizes m R (outerOperator _ b) (outerValue kzAssociator b)
      exact ((((hΦ _).mul (hΦ _)).mul hh).mul (hΦ _)).mul (hΦ _)
    | succ j =>
      exact ChordSeries.Realizes.extendStrands _
        (realizes_letterOperator hN (n := n + 1) (fun _ _ => hR _ _) j b)

end Canon.Kontsevich.ClosedBraid
