import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.Band
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.CollapseChain
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.NilpotentSpan

/-!
# The band between the collapsed solutions of nested cups

The solution collapsed along the tree of the nested cups, in the order of the real configuration,
gives a joint solution on the chamber of nested configurations. If the exchange of neighbours
multiplies these solutions by the value of its letter, the band multiplies them by the product of
the values.

## Main definitions

* `Canon.Kontsevich.ClosedBraid.cupSolution`: the collapsed solution on the chamber.

## Main results

* `Canon.Kontsevich.ClosedBraid.IsBandSmall.exists_band_value`: the value of the band.
-/

noncomputable section

open Set

namespace Canon.Kontsevich.ClosedBraid

open NilpotentODE FiniteType.CupTree

variable {n : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  {I : Submodule ℂ 𝔸} {k : ℕ} {T : Fin (n + n) → Fin (n + n) → 𝔸}

/-- A solution collapsed along the nested cups, read in the order of the nested configuration. -/
def cupSolution (H : (Fin (n + n) → ℝ) → 𝔸) (y : Fin (n + n) → ℝ) : 𝔸 :=
  H (y ∘ rightPerm (Fin.revPerm : Equiv.Perm (Fin n)))

omit [CompleteSpace 𝔸] in
/-- A collapsed solution for the strands in the order of the configuration is a joint solution on
the chamber. -/
theorem isJointSolutionOn_cupSolution {H : (Fin (n + n) → ℝ) → 𝔸} {σ : Equiv.Perm (Fin n)}
    (hH : IsCollapseChain (permFamily (σ * Fin.revPerm) T) H (cupTreeChain n)) :
    IsJointSolutionOn (configForm (permFamily σ T)) (cupSolution H) (cupChamber n) := by
  refine relabel_jointSolution (σ := rightPerm (Fin.revPerm : Equiv.Perm (Fin n))) ?_
  have h := hH.isJointSolutionOn
  rw [← permFamily_mul] at h
  exact h

/-- If every exchange of neighbours carries the collapsed solutions by the value of its letter,
the band carries them by the product of the values. -/
theorem IsBandSmall.exists_band_value {w : BraidWord n} {ε : ℝ} (hb : IsBandSmall w ε)
    (hI : I ^ (k + 1) = ⊥) (hT : IsInfinitesimalBraidFamily T) (hmem : ∀ a b, T a b ∈ I)
    {V : Equiv.Perm (Fin n) → Fin (n - 1) × Bool → 𝔸}
    (hV : ∀ σ l, ∀ H H' : (Fin (n + n) → ℝ) → 𝔸,
      IsCollapseChain (permFamily (σ * Fin.revPerm) T) H (cupTreeChain n) →
      IsCollapseChain (permFamily (σ * letterPerm l * Fin.revPerm) T) H' (cupTreeChain n) →
      ∀ y ∈ cupChamber n, ∀ W, IsPathTransport (permFamily σ T) Finset.univ
        (exchangePath y (rightStrand (BraidGroup.left l.1)) (rightStrand (BraidGroup.right l.1))
            l.2)
          0 1 W → W * cupSolution H y = cupSolution H' y * V σ l)
    {val : Equiv.Perm (Fin n) → BraidWord n → 𝔸} (hnil : ∀ σ, val σ [] = 1)
    (hcons : ∀ σ l w, val σ (l :: w) = val (σ * letterPerm l) w * V σ l) :
    ∃ (W : 𝔸) (H₀ H₁ : (Fin (n + n) → ℝ) → 𝔸),
      IsPathTransport T Finset.univ (modelConfig w ε) (-(3 / 4)) (3 / 4) W ∧
      IsCollapseChain (permFamily Fin.revPerm T) H₀ (cupTreeChain n) ∧
      IsCollapseChain (permFamily (BraidGroup.toPerm (BraidGroup.ofWord w) * Fin.revPerm) T) H₁
        (cupTreeChain n) ∧
      W * cupSolution H₀ (levelConfig n ε (-(3 / 4))) =
        cupSolution H₁ (levelConfig n ε (3 / 4)) * val 1 w := by
  obtain ⟨J, hle, hJ⟩ := exists_isNilpotentSpace hI
  have hex : ∀ σ : Equiv.Perm (Fin n), ∃ H,
      IsCollapseChain (permFamily (σ * Fin.revPerm) T) H (cupTreeChain n) := fun σ =>
    exists_isCollapseChain hJ (isFullChain_cupTreeChain n)
      (isInfinitesimalBraidFamily_permFamily hT _) fun a b => hle (hmem _ _)
  choose H hH using hex
  obtain ⟨W, hW, hval⟩ := hb.band_apply hI hT hmem (G := fun σ => cupSolution (H σ))
    (fun σ => isJointSolutionOn_cupSolution (hH σ))
    (V := V) (fun σ l y hy W h => hV σ l _ _ (hH σ) (hH _) y hy W h) hnil hcons
  exact ⟨W, H 1, H _, hW, by simpa using hH 1, hH _, hval⟩

end Canon.Kontsevich.ClosedBraid
