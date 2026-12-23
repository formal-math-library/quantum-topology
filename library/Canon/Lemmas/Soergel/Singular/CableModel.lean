import Canon.Lemmas.Soergel.Coloured.Markov
import Canon.Lemmas.Soergel.RouquierBraid
import Canon.Lemmas.Soergel.Singular.BlockVariables
import Canon.Lemmas.Soergel.Singular.Restriction

/-!
# Cables as models of complexes of singular Soergel bimodules

A coloured word is modelled by its cable when the Rouquier complex of the cable of the word with
its letters inverted in place, restricted on the left to the polynomials of the blocks, is homotopy equivalent to the complex of singular
Soergel bimodules of the word extended on the right to all polynomials
(`Soergel.Singular.IsCableModel`).  The empty word is modelled by its cable, and so is a word
whose first letter and rest are.

## Main results

* `Soergel.Singular.isCableModel_nil`, `Soergel.Singular.isCableModel_cons`.
* `Soergel.Singular.isCableModel_of_letters`: every word, once every letter is modelled.
-/

noncomputable section

namespace Soergel.Singular

open Braid Braid.BraidGroup GradedBimoduleComplex

variable (k : Type) [CommRing k] {n : ℕ} (μ : Fin n → ℕ) {N : ℕ} (hN : ∑ a, μ a = N)

/-- The block of a slot of a cable has the size of its colour. -/
theorem card_cableBlock (s : Fin n) :
    (Finset.univ.filter fun x => cableBlock μ hN x = s).card = μ s := by
  have h : (Finset.univ.filter fun x => cableBlock μ hN x = s) =
      (Finset.univ.filter fun y : Σ a, Fin (μ a) => y.1 = s).map
        (cableSlot μ hN (Equiv.refl _)).toEmbedding := by
    ext x
    obtain ⟨y, rfl⟩ := (cableSlot μ hN (Equiv.refl _)).surjective x
    rw [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, cableBlock]
  have hs : (Finset.univ.filter fun y : Σ a, Fin (μ a) => y.1 = s) =
      ({s} : Finset (Fin n)).sigma fun a => (Finset.univ : Finset (Fin (μ a))) := by
    ext ⟨a, j⟩
    simp
  rw [h, Finset.card_map, hs, Finset.card_sigma]
  simp

/-- The variables of `R^μ` as polynomials in the strands of the cable. -/
abbrev cableVar : ColourVar μ → MvPolynomial (Fin N) k := blockVar k (cableBlock μ hN) μ

/-- They are homogeneous. -/
theorem cableVar_family :
    IsHomogeneousFamily (BimoduleComplex.twoWeight N) (colourWeight μ) (cableVar k μ hN) :=
  isWeightedHomogeneous_blockVar _ μ (card_cableBlock μ hN)

/-- The polynomials in all strands as a bimodule with the blocks on the left. -/
def blockRegular : GradedBimoduleComplex k (colourWeight μ) (BimoduleComplex.twoWeight N) :=
  (regularGraded k (BimoduleComplex.twoWeight N)).restrictLeft (cableVar k μ hN)
    (cableVar_family k μ hN)

include hN in
/-- The colours at the end of a letter keep the total. -/
theorem sum_adjSwap (j : Fin (n - 1)) : ∑ a, (μ ∘ adjSwap n j) a = N :=
  (Equiv.sum_comp (adjSwap n j) μ).trans hN

include hN in
/-- The colours at the end of a word keep the total. -/
theorem sum_endColours (w : List (Fin (n - 1) × Bool)) : ∑ a, endColours w μ a = N := by
  induction w generalizing μ with
  | nil => exact hN
  | cons l w ih => exact ih _ (sum_adjSwap μ hN l.1)

/-- The cable models the word: the Rouquier complex of the cable, with the letters inverted in
place, restricted on the left to the blocks is the complex of singular Soergel bimodules extended
on the right to all polynomials.  The letters are inverted as a positive crossing of colours one
is the complex `R → B` of an inverse generator. -/
def IsCableModel (w : List (Fin (n - 1) × Bool)) : Prop :=
  GradedBimoduleComplex.HtpyEquiv
    ((rouquierBraid k N (cableBraid μ hN (flipLetters w) (Equiv.refl _))).toGraded.restrictLeft
      (cableVar k μ hN) (cableVar_family k μ hN))
    ((braidComplex k μ w).tensor (blockRegular k (endColours w μ) (sum_endColours μ hN w)))

/-- The empty word is modelled by its cable. -/
theorem isCableModel_nil : IsCableModel k μ hN [] := by
  unfold IsCableModel
  refine (((htpyEquiv_rouquierBraid_one k N).toGraded.trans
    BimoduleComplex.htpyEquiv_toGraded_regular).restrictLeft _ _).trans ?_
  exact (GradedBimoduleComplex.HtpyEquiv.leftUnit _).symm

/-- **A word is modelled by its cable if its first letter and the rest are.** -/
theorem isCableModel_cons (j : Fin (n - 1)) (e : Bool) (w : List (Fin (n - 1) × Bool))
    (h₁ : IsCableModel k μ hN [(j, e)])
    (h₂ : IsCableModel k (μ ∘ adjSwap n j) (sum_adjSwap μ hN j) w) :
    IsCableModel k μ hN ((j, e) :: w) := by
  have hbraid : cableBraid μ hN (flipLetters ((j, e) :: w)) (Equiv.refl _) =
      cableBraid μ hN (flipLetters [(j, e)]) (Equiv.refl _) *
        cableBraid (μ ∘ adjSwap n j) (sum_adjSwap μ hN j) (flipLetters w) (Equiv.refl _) := by
    simp only [flipLetters, List.map_cons, List.map_nil]
    rw [cableBraid, cableBraid, cableBraid, mul_one,
      cableBraid_eq_relabel μ hN _ ((Equiv.refl _).trans (slotSwap j))]
    simp only [Equiv.refl_trans, Equiv.symm_trans_self]
    rfl
  unfold IsCableModel at h₁ h₂ ⊢
  rw [hbraid]
  set c₁ := cableBraid μ hN (flipLetters [(j, e)]) (Equiv.refl _)
  set c₂ := cableBraid (μ ∘ adjSwap n j) (sum_adjSwap μ hN j) (flipLetters w) (Equiv.refl _)
  refine (((htpyEquiv_rouquierBraid_mul k N c₁ c₂).toGraded.trans
    (BimoduleComplex.htpyEquiv_toGraded_tensor _ _)).restrictLeft _ _).trans ?_
  refine (GradedBimoduleComplex.HtpyEquiv.restrictLeft_tensor _ _ _ _).trans ?_
  refine (h₁.tensor (GradedBimoduleComplex.HtpyEquiv.refl _)).trans ?_
  refine (GradedBimoduleComplex.HtpyEquiv.assoc _ _ _).trans ?_
  refine GradedBimoduleComplex.HtpyEquiv.trans ?_
    (GradedBimoduleComplex.HtpyEquiv.assoc _ _ _).symm
  refine GradedBimoduleComplex.HtpyEquiv.tensor (GradedBimoduleComplex.HtpyEquiv.rightUnit _) ?_
  refine (GradedBimoduleComplex.HtpyEquiv.restrictLeft_tensor _ _ _ _).symm.trans ?_
  exact ((GradedBimoduleComplex.HtpyEquiv.leftUnit _).restrictLeft _ _).trans h₂

/-- **Every word is modelled by its cable once every letter is.** -/
theorem isCableModel_of_letters
    (h : ∀ (μ : Fin n → ℕ) (hN : ∑ a, μ a = N), (∀ a, 1 ≤ μ a) → ∀ l, IsCableModel k μ hN [l])
    (hμ : ∀ a, 1 ≤ μ a) (w : List (Fin (n - 1) × Bool)) : IsCableModel k μ hN w := by
  induction w generalizing μ with
  | nil => exact isCableModel_nil k μ hN
  | cons l w ih =>
    exact isCableModel_cons k μ hN l.1 l.2 w (h μ hN hμ l)
      (ih (μ ∘ adjSwap n l.1) (sum_adjSwap μ hN l.1) fun a => hμ _)

end Soergel.Singular
