import Canon.Lemmas.Soergel.Coloured.Free
import Canon.Lemmas.Soergel.Singular.CableModel
import Canon.Lemmas.Soergel.Singular.Hochschild.Generators
import Canon.Lemmas.Soergel.Singular.RestrictionEnd
import Canon.Lemmas.Soergel.Singular.Split.Retract
import Canon.Lemmas.Soergel.Singular.SplitVariables
import Canon.Lemmas.Soergel.Symmetrizer.Invertible

/-!
# A word modelled by the cable of a finer word

A word on joined slots and a word on finer slots may have the same cable, the letters inverted
in place.  If the finer word is
modelled by its cable, its complex restricted to the variables of the joined slots is the Rouquier
complex of the cable restricted to the joined blocks; so when this restriction retracts onto the
complex of the word on the joined slots, that word is modelled by its cable as well.

## Main results

* `Soergel.Singular.htpyEquiv_blockRegular_merge`: the blocks are restricted in two steps.
* `Soergel.Singular.IsCableModel.restrictLeft_merge`: the cable through the finer word.
* `Soergel.Singular.isCableModel_of_retract`: a retraction models the joined word.
-/

noncomputable section

namespace Soergel.Singular

open Braid GradedBimoduleComplex

variable (k : Type) [CommRing k] {n n' N : ℕ} {μ : Fin n → ℕ} {hN : ∑ a, μ a = N}
  {μ' : Fin n' → ℕ} {hN' : ∑ a, μ' a = N} {f : Fin n' → Fin n}

/-- The sizes of the slots over a joined slot add up to its size. -/
theorem sum_fibre_eq (hblk : ∀ x, f (cableBlock μ' hN' x) = cableBlock μ hN x) (t : Fin n) :
    ∑ s ∈ Finset.univ.filter (fun s => f s = t), μ' s = μ t := by
  rw [← card_cableBlock μ hN t, Finset.card_eq_sum_card_fiberwise (f := cableBlock μ' hN')
    (t := Finset.univ.filter fun s => f s = t) (fun x hx => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [hblk, hx])]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  rw [← card_cableBlock μ' hN' s]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨by rw [← hblk, h, hs], h⟩, fun h => h.2⟩

/-- The variables of the joined slots have their degrees. -/
theorem mergeVar_family (hblk : ∀ x, f (cableBlock μ' hN' x) = cableBlock μ hN x) :
    IsHomogeneousFamily (colourWeight μ') (colourWeight μ) (mergeVar k f μ' μ) :=
  isWeightedHomogeneous_mergeVar f (sum_fibre_eq hblk)

/-- The ring of the finer slots as a bimodule with the joined slots on the left. -/
def mergeRegular (hblk : ∀ x, f (cableBlock μ' hN' x) = cableBlock μ hN x) :
    GradedBimoduleComplex k (colourWeight μ) (colourWeight μ') :=
  (regularGraded k (colourWeight μ')).restrictLeft (mergeVar k f μ' μ) (mergeVar_family k hblk)

/-- Restricting to the finer blocks and then to the joined slots restricts to the joined
blocks. -/
theorem htpyEquiv_restrictLeft_merge (hblk : ∀ x, f (cableBlock μ' hN' x) = cableBlock μ hN x)
    {κ : Type} {wr : κ → ℤ} (M : GradedBimoduleComplex k (BimoduleComplex.twoWeight N) wr) :
    HtpyEquiv
      ((M.restrictLeft (cableVar k μ' hN') (cableVar_family k μ' hN')).restrictLeft
        (mergeVar k f μ' μ) (mergeVar_family k hblk))
      (M.restrictLeft (cableVar k μ hN) (cableVar_family k μ hN)) :=
  HtpyEquiv.restrictLeft_restrictLeft M _ _ _ _ _ _
    (aeval_blockVar_mergeVar f _ hblk (card_cableBlock μ' hN') μ)

/-- **The polynomials in all strands over the joined slots**, through the finer slots. -/
theorem htpyEquiv_blockRegular_merge (hblk : ∀ x, f (cableBlock μ' hN' x) = cableBlock μ hN x) :
    HtpyEquiv (blockRegular k μ hN) ((mergeRegular k hblk).tensor (blockRegular k μ' hN')) := by
  refine ((htpyEquiv_restrictLeft_merge k hblk (regularGraded k _)).symm).trans ?_
  refine (((HtpyEquiv.leftUnit (blockRegular k μ' hN')).restrictLeft _ _).symm).trans ?_
  exact HtpyEquiv.restrictLeft_tensor _ _ _ _

/-- **The cable through the finer word**: when a word has the cable of a finer word that is
modelled by it, the Rouquier complex restricted to the joined blocks is the complex of the finer
word restricted to the joined slots, extended to all polynomials. -/
theorem IsCableModel.restrictLeft_merge (hblk : ∀ x, f (cableBlock μ' hN' x) = cableBlock μ hN x)
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    (hbraid : cableBraid μ' hN' (flipLetters w') (Equiv.refl _) =
      cableBraid μ hN (flipLetters w) (Equiv.refl _))
    (h : IsCableModel k μ' hN' w') :
    HtpyEquiv
      ((rouquierBraid k N (cableBraid μ hN (flipLetters w) (Equiv.refl _))).toGraded.restrictLeft
        (cableVar k μ hN) (cableVar_family k μ hN))
      (((braidComplex k μ' w').restrictLeft (mergeVar k f μ' μ) (mergeVar_family k hblk)).tensor
        (blockRegular k (endColours w' μ') (sum_endColours μ' hN' w'))) := by
  unfold IsCableModel at h
  rw [← hbraid]
  refine ((htpyEquiv_restrictLeft_merge k hblk _).symm).trans ?_
  exact (h.restrictLeft _ _).trans (HtpyEquiv.restrictLeft_tensor _ _ _ _)

variable (K : Type) [Field K]

/-- **A retraction models the word on the joined slots.**  If a word has the cable of a finer
word that is modelled by it, the complex of the finer word restricted to the joined slots
retracts up to homotopy onto the complex of the word extended by the finer slots at the end, and the
latter extended to all polynomials is not exact, then the word is modelled by its cable. -/
theorem isCableModel_of_retract (hblk : ∀ x, f (cableBlock μ' hN' x) = cableBlock μ hN x)
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {hM : ∑ a, endColours w μ a = N} {hM' : ∑ a, endColours w' μ' a = N} {f₁ : Fin n' → Fin n}
    (hend : ∀ x, f₁ (cableBlock (endColours w' μ') hM' x) = cableBlock (endColours w μ) hM x)
    (hbraid : cableBraid μ' hN' (flipLetters w') (Equiv.refl _) =
      cableBraid μ hN (flipLetters w) (Equiv.refl _))
    (h : IsCableModel K μ' hN' w')
    (hret : IsHtpyRetract ((braidComplex K μ w).tensor (mergeRegular K hend))
      ((braidComplex K μ' w').restrictLeft (mergeVar K f μ' μ) (mergeVar_family K hblk)))
    (hX : ¬ Function.Exact ((braidComplex K μ w).tensor (blockRegular K (endColours w μ) hM)).d
      ((braidComplex K μ w).tensor (blockRegular K (endColours w μ) hM)).d) :
    IsCableModel K μ hN w := by
  have hT := IsCableModel.restrictLeft_merge K hblk hbraid h
  have hX₀ : HtpyEquiv
      (((braidComplex K μ w).tensor (mergeRegular K hend)).tensor
        (blockRegular K (endColours w' μ') hM'))
      ((braidComplex K μ w).tensor (blockRegular K (endColours w μ) hM)) :=
    (HtpyEquiv.assoc _ _ _).trans
      ((HtpyEquiv.refl _).tensor (htpyEquiv_blockRegular_merge K hend).symm)
  obtain ⟨F, G, H, hF, hG, hH, hFd, hGd, hFG⟩ :=
    (hret.tensor_right (blockRegular K (endColours w' μ') hM')).htpy_trans hX₀ hT.symm
  refine htpyEquiv_restrictLeft_of_retract (hasIntervalFibres_cableBlock μ hN)
    (isInvertible_rouquierEH K N _) (fun q hq => ?_)
    (fun i => blockVar_mem_blockInvariants (cableBlock μ hN) i) hF hG hFd hGd hH hFG hX
  obtain ⟨q', rfl⟩ := exists_aeval_blockVar_eq (cableBlock μ hN) (card_cableBlock μ hN) hq
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨q', rfl⟩

end Soergel.Singular
