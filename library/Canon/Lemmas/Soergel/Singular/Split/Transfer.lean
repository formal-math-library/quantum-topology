import Canon.Lemmas.Soergel.Singular.Split.Merge
import Canon.Lemmas.Soergel.Singular.Split.Retract
import Canon.Lemmas.Soergel.Singular.SplitRestriction

/-!
# A retraction of three blocks beside other slots

If the composite of the two crossings of a split strand retracts onto the crossing of the joined
strands, then so does the complex of the two letters among all slots, restricted to the joined
slots, onto the complex of the one letter extended by the finer slots at the end.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.Split.isHtpyRetract_hi`, `Soergel.Singular.Split.isHtpyRetract_lo`.
-/

noncomputable section

namespace Soergel.Singular.Split

open GradedBimoduleComplex Braid.BraidGroup

variable (k : Type) [CommRing k] {n : ℕ} {μ : Fin n → ℕ} {j : Fin (n - 1)}
  {ρ : Fin n → ℕ} {κ : Fin (n + 1) → ℕ} {a b c : ℕ}

/-- The finer slots as a bimodule, the first two of the three joined. -/
theorem htpyEquiv_regular_fst (H : TripleAt μ j κ a b c) (P : PairAt μ j ρ (a + b) c)
    {q : Fin (n + 1) → Fin n} (Q : JoinsFst j q)
    (hq : IsHomogeneousFamily (colourWeight κ) (colourWeight ρ) (mergeVar k q κ ρ)) :
    HtpyEquiv ((regularGraded k (colourWeight κ)).restrictLeft (mergeVar k q κ ρ) hq)
      ((((regularGraded k (tripleWeight a b c)).restrictLeft (mergeFst k a b c)
        (mergeFst_family a b c)).extendScalars (otherWeight μ j)).comap (pairVar P) (tripleVar H)
          (weight_pairVar P) (weight_tripleVar H)) := by
  refine ((((HtpyEquiv.regularGraded_comap (tripleVar H) (weight_tripleVar H)).trans
    ((HtpyEquiv.regularGraded_sum (k := k) (wl := tripleWeight a b c)
      (ws := otherWeight μ j)).symm.comap _ _ _ _))).restrictLeft _ hq).trans ?_
  refine (HtpyEquiv.comap_restrictLeft _ _ _ _ _ _ (joinedFst_family k a b c μ j) _ hq (pairVar P)
    (weight_pairVar P) fun y => rename_mergeVar_fst k H P Q y).trans ?_
  exact (HtpyEquiv.extendScalars_restrictLeft _ (mergeFst_family a b c)
    (joinedFst_family k a b c μ j)).symm.comap _ _ _ _

/-- The finer slots as a bimodule, the last two of the three joined. -/
theorem htpyEquiv_regular_snd (H : TripleAt μ j κ a b c) (P : PairAt μ j ρ a (b + c))
    {q : Fin (n + 1) → Fin n} (Q : JoinsSnd j q)
    (hq : IsHomogeneousFamily (colourWeight κ) (colourWeight ρ) (mergeVar k q κ ρ)) :
    HtpyEquiv ((regularGraded k (colourWeight κ)).restrictLeft (mergeVar k q κ ρ) hq)
      ((((regularGraded k (tripleWeight a b c)).restrictLeft (mergeSnd k a b c)
        (mergeSnd_family a b c)).extendScalars (otherWeight μ j)).comap (pairVar P) (tripleVar H)
          (weight_pairVar P) (weight_tripleVar H)) := by
  refine ((((HtpyEquiv.regularGraded_comap (tripleVar H) (weight_tripleVar H)).trans
    ((HtpyEquiv.regularGraded_sum (k := k) (wl := tripleWeight a b c)
      (ws := otherWeight μ j)).symm.comap _ _ _ _))).restrictLeft _ hq).trans ?_
  refine (HtpyEquiv.comap_restrictLeft _ _ _ _ _ _ (joinedSnd_family k a b c μ j) _ hq (pairVar P)
    (weight_pairVar P) fun y => rename_mergeVar_snd k H P Q y).trans ?_
  exact (HtpyEquiv.extendScalars_restrictLeft _ (mergeSnd_family a b c)
    (joinedSnd_family k a b c μ j)).symm.comap _ _ _ _

/-- **The second strand split**: the retraction of three blocks beside the other slots. -/
theorem isHtpyRetract_hi {x y : ℕ} (P : PairAt μ j μ a (x + y)) (H : TripleAt μ j κ a x y)
    (e : Bool) (i₁ i₂ : Fin (n + 1 - 1)) (h₁ : i₁.val = j.val) (h₂ : i₂.val = j.val + 1)
    (hret : IsStrictRetract (targetHi k e a x y) (sourceHi k e a x y))
    {q q' : Fin (n + 1) → Fin n} (Q : JoinsSnd j q) (Q' : JoinsFst j q')
    (hq : IsHomogeneousFamily (colourWeight κ) (colourWeight μ) (mergeVar k q κ μ))
    (hq' : IsHomogeneousFamily
      (colourWeight ((κ ∘ adjSwap (n + 1) i₁) ∘ adjSwap (n + 1) i₂))
      (colourWeight (μ ∘ adjSwap n j))
      (mergeVar k q' ((κ ∘ adjSwap (n + 1) i₁) ∘ adjSwap (n + 1) i₂) (μ ∘ adjSwap n j))) :
    IsHtpyRetract
      ((letterComplex μ j k e).tensor ((regularGraded k _).restrictLeft _ hq'))
      (((letterComplex κ i₁ k e).tensor
        (letterComplex (κ ∘ adjSwap (n + 1) i₁) i₂ k e)).restrictLeft _ hq) := by
  refine (((hret.extendScalars (otherWeight μ j)).comap (pairVar P)
    (tripleVar ((H.swapFst i₁ h₁).swapSnd i₂ h₂)) (weight_pairVar P)
    (weight_tripleVar ((H.swapFst i₁ h₁).swapSnd i₂ h₂))).isHtpyRetract).htpy_trans ?_ ?_
  · refine (HtpyEquiv.trans ?_ ((htpyEquiv_letterComplex_pair k P e).tensor
      (htpyEquiv_regular_fst k ((H.swapFst i₁ h₁).swapSnd i₂ h₂) P.swap Q' hq')).symm)
    refine HtpyEquiv.trans ?_ (HtpyEquiv.comap_tensor _ _ _ _ _ (pairVar P.swap).surjective
      (weight_pairVar P) (weight_pairVar P.swap) _).symm
    exact (HtpyEquiv.extendScalars_tensor _ _ _).symm.comap _ _ _ _
  · refine HtpyEquiv.trans ?_ ((((htpyEquiv_letterComplex_fst k H i₁ h₁ e).tensor
      (htpyEquiv_letterComplex_snd k (H.swapFst i₁ h₁) i₂ h₂ e)).trans
        ((HtpyEquiv.comap_tensor _ _ _ _ _ (tripleVar (H.swapFst i₁ h₁)).surjective
          (weight_tripleVar H) (weight_tripleVar (H.swapFst i₁ h₁)) _).trans
          ((HtpyEquiv.extendScalars_tensor _ _ _).comap _ _ _ _))).restrictLeft _ hq).symm
    refine HtpyEquiv.trans ?_ (HtpyEquiv.comap_restrictLeft _ _ _ _ _ _
      (joinedSnd_family k a x y μ j) _ hq (pairVar P) (weight_pairVar P)
      fun z => rename_mergeVar_snd k H P Q z).symm
    exact (HtpyEquiv.extendScalars_restrictLeft _ (mergeSnd_family a x y)
      (joinedSnd_family k a x y μ j)).comap _ _ _ _

/-- **The first strand split**: the retraction of three blocks beside the other slots. -/
theorem isHtpyRetract_lo {x y : ℕ} (P : PairAt μ j μ (x + y) b) (H : TripleAt μ j κ x y b)
    (e : Bool) (i₁ i₂ : Fin (n + 1 - 1)) (h₁ : i₁.val = j.val + 1) (h₂ : i₂.val = j.val)
    (hret : IsStrictRetract (targetLo k e x y b) (sourceLo k e x y b))
    {q q' : Fin (n + 1) → Fin n} (Q : JoinsFst j q) (Q' : JoinsSnd j q')
    (hq : IsHomogeneousFamily (colourWeight κ) (colourWeight μ) (mergeVar k q κ μ))
    (hq' : IsHomogeneousFamily
      (colourWeight ((κ ∘ adjSwap (n + 1) i₁) ∘ adjSwap (n + 1) i₂))
      (colourWeight (μ ∘ adjSwap n j))
      (mergeVar k q' ((κ ∘ adjSwap (n + 1) i₁) ∘ adjSwap (n + 1) i₂) (μ ∘ adjSwap n j))) :
    IsHtpyRetract
      ((letterComplex μ j k e).tensor ((regularGraded k _).restrictLeft _ hq'))
      (((letterComplex κ i₁ k e).tensor
        (letterComplex (κ ∘ adjSwap (n + 1) i₁) i₂ k e)).restrictLeft _ hq) := by
  refine (((hret.extendScalars (otherWeight μ j)).comap (pairVar P)
    (tripleVar ((H.swapSnd i₁ h₁).swapFst i₂ h₂)) (weight_pairVar P)
    (weight_tripleVar ((H.swapSnd i₁ h₁).swapFst i₂ h₂))).isHtpyRetract).htpy_trans ?_ ?_
  · refine (HtpyEquiv.trans ?_ ((htpyEquiv_letterComplex_pair k P e).tensor
      (htpyEquiv_regular_snd k ((H.swapSnd i₁ h₁).swapFst i₂ h₂) P.swap Q' hq')).symm)
    refine HtpyEquiv.trans ?_ (HtpyEquiv.comap_tensor _ _ _ _ _ (pairVar P.swap).surjective
      (weight_pairVar P) (weight_pairVar P.swap) _).symm
    exact (HtpyEquiv.extendScalars_tensor _ _ _).symm.comap _ _ _ _
  · refine HtpyEquiv.trans ?_ ((((htpyEquiv_letterComplex_snd k H i₁ h₁ e).tensor
      (htpyEquiv_letterComplex_fst k (H.swapSnd i₁ h₁) i₂ h₂ e)).trans
        ((HtpyEquiv.comap_tensor _ _ _ _ _ (tripleVar (H.swapSnd i₁ h₁)).surjective
          (weight_tripleVar H) (weight_tripleVar (H.swapSnd i₁ h₁)) _).trans
          ((HtpyEquiv.extendScalars_tensor _ _ _).comap _ _ _ _))).restrictLeft _ hq).symm
    refine HtpyEquiv.trans ?_ (HtpyEquiv.comap_restrictLeft _ _ _ _ _ _
      (joinedFst_family k x y b μ j) _ hq (pairVar P) (weight_pairVar P)
      fun z => rename_mergeVar_fst k H P Q z).symm
    exact (HtpyEquiv.extendScalars_restrictLeft _ (mergeFst_family x y b)
      (joinedFst_family k x y b μ j)).comap _ _ _ _

end Soergel.Singular.Split
