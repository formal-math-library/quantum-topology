import Canon.Lemmas.Soergel.Singular.Split.Extend
import Canon.Lemmas.Soergel.Singular.Split.Local
import Canon.Lemmas.Soergel.Singular.Split.Variables

/-!
# The letters beside a split crossing

The complex of a letter on a pair of slots, and of a letter on two of three neighbouring slots, is
the complex of a crossing of blocks extended by the variables of the other slots of `μ`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.Split.htpyEquiv_letterComplex_pair`,
  `Soergel.Singular.Split.htpyEquiv_letterComplex_fst`,
  `Soergel.Singular.Split.htpyEquiv_letterComplex_snd`.
-/

noncomputable section

namespace Soergel.Singular.Split

open GradedBimoduleComplex Braid.BraidGroup

variable (k : Type) [CommRing k]

/-- The degrees of the variables of the slots away from a crossing. -/
abbrev otherWeight {n : ℕ} (μ : Fin n → ℕ) (j : Fin (n - 1)) : OtherVar μ j → ℤ :=
  fun y => colourWeight μ y.1

/-- The complex of a letter as the complex of a crossing of given colours, the other variables
renamed. -/
theorem htpyEquiv_letterComplex {m : ℕ} (κ : Fin m → ℕ) (i : Fin (m - 1)) (e : Bool) {a b : ℕ}
    (ha : κ (lo m i) = a) (hb : κ (hi m i) = b) {σ : Type} (ws : σ → ℤ) (E : OtherVar κ i ≃ σ)
    (hE : ∀ y, ws (E y) = otherWeight κ i y)
    (f : ColourVar κ → (Fin a ⊕ Fin b) ⊕ σ) (g : ColourVar (κ ∘ adjSwap m i) → (Fin b ⊕ Fin a) ⊕ σ)
    (hf : ∀ x, Sum.elim (pairWeight a b) ws (f x) = colourWeight κ x)
    (hg : ∀ x, Sum.elim (pairWeight b a) ws (g x) = colourWeight (κ ∘ adjSwap m i) x)
    (hfv : ∀ x, f x = Sum.map (Sum.map (Fin.cast ha) (Fin.cast hb)) E (leftStrandVar κ i x))
    (hgv : ∀ x, g x = Sum.map (Sum.map (Fin.cast hb) (Fin.cast ha)) E (rightStrandVar κ i x)) :
    HtpyEquiv (letterComplex κ i k e)
      (((signedCrossing k a b e).extendScalars ws).comap f g hf hg) := by
  subst ha hb
  rw [signedCrossing_eq_ite]
  refine ((HtpyEquiv.extendScalars_rename _ E hE).comap (leftStrandVar κ i) (rightStrandVar κ i)
    (weight_leftStrandVar κ i) (weight_rightStrandVar κ i)).trans ?_
  exact HtpyEquiv.comap_comap _ _ _ _ _ _ _ _ _ f g hf hg
    (fun x => by rw [hfv]; rcases leftStrandVar κ i x with (_ | _) | _ <;> rfl)
    (fun x => by rw [hgv]; rcases rightStrandVar κ i x with (_ | _) | _ <;> rfl)

variable {n : ℕ} {μ : Fin n → ℕ} {j : Fin (n - 1)} {ρ : Fin n → ℕ} {κ : Fin (n + 1) → ℕ}
  {a b c : ℕ}

/-- The other variables of a colouring of a pair. -/
def pairOther (H : PairAt μ j ρ a b) : OtherVar ρ j ≃ OtherVar μ j where
  toFun y := ⟨⟨y.1.1, Fin.cast (H.outer _ y.2.1 y.2.2) y.1.2⟩, y.2⟩
  invFun y := ⟨⟨y.1.1, Fin.cast (H.outer _ y.2.1 y.2.2).symm y.1.2⟩, y.2⟩
  left_inv _ := Subtype.ext (colourVar_ext rfl rfl)
  right_inv _ := Subtype.ext (colourVar_ext rfl rfl)

/-- The complex of a letter on a pair. -/
theorem htpyEquiv_letterComplex_pair (H : PairAt μ j ρ a b) (e : Bool) :
    HtpyEquiv (letterComplex ρ j k e)
      (((signedCrossing k a b e).extendScalars (otherWeight μ j)).comap (pairVar H)
        (pairVar H.swap) (weight_pairVar H) (weight_pairVar H.swap)) := by
  refine htpyEquiv_letterComplex k ρ j e H.fst H.snd _ (pairOther H)
    (fun y => by simp [otherWeight, pairOther, colourWeight, H.outer _ y.2.1 y.2.2]) _ _ _ _
    (fun x => ?_) fun x => ?_
  · change dite _ _ _ = _
    unfold leftStrandVar
    split_ifs <;> rfl
  · change dite _ _ _ = _
    unfold rightStrandVar
    split_ifs <;> rfl

/-- The other variables of the crossing of the first two of a triple. -/
def fstOther (H : TripleAt μ j κ a b c) (i : Fin (n + 1 - 1)) (hi : i.val = j.val) :
    OtherVar κ i ≃ Fin c ⊕ OtherVar μ j where
  toFun y :=
    have h₁ : y.1.1.val ≠ j.val := fun h => y.2.1 (Fin.ext (by simp [lo, h, hi]))
    have h₂ : y.1.1.val ≠ j.val + 1 := fun h => y.2.2 (Fin.ext (by simp [Soergel.hi, h, hi]))
    if h : y.1.1.val = j.val + 2 then .inl (Fin.cast (H.thd _ h) y.1.2)
    else .inr ⟨⟨outerSlot j y.1.1, Fin.cast (H.outer _ (by omega)) y.1.2⟩,
      (outerSlot_ne (by omega)).1, (outerSlot_ne (by omega)).2⟩
  invFun := Sum.elim
    (fun r => ⟨⟨⟨j.val + 2, by omega⟩, Fin.cast (H.thd _ rfl).symm r⟩, by
      constructor <;> simp [Fin.ext_iff, lo, Soergel.hi, hi]⟩)
    fun y => ⟨(tripleVar H).symm (.inr y), by
      have := (innerSlot_spec y.2.1 y.2.2).1
      constructor <;> simp only [tripleVar, Equiv.coe_fn_symm_mk, Sum.elim_inr, ne_eq, Fin.ext_iff,
        lo, Soergel.hi, hi] <;> omega⟩
  left_inv y := by
    have h₁ : y.1.1.val ≠ j.val := fun h => y.2.1 (Fin.ext (by simp [lo, h, hi]))
    have h₂ : y.1.1.val ≠ j.val + 1 := fun h => y.2.2 (Fin.ext (by simp [Soergel.hi, h, hi]))
    by_cases h : y.1.1.val = j.val + 2
    · simp only [dif_pos h, Sum.elim_inl]
      exact Subtype.ext (colourVar_ext (Fin.ext h.symm) rfl)
    · simp only [dif_neg h, Sum.elim_inr]
      exact Subtype.ext (colourVar_ext (innerSlot_outerSlot (by omega)) rfl)
  right_inv y := by
    rcases y with r | y
    · dsimp only [Sum.elim_inl]
      rw [dif_pos rfl]
      exact congrArg Sum.inl (Fin.ext rfl)
    · obtain ⟨h, h'⟩ := innerSlot_spec y.2.1 y.2.2
      dsimp only [Sum.elim_inr, tripleVar, Equiv.coe_fn_symm_mk]
      rw [dif_neg (by omega)]
      exact congrArg Sum.inr (Subtype.ext (colourVar_ext h' rfl))

/-- The other variables of the crossing of the last two of a triple. -/
def sndOther (H : TripleAt μ j κ a b c) (i : Fin (n + 1 - 1)) (hi : i.val = j.val + 1) :
    OtherVar κ i ≃ Fin a ⊕ OtherVar μ j where
  toFun y :=
    have h₁ : y.1.1.val ≠ j.val + 1 := fun h => y.2.1 (Fin.ext (by simp [lo, h, hi]))
    have h₂ : y.1.1.val ≠ j.val + 2 := fun h => y.2.2 (Fin.ext (by simp [Soergel.hi, h, hi]))
    if h : y.1.1.val = j.val then .inl (Fin.cast (H.fst _ h) y.1.2)
    else .inr ⟨⟨outerSlot j y.1.1, Fin.cast (H.outer _ (by omega)) y.1.2⟩,
      (outerSlot_ne (by omega)).1, (outerSlot_ne (by omega)).2⟩
  invFun := Sum.elim
    (fun r => ⟨⟨⟨j.val, by omega⟩, Fin.cast (H.fst _ rfl).symm r⟩, by
      constructor <;> simp [Fin.ext_iff, lo, Soergel.hi, hi]; omega⟩)
    fun y => ⟨(tripleVar H).symm (.inr y), by
      have := (innerSlot_spec y.2.1 y.2.2).1
      constructor <;> simp only [tripleVar, Equiv.coe_fn_symm_mk, Sum.elim_inr, ne_eq, Fin.ext_iff,
        lo, Soergel.hi, hi] <;> omega⟩
  left_inv y := by
    have h₁ : y.1.1.val ≠ j.val + 1 := fun h => y.2.1 (Fin.ext (by simp [lo, h, hi]))
    have h₂ : y.1.1.val ≠ j.val + 2 := fun h => y.2.2 (Fin.ext (by simp [Soergel.hi, h, hi]))
    by_cases h : y.1.1.val = j.val
    · simp only [dif_pos h, Sum.elim_inl]
      exact Subtype.ext (colourVar_ext (Fin.ext h.symm) rfl)
    · simp only [dif_neg h, Sum.elim_inr]
      exact Subtype.ext (colourVar_ext (innerSlot_outerSlot (by omega)) rfl)
  right_inv y := by
    rcases y with r | y
    · dsimp only [Sum.elim_inl]
      rw [dif_pos rfl]
      exact congrArg Sum.inl (Fin.ext rfl)
    · obtain ⟨h, h'⟩ := innerSlot_spec y.2.1 y.2.2
      dsimp only [Sum.elim_inr, tripleVar, Equiv.coe_fn_symm_mk]
      rw [dif_neg (by omega)]
      exact congrArg Sum.inr (Subtype.ext (colourVar_ext h' rfl))

/-- The complex of a letter on the first two of a triple. -/
theorem htpyEquiv_letterComplex_fst (H : TripleAt μ j κ a b c) (i : Fin (n + 1 - 1))
    (hi : i.val = j.val) (e : Bool) :
    HtpyEquiv (letterComplex κ i k e)
      (((crossingFst k e a b c).extendScalars (otherWeight μ j)).comap (tripleVar H)
        (tripleVar (H.swapFst i hi)) (weight_tripleVar H) (weight_tripleVar (H.swapFst i hi))) := by
  refine HtpyEquiv.trans ?_ ((HtpyEquiv.extendScalars_extendScalars
    (signedCrossing k a b e)).comap _ _ (weight_tripleVar H)
      (weight_tripleVar (H.swapFst i hi))).symm
  refine HtpyEquiv.trans ?_ (HtpyEquiv.comap_comap _ _ _ _ _ _ _ _ _
    (fun x => Equiv.sumAssoc _ _ _ (tripleVar H x))
    (fun x => Equiv.sumAssoc _ _ _ (tripleVar (H.swapFst i hi) x))
    (fun x => by rw [← weight_tripleVar H x]; rcases tripleVar H x with ((_ | _) | _) | _ <;> rfl)
    (fun x => by
      rw [← weight_tripleVar (H.swapFst i hi) x]
      rcases tripleVar (H.swapFst i hi) x with ((_ | _) | _) | _ <;> rfl)
    (fun _ => rfl) (fun _ => rfl)).symm
  refine htpyEquiv_letterComplex k κ i e (H.fst _ hi) (H.snd _ (by simp [Soergel.hi, hi])) _
    (fstOther H i hi) (fun y => ?_) _ _ _ _ (fun x => ?_) fun x => ?_
  · change Sum.elim _ _ (dite _ _ _) = _
    split_ifs with h
    · simp [otherWeight, colourWeight, H.thd _ h]
    · simp [otherWeight, colourWeight, H.outer _ (show y.1.1.val < j.val ∨ j.val + 2 < y.1.1.val by
        have h₁ : y.1.1.val ≠ j.val := fun h => y.2.1 (Fin.ext (by simp [lo, h, hi]))
        have h₂ : y.1.1.val ≠ j.val + 1 := fun h => y.2.2 (Fin.ext (by simp [Soergel.hi, h, hi]))
        omega)]
  · by_cases h₁ : x.1.val = j.val
    · rw [tripleVar_fst H h₁, leftStrandVar, dif_pos (Fin.ext (h₁.trans hi.symm))]
      rfl
    have hlo : x.1 ≠ lo (n + 1) i := fun h => h₁ (by simp [h, lo, hi])
    by_cases h₂ : x.1.val = j.val + 1
    · rw [tripleVar_snd H h₂, leftStrandVar, dif_neg hlo,
        dif_pos (Fin.ext (by simp [Soergel.hi, h₂, hi]))]
      rfl
    have hhi : x.1 ≠ Soergel.hi (n + 1) i := fun h => h₂ (by simp [h, Soergel.hi, hi])
    rw [leftStrandVar, dif_neg hlo, dif_neg hhi]
    by_cases h₃ : x.1.val = j.val + 2
    · rw [tripleVar_thd H h₃]
      refine Eq.trans ?_ (congrArg Sum.inr (dif_pos h₃)).symm
      rfl
    · rw [tripleVar_outer H (by omega)]
      refine Eq.trans ?_ (congrArg Sum.inr (dif_neg h₃)).symm
      rfl
  · by_cases h₁ : x.1.val = j.val
    · rw [tripleVar_fst (H.swapFst i hi) h₁, rightStrandVar, dif_pos (Fin.ext (h₁.trans hi.symm))]
      rfl
    have hlo : x.1 ≠ lo (n + 1) i := fun h => h₁ (by simp [h, lo, hi])
    by_cases h₂ : x.1.val = j.val + 1
    · rw [tripleVar_snd (H.swapFst i hi) h₂, rightStrandVar, dif_neg hlo,
        dif_pos (Fin.ext (by simp [Soergel.hi, h₂, hi]))]
      rfl
    have hhi : x.1 ≠ Soergel.hi (n + 1) i := fun h => h₂ (by simp [h, Soergel.hi, hi])
    rw [rightStrandVar, dif_neg hlo, dif_neg hhi]
    by_cases h₃ : x.1.val = j.val + 2
    · rw [tripleVar_thd (H.swapFst i hi) h₃]
      refine Eq.trans ?_ (congrArg Sum.inr (dif_pos h₃)).symm
      rfl
    · rw [tripleVar_outer (H.swapFst i hi) (by omega)]
      refine Eq.trans ?_ (congrArg Sum.inr (dif_neg h₃)).symm
      rfl

/-- The complex of a letter on the last two of a triple. -/
theorem htpyEquiv_letterComplex_snd (H : TripleAt μ j κ a b c) (i : Fin (n + 1 - 1))
    (hi : i.val = j.val + 1) (e : Bool) :
    HtpyEquiv (letterComplex κ i k e)
      (((crossingSnd k e a b c).extendScalars (otherWeight μ j)).comap (tripleVar H)
        (tripleVar (H.swapSnd i hi)) (weight_tripleVar H) (weight_tripleVar (H.swapSnd i hi))) := by
  refine HtpyEquiv.trans ?_ ((HtpyEquiv.extendScalars_comap _ rotate rotate
    (weight_rotate a b c) (weight_rotate a c b)).comap _ _
    (weight_tripleVar H) (weight_tripleVar (H.swapSnd i hi))).symm
  have hr : ∀ {p q : ℕ} (z : ((Fin a ⊕ Fin p) ⊕ Fin q) ⊕ OtherVar μ j),
      Sum.elim (Sum.elim (pairWeight p q) fun r : Fin a => 2 * ((a : ℤ) - r)) (otherWeight μ j)
        (Sum.map rotate id z) = Sum.elim (tripleWeight a p q) (otherWeight μ j) z := fun z => by
    rcases z with ((_ | _) | _) | _ <;> rfl
  refine HtpyEquiv.trans ?_ (HtpyEquiv.comap_comap _ _ _ _ _ _ _ _ _
    (fun x => Sum.map rotate id (tripleVar H x))
    (fun x => Sum.map rotate id (tripleVar (H.swapSnd i hi) x))
    (fun x => (hr _).trans (weight_tripleVar H x))
    (fun x => (hr _).trans (weight_tripleVar (H.swapSnd i hi) x))
    (fun _ => rfl) (fun _ => rfl)).symm
  refine HtpyEquiv.trans ?_ ((HtpyEquiv.extendScalars_extendScalars
    (signedCrossing k b c e)).comap _ _ (fun x => (hr _).trans (weight_tripleVar H x))
      (fun x => (hr _).trans (weight_tripleVar (H.swapSnd i hi) x))).symm
  refine HtpyEquiv.trans ?_ (HtpyEquiv.comap_comap _ _ _ _ _ _ _ _ _
    (fun x => Equiv.sumAssoc _ _ _ (Sum.map rotate id (tripleVar H x)))
    (fun x => Equiv.sumAssoc _ _ _ (Sum.map rotate id (tripleVar (H.swapSnd i hi) x)))
    (fun x => by rw [← weight_tripleVar H x]; rcases tripleVar H x with ((_ | _) | _) | _ <;> rfl)
    (fun x => by
      rw [← weight_tripleVar (H.swapSnd i hi) x]
      rcases tripleVar (H.swapSnd i hi) x with ((_ | _) | _) | _ <;> rfl)
    (fun _ => rfl) (fun _ => rfl)).symm
  refine htpyEquiv_letterComplex k κ i e (H.snd _ hi) (H.thd _ (by simp [Soergel.hi, hi])) _
    (sndOther H i hi) (fun y => ?_) _ _ _ _ (fun x => ?_) fun x => ?_
  · change Sum.elim _ _ (dite _ _ _) = _
    split_ifs with h
    · simp [otherWeight, colourWeight, H.fst _ h]
    · simp [otherWeight, colourWeight, H.outer _ (show y.1.1.val < j.val ∨ j.val + 2 < y.1.1.val by
        have h₁ : y.1.1.val ≠ j.val + 1 := fun h => y.2.1 (Fin.ext (by simp [lo, h, hi]))
        have h₂ : y.1.1.val ≠ j.val + 2 := fun h => y.2.2 (Fin.ext (by simp [Soergel.hi, h, hi]))
        omega)]
  · by_cases h₁ : x.1.val = j.val + 1
    · rw [tripleVar_snd H h₁, leftStrandVar, dif_pos (Fin.ext (h₁.trans hi.symm))]
      rfl
    have hlo : x.1 ≠ lo (n + 1) i := fun h => h₁ (by simp [h, lo, hi])
    by_cases h₂ : x.1.val = j.val + 2
    · rw [tripleVar_thd H h₂, leftStrandVar, dif_neg hlo,
        dif_pos (Fin.ext (by simp [Soergel.hi, h₂, hi]))]
      rfl
    have hhi : x.1 ≠ Soergel.hi (n + 1) i := fun h => h₂ (by simp [h, Soergel.hi, hi])
    rw [leftStrandVar, dif_neg hlo, dif_neg hhi]
    by_cases h₃ : x.1.val = j.val
    · rw [tripleVar_fst H h₃]
      refine Eq.trans ?_ (congrArg Sum.inr (dif_pos h₃)).symm
      rfl
    · rw [tripleVar_outer H (by omega)]
      refine Eq.trans ?_ (congrArg Sum.inr (dif_neg h₃)).symm
      rfl
  · by_cases h₁ : x.1.val = j.val + 1
    · rw [tripleVar_snd (H.swapSnd i hi) h₁, rightStrandVar, dif_pos (Fin.ext (h₁.trans hi.symm))]
      rfl
    have hlo : x.1 ≠ lo (n + 1) i := fun h => h₁ (by simp [h, lo, hi])
    by_cases h₂ : x.1.val = j.val + 2
    · rw [tripleVar_thd (H.swapSnd i hi) h₂, rightStrandVar, dif_neg hlo,
        dif_pos (Fin.ext (by simp [Soergel.hi, h₂, hi]))]
      rfl
    have hhi : x.1 ≠ Soergel.hi (n + 1) i := fun h => h₂ (by simp [h, Soergel.hi, hi])
    rw [rightStrandVar, dif_neg hlo, dif_neg hhi]
    by_cases h₃ : x.1.val = j.val
    · rw [tripleVar_fst (H.swapSnd i hi) h₃]
      refine Eq.trans ?_ (congrArg Sum.inr (dif_pos h₃)).symm
      rfl
    · rw [tripleVar_outer (H.swapSnd i hi) (by omega)]
      refine Eq.trans ?_ (congrArg Sum.inr (dif_neg h₃)).symm
      rfl

end Soergel.Singular.Split
