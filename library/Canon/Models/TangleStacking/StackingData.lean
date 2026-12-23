import Canon.Models.TangleStacking.StackingBandEnds

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle ChainWalk

variable {Lab : Type w} (T₁ T₂ : RibbonTangle Lab) (h : T₁.target = T₂.source)

/-- The switching width of a stacking: at most `⅛` and a quarter of every strip width. -/
def stackWidth : ℝ := Finset.univ.fold min (1 / 8) fun p : StackPiece T₁ T₂ => pieceEps T₁ T₂ p / 4

variable {T₁ T₂}

/-- The switching width is positive. -/
theorem stackWidth_pos : 0 < stackWidth T₁ T₂ :=
  (Finset.lt_fold_min _).2 ⟨by norm_num, fun p _ => by have := pieceEps_pos p; positivity⟩

/-- The switching width is at most `⅛`. -/
theorem stackWidth_le : stackWidth T₁ T₂ ≤ 1 / 8 :=
  (Finset.fold_min_le _).2 (Or.inl le_rfl)

/-- The switching width is at most a quarter of every strip width. -/
theorem stackWidth_le_eps (p : StackPiece T₁ T₂) : stackWidth T₁ T₂ ≤ pieceEps T₁ T₂ p / 4 :=
  (Finset.fold_min_le _).2 (Or.inr ⟨p, Finset.mem_univ _, le_rfl⟩)

/-- The switching width is at most every strip width. -/
theorem stackWidth_le_eps' (p : StackPiece T₁ T₂) : stackWidth T₁ T₂ ≤ pieceEps T₁ T₂ p := by
  have := stackWidth_le_eps p
  have := pieceEps_pos p
  linarith

/-- The starts of the chains form a finite type. -/
instance : Fintype (StackChainStart T₁ T₂ h) := Fintype.ofFinite _

variable (T₁ T₂) in
/-- The number of bands of the composite: the chains from a start. -/
def stackBands : ℕ := Fintype.card (StackChainStart T₁ T₂ h)

variable (T₁ T₂) in
/-- The numbering of the bands of the composite. -/
def stackBandEquiv : Fin (stackBands T₁ T₂ h) ≃ StackChainStart T₁ T₂ h :=
  (Fintype.equivFin _).symm

variable (T₁ T₂) in
/-- The pieces of the chain of the `i`-th composite band. -/
def bandChain (i : Fin (stackBands T₁ T₂ h)) : ℕ → StackPiece T₁ T₂ :=
  piece (stackNext T₁ T₂ h) (stackBandEquiv T₁ T₂ h i).1

variable (T₁ T₂) in
/-- The number of pieces of the chain of the `i`-th composite band. -/
def bandLen (i : Fin (stackBands T₁ T₂ h)) : ℕ :=
  chainLen (stackNext T₁ T₂ h) (stackBandEquiv T₁ T₂ h i).1

/-- Every composite band has at least one piece. -/
theorem bandLen_pos (i : Fin (stackBands T₁ T₂ h)) : 0 < bandLen T₁ T₂ h i :=
  chainLen_pos partialInj_stackNext (stackBandEquiv T₁ T₂ h i).2

/-- Consecutive pieces of a composite band are joined by `stackNext`. -/
theorem bandChain_next (i : Fin (stackBands T₁ T₂ h)) :
    ∀ j, j + 1 < bandLen T₁ T₂ h i →
      stackNext T₁ T₂ h (bandChain T₁ T₂ h i j) = some (bandChain T₁ T₂ h i (j + 1)) :=
  fun _ hj => next_piece partialInj_stackNext (stackBandEquiv T₁ T₂ h i).2 hj

variable (T₁ T₂) in
/-- The smooth map of the `i`-th composite band on `ℝ × ℝ`. -/
def stackBandMap (i : Fin (stackBands T₁ T₂ h)) : ℝ × ℝ → ℝ × ℝ × ℝ :=
  chainMap T₁ T₂ (bandChain T₁ T₂ h i) (bandLen T₁ T₂ h i) (stackWidth T₁ T₂)

/-- A parameter of `[0, 1]` lies in one of the `L` segments `[j / L, (j + 1) / L]`. -/
theorem exists_segment {L : ℕ} (hL : 0 < L) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ j < L, (j : ℝ) ≤ L * τ ∧ L * τ ≤ j + 1 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h0 : 0 ≤ (L : ℝ) * τ := mul_nonneg hL'.le hτ.1
  by_cases h1 : τ < 1
  · refine ⟨⌊(L : ℝ) * τ⌋₊, ?_, Nat.floor_le h0, (Nat.lt_floor_add_one _).le⟩
    rw [Nat.floor_lt h0]
    nlinarith
  · push Not at h1
    have : τ = 1 := le_antisymm hτ.2 h1
    subst this
    refine ⟨L - 1, by omega, ?_, ?_⟩ <;> rw [Nat.cast_sub (by omega)] <;> simp

/-- The clause `smooth_band` for the composite bands: each is the restriction of a smooth map
with injective differential on the square. -/
theorem stackBand_smooth (i : Fin (stackBands T₁ T₂ h)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (stackBandMap T₁ T₂ h i) ∧
      ∀ t s : I, Function.Injective (fderiv ℝ (stackBandMap T₁ T₂ h i) ((t : ℝ), (s : ℝ))) := by
  refine ⟨contDiff_chainMap _ _ _, fun t s => ?_⟩
  obtain ⟨j, hj, h1, h2⟩ := exists_segment (bandLen_pos h i) t.2
  exact injective_fderiv_chainMap (bandLen_pos h i) (bandChain_next h i) stackWidth_pos
    stackWidth_le stackWidth_le_eps' hj h1 h2 s.2

/-- A squeezed band of either factor lies between the two planes. -/
theorem pieceVal_height_mem (p : StackPiece T₁ T₂) (t s : I) :
    (pieceVal T₁ T₂ p t s).2.2 ∈ Icc (0 : ℝ) 1 := by
  rcases p with b | b
  · have := T₁.mem_Icc (.inl (b, t, s))
    simp only [pieceVal, lowerSqueeze]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have := T₂.mem_Icc (.inl (b, t, s))
    simp only [pieceVal, upperSqueeze]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The clause `mem_Icc` for the composite bands: they lie between the two planes. -/
theorem stackBandMap_mem_Icc (i : Fin (stackBands T₁ T₂ h)) (t s : I) :
    (stackBandMap T₁ T₂ h i ((t : ℝ), (s : ℝ))).2.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨j, hj, h1, h2⟩ := exists_segment (bandLen_pos h i) t.2
  unfold stackBandMap
  rw [chainMap_coe (bandLen_pos h i) (bandChain_next h i) stackWidth_pos stackWidth_le
    stackWidth_le_eps' hj h1 h2 s]
  exact pieceVal_height_mem _ _ _

end TangleStacking
