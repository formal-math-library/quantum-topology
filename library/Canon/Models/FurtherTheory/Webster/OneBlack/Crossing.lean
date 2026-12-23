/-
The bimodule of one crossing of red strands with one black strand.
-/
import Canon.Lemmas.KhovanovStudies.WebsterCrossingBlack
import Canon.Models.FurtherTheory.Webster.OneBlack.Products

/-!
# One crossing of red strands beside one black strand

The bare crossings of the red strands `m` and `m + 1`, with the black strand in a place `p` that
is not between them, generate the bimodule of the crossing over the algebra at the bottom,
together with the two diagrams that lead the black strand at the top between the red strands.

## Main results

* `FurtherTheory.Webster.span_pair_eq_top`: two elements generate the bimodule.
-/

universe u v

noncomputable section

namespace FurtherTheory.Webster

open KLR KLR.WStendhalDiagram FoamCat.Webster
open FloerLinks.Webster (toSpan_slide isReducedFor_congr)
open KLR.BraidingBimoduleSanity (exponent exponent_append)
open KLR.StendhalTriple (onePos onePos_step pos_onePos onePos_kappa)
open KLR.TensorProductAlgebra (lamSum lamSum_succ)
open StendhalAlgebra (Gen genTop genBottom idemAt dotAt upAt downAt)
open KLRAlgebra (lo hi)

variable {I : Type u} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {l : ℕ}
  {lam : Fin l → I → ℕ} {i : I} (m : Fin (l - 1))

/-- The red strands `m` and `m + 1` are joined beside a black strand that is not between them. -/
theorem kappa_lo_eq_hi_iff (p : ℕ) :
    (onePos lam i p).kappa (lo m) = (onePos lam i p).kappa (hi m) ↔ p ≠ m + 1 := by
  rw [Fin.ext_iff, onePos_kappa, onePos_kappa]
  have h1 : ((lo m : Fin l) : ℕ) = m := rfl
  have h2 : ((hi m : Fin l) : ℕ) = m + 1 := rfl
  rw [h1, h2]
  split_ifs <;> simp <;> omega

variable (Q lam i) in
/-- The crossing of the red strands `m` and `m + 1` alone, with the black strand in the place `p`.
It is zero if the black strand is between them. -/
def bareCrossing (p : ℕ) : BraidingBimodule Q lam (crossingPerm m) ({i} : Multiset I) :=
  stackClass _ Q (onePos lam i p, [redCross m (onePos lam i p)], onePos lam i p)

/-- The bare crossing is a diagram without units. -/
theorem isDiagram_bareCrossing {p : ℕ} (hp : p ≠ m + 1) :
    IsDiagram p p 0 (bareCrossing Q lam i m p) := by
  refine ⟨[redCross m (onePos lam i p)], ⟨(kappa_lo_eq_hi_iff m p).2 hp, rfl, rfl⟩, ⟨?_, ?_⟩, rfl,
    rfl⟩
  · simp [redPerm, Piece.redPerm, redCross]
  · exact (inversions_swap_lo_hi m).symm

/-- There is no crossing with the black strand between the red strands. -/
theorem bareCrossing_eq_zero : bareCrossing Q lam i m (m + 1) = 0 := by
  have h : ¬ (IsStack [redCross m (onePos lam i (m + 1))] (onePos lam i (m + 1))
      (onePos lam i (m + 1)) ∧ IsReducedFor (crossingPerm m) [redCross m (onePos lam i (m + 1))]) :=
    fun h => (kappa_lo_eq_hi_iff (lam := lam) (i := i) m (m + 1)).1 h.1.1 rfl
  rw [bareCrossing, stackClass, toSpan_of_not h, map_zero, map_zero]

/-- Exchanging two pieces on different strands keeps the class of a stack. -/
theorem stackClass_exchange {w : Equiv.Perm (Fin l)} {D E : List (Piece lam ({i} : Multiset I))}
    {a t : StendhalTriple lam ({i} : Multiset I)} (hD : IsStack D a t) (hE : IsStack E a t)
    (h1 : redPerm D = redPerm E) (h2 : (D.map Piece.redCount).sum = (E.map Piece.redCount).sum)
    (h : Exchange D E) : stackClass w Q (a, D, t) = stackClass w Q (a, E, t) :=
  congrArg (fun x => BraidingBimodule.mk Q lam w _ (LocalWQuotient.mk x))
    (toSpan_slide hD hE (isReducedFor_congr h1 h2) ⟨[], [], D, E, h, by simp, by simp⟩)

variable (Q lam i) in
/-- The algebra at the bottom of the crossing. -/
abbrev Below : Type (max u v) :=
  TensorProductAlgebra Q (lam ∘ ⇑(crossingPerm m)⁻¹) ({i} : Multiset I)

variable (Q lam i) in
/-- A dot at the bottom. -/
abbrev belowDot (p : ℕ) : Below Q lam i m := TensorProductAlgebra.mk Q _ (dotAt Q _ i p)

variable (Q lam i) in
/-- A crossing to the left at the bottom. -/
abbrev belowUp (p : ℕ) : Below Q lam i m := TensorProductAlgebra.mk Q _ (upAt Q _ i p)

variable (Q lam i) in
/-- A crossing to the right at the bottom. -/
abbrev belowDown (p : ℕ) : Below Q lam i m := TensorProductAlgebra.mk Q _ (downAt Q _ i p)

/-- A dot slides through the crossing. -/
theorem dotAt_smul_bareCrossing (p : ℕ) :
    TensorProductAlgebra.mk Q lam (dotAt Q lam i p) • bareCrossing Q lam i m p =
      MulOpposite.op (belowDot Q lam i m p) • bareCrossing Q lam i m p := by
  by_cases hp : p = m + 1
  · rw [hp, bareCrossing_eq_zero, smul_zero, smul_zero]
  have hv := (kappa_lo_eq_hi_iff (lam := lam) (i := i) m p).2 hp
  rw [bareCrossing, dotAt_smul_stackClass, op_dotAt_smul_stackClass]
  refine Eq.symm (stackClass_exchange ?_ ?_ ?_ ?_ (Or.inr (Or.inl ⟨m, _, _, rfl, rfl⟩)))
  · exact ⟨hv, rfl, trivial, rfl, rfl⟩
  · exact ⟨trivial, rfl, hv, rfl, rfl⟩
  · simp [redPerm, Piece.redPerm, redCross, dotPiece]
  · simp [Piece.redCount, redCross, dotPiece]

/-- A crossing to the left with another red strand slides through the crossing. -/
theorem upAt_smul_bareCrossing {p : ℕ} (hp : p < l) (h : p ≠ m) (h' : p ≠ m + 1) :
    TensorProductAlgebra.mk Q lam (upAt Q lam i p) • bareCrossing Q lam i m (p + 1) =
      MulOpposite.op (belowUp Q lam i m p) • bareCrossing Q lam i m p := by
  have hv := (kappa_lo_eq_hi_iff (lam := lam) (i := i) m p).2 h'
  have hv' := (kappa_lo_eq_hi_iff (lam := lam) (i := i) m (p + 1)).2 (by omega)
  have hs := onePos_step (lam := lam) (i := i) hp
  rw [bareCrossing, bareCrossing, upAt_smul_stackClass Q _ _ hp, op_upAt_smul_stackClass Q _ _ hp]
  refine Eq.symm (stackClass_exchange ?_ ?_ ?_ ?_ (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨m, ⟨p, hp⟩, _, _, fun e => h (congrArg Fin.val e), fun e => h' (congrArg Fin.val e), rfl,
      rfl⟩)))))
  · exact ⟨hv, rfl, hs, rfl, rfl⟩
  · exact ⟨hs, rfl, hv', rfl, rfl⟩
  · simp [redPerm, Piece.redPerm, redCross, leftPiece]
  · simp [Piece.redCount, redCross, leftPiece]

/-- A crossing to the right with another red strand slides through the crossing. -/
theorem downAt_smul_bareCrossing {p : ℕ} (hp : p < l) (h : p ≠ m) (h' : p ≠ m + 1) :
    TensorProductAlgebra.mk Q lam (downAt Q lam i p) • bareCrossing Q lam i m p =
      MulOpposite.op (belowDown Q lam i m p) • bareCrossing Q lam i m (p + 1) := by
  have hv := (kappa_lo_eq_hi_iff (lam := lam) (i := i) m p).2 h'
  have hv' := (kappa_lo_eq_hi_iff (lam := lam) (i := i) m (p + 1)).2 (by omega)
  have hs := onePos_step (lam := lam) (i := i) hp
  rw [bareCrossing, bareCrossing, downAt_smul_stackClass Q _ _ hp,
    op_downAt_smul_stackClass Q _ _ hp]
  refine Eq.symm (stackClass_exchange ?_ ?_ ?_ ?_ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨m, ⟨p, hp⟩, _, _, fun e => h (congrArg Fin.val e), fun e => h' (congrArg Fin.val e), rfl,
      rfl⟩))))))
  · exact ⟨hv', rfl, hs, rfl, rfl⟩
  · exact ⟨hs, rfl, hv, rfl, rfl⟩
  · simp [redPerm, Piece.redPerm, redCross, rightPiece]
  · simp [Piece.redCount, redCross, rightPiece]

variable (lam i) in
/-- The two steps of the black strand across the red strands `m` and `m + 1`. -/
theorem onePos_step_step : (onePos lam i (m + 2)).Step (hi m) (onePos lam i (m + 1)) ∧
    (onePos lam i (m + 1)).Step (lo m) (onePos lam i m) :=
  ⟨onePos_step (hi m).isLt, onePos_step (lo m).isLt⟩

/-- The black strand slides to the left over the crossing of two red strands. -/
theorem upAt_upAt_smul_bareCrossing :
    TensorProductAlgebra.mk Q lam (upAt Q lam i m) •
        TensorProductAlgebra.mk Q lam (upAt Q lam i (m + 1)) • bareCrossing Q lam i m (m + 2) =
      MulOpposite.op (belowUp Q lam i m (m + 1)) • MulOpposite.op (belowUp Q lam i m m) •
        bareCrossing Q lam i m m := by
  obtain ⟨h1, h2⟩ := onePos_step_step lam i m
  have hm : (m : ℕ) < l := (lo m).isLt
  have hm' : (m : ℕ) + 1 < l := (hi m).isLt
  have h : CrossingMove [leftPiece i hm, leftPiece i hm', redCross m (onePos lam i (m + 2))]
      [redCross m (onePos lam i m), leftPiece i hm, leftPiece i hm'] :=
    Or.inl ⟨m, _, _, _, h1, h2, rfl, rfl⟩
  have h3 := KhovanovStudies.WebsterCrossingBlack.stackClass_move (w := crossingPerm m) Q (u := [])
    (E := []) (s := onePos lam i (m + 2)) (t := onePos lam i m) h
  have h4 := upAt_smul_stackClass (w := crossingPerm m) Q (onePos lam i (m + 2))
    [redCross m (onePos lam i (m + 2))] hm'
  have h5 := op_upAt_smul_stackClass (w := crossingPerm m) Q (onePos lam i m)
    [redCross m (onePos lam i m)] hm
  have h6 := op_upAt_smul_stackClass (w := crossingPerm m) Q (onePos lam i m)
    ([redCross m (onePos lam i m)] ++ [leftPiece i hm]) hm'
  rw [bareCrossing, bareCrossing, h4, upAt_smul_stackClass Q _ _ hm, h5]
  exact h3.trans h6.symm

/-- The black strand slides to the right over the crossing of two red strands. -/
theorem downAt_downAt_smul_bareCrossing :
    TensorProductAlgebra.mk Q lam (downAt Q lam i (m + 1)) •
        TensorProductAlgebra.mk Q lam (downAt Q lam i m) • bareCrossing Q lam i m m =
      MulOpposite.op (belowDown Q lam i m m) • MulOpposite.op (belowDown Q lam i m (m + 1)) •
        bareCrossing Q lam i m (m + 2) := by
  obtain ⟨h1, h2⟩ := onePos_step_step lam i m
  have hm : (m : ℕ) < l := (lo m).isLt
  have hm' : (m : ℕ) + 1 < l := (hi m).isLt
  have h : CrossingMove [rightPiece i hm', rightPiece i hm, redCross m (onePos lam i m)]
      [redCross m (onePos lam i (m + 2)), rightPiece i hm', rightPiece i hm] :=
    Or.inr (Or.inl ⟨m, _, _, _, h1, h2, rfl, rfl⟩)
  have h3 := KhovanovStudies.WebsterCrossingBlack.stackClass_move (w := crossingPerm m) Q (u := [])
    (E := []) (s := onePos lam i m) (t := onePos lam i (m + 2)) h
  have h4 := downAt_smul_stackClass (w := crossingPerm m) Q (onePos lam i m)
    [redCross m (onePos lam i m)] hm
  have h5 := op_downAt_smul_stackClass (w := crossingPerm m) Q (onePos lam i (m + 2))
    [redCross m (onePos lam i (m + 2))] hm'
  have h6 := op_downAt_smul_stackClass (w := crossingPerm m) Q (onePos lam i (m + 2))
    ([redCross m (onePos lam i (m + 2))] ++ [rightPiece i hm']) hm
  rw [bareCrossing, bareCrossing, h4, downAt_smul_stackClass Q _ _ hm', h5]
  exact h3.trans h6.symm

/-- The black strand between the red strands at both ends passes the crossing on either side. -/
theorem downAt_smul_op_upAt_smul_bareCrossing :
    TensorProductAlgebra.mk Q lam (downAt Q lam i m) •
        MulOpposite.op (belowUp Q lam i m m) • bareCrossing Q lam i m m =
      TensorProductAlgebra.mk Q lam (upAt Q lam i (m + 1)) •
        MulOpposite.op (belowDown Q lam i m (m + 1)) • bareCrossing Q lam i m (m + 2) := by
  obtain ⟨h1, h2⟩ := onePos_step_step lam i m
  have hm : (m : ℕ) < l := (lo m).isLt
  have hm' : (m : ℕ) + 1 < l := (hi m).isLt
  have h : CrossingMove [rightPiece i hm, redCross m (onePos lam i m), leftPiece i hm]
      [leftPiece i hm', redCross m (onePos lam i (m + 2)), rightPiece i hm'] :=
    Or.inr (Or.inr (Or.inl ⟨m, _, _, _, h1, h2, rfl, rfl⟩))
  have h3 := KhovanovStudies.WebsterCrossingBlack.stackClass_move (w := crossingPerm m) Q (u := [])
    (E := []) (s := onePos lam i (m + 1)) (t := onePos lam i (m + 1)) h
  have h4 := op_upAt_smul_stackClass (w := crossingPerm m) Q (onePos lam i m)
    [redCross m (onePos lam i m)] hm
  have h5 := op_downAt_smul_stackClass (w := crossingPerm m) Q (onePos lam i (m + 2))
    [redCross m (onePos lam i (m + 2))] hm'
  have h6 := upAt_smul_stackClass (w := crossingPerm m) Q (onePos lam i (m + 1))
    ([redCross m (onePos lam i (m + 2))] ++ [rightPiece i hm']) hm'
  rw [bareCrossing, bareCrossing, h4, downAt_smul_stackClass Q _ _ hm, h5]
  exact h3.trans h6.symm

/-! ### Generators -/

variable (Q lam i) in
/-- The sum of the bare crossings. -/
def crossingSum : BraidingBimodule Q lam (crossingPerm m) ({i} : Multiset I) :=
  ∑ p ∈ Finset.range (l + 1), bareCrossing Q lam i m p

variable (Q lam i) in
/-- The black strand goes between the red strands at the top from the left of the crossing. -/
def fromLeft : BraidingBimodule Q lam (crossingPerm m) ({i} : Multiset I) :=
  TensorProductAlgebra.mk Q lam (downAt Q lam i m) • bareCrossing Q lam i m m

variable (Q lam i) in
/-- The black strand goes between the red strands at the top from the right of the crossing. -/
def fromRight : BraidingBimodule Q lam (crossingPerm m) ({i} : Multiset I) :=
  TensorProductAlgebra.mk Q lam (upAt Q lam i (m + 1)) • bareCrossing Q lam i m (m + 2)

variable (Q lam i) in
/-- The two ways between the red strands at the top. -/
def betweenSum : BraidingBimodule Q lam (crossingPerm m) ({i} : Multiset I) :=
  fromLeft Q lam i m + fromRight Q lam i m

variable (Q lam i) in
/-- An idempotent at the bottom. -/
abbrev belowIdem (p : ℕ) : Below Q lam i m := TensorProductAlgebra.idem Q _ (onePos _ i p)

/-- An idempotent takes one bare crossing out of their sum. -/
theorem op_idem_smul_crossingSum {p : ℕ} (hp : p ≤ l) :
    MulOpposite.op (belowIdem Q lam i m p) • crossingSum Q lam i m = bareCrossing Q lam i m p := by
  have hone : ∀ r ∈ Finset.range (l + 1), MulOpposite.op (belowIdem Q lam i m p) •
      bareCrossing Q lam i m r = if p = r then bareCrossing Q lam i m r else 0 := by
    intro r hr
    by_cases h : r = m + 1
    · rw [h, bareCrossing_eq_zero, smul_zero, ite_self]
    · exact (isDiagram_bareCrossing m h).op_idem_smul (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)) hp
  rw [crossingSum, Finset.smul_sum, Finset.sum_congr rfl hone, Finset.sum_ite_eq,
    if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le hp))]

/-- Dots slide through the crossing. -/
theorem dotAt_pow_smul_bareCrossing (p n : ℕ) :
    TensorProductAlgebra.mk Q lam (dotAt Q lam i p ^ n) • bareCrossing Q lam i m p =
      MulOpposite.op (belowDot Q lam i m p ^ n) • bareCrossing Q lam i m p := by
  induction n with
  | zero => rw [pow_zero, pow_zero, map_one, MulOpposite.op_one, one_smul, one_smul]
  | succ n ih =>
    rw [pow_succ, map_mul, BraidingBimodule.top_mul_smul, dotAt_smul_bareCrossing, smul_comm, ih,
      ← mul_smul, ← MulOpposite.op_mul, pow_succ]

/-- The black strand crosses one red strand to the right. -/
theorem isDiagram_fromLeft :
    IsDiagram (m + 1) m (lam (lo m) i) (fromLeft Q lam i m) :=
  (isDiagram_bareCrossing (p := m) m (by omega)).downAt_smul (lo m).isLt

/-- The black strand crosses one red strand to the left. -/
theorem isDiagram_fromRight : IsDiagram (m + 1) (m + 2) 0 (fromRight Q lam i m) :=
  (isDiagram_bareCrossing (p := m + 2) m (by omega)).upAt_smul (hi m).isLt

/-- An idempotent takes out the way from the left. -/
theorem op_idem_smul_betweenSum_left :
    MulOpposite.op (belowIdem Q lam i m m) • betweenSum Q lam i m = fromLeft Q lam i m := by
  have hm : (m : ℕ) + 1 < l := (hi m).isLt
  rw [betweenSum, smul_add, (isDiagram_fromLeft m).op_idem_smul (by omega) (by omega),
    (isDiagram_fromRight m).op_idem_smul (by omega) (by omega), if_pos rfl, if_neg (by omega),
    add_zero]

/-- An idempotent takes out the way from the right. -/
theorem op_idem_smul_betweenSum_right :
    MulOpposite.op (belowIdem Q lam i m (m + 2)) • betweenSum Q lam i m = fromRight Q lam i m := by
  have hm : (m : ℕ) + 1 < l := (hi m).isLt
  rw [betweenSum, smul_add, (isDiagram_fromLeft m).op_idem_smul (by omega) (by omega),
    (isDiagram_fromRight m).op_idem_smul (by omega) (by omega), if_pos rfl, if_neg (by omega),
    zero_add]

section Span

variable {W : Submodule (Below Q lam i m)ᵐᵒᵖ
    (BraidingBimodule Q lam (crossingPerm m) ({i} : Multiset I))}
  (hX : ∀ p ≤ l, bareCrossing Q lam i m p ∈ W) (hU : fromLeft Q lam i m ∈ W)
  (hV : fromRight Q lam i m ∈ W)
include hX hU hV

/-- Generating diagrams over a bare crossing. -/
theorem genClass_smul_bareCrossing_mem (g : Gen lam ({i} : Multiset I)) {p : ℕ} (hp : p ≤ l) :
    genClass Q g • bareCrossing Q lam i m p ∈ W := by
  by_cases hpm : p = m + 1
  · rw [hpm, bareCrossing_eq_zero, smul_zero]
    exact W.zero_mem
  have hd := isDiagram_bareCrossing (Q := Q) (lam := lam) (i := i) m hpm
  have hm : (m : ℕ) + 1 < l := (hi m).isLt
  rcases genClass_cases Q g with ⟨r, hr, e⟩ | ⟨r, hr, e⟩ | ⟨r, hr, e⟩ | ⟨r, hr, e⟩ <;> rw [e]
  · rw [hd.idem_smul hp hr]
    split_ifs
    · exact hX p hp
    · exact W.zero_mem
  · by_cases h : r = p
    · subst h
      rw [dotAt_smul_bareCrossing]
      exact W.smul_mem _ (hX r hp)
    · rw [hd.dotAt_smul_eq_zero hp hr h]
      exact W.zero_mem
  · by_cases h : r + 1 = p
    · subst h
      by_cases h2 : r = m + 1
      · subst h2
        exact hV
      · rw [upAt_smul_bareCrossing m hr (by omega) h2]
        exact W.smul_mem _ (hX r hr.le)
    · rw [hd.upAt_smul_eq_zero hp hr h]
      exact W.zero_mem
  · by_cases h : r = p
    · subst h
      by_cases h2 : r = m
      · subst h2
        exact hU
      · rw [downAt_smul_bareCrossing m hr h2 hpm]
        exact W.smul_mem _ (hX _ hr)
    · rw [hd.downAt_smul_eq_zero hp hr h]
      exact W.zero_mem

omit hV in
/-- Generating diagrams over the way from the left. -/
theorem genClass_smul_fromLeft_mem (g : Gen lam ({i} : Multiset I)) :
    genClass Q g • fromLeft Q lam i m ∈ W := by
  have hd := isDiagram_fromLeft (Q := Q) (lam := lam) (i := i) m
  have hm : (m : ℕ) + 1 < l := (hi m).isLt
  rcases genClass_cases Q g with ⟨r, hr, e⟩ | ⟨r, hr, e⟩ | ⟨r, hr, e⟩ | ⟨r, hr, e⟩ <;> rw [e]
  · rw [hd.idem_smul (by omega) hr]
    split_ifs
    · exact hU
    · exact W.zero_mem
  · by_cases h : r = m + 1
    · subst h
      rw [fromLeft, ← BraidingBimodule.top_mul_smul, ← map_mul, ← StendhalAlgebra.downAt_mul_dotAt,
        map_mul, BraidingBimodule.top_mul_smul, dotAt_smul_bareCrossing, smul_comm]
      exact W.smul_mem _ hU
    · rw [hd.dotAt_smul_eq_zero (by omega) hr h]
      exact W.zero_mem
  · by_cases h : r = m
    · subst h
      rw [fromLeft, upAt_smul_downAt_smul hr (isDiagram_bareCrossing m (by omega)),
        dotAt_pow_smul_bareCrossing]
      exact W.smul_mem _ (hX _ hr.le)
    · rw [hd.upAt_smul_eq_zero (by omega) hr (by omega)]
      exact W.zero_mem
  · by_cases h : r = m + 1
    · subst h
      rw [fromLeft, downAt_downAt_smul_bareCrossing]
      exact W.smul_mem _ (W.smul_mem _ (hX _ (by omega)))
    · rw [hd.downAt_smul_eq_zero (by omega) hr h]
      exact W.zero_mem

omit hU in
/-- Generating diagrams over the way from the right. -/
theorem genClass_smul_fromRight_mem (g : Gen lam ({i} : Multiset I)) :
    genClass Q g • fromRight Q lam i m ∈ W := by
  have hd := isDiagram_fromRight (Q := Q) (lam := lam) (i := i) m
  have hm : (m : ℕ) + 1 < l := (hi m).isLt
  rcases genClass_cases Q g with ⟨r, hr, e⟩ | ⟨r, hr, e⟩ | ⟨r, hr, e⟩ | ⟨r, hr, e⟩ <;> rw [e]
  · rw [hd.idem_smul (by omega) hr]
    split_ifs
    · exact hV
    · exact W.zero_mem
  · by_cases h : r = m + 1
    · subst h
      rw [fromRight, ← BraidingBimodule.top_mul_smul, ← map_mul, ← StendhalAlgebra.upAt_mul_dotAt,
        map_mul, BraidingBimodule.top_mul_smul, dotAt_smul_bareCrossing, smul_comm]
      exact W.smul_mem _ hV
    · rw [hd.dotAt_smul_eq_zero (by omega) hr h]
      exact W.zero_mem
  · by_cases h : r = m
    · subst h
      rw [fromRight, upAt_upAt_smul_bareCrossing]
      exact W.smul_mem _ (W.smul_mem _ (hX _ hr.le))
    · rw [hd.upAt_smul_eq_zero (by omega) hr (by omega)]
      exact W.zero_mem
  · by_cases h : r = m + 1
    · subst h
      rw [fromRight, downAt_smul_upAt_smul hr (isDiagram_bareCrossing (p := m + 2) m (by omega)),
        dotAt_pow_smul_bareCrossing]
      exact W.smul_mem _ (hX _ (by omega))
    · rw [hd.downAt_smul_eq_zero (by omega) hr h]
      exact W.zero_mem

end Span

/-- The transposition of two neighbours determines them. -/
theorem crossingPerm_injective : Function.Injective (crossingPerm : Fin (l - 1) → _) := by
  intro a b h
  have h1 := congrArg (fun f : Equiv.Perm (Fin l) => (f (lo a) : ℕ)) h
  have ha : ((hi a : Fin l) : ℕ) = (lo a : Fin l) + 1 := rfl
  have hb : ((hi b : Fin l) : ℕ) = (lo b : Fin l) + 1 := rfl
  simp only [crossingPerm, Equiv.swap_apply_left] at h1
  refine Fin.ext (show ((lo a : Fin l) : ℕ) = (lo b : Fin l) from ?_)
  by_cases h2 : lo a = lo b
  · rw [h2]
  by_cases h3 : lo a = hi b
  · rw [h3, Equiv.swap_apply_right] at h1
    rw [h3] at ha
    omega
  · rw [Equiv.swap_apply_of_ne_of_ne h2 h3] at h1
    omega

/-- **Two elements generate the bimodule of the crossing** over the algebra at the bottom. -/
theorem span_pair_eq_top :
    Submodule.span (Below Q lam i m)ᵐᵒᵖ {crossingSum Q lam i m, betweenSum Q lam i m} = ⊤ := by
  let W := Submodule.span (Below Q lam i m)ᵐᵒᵖ {crossingSum Q lam i m, betweenSum Q lam i m}
  have hm : (m : ℕ) + 1 < l := (hi m).isLt
  have hc : crossingSum Q lam i m ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  have hd : betweenSum Q lam i m ∈ W := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hX : ∀ p ≤ l, bareCrossing Q lam i m p ∈ W := fun p hp => by
    rw [← op_idem_smul_crossingSum m hp]
    exact W.smul_mem _ hc
  have hU : fromLeft Q lam i m ∈ W := by
    rw [← op_idem_smul_betweenSum_left m]
    exact W.smul_mem _ hd
  have hV : fromRight Q lam i m ∈ W := by
    rw [← op_idem_smul_betweenSum_right m]
    exact W.smul_mem _ hd
  have htop : ∀ (a : TensorProductAlgebra Q lam ({i} : Multiset I)), ∀ x ∈ W, a • x ∈ W := by
    intro a
    induction a using FloerLinks.Webster.tensorProductAlgebra_induction with
    | scalar r =>
      intro x hx
      rw [FloerLinks.Webster.algebraMap_smul_braiding,
        ← FloerLinks.Webster.op_algebraMap_smul_braiding]
      exact W.smul_mem _ hx
    | gen g =>
      intro x hx
      obtain ⟨u, v, rfl⟩ := Submodule.mem_span_pair.1 hx
      rw [smul_add, smul_comm _ u, smul_comm _ v]
      refine W.add_mem (W.smul_mem _ ?_) (W.smul_mem _ ?_)
      · rw [crossingSum, Finset.smul_sum]
        exact W.sum_mem fun p hp => genClass_smul_bareCrossing_mem m hX hU hV g
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp))
      · rw [betweenSum, smul_add]
        exact W.add_mem (genClass_smul_fromLeft_mem m hX hU g)
          (genClass_smul_fromRight_mem m hX hV g)
    | mul a b ha hb =>
      intro x hx
      rw [BraidingBimodule.top_mul_smul]
      exact ha _ (hb x hx)
    | add a b ha hb =>
      intro x hx
      rw [add_smul]
      exact W.add_mem (ha x hx) (hb x hx)
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x ∈ crossingSpan (lam := lam) (ν := ({i} : Multiset I)) (crossingPerm m) Q :=
    crossingSpan_eq_top Q (inversions_swap_lo_hi m) ▸ Submodule.mem_top
  have hk : ∀ (r : k), ∀ x ∈ W, r • x ∈ W := fun r x hx => by
    rw [← FloerLinks.Webster.op_algebraMap_smul_braiding]
    exact W.smul_mem _ hx
  let W' : Submodule k (BraidingBimodule Q lam (crossingPerm m) ({i} : Multiset I)) :=
    { W.toAddSubmonoid with smul_mem' := fun r x hx => hk r x hx }
  refine (?_ : crossingSpan (crossingPerm m) Q ≤ W') hx
  refine iSup_le fun ⟨m', s⟩ => Submodule.map₂_le.2 fun a _ b _ => ?_
  refine htop a _ (W.smul_mem _ ?_)
  by_cases h : m' = m
  · subst h
    have := hX s.pos s.pos_le
    rwa [bareCrossing, ← s.eq_onePos] at this
  · have h' : ¬ (IsStack [redCross m' s] s s ∧ IsReducedFor (crossingPerm m) [redCross m' s]) := by
      rintro ⟨-, h1, -⟩
      refine h (crossingPerm_injective (Eq.trans ?_ (Equiv.swap_inv _ _)))
      simpa [redPerm, Piece.redPerm, redCross] using h1
    have : stackClass (crossingPerm m) Q (s, [redCross m' s], s) = 0 := by
      rw [stackClass, toSpan_of_not h', map_zero, map_zero]
    exact this ▸ W.zero_mem

end FurtherTheory.Webster

end
