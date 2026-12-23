import Canon.Lemmas.RibbonTangleFunctor.Crossing
import Canon.Lemmas.RibbonTangleFunctor.StraightBands

/-!
# Crossings of ribbons are read as crossings

The ribbon tangle of two standard strips that exchange their places is read as the crossing of two
letters, of the same sign.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.isReadAs_crossing`: the statement.
-/

open Set Topology CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB RibbonTangle
open scoped ContDiff unitInterval

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

open ComparisonTheorems.RibbonTangleFunctor RibbonTangle

universe v u

/-- The depth in the cube decreases with the second coordinate of the slab. -/
theorem slabDepth_antitone : Antitone slabDepth := fun y y' h => by
  have h1 := Real.arctan_mono (mul_le_mul_of_nonneg_left h Real.pi_pos.le)
  have h2 := div_le_div_of_nonneg_right h1 Real.pi_pos.le
  unfold slabDepth
  linarith

variable {V : Type u}

/-- The places of a row of two letters. -/
theorem places_pair (a b : V × Bool) :
    places ((FreeMonoidalCategory.of a).tensor (FreeMonoidalCategory.of b)) =
      [Block.lHalf, Block.rHalf] := by
  simp [places]

/-- A chart for a row of two letters sends the ends of the edges to the heights `1 / 4` and `3 / 4`.
-/
theorem chart_pair {x y : V × Bool} {a b : V × Bool} {top : Bool} {u : ℝ × ℝ → ℝ}
    (h : IsLevelChart [x, y]
      (boundary ((FreeMonoidalCategory.of a).tensor (FreeMonoidalCategory.of b))) top u)
    (hu : StrictMono fun x => u (x, level top)) :
    u (edgeEnd 0 x.2, level top) = 1 / 4 ∧ u (edgeEnd 1 y.2, level top) = 3 / 4 := by
  have h1 := (eq_word_of_isLevelChart h hu).2
  have h2 := h1 0 (by simp) (by simp [places])
  have h3 := h1 1 (by simp) (by simp [places])
  simp only [places_pair, List.getElem_cons_zero, List.getElem_cons_succ] at h2 h3
  rw [h2, h3]
  constructor <;> norm_num [Block.lHalf, Block.rHalf, Block.app_rect]

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] {K : RibbonTangle V}

/-- **Crossings.** The standard crossing of two ribbons is read as the crossing of two letters. -/
theorem isReadAs_crossing (ε : Bool) {x y : V × Bool} (hs : K.source = [x, y])
    (ht : K.target = [y, x]) (hK : K.annuli = 0) (e : Fin 2 ≃ Fin K.bands)
    (h : ∀ i (p : I × I), K.toFun (.inl (e i, p)) = stdCrossPoint ε i (![x.2, y.2] i) (p.1, p.2))
    {u : ℝ × ℝ → ℝ} (hu : IsChart K.source K.target
      (boundary ((FreeMonoidalCategory.of (x.1, !x.2)).tensor
        (FreeMonoidalCategory.of (y.1, !y.2))))
      (boundary ((FreeMonoidalCategory.of (y.1, !y.2)).tensor
        (FreeMonoidalCategory.of (x.1, !x.2)))) u) :
    IsReadAs K (crossingExpr ε (x.1, !x.2) (y.1, !y.2)) := by
  have hθ : ContDiff ℝ ∞ stdCrossAngle :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  let X : Fin 2 → ℝ → ℝ := fun i z =>
    1 / 2 + (if i = 0 then -1 else 1) * Real.cos (stdCrossAngle z) / 2
  let Y : Fin 2 → ℝ → ℝ := fun i z =>
    (if decide (i = 0) = ε then -1 else 1) * Real.sin (stdCrossAngle z) / 2
  replace h : ∀ i (p : I × I),
      K.toFun (.inl (e i, p)) = flatStrip (X i) (Y i) (![x.2, y.2] i) (p.1, p.2) := fun i p => by
    refine (h i p).trans ?_
    first
    | rfl
    | simp only [stdCrossPoint, flatStrip, X, Y] <;> fin_cases i <;> cases ε <;> norm_num <;>
        (repeat' apply And.intro) <;> ring_nf <;> cases x.2 <;> cases y.2 <;>
        norm_num [outward, stdOffset] <;> ring_nf
  obtain ⟨D, W, hD, hDW, hc, hW⟩ := exists_picture_of_flatStrips hu hK e (x := X) (y := Y)
    (fun i => contDiff_const.add ((contDiff_const.mul (Real.contDiff_cos.comp hθ)).div_const _))
    (fun i => (contDiff_const.mul (Real.contDiff_sin.comp hθ)).div_const _) h
  obtain ⟨D', hD'⟩ : IsDrawn (crossingExpr ε (x.1, !x.2) (y.1, !y.2)) := by
    cases ε
    · exact isDrawn_crossingInv _ _
    · exact isDrawn_crossing _ _
  have hlow : ∀ w ≤ (1 / 3 : ℝ), (X 0 w = 0 ∧ X 1 w = 1) ∧ ∀ i, Y i w = 0 := fun w hw => by
    simp only [X, Y, stdCrossAngle,
      Real.smoothTransition.zero_of_nonpos (show 3 * w - 1 ≤ 0 by linarith)]
    norm_num
  have hhigh : ∀ w, (2 / 3 : ℝ) ≤ w → (X 0 w = 1 ∧ X 1 w = 0) ∧ ∀ i, Y i w = 0 := fun w hw => by
    simp only [X, Y, stdCrossAngle,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * w - 1 by linarith)]
    norm_num
  have h0 := hlow 0 (by norm_num)
  have h1 := hhigh 1 (by norm_num)
  have hbot := chart_pair (hs ▸ hu.bottom) (hu.strictMono _)
  have htop := chart_pair (ht ▸ hu.top) (hu.strictMono _)
  have hlab : K.label (.inl (e 0)) = x.1 ∧ K.label (.inl (e 1)) = y.1 := by
    obtain ⟨hk, h2⟩ := getElem_of_flatStrip (x := X 0) (y := Y 0) (h 0) (top := false) (k := 0)
      (h0.1.1.trans Nat.cast_zero.symm) (h0.2 0)
    obtain ⟨hk', h3⟩ := getElem_of_flatStrip (x := X 1) (y := Y 1) (h 1) (top := false) (k := 1)
      (h0.1.2.trans Nat.cast_one.symm) (h0.2 1)
    exact ⟨(congrArg Prod.fst (h2.symm.trans (List.getElem_of_eq hs hk))),
      (congrArg Prod.fst (h3.symm.trans (List.getElem_of_eq hs hk')))⟩
  have hp0 : ((projIcc (0 : ℝ) 1 zero_le_one 0 : Icc (0 : ℝ) 1) : ℝ) = 0 := by simp
  have hp1 : ((projIcc (0 : ℝ) 1 zero_le_one 1 : Icc (0 : ℝ) 1) : ℝ) = 1 := by simp
  refine ⟨D, D', hD, hD', isDeformableTo_crossing ε _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hDW hD'⟩
  · funext i
    rw [(hc i).1]
    fin_cases i
    exacts [hlab.1, hlab.2]
  · funext i
    rw [(hc i).2]
    fin_cases i <;> rfl
  · intro i
    obtain ⟨h2, h3⟩ := hW i 0 0 hp0.symm
    rw [h2, h3, h0.2, slabDepth_zero]
    refine ⟨Prod.ext rfl ?_, by simp⟩
    fin_cases i
    · show u (X 0 0 - outward x.2 / 4, 0) = _
      rw [h0.1.1, show ((0 : ℝ) - outward x.2 / 4, (0 : ℝ)) = (edgeEnd 0 x.2, level false) by
        simp [edgeEnd, level], hbot.1]
      norm_num
    · show u (X 1 0 - outward y.2 / 4, 0) = _
      rw [h0.1.2, show ((1 : ℝ) - outward y.2 / 4, (0 : ℝ)) = (edgeEnd 1 y.2, level false) by
        simp [edgeEnd, level], hbot.2]
      norm_num
  · intro i
    obtain ⟨h2, h3⟩ := hW i 1 1 hp1.symm
    rw [h2, h3, h1.2, slabDepth_zero]
    refine ⟨Prod.ext rfl ?_, by simp⟩
    fin_cases i
    · show u (X 0 1 - outward x.2 / 4, 1) = _
      rw [h1.1.1, show ((1 : ℝ) - outward x.2 / 4, (1 : ℝ)) = (edgeEnd 1 x.2, level true) by
        simp [edgeEnd, level], htop.2]
      norm_num
    · show u (X 1 1 - outward y.2 / 4, 1) = _
      rw [h1.1.2, show ((0 : ℝ) - outward y.2 / 4, (1 : ℝ)) = (edgeEnd 0 y.2, level true) by
        simp [edgeEnd, level], htop.1]
      norm_num
  · intro i t
    rw [(hW i t _ rfl).2]
    positivity
  · intro t
    rw [(hW 0 t _ rfl).1, (hW 1 t _ rfl).1]
    set w : ℝ := (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
    have h2 : 0 ≤ Real.sin (stdCrossAngle w) := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg (3 * w - 1))) (by
        unfold stdCrossAngle
        nlinarith [Real.pi_pos, Real.smoothTransition.le_one (3 * w - 1)])
    cases ε
    · have h3 := slabDepth_antitone (show Y 1 w ≤ Y 0 w by
        simp only [Y]
        norm_num
        linarith)
      simp only [outward]
      norm_num
      linarith
    · have h3 := slabDepth_antitone (show Y 0 w ≤ Y 1 w by
        simp only [Y]
        norm_num
        linarith)
      simp only [outward]
      norm_num
      linarith
  · intro t h2
    rw [(hW 0 t _ rfl).1, (hW 1 t _ rfl).1]
    have h3 := hlow (projIcc (0 : ℝ) 1 zero_le_one t) (by
      rw [coe_projIcc]
      exact max_le (by norm_num) ((min_le_right _ _).trans (h2.trans (by norm_num))))
    rw [h3.1.1, h3.1.2]
    exact hu.strictMono _ (by simpa [edgeEnd] using edgeEnd_lt zero_lt_one x.2 y.2)
  · intro t h2
    rw [(hW 0 t _ rfl).1, (hW 1 t _ rfl).1]
    have h3 := hhigh (projIcc (0 : ℝ) 1 zero_le_one t) (by
      rw [coe_projIcc]
      exact le_max_of_le_right (le_min (by norm_num) (le_trans (by norm_num) h2)))
    rw [h3.1.1, h3.1.2]
    exact hu.strictMono _ (by simpa [edgeEnd] using edgeEnd_lt zero_lt_one y.2 x.2)

end ComparisonTheorems.RibbonTangleFunctor

end
