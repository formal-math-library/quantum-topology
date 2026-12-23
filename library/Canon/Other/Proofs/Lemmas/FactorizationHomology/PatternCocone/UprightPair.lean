import Canon.Other.Proofs.Lemmas.Combinatorics.KeyList
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternDevelop
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternPointFamily
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.KeySplit
import Mathlib.Topology.Path

/-!
# The upright pair

The first point of a family is doubled by the point a little above it in position. In every
lexicographic order the two are neighbours, the first one earlier, and the developed chord from the
first to the second points up.

## Main definitions

* `Canon.GluingPattern.liftPoint`: the point above a point in position.
* `Canon.GluingPattern.upright`: the family with the upright pair.

## Main results

* `Canon.keyList_lexKey_doubled`: a doubled place is a block of two neighbours.
* `Canon.GluingPattern.keyList_upright`: the order of the upright family is that of the family
  with the first point split.
* `Canon.GluingPattern.im_develop_liftPoint_pos`: the chord of the pair points up.
-/

open Set Topology Filter Complex
open scoped Real

noncomputable section

namespace Canon

/-- Doubling the first of different places by a place just above it splits it into two neighbours
in the lexicographic order. -/
theorem keyList_lexKey_doubled {r : ℕ} {z : Fin (r + 1) → ℂ} {z' : Fin (r + 2) → ℂ} {ε : ℝ}
    (hε : 0 < ε)
    (hz : Function.Injective z) (h₀ : z' 0 = z 0) (h₁ : z' 1 = z 0 + (ε : ℂ) * I)
    (hs : ∀ i : Fin r, z' i.succ.succ = z i.succ)
    (gap : ∀ i, (z i).re = (z 0).re → (z 0).im < (z i).im → ε < (z i).im - (z 0).im) :
    keyList (lexKey ∘ z') = (keyList (lexKey ∘ z)).flatMap (DiscTuple.mergeBlocks r) := by
  have hne : ∀ i, z i ≠ z 0 + (ε : ℂ) * I := fun i e => by
    have := gap i (by simp [e]) (by simp [e, hε])
    simp [e] at this
  have hz' : Function.Injective z' := by
    intro j j' e
    revert e
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j <;>
      refine Fin.cases ?_ (Fin.cases ?_ fun i' => ?_) j' <;>
      simp only [h₀, h₁, hs, show Fin.succ (0 : Fin (r + 1)) = 1 from rfl] <;> intro e
    all_goals first
      | trivial
      | exact absurd e (hne _)
      | exact absurd e.symm (hne _)
      | exact absurd (hz e) (Fin.succ_ne_zero _)
      | exact absurd (hz e).symm (Fin.succ_ne_zero _)
      | exact congrArg Fin.succ (congrArg Fin.succ (Fin.succ_injective _ (hz e)))
  refine keyList_split (lexKey_injective.comp hz) (lexKey_injective.comp hz') ?_
    (fun i j h => ?_) (fun i h => ?_) (fun i h => ?_) <;>
    simp only [Function.comp_apply, h₀, h₁, hs, lexKey_lt_lexKey] at *
  · simp [hε]
  · exact h
  · refine ⟨h, ?_⟩
    rcases h with h | ⟨e₁, e₂⟩
    exacts [.inl (by simpa using h), .inr ⟨by simpa using e₁, by simp; linarith⟩]
  · refine ⟨h, ?_⟩
    rcases h with h | ⟨e₁, e₂⟩
    exacts [.inl (by simpa using h),
      .inr ⟨by simpa using e₁, by simp; linarith [gap i.succ e₁.symm e₂]⟩]

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- The point above a point in position. -/
def liftPoint (x : P.Surface) (ε : ℝ) : P.Surface :=
  P.unfold (P.position x + (ε : ℂ) * I)

theorem position_liftPoint (x : P.Surface) {ε : ℝ} (hε : 0 ≤ ε) :
    P.position (P.liftPoint x ε) = P.position x + (ε : ℂ) * I :=
  P.position_unfold (P.add_mul_I_mem_range_position x hε)

@[simp]
theorem liftPoint_zero (x : P.Surface) : P.liftPoint x 0 = x := by
  simp [liftPoint]

/-- The point above moves continuously with the position and the height. -/
theorem continuous_liftPoint {Z : Type*} [TopologicalSpace Z] {f : Z → P.Surface} {g : Z → ℝ}
    (hp : Continuous fun z => P.position (f z)) (hg : Continuous g) (h0 : ∀ z, 0 ≤ g z) :
    Continuous fun z => P.liftPoint (f z) (g z) :=
  P.continuousOn_unfold.comp_continuous
    (hp.add ((continuous_ofReal.comp hg).mul continuous_const))
    fun z => P.add_mul_I_mem_range_position (f z) (h0 z)

/-- The length of an upright pair at the first point: every point straight above is further. -/
def IsUprightLength (c : P.PointFamily (r + 1)) (ε : ℝ) : Prop :=
  (0 < ε ∧ ε < 1) ∧ ∀ i, (P.position (c.point i)).re = (P.position (c.point 0)).re →
    (P.position (c.point 0)).im < (P.position (c.point i)).im →
      ε < (P.position (c.point i)).im - (P.position (c.point 0)).im

theorem liftPoint_ne {c : P.PointFamily (r + 1)} {ε : ℝ} (h : P.IsUprightLength c ε)
    (i : Fin (r + 1)) : P.liftPoint (c.point 0) ε ≠ c.point i := fun e => by
  have e' := congrArg P.position e
  rw [P.position_liftPoint _ h.1.1.le] at e'
  have hr : (P.position (c.point i)).re = (P.position (c.point 0)).re := by simp [← e']
  have := h.2 i hr (by simp [← e', h.1.1])
  simp [← e'] at this

/-- The points of the upright family. -/
def uprightPoint (c : P.PointFamily (r + 1)) (ε : ℝ) : Fin (r + 2) → P.Surface × ℂ :=
  Fin.cons (c.1 0) (Fin.cons (P.liftPoint (c.point 0) ε, c.framing 0) fun i => c.1 i.succ)

/-- The family with the upright pair. -/
def upright (c : P.PointFamily (r + 1)) (ε : ℝ) (h : P.IsUprightLength c ε) :
    P.PointFamily (r + 2) :=
  ⟨P.uprightPoint c ε, fun j j' e => by
    have h' : P.liftPoint (c.1 0).1 ε ≠ (c.1 0).1 ∧ ∀ i, P.liftPoint (c.1 0).1 ε ≠ (c.1 i).1 :=
      ⟨P.liftPoint_ne h 0, P.liftPoint_ne h⟩
    revert e
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j <;>
      refine Fin.cases ?_ (Fin.cases ?_ fun i' => ?_) j' <;>
      simp only [uprightPoint, Fin.cons_zero, Fin.cons_succ] <;> intro e
    all_goals first
      | trivial
      | exact absurd e (h'.2 _)
      | exact absurd e.symm (h'.2 _)
      | exact absurd (c.2.1 e) (Fin.succ_ne_zero _)
      | exact absurd (c.2.1 e).symm (Fin.succ_ne_zero _)
      | exact congrArg Fin.succ (congrArg Fin.succ (Fin.succ_injective _ (c.2.1 e))),
    fun j => by
      refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j <;>
        simp only [uprightPoint, Fin.cons_zero, Fin.cons_succ]
      exacts [c.2.2 0, c.2.2 0, c.2.2 i.succ]⟩

/-- The upright family moves continuously while the position of the first point does. -/
theorem continuous_upright {Z : Type*} [TopologicalSpace Z] {f : Z → P.PointFamily (r + 1)}
    {g : Z → ℝ} (hf : Continuous f) (hp : Continuous fun z => P.position ((f z).point 0))
    (hg : Continuous g) (h : ∀ z, P.IsUprightLength (f z) (g z)) :
    Continuous fun z => P.upright (f z) (g z) (h z) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j <;>
    simp only [uprightPoint, Fin.cons_zero, Fin.cons_succ]
  · exact (continuous_apply 0).comp (continuous_subtype_val.comp hf)
  · exact (P.continuous_liftPoint hp hg fun z => (h z).1.1.le).prodMk
      ((PointFamily.continuous_framing 0).comp hf)
  · exact (continuous_apply i.succ).comp (continuous_subtype_val.comp hf)

/-- The upright families along a path on which the position of the first point moves
continuously. -/
def uprightPath {c c' : P.PointFamily (r + 1)} {ε ε' : ℝ} (q : Path c c')
    (hp : Continuous fun t => P.position ((q t).point 0)) (g : Path ε ε')
    (hg : ∀ t, P.IsUprightLength (q t) (g t)) (h : P.IsUprightLength c ε)
    (h' : P.IsUprightLength c' ε') : Path (P.upright c ε h) (P.upright c' ε' h') where
  toFun t := P.upright (q t) (g t) (hg t)
  continuous_toFun := P.continuous_upright q.continuous hp g.continuous hg
  source' := by simp
  target' := by simp

/-- The order of the upright family: the first point split into two neighbours. -/
theorem keyList_upright (c : P.PointFamily (r + 1)) {ε : ℝ} (h : P.IsUprightLength c ε) :
    keyList (P.key (P.upright c ε h)) = (keyList (P.key c)).flatMap (DiscTuple.mergeBlocks r) :=
  keyList_lexKey_doubled (z := fun i => P.position (c.point i))
    (z' := fun j => P.position ((P.upright c ε h).point j)) h.1.1
    (P.injective_position.comp c.2.1) rfl (P.position_liftPoint _ h.1.1.le) (fun _ => rfl) h.2

/-- The chord from a point to the one above it points up in the developed coordinate. -/
theorem im_develop_liftPoint_pos (x : P.Surface) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    0 < (P.develop (P.liftPoint x ε) - P.develop x).im := by
  have hlift : ∀ {y : P.Surface}, P.position y = P.position x + (ε : ℂ) * I →
      P.liftPoint x ε = y := fun e => P.injective_position
          ((P.position_liftPoint x hε.le).trans e.symm)
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · have hz := add_mul_I_mem_gluingDisc z.2 hε.le
    rw [hlift (y := P.discMap ⟨_, hz⟩) rfl]
    simp [hε]
  · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := w.2
    have hR := P.bendRadius_pos i
    have hA : 0 < P.bendRadius i + (w : ℂ).re := by linarith
    have hπ := Real.pi_pos
    rcases le_or_gt (w : ℂ).im 0 with hy | hy
    · rcases lt_or_ge (w : ℂ).im (-1) with hd | hd
      · have hz := P.lowerEnd_mem i w.2 hd
        have hz' := add_mul_I_mem_gluingDisc hz hε.le
        rw [hlift (y := P.discMap ⟨_, hz'⟩) (by
            rw [position_bandMap, P.bandPosition_of_nonpos hy]; rfl),
          P.bandMap_eq_discMap_iff (z := ⟨_, hz⟩) |>.2 (.inl ⟨hd, rfl⟩)]
        simp [hε]
      · have hw : ((w : ℂ) - (ε : ℂ) * I) ∈ handleBand :=
          ⟨⟨by simpa using h₁, by simpa using h₂⟩, by simp; linarith, by simp; linarith⟩
        rw [hlift (y := P.bandMap (i, ⟨_, hw⟩)) (by
          rw [position_bandMap, position_bandMap, P.bandPosition_of_nonpos hy,
            P.bandPosition_of_nonpos (by simp; linarith)]
          simp [lowerEnd]
          ring)]
        simp only [develop_bandMap, sub_im, bandDevelop_im, sub_re, mul_re, ofReal_re, I_re,
          mul_zero, ofReal_im, I_im, mul_one, sub_self, sub_zero, mul_im, add_zero]
        have hm : Real.sin (bendAngle ((w : ℂ).im - ε)) ≥ Real.sin (bendAngle (w : ℂ).im) ∧
            (-1 < (w : ℂ).im →
              Real.sin (bendAngle (w : ℂ).im) < Real.sin (bendAngle ((w : ℂ).im - ε))) := by
          have a₁ : bendAngle ((w : ℂ).im - ε) ≤ bendAngle (w : ℂ).im := by
            unfold bendAngle
            gcongr
            linarith
          have a₂ : π ≤ bendAngle ((w : ℂ).im - ε) := by
            unfold bendAngle
            nlinarith [le_max_left (-1 : ℝ) (min 1 ((w : ℂ).im - ε))]
          have a₃ : bendAngle (w : ℂ).im ≤ π + π / 2 := by
            rw [bendAngle, min_eq_right (by linarith), max_eq_right hd]
            nlinarith
          have hs : ∀ t, Real.sin t = - Real.sin (t - π) := fun t => by
            rw [Real.sin_sub_pi]; ring
          rw [hs (bendAngle _), hs (bendAngle (w : ℂ).im)]
          refine ⟨?_, fun hd' => ?_⟩
          · exact neg_le_neg (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
              (by linarith))
          · refine neg_lt_neg (Real.sin_lt_sin_of_lt_of_le_pi_div_two
              (by linarith) (by linarith) ?_)
            refine sub_lt_sub_right ?_ _
            unfold bendAngle
            rw [min_eq_right (by linarith), min_eq_right (by linarith), max_eq_right hd'.le]
            have : max (-1) ((w : ℂ).im - ε) < (w : ℂ).im := max_lt hd' (by linarith)
            gcongr
        rcases hd.eq_or_lt with e | e
        · have : max 0 (|(w : ℂ).im - ε| - 1) = ε := by
            rw [← e, abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
          rw [this, show max 0 (|(w : ℂ).im| - 1) = 0 by rw [← e]; norm_num]
          nlinarith [hm.1]
        · have : max 0 (|(w : ℂ).im| - 1) = 0 :=
            max_eq_left (by rw [abs_of_nonpos hy]; linarith)
          nlinarith [hm.2 e, le_max_left (0 : ℝ) (|(w : ℂ).im - ε| - 1)]
    · rcases lt_or_ge 1 (w : ℂ).im with hd | hd
      · have hz := P.upperEnd_mem i w.2 hd
        have hz' := add_mul_I_mem_gluingDisc hz hε.le
        rw [hlift (y := P.discMap ⟨_, hz'⟩) (by
            rw [position_bandMap, P.bandPosition_of_pos hy]; rfl),
          P.bandMap_eq_discMap_iff (z := ⟨_, hz⟩) |>.2 (.inr ⟨hd, rfl⟩)]
        simp [hε]
      · have hw : ((w : ℂ) + (ε : ℂ) * I) ∈ handleBand :=
          ⟨⟨by simpa using h₁, by simpa using h₂⟩, by simp; linarith, by simp; linarith⟩
        rw [hlift (y := P.bandMap (i, ⟨_, hw⟩)) (by
          rw [position_bandMap, position_bandMap, P.bandPosition_of_pos hy,
            P.bandPosition_of_pos (by simp; linarith)]
          simp [upperEnd]
          ring)]
        simp only [develop_bandMap, sub_im, bandDevelop_im, add_re, mul_re, ofReal_re, I_re,
          mul_zero, ofReal_im, I_im, mul_one, sub_self, add_im, mul_im, add_zero]
        have hm : Real.sin (bendAngle (w : ℂ).im) ≤ Real.sin (bendAngle ((w : ℂ).im + ε)) ∧
            ((w : ℂ).im < 1 →
              Real.sin (bendAngle (w : ℂ).im) < Real.sin (bendAngle ((w : ℂ).im + ε))) := by
          have a₁ : bendAngle (w : ℂ).im ≤ bendAngle ((w : ℂ).im + ε) := by
            unfold bendAngle
            gcongr
            linarith
          have a₂ : bendAngle ((w : ℂ).im + ε) ≤ 2 * π := by
            unfold bendAngle
            nlinarith [max_le (show (-1 : ℝ) ≤ 1 by
                norm_num) (min_le_left (1 : ℝ) ((w : ℂ).im + ε))]
          have a₃ : π + π / 2 ≤ bendAngle (w : ℂ).im := by
            rw [bendAngle, min_eq_right hd, max_eq_right (by linarith)]
            nlinarith
          rw [← Real.sin_sub_two_pi (bendAngle (w : ℂ).im),
            ← Real.sin_sub_two_pi (bendAngle ((w : ℂ).im + ε))]
          refine ⟨?_, fun hd' => ?_⟩
          · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
          · refine Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) ?_
            refine sub_lt_sub_right ?_ _
            unfold bendAngle
            rw [min_eq_right hd, max_eq_right (show -1 ≤ (w : ℂ).im by linarith),
              max_eq_right (le_min (by norm_num) (show (-1 : ℝ) ≤ (w : ℂ).im + ε by linarith))]
            have : (w : ℂ).im < min 1 ((w : ℂ).im + ε) := lt_min hd' (by linarith)
            gcongr
        rcases hd.eq_or_lt with e | e
        · have : max 0 (|(w : ℂ).im + ε| - 1) = ε := by
            rw [e, abs_of_pos (by linarith), max_eq_right (by linarith)]; ring
          rw [this, show max 0 (|(w : ℂ).im| - 1) = 0 by rw [e]; norm_num]
          nlinarith [hm.1]
        · have : max 0 (|(w : ℂ).im| - 1) = 0 :=
            max_eq_left (by rw [abs_of_pos hy]; linarith)
          nlinarith [hm.2 e, le_max_left (0 : ℝ) (|(w : ℂ).im + ε| - 1)]

end GluingPattern

end Canon

end
