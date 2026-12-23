import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.ClosureUnique
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Branches
import Canon.Other.Proofs.Lemmas.Knot.Isotopies
import Canon.Other.Proofs.Lemmas.Knot.Move

/-!
# The model of a closed braid for the Kontsevich integral

A closed braid word is drawn with its letters in the arc of angles within an eighth of a turn of
`0`, all points of the moving plane scaled by a small factor `ε`, and with the axis turned to be
horizontal, so that the height of the point at the angle `θ` (in turns) and the radius `r` is
`r sin (2 π θ)`. The circles then lie close to the unit circle of a vertical plane: the returning
strands on the left and the braided strands on the right.

## Main definitions

* `Canon.Kontsevich.ClosedBraid.modelSystem`: the motion, its letters in an arc round the angle `0`.
* `Canon.Kontsevich.ClosedBraid.modelPoint`: the point of a position at an angle.
* `Canon.Kontsevich.ClosedBraid.modelCurves`, `modelLink`: the circles of the model and their link.

## Main results

* `Canon.Kontsevich.ClosedBraid.isIsotopicMatching_modelLink`: the model is isotopic to the closed
  link, position by position.
* `Canon.Kontsevich.ClosedBraid.exists_word_isIsotopic_modelLink`: every link has a model.
-/

noncomputable section

open scoped ContDiff
open Real Set Function

namespace Canon.Kontsevich.ClosedBraid

open StrandSystem (base sweep)

variable {n : ℕ} (w : BraidWord n)

/-- The units of the track of a word in one turn: the letters take at most a quarter of them. -/
def period : ℝ := 4 * ((w.length : ℝ) + 1)

/-- The turn is at least four units long. -/
lemma four_le_period : 4 ≤ period w := by
  unfold period
  linarith [(w.length.cast_nonneg : (0 : ℝ) ≤ (w.length : ℝ))]

/-- The track fits into a quarter of a turn. -/
lemma track_len_le : (BraidWord.track w).len ≤ period w / 4 := by
  show (w.length : ℝ) ≤ _
  unfold period
  linarith

/-- The closed word with its letters in the arc of angles within an eighth of a turn of `0`. -/
def modelSystem : StrandSystem n :=
  ((BraidWord.track w).close (period w)
    ((track_len_le w).trans (by linarith [four_le_period w]))
    (by linarith [four_le_period w])).shift (1 / 8)

/-- The permutation of the model is that of the track. -/
lemma perm_modelSystem : (modelSystem w).perm = (BraidWord.track w).perm := rfl

/-- Round the angle `0` the positions are those of the track. -/
lemma modelSystem_point {θ : ℝ} (hθ : θ ∈ Ico (-7 / 8 : ℝ) (7 / 8)) (p : Fin n) :
    (modelSystem w).point p θ = (BraidWord.track w).point p (period w * (θ + 1 / 8)) := by
  show StrandSystem.repeatPoint (BraidWord.track w).perm
    (fun q t => (BraidWord.track w).point q (t * period w)) p (θ + 1 / 8) = _
  have hT := four_le_period w
  rcases lt_or_ge (θ + 1 / 8) 0 with h | h
  · have hfl : ⌊θ + 1 / 8⌋ = -1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith [hθ.1], by push_cast; linarith⟩
    have hle : (BraidWord.track w).len ≤ (θ + 1 / 8 - ((-1 : ℤ) : ℝ)) * period w :=
      (track_len_le w).trans (by push_cast; nlinarith [hθ.1])
    simp only [StrandSystem.repeatPoint, Int.fract, hfl]
    rw [(BraidWord.track w).after _ _ hle, (BraidWord.track w).before _ _
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) h.le), zpow_neg_one,
      ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  · have hfl : ⌊θ + 1 / 8⌋ = 0 :=
      Int.floor_eq_iff.2 ⟨by simpa using h, by push_cast; linarith [hθ.2]⟩
    simp only [StrandSystem.repeatPoint, Int.fract, hfl, zpow_zero, Equiv.Perm.one_apply,
      Int.cast_zero, sub_zero, mul_comm]

/-- Before the arc every position is at rest. -/
lemma modelSystem_point_of_le {θ : ℝ} (h₀ : -7 / 8 ≤ θ) (h₁ : θ ≤ -1 / 8) (p : Fin n) :
    (modelSystem w).point p θ = base p := by
  rw [modelSystem_point w ⟨h₀, h₁.trans_lt (by norm_num)⟩]
  exact (BraidWord.track w).before _ _
    (mul_nonpos_of_nonneg_of_nonpos (by linarith [four_le_period w]) (by linarith))

/-- After the arc every position is at rest at its image. -/
lemma modelSystem_point_of_ge {θ : ℝ} (h₀ : 1 / 8 ≤ θ) (h₁ : θ < 7 / 8) (p : Fin n) :
    (modelSystem w).point p θ = base ((BraidWord.track w).perm p) := by
  rw [modelSystem_point w ⟨by linarith, h₁⟩]
  exact (BraidWord.track w).after _ _
    ((track_len_le w).trans (by nlinarith [four_le_period w]))

/-- The point at the angle `θ`, in turns, of a position of the scaled motion, the axis turned to
be the second one. -/
def modelPoint (ε : ℝ) (p : Fin n) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  rotateFirstAxis (π / 2) (sweep θ (ε • (modelSystem w).point p θ))

/-- The height of a point of the model. -/
lemma height_modelPoint (ε : ℝ) (p : Fin n) (θ : ℝ) : height (modelPoint w ε p θ) =
    exp (-(ε * ((modelSystem w).point p θ).1)) * sin (2 * π * θ) := by
  simp [height, modelPoint, rotateFirstAxis, sweep]

/-- The horizontal position of a point of the model. -/
lemma horizontal_modelPoint (ε : ℝ) (p : Fin n) (θ : ℝ) : horizontal (modelPoint w ε p θ) =
    ⟨exp (-(ε * ((modelSystem w).point p θ).1)) * cos (2 * π * θ),
      -(ε * ((modelSystem w).point p θ).2)⟩ := by
  simp [horizontal, modelPoint, rotateFirstAxis, sweep]

/-- Whole turns later a position runs on as its image. -/
lemma modelPoint_add_intCast (ε : ℝ) (p : Fin n) (θ : ℝ) (j : ℤ) :
    modelPoint w ε p (θ + j) = modelPoint w ε (((BraidWord.track w).perm ^ j) p) θ := by
  rw [modelPoint, modelPoint, (modelSystem w).point_add_intCast, perm_modelSystem,
    StrandSystem.sweep_add_int]

/-- The radius of the circle of a position, `0` outermost. -/
def radius (ε : ℝ) (q : Fin n) : ℝ := exp (-(ε * ((q : ℝ) + 1)))

/-- A radius is positive. -/
lemma radius_pos (ε : ℝ) (q : Fin n) : 0 < radius ε q := exp_pos _

/-- Outside the arc the points lie on circles in the vertical plane. -/
lemma modelPoint_of_point_eq_base {ε θ : ℝ} {p q : Fin n}
    (h : (modelSystem w).point p θ = base q) :
    height (modelPoint w ε p θ) = radius ε q * sin (2 * π * θ) ∧
      horizontal (modelPoint w ε p θ) = ((radius ε q * cos (2 * π * θ) : ℝ) : ℂ) := by
  rw [height_modelPoint, horizontal_modelPoint, h]
  exact ⟨rfl, Complex.ext rfl (by simp only [base, mul_zero, neg_zero, Complex.ofReal_im])⟩

/-- The circles of the model. -/
abbrev Circle : Type := (modelSystem w).Component

/-- The number of circles. -/
def numCircles : ℕ := Nat.card (Circle w)

/-- The position in which a circle starts at the bottom. -/
def startPos (c : Fin (numCircles w)) : Fin n := ((modelSystem w).componentEquiv.symm c).out

/-- The number of braided strands of a circle. -/
def turns (c : Fin (numCircles w)) : ℕ := minimalPeriod (BraidWord.track w).perm (startPos w c)

/-- Every circle has a braided strand. -/
lemma turns_pos (c : Fin (numCircles w)) : 0 < turns w c :=
  (modelSystem w).turnCount_pos ((modelSystem w).componentEquiv.symm c)

/-- The circles, each starting at a lowest point. -/
def modelCurves (ε : ℝ) (c : Fin (numCircles w)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  modelPoint w ε (startPos w c) (turns w c * t - 1 / 4)

/-- In the `j`-th turn of a circle runs the position `π ^ j` of its start. -/
lemma modelCurves_eq (ε : ℝ) (c : Fin (numCircles w)) (j : ℕ) (t : ℝ) :
    modelCurves w ε c t = modelPoint w ε (((BraidWord.track w).perm ^ j) (startPos w c))
      (turns w c * t - 1 / 4 - j) := by
  rw [modelCurves, ← zpow_natCast, ← modelPoint_add_intCast, Int.cast_natCast, sub_add_cancel]

variable {ε : ℝ}

/-- The motion scaled by a factor other than zero. -/
def scaledSystem (hε : ε ≠ 0) : StrandSystem n where
  perm := (modelSystem w).perm
  point p t := ε • (modelSystem w).point p t
  contDiff p := ((modelSystem w).contDiff p).const_smul ε
  point_add_one p t := congrArg (ε • ·) ((modelSystem w).point_add_one p t)
  injective t := (smul_right_injective (ℝ × ℝ) hε).comp ((modelSystem w).injective t)

/-- The rotation that makes the axis horizontal. -/
def axisRotation : AmbientIsotopy :=
  AmbientIsotopy.twist 0 (fun _ => π / 2) contDiff_const

/-- The circles are those of the scaled motion, rotated and started at a lowest point. -/
lemma modelCurves_eq_move (hε : ε ≠ 0) (c : Fin (numCircles w)) :
    modelCurves w ε c = fun t => ((scaledSystem w hε).toLink.move axisRotation).curve c
      (t - 1 / (4 * turns w c)) := by
  funext t
  have hm : (turns w c : ℝ) ≠ 0 := by exact_mod_cast (turns_pos w c).ne'
  have key : ∀ s : ℝ, ((scaledSystem w hε).toLink.move axisRotation).curve c s =
      modelPoint w ε (startPos w c) (turns w c * s) := fun s => by
    show twistMap 0 (fun _ => π / 2) 1
      (sweep (turns w c * s) (ε • (modelSystem w).point (startPos w c) (turns w c * s))) = _
    simp [twistMap, modelPoint]
  rw [key, modelCurves]
  congr 1
  field_simp

/-- The link of the model. -/
def modelLink (hε : ε ≠ 0) : Link where
  numComponents := numCircles w
  curve := modelCurves w ε
  smooth c := modelCurves_eq_move w hε c ▸
    (((scaledSystem w hε).toLink.move axisRotation).smooth c).comp
      (contDiff_id.sub contDiff_const)
  periodic c t := by
    simp only [modelCurves_eq_move w hε, show t + 1 - 1 / (4 * (turns w c : ℝ)) =
      t - 1 / (4 * turns w c) + 1 by ring]
    exact ((scaledSystem w hε).toLink.move axisRotation).periodic c _
  deriv_ne_zero c t := by
    rw [modelCurves_eq_move w hε, deriv_comp_sub_const]
    exact ((scaledSystem w hε).toLink.move axisRotation).deriv_ne_zero c _
  eq_imp c d s t h := by
    simp only [modelCurves_eq_move w hε] at h
    obtain ⟨rfl, k, hk⟩ := ((scaledSystem w hε).toLink.move axisRotation).eq_imp _ _ _ _ h
    exact ⟨rfl, k, by linarith⟩

/-- The model is isotopic to the closed link of the word, the circle through each position going
to the circle through it. -/
theorem isIsotopicMatching_modelLink (hε : 0 < ε) :
    w.closedLink.IsIsotopicMatching (modelLink w hε.ne') w.componentAt
      fun p => (modelSystem w).componentOf p := by
  refine ((BraidWord.track w).isIsotopicMatching_close (L' := period w) w.length_le_succ
    w.succ_length_pos ((track_len_le w).trans (by linarith [four_le_period w]))
    (by linarith [four_le_period w])).trans ?_
  refine (StrandSystem.isIsotopicMatching_shift _ (1 / 8)).trans ?_
  refine (StrandSystem.isIsotopicMatching_of_family (P := modelSystem w)
    (Q := scaledSystem w hε.ne')
    (H := fun u p t => ((1 - u) + u * ε) • (modelSystem w).point p t) (fun p => ?_)
    (fun u _ p t => ?_) (fun u hu t => ?_) (fun p t => by simp) (fun p t => ?_) rfl).trans ?_
  · exact ((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_const)).smul
      (((modelSystem w).contDiff p).comp contDiff_snd)
  · exact congrArg _ ((modelSystem w).point_add_one p t)
  · have h : 0 < (1 - u) + u * ε := by
      rcases hu.2.lt_or_eq with h | h
      · nlinarith [hu.1]
      · subst h; linarith
    exact (smul_right_injective (ℝ × ℝ) h.ne').comp ((modelSystem w).injective t)
  · simp [scaledSystem]
  refine ⟨Equiv.refl _, axisRotation, fun c => shiftReparam (1 / (4 * turns w c)), fun c t => ?_,
    fun _ => rfl⟩
  show ((scaledSystem w hε.ne').toLink.move axisRotation).curve c t =
    modelCurves w ε c (t + 1 / (4 * turns w c))
  rw [show modelCurves w ε c = _ from modelCurves_eq_move w hε.ne' c]
  exact congrArg _ (add_sub_cancel_right _ _).symm

/-- The model is isotopic to the closed link of the word. -/
theorem isIsotopic_modelLink (hε : 0 < ε) : w.closedLink.IsIsotopic (modelLink w hε.ne') :=
  (isIsotopicMatching_modelLink w hε).isIsotopic

/-- Every link has isotopic models of every small size. -/
theorem exists_word_isIsotopic_modelLink (L : Link) : ∃ (n : ℕ) (w : BraidWord n),
    ∀ (ε : ℝ) (hε : 0 < ε), L.IsIsotopic (modelLink w hε.ne') := by
  obtain ⟨M, hLM, hb, hg⟩ := L.exists_isIsotopic_isBraided_isGeneric
  obtain ⟨n, w, -, hw⟩ := hb.exists_isIsotopic_closedLink hg
  exact ⟨n, w, fun ε hε => hLM.trans (hw.trans (isIsotopic_modelLink w hε))⟩

end Canon.Kontsevich.ClosedBraid
