import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.BraidValue
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.ModelMesh

/-!
# The arcs of the model of a closed braid

Between its cups and caps the model has one rising arc for each braided strand, labelled by its
position at the bottom, and one falling arc for each returning strand. Away from the levels of
the letters the strands are on real positions in the order of nested cups.

## Main definitions

* `Canon.Kontsevich.ClosedBraid.strandArc`: the arcs of the strands of the closure.

## Main results

* `Canon.Kontsevich.ClosedBraid.IsSmall.exists_angle_rightArc`: the positions of braided strands.
* `Canon.Kontsevich.ClosedBraid.IsSmall.position_leftArc`, `position_rightArc_of_le`,
  `position_rightArc_of_ge`: the real positions.
* `Canon.Kontsevich.ClosedBraid.isGluing_closureGluing`: the circles run through every strand once.
-/

noncomputable section

open Real Set Function

namespace Canon.Kontsevich.ClosedBraid

open FiniteType.CupTree (leftStrand rightStrand)

variable {n : ℕ} (w : BraidWord n)

/-- Each position is met once in one run through the circles. -/
lemma bijective_orbit : Bijective fun a : Σ c, Fin (turns w c) =>
    ((BraidWord.track w).perm ^ (a.2 : ℕ)) (startPos w a.1) := by
  set σ := (BraidWord.track w).perm
  refine ⟨?_, fun p => ?_⟩
  · rintro ⟨c, i⟩ ⟨d, j⟩ h
    simp only at h
    obtain rfl : c = d := by
      refine (modelSystem w).componentEquiv.symm.injective ?_
      rw [← Quotient.out_eq ((modelSystem w).componentEquiv.symm c),
        ← Quotient.out_eq ((modelSystem w).componentEquiv.symm d)]
      refine Quotient.sound ?_
      show σ.SameCycle (startPos w c) (startPos w d)
      exact Equiv.Perm.sameCycle_pow_left.1 (h ▸ Equiv.Perm.sameCycle_pow_right.2 (.refl σ _)).symm
        |>.symm
    rw [← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow] at h
    exact congrArg _ (Fin.ext (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt h))
  · set c := (modelSystem w).componentEquiv (Quotient.mk _ p) with hc
    have hs : σ.SameCycle (startPos w c) p := Quotient.exact
      (s := Equiv.Perm.SameCycle.setoid (modelSystem w).perm) (by
        show Quotient.mk _ ((modelSystem w).componentEquiv.symm c).out = _
        rw [Quotient.out_eq, hc, Equiv.symm_apply_apply])
    obtain ⟨i, hi⟩ := hs.exists_nat_pow_eq
    refine ⟨⟨c, ⟨i % turns w c, Nat.mod_lt _ (turns_pos w c)⟩⟩, ?_⟩
    show (σ ^ (i % minimalPeriod σ (startPos w c))) (startPos w c) = p
    rw [← Equiv.Perm.iterate_eq_pow, iterate_mod_minimalPeriod_eq,
      Equiv.Perm.iterate_eq_pow, hi]

/-- The positions as the turns of the circles. -/
def orbitEquiv : (Σ c, Fin (turns w c)) ≃ Fin n := Equiv.ofBijective _ (bijective_orbit w)

/-- The circle through a position. -/
def circleOf (p : Fin n) : Fin (numCircles w) := ((orbitEquiv w).symm p).1

/-- The turn of its circle in which a position is run through. -/
def turnOf (p : Fin n) : Fin (turns w (circleOf w p)) := ((orbitEquiv w).symm p).2

/-- The position in its turn. -/
lemma pow_turnOf (p : Fin n) :
    ((BraidWord.track w).perm ^ (turnOf w p : ℕ)) (startPos w (circleOf w p)) = p :=
  (orbitEquiv w).apply_symm_apply p

/-- The rising arc of the braided strand at a position. -/
def rightArc (p : Fin n) : (modelMesh w).Arc :=
  ⟨circleOf w p, ⟨2 * turnOf w p, show 2 * (turnOf w p : ℕ) < 2 * turns w _ by omega⟩⟩

/-- The falling arc of the returning strand at a position. -/
def leftArc (q : Fin n) : (modelMesh w).Arc :=
  ⟨circleOf w ((BraidWord.track w).perm.symm q), ⟨2 * turnOf w ((BraidWord.track w).perm.symm q) +
      1,
    show 2 * (turnOf w ((BraidWord.track w).perm.symm q) : ℕ) + 1 < 2 * turns w _ by omega⟩⟩

/-- The two kinds of strands have all arcs, each once. -/
lemma bijective_addCases : Bijective
    (Fin.addCases (motive := fun _ => (modelMesh w).Arc) (leftArc w) (rightArc w)) := by
  have key : ∀ a b : Σ c, Fin (turns w c), a.1 = b.1 → (a.2 : ℕ) = b.2 → a = b := by
    rintro ⟨c, i⟩ ⟨d, j⟩ (rfl : c = d) h
    exact congrArg _ (Fin.ext h)
  have hinj : ∀ p q : Fin n, circleOf w p = circleOf w q → (turnOf w p : ℕ) = turnOf w q → p = q :=
    fun p q h h' => (orbitEquiv w).symm.injective (key _ _ h h')
  have hfst : ∀ {a b : (modelMesh w).Arc}, a = b → a.1 = b.1 ∧ (a.2 : ℕ) = b.2 := by
    rintro a b rfl; exact ⟨rfl, rfl⟩
  refine ⟨fun a b h => ?_, fun a => ?_⟩
  · induction a using Fin.addCases <;> induction b using Fin.addCases <;>
      simp only [Fin.addCases_left, Fin.addCases_right] at h <;>
      obtain ⟨h₁, h₂⟩ := hfst h <;> simp only [leftArc, rightArc] at h₁ h₂
    · exact congrArg _ ((BraidWord.track w).perm.symm.injective (hinj _ _ h₁ (by omega)))
    · omega
    · omega
    · exact congrArg _ (hinj _ _ h₁ (by omega))
  · obtain ⟨c, k, hk⟩ := a
    have hk' : k < 2 * turns w c := hk
    set p := orbitEquiv w ⟨c, ⟨k / 2, by omega⟩⟩ with hp
    have hc : circleOf w p = c ∧ (turnOf w p : ℕ) = k / 2 := by
      have h := (orbitEquiv w).symm_apply_apply ⟨c, ⟨k / 2, by omega⟩⟩
      rw [← hp] at h
      exact ⟨congrArg Sigma.fst h, congrArg (fun a : Σ c, Fin (turns w c) => (a.2 : ℕ)) h⟩
    have hext : ∀ a : (modelMesh w).Arc, a.1 = c → (a.2 : ℕ) = k → a = ⟨c, ⟨k, hk⟩⟩ := by
      rintro ⟨d, l⟩ (rfl : d = c) h
      exact congrArg _ (Fin.ext h)
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exact ⟨rightStrand p, (Fin.addCases_right p).trans
        (hext _ hc.1 (show 2 * (turnOf w p : ℕ) = k by omega))⟩
    · refine ⟨leftStrand ((BraidWord.track w).perm p),
        (Fin.addCases_left _).trans (hext _ ?_ ?_)⟩
      · show circleOf w ((BraidWord.track w).perm.symm _) = c
        rw [Equiv.symm_apply_apply]; exact hc.1
      · show 2 * (turnOf w ((BraidWord.track w).perm.symm _) : ℕ) + 1 = k
        rw [Equiv.symm_apply_apply]; omega

/-- The arcs of the strands of the closure. -/
def strandArc : Fin (n + n) ≃ (modelMesh w).Arc := Equiv.ofBijective _ (bijective_addCases w)

/-- A returning strand runs along its falling arc. -/
lemma strandArc_leftStrand (q : Fin n) : strandArc w (leftStrand q) = leftArc w q := by
  show Fin.addCases (motive := fun _ => (modelMesh w).Arc) _ _ (Fin.castAdd n q) = _
  exact Fin.addCases_left q

/-- A braided strand runs along its rising arc. -/
lemma strandArc_rightStrand (p : Fin n) : strandArc w (rightStrand p) = rightArc w p := by
  show Fin.addCases (motive := fun _ => (modelMesh w).Arc) _ _ (Fin.natAdd n p) = _
  exact Fin.addCases_right p

/-- The circles run through every strand once. -/
theorem isGluing_closureGluing : FiniteType.Gluing.IsGluing
    (FiniteType.CupTree.closureGluing (BraidWord.track w).perm (startPos w)) := by
  intro s
  have key : ∀ c, ((FiniteType.CupTree.closureGluing (BraidWord.track w).perm (startPos w) c).map
      Prod.fst).count s = ∑ j : Fin (turns w c),
        ([leftStrand (orbitEquiv w ⟨c, j⟩), rightStrand (orbitEquiv w ⟨c, j⟩)].count s) := by
    intro c
    rw [FiniteType.CupTree.closureGluing, List.map_flatMap, List.count_flatMap]
    rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
    exact Finset.sum_range _
  rw [Finset.sum_congr rfl fun c _ => key c,
    ← Fintype.sum_sigma fun a => [leftStrand (orbitEquiv w a), rightStrand (orbitEquiv w a)].count
        s,
    (orbitEquiv w).sum_comp fun p => [leftStrand p, rightStrand p].count s]
  have hlr : ∀ p q : Fin n, leftStrand p ≠ rightStrand q := fun p q e => by
    have := congrArg Fin.val e
    simp only [leftStrand, rightStrand, Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hl : Injective (leftStrand (n := n)) := fun p q e => Fin.castAdd_injective n n e
  have hr : Injective (rightStrand (n := n)) := fun p q e => Fin.natAdd_injective n n e
  induction s using Fin.addCases with
  | left q =>
    rw [Finset.sum_eq_single q (fun p _ hp => List.count_eq_zero.2 fun e => ?_) (by simp)]
    · exact List.count_eq_one_of_mem (by simp [hlr q q]) (by simp [leftStrand])
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      exact e.elim (fun e => hp (hl e).symm) fun e => hlr q p e
  | right q =>
    rw [Finset.sum_eq_single q (fun p _ hp => List.count_eq_zero.2 fun e => ?_) (by simp)]
    · exact List.count_eq_one_of_mem (by simp [hlr q q]) (by simp [rightStrand])
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      exact e.elim (fun e => hlr p q e.symm) fun e => hp (hr e).symm

variable {w} {ε : ℝ}

/-- The point of a rising arc is that of its position at an angle in the right half. -/
lemma modelCurves_rightArc (p : Fin n) {t : ℝ}
    (ht : t ∈ Icc ((modelMesh w).start (rightArc w p)) ((modelMesh w).stop (rightArc w p))) :
    (turns w (circleOf w p) * t - 1 / 4 - (turnOf w p : ℕ) ∈ Icc (-1 / 4 : ℝ) (1 / 4)) ∧
      modelCurves w ε (rightArc w p).1 t =
        modelPoint w ε p (turns w (circleOf w p) * t - 1 / 4 - (turnOf w p : ℕ)) := by
  have hm : (0 : ℝ) < turns w (circleOf w p) := by exact_mod_cast turns_pos w _
  refine ⟨?_, (modelCurves_eq w ε (circleOf w p) (turnOf w p) t).trans (by rw [pow_turnOf])⟩
  obtain ⟨h₁, h₂⟩ := ht
  simp only [Mesh.start, Mesh.stop, modelMesh, rightArc, Fin.val_castSucc, Fin.val_succ] at h₁ h₂
  push_cast at h₁ h₂
  rw [div_le_iff₀ (by positivity)] at h₁
  rw [le_div_iff₀ (by positivity)] at h₂
  constructor <;> linarith

/-- The point of a falling arc is that of the position before it at an angle in the left half. -/
lemma modelCurves_leftArc (q : Fin n) {t : ℝ}
    (ht : t ∈ Icc ((modelMesh w).start (leftArc w q)) ((modelMesh w).stop (leftArc w q))) :
    ∃ θ ∈ Icc (1 / 4 : ℝ) (3 / 4),
      θ = turns w (leftArc w q).1 * t - 1 / 4 - (turnOf w ((BraidWord.track w).perm.symm q) : ℕ) ∧
      height (modelCurves w ε (leftArc w q).1 t) = radius ε q * sin (2 * π * θ) ∧
      horizontal (modelCurves w ε (leftArc w q).1 t) =
        ((radius ε q * cos (2 * π * θ) : ℝ) : ℂ) := by
  set p := (BraidWord.track w).perm.symm q
  have hm : (0 : ℝ) < turns w (circleOf w p) := by exact_mod_cast turns_pos w _
  set θ := turns w (circleOf w p) * t - 1 / 4 - (turnOf w p : ℕ)
  have hθ : θ ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
    obtain ⟨h₁, h₂⟩ := ht
    simp only [Mesh.start, Mesh.stop, modelMesh, leftArc, Fin.val_castSucc, Fin.val_succ] at h₁ h₂
    push_cast at h₁ h₂
    rw [div_le_iff₀ (by positivity)] at h₁
    rw [le_div_iff₀ (by positivity)] at h₂
    constructor <;> simp only [θ] <;> linarith
  have hc : modelCurves w ε (leftArc w q).1 t = modelPoint w ε p θ :=
    (modelCurves_eq w ε (circleOf w p) (turnOf w p) t).trans (by rw [pow_turnOf])
  refine ⟨θ, hθ, rfl, ?_⟩
  rw [hc]
  have hb := modelSystem_point_of_ge w (by linarith [hθ.1] : (1 : ℝ) / 8 ≤ θ)
    (by linarith [hθ.2]) p
  rw [show (BraidWord.track w).perm p = q from Equiv.apply_symm_apply _ q] at hb
  exact modelPoint_of_point_eq_base w hb

/-- A rising arc runs from the circle of its position to that of the image. -/
lemma height_ends_rightArc (p : Fin n) :
    height (modelCurves w ε (rightArc w p).1 ((modelMesh w).start (rightArc w p))) = -radius ε p ∧
    height (modelCurves w ε (rightArc w p).1 ((modelMesh w).stop (rightArc w p))) =
      radius ε ((BraidWord.track w).perm p) := by
  have hl := ((modelMesh w).start_lt_stop (rightArc w p)).le
  have hm : (turns w (circleOf w p) : ℝ) ≠ 0 := by exact_mod_cast (turns_pos w _).ne'
  constructor
  · rw [(modelCurves_rightArc p (left_mem_Icc.2 hl)).2]
    have : turns w (circleOf w p) * (modelMesh w).start (rightArc w p) - 1 / 4 -
        (turnOf w p : ℕ) = (-1 / 4 : ℝ) := by
      simp only [Mesh.start, modelMesh, rightArc, Fin.val_castSucc]
      push_cast
      field_simp
      ring
    rw [this, (modelPoint_of_point_eq_base w
      (modelSystem_point_of_le w (by norm_num) (by norm_num) p)).1,
      show 2 * π * (-1 / 4) = -(π / 2) by ring, sin_neg, sin_pi_div_two, mul_neg_one]
  · rw [(modelCurves_rightArc p (right_mem_Icc.2 hl)).2]
    have : turns w (circleOf w p) * (modelMesh w).stop (rightArc w p) - 1 / 4 -
        (turnOf w p : ℕ) = (1 / 4 : ℝ) := by
      simp only [Mesh.stop, modelMesh, rightArc, Fin.val_succ]
      push_cast
      field_simp
      ring
    rw [this, (modelPoint_of_point_eq_base w
      (modelSystem_point_of_ge w (by norm_num) (by norm_num) p)).1,
      show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two, mul_one]

/-- A falling arc runs from the highest to the lowest point of the circle of its position. -/
lemma height_ends_leftArc (q : Fin n) :
    height (modelCurves w ε (leftArc w q).1 ((modelMesh w).start (leftArc w q))) = radius ε q ∧
    height (modelCurves w ε (leftArc w q).1 ((modelMesh w).stop (leftArc w q))) =
      -radius ε q := by
  have hl := ((modelMesh w).start_lt_stop (leftArc w q)).le
  set p := (BraidWord.track w).perm.symm q with hp
  have hm : (turns w (circleOf w p) : ℝ) ≠ 0 := by exact_mod_cast (turns_pos w _).ne'
  constructor
  · obtain ⟨θ, -, hθ, hh, -⟩ := modelCurves_leftArc (ε := ε) q (left_mem_Icc.2 hl)
    have : θ = 1 / 4 := by
      rw [hθ]
      simp only [Mesh.start, modelMesh, leftArc, Fin.val_castSucc, ← hp]
      push_cast
      field_simp
      ring
    rw [hh, this, show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two, mul_one]
  · obtain ⟨θ, -, hθ, hh, -⟩ := modelCurves_leftArc (ε := ε) q (right_mem_Icc.2 hl)
    have : θ = 3 / 4 := by
      rw [hθ]
      simp only [Mesh.stop, modelMesh, leftArc, Fin.val_succ, ← hp]
      push_cast
      field_simp
      ring
    rw [hh, this, show 2 * π * (3 / 4) = π + π / 2 by ring, sin_add, sin_pi, cos_pi,
      sin_pi_div_two]
    ring

/-- A braided strand goes up. -/
lemma goesUp_rightArc (p : Fin n) : (modelMesh w).GoesUp (modelCurves w ε) (rightArc w p) := by
  rw [Mesh.GoesUp, (height_ends_rightArc p).1, (height_ends_rightArc p).2]
  linarith [radius_pos ε p, radius_pos ε ((BraidWord.track w).perm p)]

/-- A returning strand goes down. -/
lemma not_goesUp_leftArc (q : Fin n) :
    ¬(modelMesh w).GoesUp (modelCurves w ε) (leftArc w q) := by
  rw [Mesh.GoesUp, (height_ends_leftArc q).1, (height_ends_leftArc q).2]
  linarith [radius_pos ε q]

/-- The heights of a braided strand. -/
lemma levels_rightArc (p : Fin n) :
    (modelMesh w).bottom (modelCurves w ε) (rightArc w p) = -radius ε p ∧
      (modelMesh w).top (modelCurves w ε) (rightArc w p) =
        radius ε ((BraidWord.track w).perm p) := by
  rw [Mesh.bottom, Mesh.top, (height_ends_rightArc p).1, (height_ends_rightArc p).2]
  have := radius_pos ε p
  have := radius_pos ε ((BraidWord.track w).perm p)
  exact ⟨min_eq_left (by linarith), max_eq_right (by linarith)⟩

/-- The heights of a returning strand. -/
lemma levels_leftArc (q : Fin n) :
    (modelMesh w).bottom (modelCurves w ε) (leftArc w q) = -radius ε q ∧
      (modelMesh w).top (modelCurves w ε) (leftArc w q) = radius ε q := by
  rw [Mesh.bottom, Mesh.top, (height_ends_leftArc q).1, (height_ends_leftArc q).2]
  have := radius_pos ε q
  exact ⟨min_eq_right (by linarith), max_eq_left (by linarith)⟩

/-- The positive root for a point of a circle. -/
lemma radius_mul_eq_sqrt (ε : ℝ) (q : Fin n) {θ t : ℝ}
    (ht : radius ε q * sin θ = t) (hc : 0 ≤ cos θ) :
    radius ε q * cos θ = √(radius ε q ^ 2 - t ^ 2) := by
  rw [show radius ε q ^ 2 - t ^ 2 = (radius ε q * cos θ) ^ 2 by
      rw [← ht]; linear_combination (-(radius ε q ^ 2)) * sin_sq_add_cos_sq θ,
    sqrt_sq (mul_nonneg (radius_pos ε q).le hc)]

/-- A braided strand at a level: the point of its position at the angle with that height. -/
theorem IsSmall.exists_angle_rightArc (h : IsSmall w ε) (p : Fin n) {t : ℝ}
    (ht : t ∈ Icc (-radius ε p) (radius ε ((BraidWord.track w).perm p))) :
    ∃ θ ∈ Icc (-1 / 4 : ℝ) (1 / 4), modelHeight w ε p θ = t ∧
      positionAt (modelCurves w ε) ((modelMesh w).arcPoint (modelCurves w ε) (rightArc w p) t) =
        horizontal (modelPoint w ε p θ) := by
  obtain ⟨hs, hh⟩ := h.isCriticalMesh.arcParam_mem (b := rightArc w p)
    (by rwa [(levels_rightArc p).1, (levels_rightArc p).2])
  obtain ⟨hθ, hc⟩ := modelCurves_rightArc (ε := ε) p hs
  refine ⟨_, hθ, by rw [modelHeight, ← hc]; exact hh, ?_⟩
  exact congrArg horizontal hc

/-- A returning strand has a real negative position at every level. -/
theorem IsSmall.position_leftArc (h : IsSmall w ε) (q : Fin n) {t : ℝ}
    (ht : t ∈ Icc (-radius ε q) (radius ε q)) :
    positionAt (modelCurves w ε) ((modelMesh w).arcPoint (modelCurves w ε) (leftArc w q) t) =
      ((-√(radius ε q ^ 2 - t ^ 2) : ℝ) : ℂ) := by
  obtain ⟨hs, hh⟩ := h.isCriticalMesh.arcParam_mem (b := leftArc w q)
    (by rwa [(levels_leftArc q).1, (levels_leftArc q).2])
  obtain ⟨θ, hθ, -, hht, hpos⟩ := modelCurves_leftArc (ε := ε) q hs
  show horizontal (modelCurves w ε (leftArc w q).1
    ((modelMesh w).arcParam (modelCurves w ε) (leftArc w q) t)) = _
  rw [hpos, Complex.ofReal_inj, ← radius_mul_eq_sqrt ε q (θ := π - 2 * π * θ)
    (by rw [sin_pi_sub]; exact hht.symm.trans hh), cos_pi_sub]
  · ring
  · rw [cos_pi_sub, neg_nonneg]
    exact cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [pi_pos, hθ.1])
      (by nlinarith [pi_pos, hθ.2])

/-- Below the letters a braided strand is at the real position of its bottom. -/
theorem IsSmall.position_rightArc_of_le (h : IsSmall w ε) (p : Fin n) {t : ℝ}
    (ht₀ : -radius ε p ≤ t) (ht : t ≤ -(3 / 4)) :
    positionAt (modelCurves w ε) ((modelMesh w).arcPoint (modelCurves w ε) (rightArc w p) t) =
      ((√(radius ε p ^ 2 - t ^ 2) : ℝ) : ℂ) := by
  obtain ⟨θ, hθ, hth, hpos⟩ := h.exists_angle_rightArc p (t := t)
    ⟨ht₀, by linarith [radius_pos ε ((BraidWord.track w).perm p)]⟩
  have hlo : θ ≤ -1 / 8 := by
    refine le_of_not_gt fun hlt => ?_
    rcases le_or_gt θ (1 / 8) with h' | h'
    · have h₁ := (abs_lt.1 (h.abs_height_lt p θ ⟨hlt.le, h'⟩)).1
      linarith
    · have h₁ := (modelPoint_of_point_eq_base (ε := ε) w
        (modelSystem_point_of_ge w h'.le (by linarith [hθ.2]) p)).1
      have h₂ : 0 ≤ sin (2 * π * θ) := sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [pi_pos]) (by nlinarith [pi_pos, hθ.2])
      rw [modelHeight, h₁] at hth
      nlinarith [radius_pos ε ((BraidWord.track w).perm p)]
  obtain ⟨hh, hz⟩ := modelPoint_of_point_eq_base (ε := ε) w
    (modelSystem_point_of_le w (by linarith [hθ.1]) hlo p)
  rw [hpos, hz, radius_mul_eq_sqrt ε p (hh.symm.trans hth)]
  exact cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos, hθ.1], by nlinarith [pi_pos]⟩

/-- Above the letters a braided strand is at the real position of its top. -/
theorem IsSmall.position_rightArc_of_ge (h : IsSmall w ε) (p : Fin n) {t : ℝ}
    (ht : 3 / 4 ≤ t) (ht₁ : t ≤ radius ε ((BraidWord.track w).perm p)) :
    positionAt (modelCurves w ε) ((modelMesh w).arcPoint (modelCurves w ε) (rightArc w p) t) =
      ((√(radius ε ((BraidWord.track w).perm p) ^ 2 - t ^ 2) : ℝ) : ℂ) := by
  obtain ⟨θ, hθ, hth, hpos⟩ := h.exists_angle_rightArc p (t := t)
    ⟨by linarith [radius_pos ε p], ht₁⟩
  have hhi : 1 / 8 ≤ θ := by
    refine le_of_not_gt fun hlt => ?_
    rcases le_or_gt (-1 / 8) θ with h' | h'
    · have h₁ := (abs_lt.1 (h.abs_height_lt p θ ⟨h', hlt.le⟩)).2
      linarith
    · have h₁ := (modelPoint_of_point_eq_base (ε := ε) w
        (modelSystem_point_of_le w (by linarith [hθ.1]) h'.le p)).1
      have h₂ : sin (2 * π * θ) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le
        (by nlinarith [pi_pos]) (by nlinarith [pi_pos, hθ.1])
      rw [modelHeight, h₁] at hth
      nlinarith [radius_pos ε p]
  obtain ⟨hh, hz⟩ := modelPoint_of_point_eq_base (ε := ε) w
    (modelSystem_point_of_ge w hhi (by linarith [hθ.2]) p)
  rw [hpos, hz, radius_mul_eq_sqrt ε _ (hh.symm.trans hth)]
  exact cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith [pi_pos, hθ.2]⟩

end Canon.Kontsevich.ClosedBraid
