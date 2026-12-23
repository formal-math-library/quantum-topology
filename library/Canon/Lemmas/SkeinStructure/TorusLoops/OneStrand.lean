/-
The curves of classes (0, 1) and (±1, 1) as toroidal closures of one strand.
-/
import Canon.Lemmas.SkeinStructure.TorusCurves.SlopePowerSum
import Canon.Lemmas.SkeinStructure.TorusLoops.AxisClosure

/-!
# One strand round an axis

One strand at rest beside the axis gives the curve of class `(0, 1)`.  The shears of the torus turn
it once round the axis, forwards or backwards, which gives the curves of classes `(±1, 1)`.

## Main results

* `SkeinStructure.TorusLoops.eq_value_one_of_isSlopePowerSum`: the curve of class `(0, 1)`.
* `SkeinStructure.TorusLoops.eq_value_turn_of_isSlopePowerSum`: the curve of class `(1, 1)`.
* `SkeinStructure.TorusLoops.eq_value_turn_inv_of_isSlopePowerSum`: the curve of class `(-1, 1)`.
-/

noncomputable section

namespace SkeinStructure.TorusLoops

open Braid Braid.ClosedBraid Skein Homfly Homfly.TorusAlgebra
open Homfly.LoopBands (angle)
open EllipticHall (moveVec)
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

/-- The word of two letters turning the second of two strands once round the first. -/
def turnWord (b : Bool) : List (Fin (2 - 1) × Bool) := [(0, b), (0, b)]

/-- The number of turns of the word. -/
def turnSign (b : Bool) : ℤ := bif b then 1 else -1

/-- The radii of two points turning `c` times round their midpoint. -/
def circleR (c : ℤ) (k : Fin 2) (θ : ℝ) : ℝ :=
  3 / 2 + (![1, -1] : Fin 2 → ℝ) k * Real.cos (c * θ) / 2

/-- The heights of two points turning `c` times round their midpoint. -/
def circleZ (c : ℤ) (k : Fin 2) (θ : ℝ) : ℝ :=
  -((![1, -1] : Fin 2 → ℝ) k * Real.sin (c * θ)) / 2

/-- Two points turning round their midpoint form a loop. -/
theorem isConfLoop_circle (c : ℤ) {π : Equiv.Perm (Fin 2)} (hπ : π = 1) :
    IsConfLoop π (circleR c) (circleZ c) where
  contDiff_r k := contDiff_const.add
    ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const _)
  contDiff_z k :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).neg.div_const _
  pos k θ := by
    have h1 := Real.neg_one_le_cos (c * θ)
    have h2 := Real.cos_le_one (c * θ)
    fin_cases k <;> simp [circleR] <;> linarith
  inj θ k l hr hz := by
    have h := Real.sin_sq_add_cos_sq (c * θ)
    fin_cases k <;> fin_cases l <;> simp [circleR, circleZ] at hr hz ⊢ <;> nlinarith
  shift_r k θ := by
    rw [hπ, Equiv.Perm.one_apply]
    simp only [circleR, mul_add, Real.cos_add_int_mul_two_pi]
  shift_z k θ := by
    rw [hπ, Equiv.Perm.one_apply]
    simp only [circleZ, mul_add, Real.sin_add_int_mul_two_pi]

/-- The point of a turning pair seen from the other is on the unit circle. -/
theorem rel_circle (c : ℤ) (θ : ℝ) :
    rel (0 : Fin 2) (circleR c) (circleZ c) 1 θ = (Circle.exp (c * θ) : ℂ) := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  simp [rel, circleR, circleZ]
  ring

/-- The two strands of the empty word rest. -/
theorem rel_nil (θ : ℝ) :
    rel (0 : Fin 2) (fun k θ => (strandPos ([] : List (Fin (2 - 1) × Bool)) k θ).1)
      (fun k θ => (strandPos ([] : List (Fin (2 - 1) × Bool)) k θ).2) 1 θ = 1 := by
  norm_num [rel, strandPos, pagePos]

/-- The permutation of the turning word is trivial. -/
theorem strandPerm_turnWord (b : Bool) : strandPerm (turnWord b) = 1 := by
  cases b <;> decide

/-- The turning word is homotopic to two points turning round their midpoint. -/
theorem confHomotopic_turnWord (b : Bool) :
    ConfHomotopic (strandPerm (turnWord b)) (fun k θ => (strandPos (turnWord b) k θ).1)
      (fun k θ => (strandPos (turnWord b) k θ).2) (circleR (turnSign b))
      (circleZ (turnSign b)) := by
  have h := isConfLoop_circle (turnSign b) (strandPerm_turnWord b)
  refine ConfHomotopic.of_pattern_Ico (isConfLoop_strandPos _) h.contDiff_r h.contDiff_z h.pos
    h.shift_r h.shift_z fun θ hθ k l hkl => ?_
  simp only [strandPos_of_mem_Ico (turnWord b) _ hθ.1 hθ.2]
  have hpi := Real.pi_pos
  have key : 0 < ((pagePos 2 (strand (turnWord b) 0 (2 * (θ / (2 * Real.pi))))).1 -
        (pagePos 2 (strand (turnWord b) 1 (2 * (θ / (2 * Real.pi))))).1) *
          Real.cos (turnSign b * θ) ∨
      0 < ((pagePos 2 (strand (turnWord b) 1 (2 * (θ / (2 * Real.pi))))).2 -
        (pagePos 2 (strand (turnWord b) 0 (2 * (θ / (2 * Real.pi))))).2) *
          Real.sin (turnSign b * θ) := by
    set t := 2 * (θ / (2 * Real.pi)) with ht
    have htπ : θ = Real.pi * t := by rw [ht]; field_simp
    rcases le_or_gt t 1 with h1 | h1
    · rw [turnWord, strand_cons_of_le _ _ _ h1, strand_cons_of_le _ _ _ h1,
        halfTurn_left (n := 2) ((0 : Fin (2 - 1)), b) (k := 0) rfl,
        halfTurn_right (n := 2) ((0 : Fin (2 - 1)), b) (k := 1) rfl]
      rcases h1.lt_or_eq with h1 | h1
      · rcases hθ.1.lt_or_eq with h0 | h0
        · have ht0 : 0 < t := by positivity
          have hs0 := Real.smoothTransition.pos_of_pos ht0
          have hs1 := Real.smoothTransition.lt_one_of_lt_one h1
          have hA : 0 < Real.sin (Real.pi * Real.smoothTransition t) :=
            Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
          have hB : 0 < Real.sin θ :=
            Real.sin_pos_of_pos_of_lt_pi h0 (by rw [htπ]; nlinarith)
          right
          cases b <;>
            simp [pagePos, turnAngle, turnSign, Complex.exp_im] <;> nlinarith
        · left
          rw [ht, ← h0]
          norm_num [pagePos, turnAngle]
      · left
        rw [htπ, h1]
        cases b <;> norm_num [pagePos, turnAngle, turnSign]
    · have ht2 : t < 2 := by rw [ht]; linarith [(div_lt_one Real.two_pi_pos).2 hθ.2]
      rw [turnWord, strand_cons_of_one_le _ _ _ h1.le, strand_cons_of_one_le _ _ _ h1.le,
        strand_cons_of_le _ _ _ (by linarith), strand_cons_of_le _ _ _ (by linarith),
        halfTurn_right (n := 2) ((0 : Fin (2 - 1)), b)
          (k := BraidGroup.adjSwap 2 (0 : Fin (2 - 1)) 0) rfl,
        halfTurn_left (n := 2) ((0 : Fin (2 - 1)), b)
          (k := BraidGroup.adjSwap 2 (0 : Fin (2 - 1)) 1) rfl]
      have hs0 := Real.smoothTransition.pos_of_pos (sub_pos.2 h1)
      have hs1 := Real.smoothTransition.lt_one_of_lt_one (show t - 1 < 1 by linarith)
      have hA : 0 < Real.sin (Real.pi * Real.smoothTransition (t - 1)) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
      have hB : 0 < Real.sin (θ - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by rw [htπ]; nlinarith) (by rw [htπ]; nlinarith)
      rw [Real.sin_sub_pi] at hB
      right
      cases b <;>
        simp [pagePos, turnAngle, turnSign, Complex.exp_im] <;> nlinarith
  fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | skip
  all_goals
    simp [circleR, circleZ, turnWord] at key ⊢
    rcases key with h | h
    · left; nlinarith
    · right; nlinarith

variable {R : Type*} [CommRing R] (a z δ : R)

/-- A shear turns the resting strand into the strand turning once round the axis. -/
theorem mappingClassMap_closure_nil (b : Bool) {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![1, turnSign b; 0, 1]) :
    mappingClassMap a z δ γ (closure a z δ (0 : Fin 2) 1) =
      closure a z δ (0 : Fin 2) (BraidGroup.mk 2 (FreeGroup.mk (turnWord b))) := by
  have hone : ∀ k : Fin 2, k ≠ 0 → k = 1 := fun k hk => Fin.eq_one_of_ne_zero k hk
  have hwidth : ∀ r' z' : Fin 2 → ℝ → ℝ, IsTorusWidth 0 r' z' 1 := fun r' z' =>
    ⟨one_pos, le_rfl, fun θ c d x hc hd _ _ => (hone c hc).trans (hone d hd).symm⟩
  have hN : strandPerm ([] : List (Fin (2 - 1) × Bool)) 0 = 0 := rfl
  have hW : strandPerm (turnWord b) 0 = 0 := by rw [strandPerm_turnWord]; rfl
  have hC := isConfLoop_circle (turnSign b) (strandPerm_turnWord b)
  have hC' := isConfLoop_circle (turnSign b) (strandPerm_nil (n := 2))
  rw [show (1 : BraidGroup 2) = BraidGroup.mk 2 (FreeGroup.mk []) from
      (map_one (BraidGroup.mk 2)).symm,
    closure_mk a z δ hN (hwidth _ _), closure_mk a z δ hW (hwidth _ _), mappingClassMap_mk]
  refine FramedSkein.mk_congr _ a z δ ?_
  rw [mk_eq_torusClass (isConfLoop_strandPos (turnWord b)) hW (hwidth _ _),
    torusClass_eq_of_confHomotopic (confHomotopic_turnWord b) (isConfLoop_strandPos _) hC hW]
  have hperm : ∀ {π π' : Equiv.Perm (Fin 2)} (h : IsConfLoop π (circleR (turnSign b))
      (circleZ (turnSign b))) (h' : IsConfLoop π' (circleR (turnSign b)) (circleZ (turnSign b)))
      (e : π 0 = 0) (e' : π' 0 = 0), π = π' → torusClass h e = torusClass h' e' := by
    intro π π' h h' e e' hp; subst hp; rfl
  rw [← hperm hC' hC hN hW (by rw [strandPerm_turnWord]; rfl),
    ← mk_eq_torusClass hC' hN (hwidth _ _)]
  refine OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => ?_
  funext p
  simp only [Equiv.refl_apply]
  rw [hone _ ((isAxisBase_axisCycleMin hN).1 i)]
  have hd : ∀ x : ℝ, direction (Circle.exp x : ℂ) = Circle.exp x := fun x => Subtype.ext (by
    rw [coe_direction (Circle.coe_ne_zero _), Circle.norm_coe, Complex.ofReal_one, div_one])
  have hd1 : direction (1 : ℂ) = 1 := Subtype.ext (by simp [coe_direction one_ne_zero])
  simp only [band, rel_circle, rel_nil, hd, hd1]
  simp [TorusPlacement.thickMatrix, hγ, ← Circle.exp_intCast_mul, mul_comm, Complex.norm_exp]

variable {K : Type*} [Field K] (v s : Kˣ)

/-- **The resting strand has class `(0, 1)`.** -/
theorem eq_value_one_of_isSlopePowerSum {P : TorusAlgebra v s}
    (h : IsSlopePowerSum v s (0, 1) P) : P = value _ _ _ 0 1 := by
  let γ : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  have hP : IsSlopePowerSum v s (0, 1) (decorate _ _ _ γ (FramedAnnulus.powerSum v s 1)) :=
    isSlopePowerSum_decorate v s γ one_pos (by simp [γ]) fun j hj hj' =>
      h.1 j hj (by simpa using hj')
  rw [isSlopePowerSum_unique v s h hP, powerSum_one,
    decorate_closure_eq_value_strands _ _ _ (γ := γ) rfl 0 []]
  exact congrArg _ ((congrArg _ (map_one (BraidGroup.mk 1))).trans (map_one _))

/-- A shear carries the resting strand to the turning one. -/
theorem eq_closure_turnWord_of_isSlopePowerSum (b : Bool) {P : TorusAlgebra v s}
    (h : IsSlopePowerSum v s (turnSign b, 1) P) :
    P = closure _ _ _ (0 : Fin 2) (BraidGroup.mk 2 (FreeGroup.mk (turnWord b))) := by
  let γ : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![1, turnSign b; 0, 1], by simp [Matrix.det_fin_two]⟩
  obtain ⟨Q, hQ, -⟩ := existsUnique_isSlopePowerSum v s (x := (0, 1)) (by simp) fun j hj hj' =>
    h.1 j hj (by simpa using hj')
  have h' := isSlopePowerSum_map v s hQ γ
  rw [show moveVec γ (0, 1) = (turnSign b, 1) by simp [moveVec, γ]] at h'
  rw [isSlopePowerSum_unique v s h h', eq_value_one_of_isSlopePowerSum v s hQ]
  exact mappingClassMap_closure_nil _ _ _ b rfl

/-- **The strand turning forwards has class `(1, 1)`.** -/
theorem eq_value_turn_of_isSlopePowerSum {P : TorusAlgebra v s}
    (h : IsSlopePowerSum v s (1, 1) P) : P = value _ _ _ 0 (turn 0) := by
  refine (eq_closure_turnWord_of_isSlopePowerSum v s true h).trans (congrArg _ ?_)
  show BraidGroup.mk 2 (FreeGroup.mk (turnWord true)) =
    BraidGroup.mk 2 (FreeGroup.of 0) * BraidGroup.mk 2 (FreeGroup.of 0)
  rw [← map_mul]
  rfl

/-- **The strand turning backwards has class `(-1, 1)`.** -/
theorem eq_value_turn_inv_of_isSlopePowerSum {P : TorusAlgebra v s}
    (h : IsSlopePowerSum v s (-1, 1) P) : P = value _ _ _ 0 (turn 0)⁻¹ := by
  refine (eq_closure_turnWord_of_isSlopePowerSum v s false h).trans (congrArg _ ?_)
  show BraidGroup.mk 2 (FreeGroup.mk (turnWord false)) =
    (BraidGroup.mk 2 (FreeGroup.of 0) * BraidGroup.mk 2 (FreeGroup.of 0))⁻¹
  rw [← map_mul, ← map_inv]
  rfl

end SkeinStructure.TorusLoops
