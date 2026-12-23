/-
The total turning of a closed chain of reflections.
-/
import Canon.Lemmas.Montesinos.Turning.Step

/-!
# The Euler number of a closed chain of reflections

Reflections `Lⱼ` of the projective line, indexed periodically, with `(Lⱼ Lⱼ₊₁)^qⱼ = 1` have a
total turning, the sum of the values of the steps.  It does not depend on the point from which it
is seen and changes by the sign of the factor under projective transformations.  Seen from a point
off the fixed points it is the turning of a chain of chords, so its absolute value is at most the
positive part of `∑ (1 - 1/qⱼ) - 2`.

## Main definitions

* `FibredBoundary.IsReflectionChain`, `FibredBoundary.turningSum`

## Main results

* `FibredBoundary.IsReflectionChain.exists_chords`
* `FibredBoundary.IsReflectionChain.abs_turningSum_le`
* `FibredBoundary.IsReflectionChain.orientation_add_eq_zero`
-/

noncomputable section

open CrossRatioCocycle (area)
open scoped LinearAlgebra.Projectivization
open Montesinos.Turning

namespace FibredBoundary

/-- The image of a pair of points. -/
def mapPair (M : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (P : Line × Line) : Line × Line :=
  (M • P.1, M • P.2)

/-- A periodic sequence of reflections with fixed pairs in which the product of neighbours has
finite order. -/
structure IsReflectionChain (n : ℕ) (L : ℕ → (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (P : ℕ → Line × Line)
    (q : ℕ → ℕ) : Prop where
  reflection : ∀ j, IsReflection (L j) (P j)
  ne : ∀ j, (P j).1 ≠ (P j).2
  one_le : ∀ j, 1 ≤ q j
  rotate_iterate : ∀ j x, (rotate (L j) (L (j + 1)))^[q j] x = x
  periodic : ∀ j, L (j + n) = L j ∧ P (j + n) = P j ∧ q (j + n) = q j

/-- The total turning of a chain seen from the point `p`. -/
def turningSum (n : ℕ) (L : ℕ → (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (P : ℕ → Line × Line) (q : ℕ → ℕ)
    (p : Line) : ℝ :=
  ∑ j ∈ Finset.range n, stepValue (L j) (L (j + 1)) (q j) p (P j) (P (j + 1))

/-- Finitely many points omit one. -/
theorem exists_notMem_line {S : Set Line} (hS : S.Finite) : ∃ p, p ∉ S := by
  have : Infinite Line := Infinite.of_injective realPoint realPoint_injective
  exact Infinite.exists_notMem_finset hS.toFinset |>.imp fun p hp h => hp (hS.mem_toFinset.2 h)

/-- A preserving transformation that carries a point to infinity. -/
theorem exists_frame (p : Line) :
    ∃ M : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ, 0 < areaFactor M ∧ M • p = infinity ∧
      ∀ x, x ≠ p → ∃ t, M • x = realPoint t := by
  obtain ⟨u, v, hv⟩ : ∃ u v, p.rep = (u, v) := ⟨_, _, rfl⟩
  have hD : 0 < u ^ 2 + v ^ 2 := by
    rcases not_and_or.1 (fun h : u = 0 ∧ v = 0 => p.rep_nonzero (by rw [hv, h.1, h.2]; rfl))
      with h | h <;> positivity
  let M : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun w => (u * w.1 + v * w.2, -v * w.1 + u * w.2)
      map_add' := fun a b => Prod.ext (by simp; ring) (by simp; ring)
      map_smul' := fun r a => Prod.ext (by simp; ring) (by simp; ring)
      invFun := fun w =>
        ((u * w.1 - v * w.2) / (u ^ 2 + v ^ 2), (v * w.1 + u * w.2) / (u ^ 2 + v ^ 2))
      left_inv := fun w => by refine Prod.ext ?_ ?_ <;> (dsimp only; field_simp; ring)
      right_inv := fun w => by refine Prod.ext ?_ ?_ <;> (dsimp only; field_simp; ring) }
  have hMp : M • p = infinity := by
    conv_lhs => rw [← p.mk_rep]
    rw [Projectivization.smul_mk, infinity, Projectivization.mk_eq_mk_iff']
    refine ⟨u ^ 2 + v ^ 2, ?_⟩
    simp [M, LinearEquiv.smul_def, hv]
    constructor <;> ring
  refine ⟨M, ?_, hMp, fun x hx => ?_⟩
  · have : areaFactor M = u ^ 2 + v ^ 2 := by simp [areaFactor, M, area]; ring
    linarith
  · refine (eq_infinity_or_realPoint (M • x)).resolve_left fun h => hx ?_
    exact smul_left_cancel M (h.trans hMp.symm)

/-- The sign of a positive factor. -/
theorem sgn_areaFactor_of_pos {M : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} (hM : 0 < areaFactor M) :
    sgn (areaFactor M) = 1 := by
  rw [sgn, sign_pos hM, SignType.coe_one]

/-- A conjugate of a reflection is one. -/
theorem IsReflection.conj {L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {P : Line × Line} (h : IsReflection L P)
    (M : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) : IsReflection (M * L * M⁻¹) (mapPair M P) := by
  refine ⟨?_, fun x => ?_, ?_, ?_⟩
  · rw [areaFactor_mul, areaFactor_mul, mul_right_comm, ← areaFactor_mul, mul_inv_cancel,
      areaFactor_one, one_mul]
    exact h.reversing
  · simp only [mul_smul, inv_smul_smul, h.involutive, smul_inv_smul]
  all_goals simp only [mapPair, mul_smul, inv_smul_smul]
  exacts [congrArg _ h.fst, congrArg _ h.snd]

/-- Rotations of conjugates are conjugates. -/
theorem rotate_conj_iterate (L L' M : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (i : ℕ) (x : Line) :
    (rotate (M * L * M⁻¹) (M * L' * M⁻¹))^[i] (M • x) = M • (rotate L L')^[i] x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp only [rotate, mul_smul, inv_smul_smul]

/-- A transformation multiplies the value of a step by the sign of its factor. -/
theorem stepValue_conj (L L' M : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (α : ℕ) (p : Line) (a b : Line × Line) :
    stepValue (M * L * M⁻¹) (M * L' * M⁻¹) α (M • p) (mapPair M a) (mapPair M b) =
      sgn (areaFactor M) * stepValue L L' α p a b := by
  simp only [stepValue, orbitOrientation, mapPair, rotate_conj_iterate, pairOrientation_smul,
    ← mul_add, ← Finset.mul_sum]
  ring

/-- The value of a step does not see the order within the pairs. -/
theorem stepValue_swap (L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (α : ℕ) (p : Line) (a b : Line × Line) :
    stepValue L L' α p a.swap b = stepValue L L' α p a b ∧
      stepValue L L' α p a b.swap = stepValue L L' α p a b := by
  have h1 : ∀ (x : Line) (P Q : Line × Line),
      pairOrientation x P Q.swap = pairOrientation x P Q := fun x P Q => by
    simp only [pairOrientation, Prod.fst_swap, Prod.snd_swap]; ring
  have h2 : ∀ (x : Line) (P Q : Line × Line),
      pairOrientation x P.swap Q = pairOrientation x P Q := fun x P Q => by
    simp only [pairOrientation, Prod.fst_swap, Prod.snd_swap]; ring
  simp only [stepValue, orbitOrientation, h1, h2, Prod.fst_swap, Prod.snd_swap,
    Finset.sum_add_distrib, true_and]
  ring

/-- The coordinate of a real point, zero at infinity. -/
def coord (x : Line) : ℝ :=
  open Classical in if h : ∃ t, x = realPoint t then h.choose else 0

/-- The point with a given coordinate. -/
theorem realPoint_coord {x : Line} (h : ∃ t, x = realPoint t) : realPoint (coord x) = x := by
  rw [coord, dif_pos h]
  exact h.choose_spec.symm

/-- The chord of a pair: the two coordinates in increasing order. -/
def chordOf (Q : Line × Line) : ℝ × ℝ :=
  (min (coord Q.1) (coord Q.2), max (coord Q.1) (coord Q.2))

/-- A pair of distinct real points is the pair of its chord, up to the order. -/
theorem chordPair_chordOf {Q : Line × Line} (h1 : ∃ t, Q.1 = realPoint t)
    (h2 : ∃ t, Q.2 = realPoint t) (hne : Q.1 ≠ Q.2) :
    (chordOf Q).1 < (chordOf Q).2 ∧ (Q = chordPair (chordOf Q) ∨ Q.swap = chordPair (chordOf Q)) := by
  have hc : coord Q.1 ≠ coord Q.2 := fun e => hne (by
    rw [← realPoint_coord h1, e, realPoint_coord h2])
  rcases hc.lt_or_gt with h | h
  · refine ⟨by simp [chordOf, h, h.le], Or.inl ?_⟩
    simp [chordPair, chordOf, h.le, realPoint_coord h1, realPoint_coord h2]
  · refine ⟨by simp [chordOf, h, h.le], Or.inr ?_⟩
    simp [chordPair, chordOf, h.le, realPoint_coord h1, realPoint_coord h2, Prod.swap]

/-- The orientation cocycle for averaged pairs. -/
theorem pairOrientation_sub (p p' : Line) (a b : Line × Line) :
    pairOrientation p b a - pairOrientation p' b a =
      (orientation p p' a.1 + orientation p p' a.2) / 2 -
        (orientation p p' b.1 + orientation p p' b.2) / 2 := by
  simp only [pairOrientation]
  linarith [orientation_cocycle p p' b.1 a.1, orientation_cocycle p p' b.1 a.2,
    orientation_cocycle p p' b.2 a.1, orientation_cocycle p p' b.2 a.2]

namespace IsReflectionChain

variable {n : ℕ} {L : ℕ → (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {P : ℕ → Line × Line} {q : ℕ → ℕ}

/-- The total turning does not depend on the point. -/
theorem turningSum_eq (h : IsReflectionChain n L P q) (p p' : Line) :
    turningSum n L P q p = turningSum n L P q p' := by
  rw [← sub_eq_zero, turningSum, turningSum, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans
    ((Finset.sum_range_sub (fun j => (orientation p p' (P j).1 + orientation p p' (P j).2) / 2)
      n).trans ?_)
  · rw [stepValue, stepValue, sub_sub_sub_cancel_left, ← neg_sub (pairOrientation p _ _),
      pairOrientation_sub]
    ring
  · rw [← Nat.zero_add n, (h.periodic 0).2.1, sub_self]

/-- The image of a chain under a transformation. -/
theorem conj (h : IsReflectionChain n L P q) (M : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) :
    IsReflectionChain n (fun j => M * L j * M⁻¹) (fun j => mapPair M (P j)) q where
  reflection j := (h.reflection j).conj M
  ne j e := h.ne j (smul_left_cancel M e)
  one_le := h.one_le
  rotate_iterate j x := by
    rw [← smul_inv_smul M x, rotate_conj_iterate, h.rotate_iterate]
  periodic j := ⟨by rw [(h.periodic j).1], by rw [(h.periodic j).2.1], (h.periodic j).2.2⟩

/-- The total turning of the image. -/
theorem turningSum_conj (h : IsReflectionChain n L P q) (M : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (p : Line) :
    turningSum n (fun j => M * L j * M⁻¹) (fun j => mapPair M (P j)) q p =
      sgn (areaFactor M) * turningSum n L P q p := by
  rw [(h.conj M).turningSum_eq p (M • p)]
  simp only [turningSum, stepValue_conj, ← Finset.mul_sum]

/-- **Chords of a chain**: seen from a point off the fixed points, carried to infinity by the
preserving transformation `M`, a chain is a chain of chords with the same turnings. -/
theorem exists_chords (h : IsReflectionChain n L P q) {p : Line}
    (hp : ∀ j, p ≠ (P j).1 ∧ p ≠ (P j).2) {M : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} (hM : 0 < areaFactor M)
    (hMp : M • p = infinity) (hfin : ∀ x, x ≠ p → ∃ t, M • x = realPoint t) :
    ∀ j, (chordOf (mapPair M (P j))).1 < (chordOf (mapPair M (P j))).2 ∧
      IsReflection (M * L j * M⁻¹) (chordPair (chordOf (mapPair M (P j)))) ∧
      IsStep (q j) (chordOf (mapPair M (P j))) (chordOf (mapPair M (P (j + 1)))) ∧
      stepValue (L j) (L (j + 1)) (q j) p (P j) (P (j + 1)) =
        turn (chordOf (mapPair M (P j))) (chordOf (mapPair M (P (j + 1)))) := by
  have hpair : ∀ j, (chordOf (mapPair M (P j))).1 < (chordOf (mapPair M (P j))).2 ∧
      IsReflection (M * L j * M⁻¹) (chordPair (chordOf (mapPair M (P j)))) ∧
      (mapPair M (P j) = chordPair (chordOf (mapPair M (P j))) ∨
        (mapPair M (P j)).swap = chordPair (chordOf (mapPair M (P j)))) := by
    intro j
    obtain ⟨h1, h2⟩ := chordPair_chordOf (Q := mapPair M (P j)) (hfin _ (hp j).1.symm)
      (hfin _ (hp j).2.symm) ((h.conj M).ne j)
    refine ⟨h1, ?_, h2⟩
    have hr := (h.conj M).reflection j
    rcases h2 with e | e <;> rw [← e]
    exacts [hr, ⟨hr.reversing, hr.involutive, hr.snd, hr.fst⟩]
  intro j
  obtain ⟨a1, a2, a3⟩ := hpair j
  obtain ⟨b1, b2, b3⟩ := hpair (j + 1)
  obtain ⟨hs, hv⟩ := isStep_and_stepValue_eq_turn a2 b2 a1 b1 (h.one_le j)
    ((h.conj M).rotate_iterate j)
  refine ⟨a1, a2, hs, ?_⟩
  rw [← hv, ← one_mul (stepValue (L j) _ _ _ _ _), ← sgn_areaFactor_of_pos hM,
    ← stepValue_conj, hMp]
  obtain ⟨s1, -⟩ := stepValue_swap (M * L j * M⁻¹) (M * L (j + 1) * M⁻¹) (q j) infinity
    (mapPair M (P j)) (mapPair M (P (j + 1)))
  rcases a3 with e | e <;> rcases b3 with e' | e' <;> rw [← e, ← e']
  · exact (stepValue_swap _ _ _ _ _ _).2.symm
  · exact s1.symm
  · rw [(stepValue_swap _ _ _ _ _ _).2]
    exact s1.symm

/-- The chords of a chain seen from a generic point: their total turning is that of the chain. -/
theorem exists_chord_chain (h : IsReflectionChain n L P q) (hn : 0 < n) :
    ∃ (M : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (c : ℕ → ℝ × ℝ), 0 < areaFactor M ∧
      (∀ j, (c j).1 < (c j).2 ∧ IsReflection (M * L j * M⁻¹) (chordPair (c j))) ∧
      (∀ j, c (j + n) = c j) ∧ (∀ j, IsStep (q j) (c j) (c (j + 1))) ∧
      ∀ p, turningSum n L P q p = ∑ j ∈ Finset.range n, turn (c j) (c (j + 1)) := by
  have hper : Function.Periodic P n := fun j => (h.periodic j).2.1
  obtain ⟨p, hp⟩ := exists_notMem_line (S := (fun j => (P j).1) '' Set.Iio n ∪
    (fun j => (P j).2) '' Set.Iio n) (((Set.finite_Iio n).image _).union
      ((Set.finite_Iio n).image _))
  have hp' : ∀ j, p ≠ (P j).1 ∧ p ≠ (P j).2 := fun j => by
    rw [← hper.map_mod_nat j]
    exact ⟨fun e => hp (Or.inl ⟨_, Nat.mod_lt _ hn, e.symm⟩),
      fun e => hp (Or.inr ⟨_, Nat.mod_lt _ hn, e.symm⟩)⟩
  obtain ⟨M, hM, hMp, hfin⟩ := exists_frame p
  have hk := h.exists_chords hp' hM hMp hfin
  refine ⟨M, fun j => chordOf (mapPair M (P j)), hM, fun j => ⟨(hk j).1, (hk j).2.1⟩,
    fun j => congrArg (fun Q => chordOf (mapPair M Q)) (hper j), fun j => (hk j).2.2.1, fun p' => ?_⟩
  rw [h.turningSum_eq p' p]
  exact Finset.sum_congr rfl fun j _ => (hk j).2.2.2

/-- **The bound on the total turning.** -/
theorem abs_turningSum_le (h : IsReflectionChain n L P q) (p : Line) :
    |turningSum n L P q p| ≤ max (excess n q) 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [turningSum]
  have key : ∀ {L : ℕ → (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {P : ℕ → Line × Line},
      IsReflectionChain n L P q → turningSum n L P q p ≤ max (excess n q) 0 := by
    intro L P h
    obtain ⟨M, c, -, -, hper, hs, he⟩ := h.exists_chord_chain hn
    rw [he p]
    exact (sum_turn_bound hper (fun j => (h.periodic j).2.2) h.one_le hs).1
  have h2 := key (h.conj mirror)
  rw [h.turningSum_conj, mirror_smul.2.2, sgn, sign_neg (by norm_num), SignType.coe_neg_one,
    neg_one_mul] at h2
  exact abs_le.2 ⟨by linarith, key h⟩

/-- A chord pair is seen by the neighbouring one with average zero. -/
theorem orientation_add_eq_zero (h : IsReflectionChain n L P q) (j : ℕ) :
    orientation (P (j + 1)).1 (P (j + 1)).2 (P j).1 +
      orientation (P (j + 1)).1 (P (j + 1)).2 (P j).2 = 0 := by
  obtain ⟨p, hp⟩ := exists_notMem_line
    (S := ({(P j).1, (P j).2, (P (j + 1)).1, (P (j + 1)).2} : Set Line)) (Set.toFinite _)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp
  obtain ⟨M, hM, hMp, hfin⟩ := exists_frame p
  obtain ⟨ha1, ha2⟩ := chordPair_chordOf (Q := mapPair M (P j)) (hfin _ (Ne.symm hp.1))
    (hfin _ (Ne.symm hp.2.1)) ((h.conj M).ne j)
  obtain ⟨hb1, hb2⟩ := chordPair_chordOf (Q := mapPair M (P (j + 1))) (hfin _ (Ne.symm hp.2.2.1))
    (hfin _ (Ne.symm hp.2.2.2)) ((h.conj M).ne (j + 1))
  have refl : ∀ j, (mapPair M (P j) = chordPair (chordOf (mapPair M (P j))) ∨
      (mapPair M (P j)).swap = chordPair (chordOf (mapPair M (P j)))) →
      IsReflection (M * L j * M⁻¹) (chordPair (chordOf (mapPair M (P j)))) := by
    intro j hj
    have hr := (h.conj M).reflection j
    rcases hj with e | e <;> rw [← e]
    exacts [hr, ⟨hr.reversing, hr.involutive, hr.snd, hr.fst⟩]
  obtain ⟨hs, -⟩ := isStep_and_stepValue_eq_turn (refl j ha2) (refl (j + 1) hb2) ha1 hb1
    (h.one_le j) ((h.conj M).rotate_iterate j)
  set a := chordOf (mapPair M (P j))
  set b := chordOf (mapPair M (P (j + 1)))
  have main : orientation (realPoint b.1) (realPoint b.2) (realPoint a.1) +
      orientation (realPoint b.1) (realPoint b.2) (realPoint a.2) = 0 := by
    rcases hs with e | ⟨⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩, -, -⟩
    · rw [e, orientation_self_right, orientation_swap12, orientation_self_left]
      ring
    all_goals
      simp only [orientation_realPoint, sgn]
    · rw [sign_pos, sign_neg]
      · simp
      · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
          (by linarith)
      · exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) (by linarith))
          (by linarith)
    · rw [sign_neg, sign_pos]
      · simp
      · exact mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
      · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
          (by linarith)
  have key : ∀ Q R : Line × Line, (mapPair M Q = chordPair a ∨ (mapPair M Q).swap = chordPair a) →
      (mapPair M R = chordPair b ∨ (mapPair M R).swap = chordPair b) →
      orientation (M • R.1) (M • R.2) (M • Q.1) + orientation (M • R.1) (M • R.2) (M • Q.2) = 0 := by
    intro Q R hQ hR
    simp only [mapPair, chordPair, Prod.swap, Prod.ext_iff] at hQ hR
    rcases hQ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hR with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;>
      simp only [e1, e2, f1, f2, orientation_swap01 (realPoint b.1) (realPoint b.2)] <;> linarith
  have e := key _ _ ha2 hb2
  rwa [orientation_smul, orientation_smul, sgn_areaFactor_of_pos hM, one_mul, one_mul] at e

end IsReflectionChain

end FibredBoundary

end
