/-
Values of the linking integrals and of the framing number of `Canon.Lemmas.Tangle.Linking` on
explicit tangles: a vertical strand with a ring around it or beside it, the two crossings, and
vertical strands with a turning framing.
-/
import Canon.Tangle.Elementary
import Canon.Lemmas.Tangle.StrandExamples
import Canon.Lemmas.Tangle.Linking
import Canon.Lemmas.Tangle.HopfLinking
import Canon.Lemmas.Tangle.FramedExamples
import Canon.Lemmas.Tangle.BlackboardFrame

/-!
# Linking numbers of explicit tangles

* `TangleB.arcArcLinking_crossing_zero_one`, `TangleB.arcArcLinking_crossing_one_zero`: the linking
  integrals of the two arcs of the crossings `TangleB.crossing`, which tell the positive crossing
  from the negative one.

* `FramedTangleB.framingNumber_twistedStrand`, `FramedTangleB.framingNumber_of_turningFrame`: the
  framing number of a vertical strand whose framing makes `k` full turns is `k`.

Together with the invariance theorems of `Canon.Lemmas.Tangle.Linking` these values show that the
tangles in question are not isotopic.
-/

open Set
open scoped ContDiff

namespace TangleB

open GaussLinking Curve

/-! ### The two crossings -/

/-- The inward vertical vectors at the two end points of a strand, run upwards or downwards,
whose height is its parameter. -/
theorem inwardDir_directed_crossArc (fwd : Bool) (a d e : ℝ) :
    inwardDir (directed fwd (crossArc a d e) 0) = (0, 0, if fwd then 1 else -1) ∧
      inwardDir (directed fwd (crossArc a d e) 1) = (0, 0, if fwd then -1 else 1) := by
  cases fwd <;> simp [inwardDir, directed, crossArc]

/-- The linking integral of the first arc of a crossing, closed up outside the box, with the
second arc: `±4π` for the positive crossing and `0` for the negative one, the sign being `+` when
the two arcs are directed the same way. -/
theorem arcArcLinking_crossing_zero_one (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).arcArcLinking 0 1 =
      (if up₀ = up₁ then 1 else -1) * (if pos then 4 * Real.pi else 0) := by
  have e : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
  show arcLinking (inwardDir (directed up₁ (crossArc (3 / 2) (-1) (-crossSign pos)) 0))
    (inwardDir (directed up₁ (crossArc (3 / 2) (-1) (-crossSign pos)) 1)) 1
    (closeUp 2 (directed up₀ (crossArc (1 / 2) 1 (crossSign pos))))
    (directed up₁ (crossArc (3 / 2) (-1) (-crossSign pos))) = _
  rw [(inwardDir_directed_crossArc up₁ _ _ _).1, (inwardDir_directed_crossArc up₁ _ _ _).2,
    arcLinking_closeUp_directed, e]
  cases pos
  · rw [show crossSign false = 1 from rfl,
      arcLinking_closeUp_crossArc_of_pos one_ne_zero one_pos le_rfl]
    simp
  · rw [show crossSign true = -1 from rfl,
      arcLinking_closeUp_crossArc_of_neg one_ne_zero (by norm_num) le_rfl, Real.sign_one]
    simp

/-- The linking integral of the second arc of a crossing, closed up outside the box, with the
first arc: `0` for the positive crossing and `∓4π` for the negative one, the sign being `-` when
the two arcs are directed the same way. -/
theorem arcArcLinking_crossing_one_zero (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).arcArcLinking 1 0 =
      (if up₀ = up₁ then 1 else -1) * (if pos then 0 else -(4 * Real.pi)) := by
  have e : crossArc (1 / 2) 1 (crossSign pos) =
      crossArc (3 / 2 + -1) (-(-1)) (-(-crossSign pos)) := by
    norm_num
  have hsign : (if up₁ = up₀ then (1 : ℝ) else -1) = if up₀ = up₁ then 1 else -1 := by
    cases up₀ <;> cases up₁ <;> rfl
  show arcLinking (inwardDir (directed up₀ (crossArc (1 / 2) 1 (crossSign pos)) 0))
    (inwardDir (directed up₀ (crossArc (1 / 2) 1 (crossSign pos)) 1)) 1
    (closeUp 2 (directed up₁ (crossArc (3 / 2) (-1) (-crossSign pos))))
    (directed up₀ (crossArc (1 / 2) 1 (crossSign pos))) = _
  rw [(inwardDir_directed_crossArc up₀ _ _ _).1, (inwardDir_directed_crossArc up₀ _ _ _).2,
    arcLinking_closeUp_directed, hsign, e]
  cases pos
  · rw [show crossSign false = 1 from rfl,
      arcLinking_closeUp_crossArc_of_neg (by norm_num) (by norm_num) le_rfl, Real.sign_neg,
      Real.sign_one]
    simp
  · rw [show crossSign true = -1 from rfl,
      arcLinking_closeUp_crossArc_of_pos (by norm_num) (by norm_num) (by norm_num)]
    simp

/-- The linking integrals of the arcs of the positive and of the negative crossing differ,
however the arcs of the negative crossing are numbered. -/
theorem arcArcLinking_crossing_ne (up₀ up₁ : Bool) (σ : Equiv.Perm (Fin 2)) :
    (crossing false up₀ up₁).arcArcLinking (σ 0) (σ 1) ≠
      (crossing true up₀ up₁).arcArcLinking 0 1 := by
  have hpi := Real.pi_pos
  have h01 : σ 0 ≠ σ 1 := fun e => absurd (σ.injective e) (by decide)
  have hs : (if up₀ = up₁ then (1 : ℝ) else -1) = 1 ∨ (if up₀ = up₁ then (1 : ℝ) else -1) = -1 := by
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hfin : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rw [arcArcLinking_crossing_zero_one]
  rcases hfin (σ 0) with h0 | h0 <;> rcases hfin (σ 1) with h1 | h1
  · exact absurd (h0.trans h1.symm) h01
  · rw [h0, h1, arcArcLinking_crossing_zero_one]
    intro e
    rcases hs with h | h <;> rw [h] at e <;> norm_num at e
  · rw [h0, h1, arcArcLinking_crossing_one_zero]
    intro e
    rcases hs with h | h <;> rw [h] at e <;> norm_num at e <;> linarith
  · exact absurd (h0.trans h1.symm) h01

end TangleB

/-! ### Strands with a turning framing -/

namespace FramedTangleB

open GaussLinking

variable {a c : ℕ}

/-- The vertical strand whose framing makes `k` full turns has framing number `k`. -/
theorem framingNumber_twistedStrand (h : ℝ) (hh : 0 < h) (k : ℤ) (i : Fin 1) :
    (twistedStrand h hh k).framingNumber i = k := by
  have key := framingNumber_of_vertical_up (twistedStrand h hh k) i (x₀ := 1 / 2) hh
    (θ := fun t => -(2 * Real.pi * k * t)) (by fun_prop) (fun t _ => rfl) (fun t _ => by
      rw [twistedStrand_arcFrame, Real.sin_neg, Real.cos_neg, neg_neg])
  rw [key]
  have hpi := Real.pi_pos
  field_simp
  ring

/-- A vertical arc run downwards whose framing is the turning frame with `n` turns has framing
number `n`. -/
theorem framingNumber_of_turningFrame (T : FramedTangleB a c) (i : Fin a) {x h : ℝ} (hh : 0 < h)
    (n : ℤ) (harc : ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t = TangleB.Curve.strand x h true t)
    (hframe : ∀ t ∈ Icc (0 : ℝ) 1, T.arcFrame i t = TangleB.Curve.turningFrame n t) :
    T.framingNumber i = n := by
  have hθ : ContDiff ℝ 1 fun t => 2 * Real.pi * n * TangleB.Curve.smoothStep t :=
    contDiff_const.mul (TangleB.Curve.smoothStep_contDiff.of_le (by exact_mod_cast le_top))
  have key := framingNumber_of_vertical_down T i (x₀ := x) hh hθ (fun t ht => harc t ht)
    (fun t ht => hframe t ht)
  rw [key, TangleB.Curve.smoothStep_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1),
    TangleB.Curve.smoothStep_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have hpi := Real.pi_pos
  field_simp
  ring

end FramedTangleB
