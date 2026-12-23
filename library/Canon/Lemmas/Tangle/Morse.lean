/-
Morse tangles: the critical points of the height on a Morse tangle, and the standard strands as
Morse tangles.
-/
import Canon.Tangle.Morse
import Canon.Lemmas.Analysis.NondegenerateCritical
import Canon.Lemmas.Kontsevich.HumpStrand
import Canon.Lemmas.Tangle.StrandExamples

/-!
# Morse tangles

* The height along an arc or a circle of a tangle is smooth.
* On a Morse tangle the height has finitely many critical points on each arc, and its local
  maxima along an arc are the critical points with negative second derivative.
* Vertical strands, two strands twisted around each other and the S-shaped strand are Morse
  tangles.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The height along an arc of a tangle is a smooth function of the parameter. -/
theorem contDiff_arcHeight (T : TangleB a c) (i : Fin a) : ContDiff ℝ ∞ (T.arcHeight i) :=
  (T.arc_contDiff i).snd.snd

/-- The height along a circle of a tangle is a smooth function of the parameter. -/
theorem contDiff_circleHeight (T : TangleB a c) (j : Fin c) : ContDiff ℝ ∞ (T.circleHeight j) :=
  (T.circle_contDiff j).snd.snd

/-- The height along a circle of a tangle has period `1`. -/
theorem circleHeight_periodic (T : TangleB a c) (j : Fin c) :
    Function.Periodic (T.circleHeight j) 1 :=
  fun s => congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (T.circle_periodic j s)

/-- A tangle without circles on whose arcs the height has no critical point is a Morse tangle. -/
theorem isMorse_of_forall_deriv_ne_zero (T : TangleB a 0)
    (h : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, deriv (T.arcHeight i) s ≠ 0) : T.IsMorse :=
  ⟨fun i s hs h0 => absurd h0 (h i s hs), fun j => j.elim0⟩

/-- On a Morse tangle the height has finitely many critical points on each arc. -/
theorem IsMorse.finite_critical_arc {T : TangleB a c} (hT : T.IsMorse) (i : Fin a) :
    {s ∈ Icc (0 : ℝ) 1 | deriv (T.arcHeight i) s = 0}.Finite := by
  have hh : ContDiff ℝ 2 (T.arcHeight i) := (contDiff_arcHeight T i).of_le (by norm_cast)
  have hclosed : IsClosed {s ∈ Icc (0 : ℝ) 1 | deriv (T.arcHeight i) s = 0} :=
    isClosed_Icc.inter (isClosed_eq (NondegenerateCritical.continuous_deriv hh) continuous_const)
  have hcompact : IsCompact {s ∈ Icc (0 : ℝ) 1 | deriv (T.arcHeight i) s = 0} :=
    isCompact_Icc.of_isClosed_subset hclosed fun t ht => ht.1
  refine hcompact.finite (isDiscrete_iff_nhdsNE.2 fun t ht => ?_)
  have hev := NondegenerateCritical.eventually_deriv_ne_zero hh (hT.1 i t ht.1 ht.2)
  rw [Filter.inf_principal_eq_bot]
  filter_upwards [hev] with s hs hmem
  exact hs hmem.2

/-- On a Morse tangle the local maxima of the height along an arc are the critical points with
negative second derivative. -/
theorem IsMorse.isLocalMax_iff {T : TangleB a c} (hT : T.IsMorse) (i : Fin a) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    IsLocalMax (T.arcHeight i) s ↔
      deriv (T.arcHeight i) s = 0 ∧ deriv (deriv (T.arcHeight i)) s < 0 := by
  have hh : ContDiff ℝ 2 (T.arcHeight i) := (contDiff_arcHeight T i).of_le (by norm_cast)
  constructor
  · intro hmax
    have hcrit : deriv (T.arcHeight i) s = 0 := hmax.deriv_eq_zero
    exact ⟨hcrit, lt_of_le_of_ne (NondegenerateCritical.deriv_deriv_nonpos_of_isLocalMax hh hmax)
      (hT.1 i s hs hcrit)⟩
  · rintro ⟨h1, h2⟩
    exact isLocalMax_of_deriv_deriv_neg h2 h1 hh.continuous.continuousAt

/-- The height along a vertical strand of a box of height `h` is `h (1 - s)`. -/
theorem arcHeight_verticalStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) {n : ℕ} (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) (i : Fin n) :
    (verticalStrands w h hw hh p hp hpw).arcHeight i = fun s => h * (1 - s) := by
  funext s
  unfold arcHeight
  rw [verticalStrands_arc]

/-- The function `h (1 - s)` of `s` has no critical point when `h` is not zero. -/
theorem deriv_const_mul_one_sub_ne_zero {h : ℝ} (hh : h ≠ 0) (s : ℝ) :
    deriv (fun s : ℝ => h * (1 - s)) s ≠ 0 := by
  have h1 : HasDerivAt (fun s : ℝ => h * (1 - s)) (h * -1) s :=
    ((hasDerivAt_id' s).const_sub 1).const_mul h
  rw [h1.deriv]
  simpa using hh

/-- Vertical strands form a Morse tangle. -/
theorem isMorse_verticalStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) {n : ℕ} (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) :
    (verticalStrands w h hw hh p hp hpw).IsMorse := by
  refine isMorse_of_forall_deriv_ne_zero _ fun i s _ => ?_
  rw [arcHeight_verticalStrands]
  exact deriv_const_mul_one_sub_ne_zero hh.ne' s

/-- Two strands twisted around each other form a Morse tangle. -/
theorem isMorse_twoHelix (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0) :
    (twoHelix h hh a ha).IsMorse := by
  refine isMorse_of_forall_deriv_ne_zero _ fun i s _ => ?_
  have e : (twoHelix h hh a ha).arcHeight i = fun s => h * (1 - s) := rfl
  rw [e]
  exact deriv_const_mul_one_sub_ne_zero hh.ne' s

/-- The S-shaped strand is a Morse tangle. -/
theorem isMorse_humpKnot (h : ℝ) (hh : 0 < h) : (humpKnot h hh).IsMorse :=
  ⟨fun _ s _ h0 => humpStrand_height_nondegenerate (1 / 2) (1 / 4) hh.ne' s h0,
    fun j => j.elim0⟩

end TangleB
