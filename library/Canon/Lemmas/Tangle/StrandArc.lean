/-
Strands of a tangle: arcs along which the height is strictly monotone.
-/
import Canon.Lemmas.Tangle.MorseOne
import Canon.Lemmas.Tangle.IdentityLaw

/-!
# Strands of a tangle

An arc of a tangle is a strand (`TangleB.IsStrandArc`) when its velocity is never horizontal.  A
strand runs from one face of the box to the other, meets every level of the box, and meets it
once.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The derivative of the height along an arc is the vertical coordinate of the velocity. -/
theorem hasDerivAt_arc_snd_snd (T : TangleB a c) (i : Fin a) (t : ℝ) :
    HasDerivAt (fun s => (T.arc i s).2.2) (deriv (T.arc i) t).2.2 t :=
  ((((T.arc_contDiff i).differentiable (by simp)) t).hasDerivAt).snd.snd

/-- The height along an arc is continuous. -/
theorem continuous_arc_height (T : TangleB a c) (i : Fin a) :
    Continuous fun s => (T.arc i s).2.2 :=
  continuous_snd.comp (continuous_snd.comp (T.arc_contDiff i).continuous)

/-- The vertical coordinate of the velocity of an arc is continuous. -/
theorem continuous_deriv_arc_height (T : TangleB a c) (i : Fin a) :
    Continuous fun t => (deriv (T.arc i) t).2.2 :=
  continuous_snd.comp (continuous_snd.comp ((T.arc_contDiff i).continuous_deriv (by simp)))

/-- An arc along which the velocity is never horizontal is a strand: its height is strictly
monotone. -/
theorem exists_isStrandArc (T : TangleB a c) (i : Fin a)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2.2 ≠ 0) : ∃ d, T.IsStrandArc i d := by
  rcases forall_pos_or_forall_neg_of_ne_zero (T.continuous_deriv_arc_height i) h with hp | hn
  · exact ⟨false, fun t ht => by simpa using hp t ht⟩
  · exact ⟨true, fun t ht => by simpa using hn t ht⟩

/-- The height increases strictly along a strand directed upwards. -/
theorem IsStrandArc.strictMonoOn {T : TangleB a c} {i : Fin a} (h : T.IsStrandArc i false) :
    StrictMonoOn (fun s => (T.arc i s).2.2) (Icc (0 : ℝ) 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) (T.continuous_arc_height i).continuousOn
    fun t ht => by
      rw [(T.hasDerivAt_arc_snd_snd i t).deriv]
      simpa using h t (interior_subset ht)

/-- The height decreases strictly along a strand directed downwards. -/
theorem IsStrandArc.strictAntiOn {T : TangleB a c} {i : Fin a} (h : T.IsStrandArc i true) :
    StrictAntiOn (fun s => (T.arc i s).2.2) (Icc (0 : ℝ) 1) :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 1) (T.continuous_arc_height i).continuousOn
    fun t ht => by
      rw [(T.hasDerivAt_arc_snd_snd i t).deriv]
      simpa using h t (interior_subset ht)

/-- The direction of a strand is determined by the arc. -/
theorem IsStrandArc.unique {T : TangleB a c} {i : Fin a} {d d' : Bool} (h : T.IsStrandArc i d)
    (h' : T.IsStrandArc i d') : d = d' := by
  have h0 := h 0 (left_mem_Icc.2 zero_le_one)
  have h0' := h' 0 (left_mem_Icc.2 zero_le_one)
  cases d <;> cases d' <;> simp_all <;> linarith

/-- The height is injective along a strand. -/
theorem IsStrandArc.eq_of_height_eq {T : TangleB a c} {i : Fin a} {d : Bool}
    (h : T.IsStrandArc i d) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (he : (T.arc i t).2.2 = (T.arc i t').2.2) : t = t' := by
  cases d
  · exact h.strictMonoOn.injOn ht ht' he
  · exact h.strictAntiOn.injOn ht ht' he

/-- A strand directed downwards starts on the top face and ends on the bottom face, and a strand
directed upwards starts on the bottom face and ends on the top face. -/
theorem IsStrandArc.height_zero_one {T : TangleB a c} {i : Fin a} {d : Bool}
    (h : T.IsStrandArc i d) : (T.arc i 0).2.2 = (if d = true then T.height else 0) ∧
      (T.arc i 1).2.2 = if d = true then 0 else T.height := by
  have h0 := (T.arc_zero_mem i).2.2.2
  have h1 := (T.arc_one_mem i).2.2.2
  have hpos := T.height_pos
  cases d
  · have hlt : (T.arc i 0).2.2 < (T.arc i 1).2.2 :=
      h.strictMonoOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] at hlt <;>
      first | exact absurd hlt (lt_irrefl _) | exact absurd hlt (lt_asymm hpos) | simp [h0, h1]
  · have hlt : (T.arc i 1).2.2 < (T.arc i 0).2.2 :=
      h.strictAntiOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] at hlt <;>
      first | exact absurd hlt (lt_irrefl _) | exact absurd hlt (lt_asymm hpos) | simp [h0, h1]

/-- A strand directed downwards starts on the top face, and a strand directed upwards on the
bottom face. -/
theorem IsStrandArc.height_zero {T : TangleB a c} {i : Fin a} {d : Bool}
    (h : T.IsStrandArc i d) : (T.arc i 0).2.2 = if d = true then T.height else 0 :=
  h.height_zero_one.1

/-- A strand directed downwards ends on the bottom face, and a strand directed upwards on the
top face. -/
theorem IsStrandArc.height_one {T : TangleB a c} {i : Fin a} {d : Bool}
    (h : T.IsStrandArc i d) : (T.arc i 1).2.2 = if d = true then 0 else T.height :=
  h.height_zero_one.2

/-- A strand meets every level of the box. -/
theorem IsStrandArc.exists_height_eq {T : TangleB a c} {i : Fin a} {d : Bool}
    (h : T.IsStrandArc i d) {z : ℝ} (hz : z ∈ Icc 0 T.height) :
    ∃ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = z := by
  have hc : ContinuousOn (fun s => (T.arc i s).2.2) (Icc (0 : ℝ) 1) :=
    (T.continuous_arc_height i).continuousOn
  have h0 := h.height_zero
  have h1 := h.height_one
  cases d
  · have := intermediate_value_Icc zero_le_one hc
    simp only [Bool.false_eq_true, if_false] at h0 h1
    rw [h0, h1] at this
    exact this hz
  · have := intermediate_value_Icc' zero_le_one hc
    simp only [if_true] at h0 h1
    rw [h0, h1] at this
    exact this hz

end TangleB
