/-
Layered drawings moved by a translation or a half turn of the plane, and segments on two sides of
a line.
-/
import Canon.Lemmas.Diagram.Realization.Straight
import Mathlib.Tactic.LinearCombination

/-!
# Placed drawings

A layered drawing of a state keeps its properties when it is translated or turned by a half turn
of the plane.  This file records those that are needed to glue two such drawings, and the facts
about segments that lie on the two sides of a line or are parallel to the axes.

* `StandardForms.TuraevGenusZero.place`: a translation, or a half turn followed by one.
* `StandardForms.TuraevGenusZero.meet_seg_place`, `meet_seg_diagonal_place`,
  `meet_diagonals_place`, `parallelogram_place`: the properties of a placed drawing.
* `StandardForms.TuraevGenusZero.ends_of_snd_le`: segments on the two sides of a line.
-/

open Diagram Diagram.Realization
open Diagram.PD (segPoint)

namespace StandardForms.TuraevGenusZero

/-- The integer point `P` multiplied by `ε` and moved by `a`. -/
def place (ε : ℤ) (a P : ℤ × ℤ) : ℤ × ℤ := (a.1 + ε * P.1, a.2 + ε * P.2)

variable {ε : ℤ} {a : ℤ × ℤ}

/-- Placing keeps different points different. -/
theorem place_injective (hε : ε ≠ 0) : Function.Injective (place ε a) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  simp only [place, Prod.mk.injEq, add_right_inj] at h
  exact Prod.ext (mul_left_cancel₀ hε h.1) (mul_left_cancel₀ hε h.2)

/-- A point of a placed segment is the placed point of the segment. -/
theorem segPoint_place (P Q : ℤ × ℤ) (t : ℝ) :
    segPoint (realPoint (place ε a P)) (realPoint (place ε a Q)) t =
      ((a.1 : ℝ) + ε * (segPoint (realPoint P) (realPoint Q) t).1,
        (a.2 : ℝ) + ε * (segPoint (realPoint P) (realPoint Q) t).2) := by
  simp only [segPoint, realPoint, place, Int.cast_add, Int.cast_mul]
  exact Prod.ext (by simp only; ring) (by simp only; ring)

/-- Two placed segments meet only where the segments meet. -/
theorem segPoint_eq_of_place (hε : ε ≠ 0) {P Q P' Q' : ℤ × ℤ} {t t' : ℝ}
    (h : segPoint (realPoint (place ε a P)) (realPoint (place ε a Q)) t =
      segPoint (realPoint (place ε a P')) (realPoint (place ε a Q')) t') :
    segPoint (realPoint P) (realPoint Q) t = segPoint (realPoint P') (realPoint Q') t' := by
  rw [segPoint_place, segPoint_place, Prod.mk.injEq, add_right_inj, add_right_inj] at h
  have hε' : (ε : ℝ) ≠ 0 := by exact_mod_cast hε
  exact Prod.ext (mul_left_cancel₀ hε' h.1) (mul_left_cancel₀ hε' h.2)

section Drawing

variable {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {A : Finset (Fin n)}
  {L : List (Fin n × ZMod 4)} {H : ℤ} {path : Fin n × ZMod 4 → List (ℤ × ℤ)}
  {corner : Fin n → ℤ × ℤ} {turn : Fin n → ZMod 4}

/-- Two segments of a placed drawing meet at most in a common end, unless they are the same. -/
theorem meet_seg_place (h : IsStateDrawing edge A L H path corner turn) (hε : ε ≠ 0)
    {d d' : Fin n × ZMod 4} {P Q P' Q' : ℤ × ℤ} (hi : [P, Q] <:+: (path d).map (place ε a))
    (hi' : [P', Q'] <:+: (path d').map (place ε a)) {t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht' : t' ∈ Set.Icc (0 : ℝ) 1)
    (heq : segPoint (realPoint P) (realPoint Q) t = segPoint (realPoint P') (realPoint Q') t') :
    (P = P' ∧ Q = Q') ∨ (P = Q' ∧ Q = P') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1)) := by
  obtain ⟨l, hl, e⟩ := List.infix_map_iff.1 hi
  obtain ⟨l', hl', e'⟩ := List.infix_map_iff.1 hi'
  obtain ⟨p, q, rfl⟩ : ∃ p q, l = [p, q] := List.length_eq_two.1 (by
    have := congrArg List.length e
    simpa using this.symm)
  obtain ⟨p', q', rfl⟩ : ∃ p q, l' = [p, q] := List.length_eq_two.1 (by
    have := congrArg List.length e'
    simpa using this.symm)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e e'
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨rfl, rfl⟩ := e'
  rcases h.meet_seg hl hl' ht ht' (segPoint_eq_of_place hε heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | e
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr e)

/-- A segment and a diagonal of a placed drawing meet at most in a common end. -/
theorem meet_seg_diagonal_place (h : IsStateDrawing edge A L H path corner turn) (hε : ε ≠ 0)
    {d : Fin n × ZMod 4} {P Q : ℤ × ℤ} (hi : [P, Q] <:+: (path d).map (place ε a))
    {c : Fin n} (hc : c ∈ A) {j : ZMod 4} {B T : ℤ × ℤ} (hB : (path (c, j)).head? = some B)
    (hT : (path (c, j + 2)).head? = some T) {t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht' : t' ∈ Set.Icc (0 : ℝ) 1)
    (heq : segPoint (realPoint P) (realPoint Q) t =
      segPoint (realPoint (place ε a B)) (realPoint (place ε a T)) t') :
    (t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) := by
  obtain ⟨l, hl, e⟩ := List.infix_map_iff.1 hi
  obtain ⟨p, q, rfl⟩ : ∃ p q, l = [p, q] := List.length_eq_two.1 (by
    have := congrArg List.length e
    simpa using this.symm)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl⟩ := e
  have heq' := segPoint_eq_of_place hε heq
  obtain ⟨B', T', hBT, ⟨hb, hT'⟩ | ⟨hT', hb⟩⟩ := h.exists_diagonal hc j
  · obtain rfl := Option.some.inj (hb.symm.trans hB)
    obtain rfl := Option.some.inj (hT'.symm.trans hT)
    exact h.meet_seg_diagonal hl hc hBT ht ht' heq'
  · obtain rfl := Option.some.inj (hT'.symm.trans hB)
    obtain rfl := Option.some.inj (hb.symm.trans hT)
    rw [segPoint_comm (realPoint T')] at heq'
    have := h.meet_seg_diagonal hl hc hBT ht (flip_mem_Icc ht') heq'
    exact ⟨this.1, end_of_flip this.2⟩

/-- The ends of two opposite darts at a crossing lie on the two levels of its square. -/
theorem snd_heads (h : IsStateDrawing edge A L H path corner turn) {c : Fin n} (hc : c ∈ A)
    {j : ZMod 4} {B T : ℤ × ℤ} (hB : (path (c, j)).head? = some B)
    (hT : (path (c, j + 2)).head? = some T) :
    (B.2 = (corner c).2 ∧ T.2 = (corner c).2 + 1) ∨
      (B.2 = (corner c).2 + 1 ∧ T.2 = (corner c).2) := by
  obtain ⟨B', T', hBT, ⟨hb, hT'⟩ | ⟨hT', hb⟩⟩ := h.exists_diagonal hc j
  · obtain rfl := Option.some.inj (hb.symm.trans hB)
    obtain rfl := Option.some.inj (hT'.symm.trans hT)
    rcases hBT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inl ⟨rfl, rfl⟩
  · obtain rfl := Option.some.inj (hT'.symm.trans hB)
    obtain rfl := Option.some.inj (hb.symm.trans hT)
    rcases hBT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inr ⟨rfl, rfl⟩

/-- The diagonals at two crossings of a placed drawing meet at most in a common end. -/
theorem meet_diagonals_place (h : IsStateDrawing edge A L H path corner turn) (hε : ε ≠ 0)
    {c c' : Fin n} (hc : c ∈ A) (hc' : c' ∈ A) (hne : c ≠ c') {j j' : ZMod 4}
    {B T B' T' : ℤ × ℤ} (hB : (path (c, j)).head? = some B)
    (hT : (path (c, j + 2)).head? = some T) (hB' : (path (c', j')).head? = some B')
    (hT' : (path (c', j' + 2)).head? = some T') {t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht' : t' ∈ Set.Icc (0 : ℝ) 1)
    (heq : segPoint (realPoint (place ε a B)) (realPoint (place ε a T)) t =
      segPoint (realPoint (place ε a B')) (realPoint (place ε a T')) t') :
    (t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) := by
  have heq' := congrArg Prod.snd (segPoint_eq_of_place hε heq)
  have hlev : (corner c).2 ≠ (corner c').2 := fun e => hne (h.corner_inj c hc c' hc' e)
  rcases snd_heads h hc hB hT with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    rcases snd_heads h hc' hB' hT' with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
    simp only [segPoint, realPoint, e1, e2, e3, e4, Int.cast_add, Int.cast_one] at heq'
  · exact meet_levels hlev ht ht' (by linarith)
  · have := meet_levels hlev ht (flip_mem_Icc ht') (by linarith)
    exact ⟨this.1, end_of_flip this.2⟩
  · have := meet_levels hlev (flip_mem_Icc ht) ht' (by linarith)
    exact ⟨end_of_flip this.1, this.2⟩
  · have := meet_levels hlev (flip_mem_Icc ht) (flip_mem_Icc ht') (by linarith)
    exact ⟨end_of_flip this.1, end_of_flip this.2⟩

/-- The placed ends of the four darts of a crossing are the corners of a parallelogram, met
counterclockwise. -/
theorem parallelogram_place (h : IsStateDrawing edge A L H path corner turn)
    (hε : ε = 1 ∨ ε = -1) {c : Fin n} (hc : c ∈ A) (X : ZMod 4 → ℝ × ℝ)
    (hX : ∀ (j : ZMod 4) (P : ℤ × ℤ), (path (c, j)).head? = some P →
      X j = realPoint (place ε a P)) :
    X 0 + X 2 = X 1 + X 3 ∧
      0 < ((X 0).1 - (X 2).1) * ((X 1).2 - (X 3).2) -
        ((X 0).2 - (X 2).2) * ((X 1).1 - (X 3).1) := by
  obtain ⟨h1, h2, h3, h0⟩ := h.corner_eq c hc
  obtain ⟨Y, hY⟩ : ∃ Y : ZMod 4 → ℝ × ℝ,
      Y = fun j => ((ε : ℝ) * ((X j).1 - a.1), (ε : ℝ) * ((X j).2 - a.2)) := ⟨_, rfl⟩
  have hεε : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> simp
  have key : ∀ (j : ZMod 4) (P : ℤ × ℤ), (path (c, j)).head? = some P → Y j = realPoint P := by
    intro j P hP
    rw [hY]
    simp only [hX j P hP, realPoint, place, Int.cast_add, Int.cast_mul]
    refine Prod.ext ?_ ?_
    · simp only
      linear_combination (P.1 : ℝ) * hεε
    · simp only
      linear_combination (P.2 : ℝ) * hεε
  obtain ⟨e, epos⟩ := parallelogram_of_turn Y (turn c) (corner c).1 (corner c).2 (key _ _ h1)
    ((key _ _ h2).trans (by simp [realPoint])) ((key _ _ h3).trans (by simp [realPoint]))
    ((key _ _ h0).trans (by simp [realPoint]))
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [hY, Prod.fst_add, Prod.snd_add] at e1 e2 epos
  rcases hε with rfl | rfl <;> push_cast at e1 e2 epos
  all_goals
    refine ⟨Prod.ext ?_ ?_, ?_⟩
    · simp only [Prod.fst_add]; linarith
    · simp only [Prod.snd_add]; linarith
    · nlinarith

end Drawing

/-! ### Segments and lines -/

/-- The height of a point of a segment is at most the bound of the heights of its ends. -/
theorem segPoint_snd_le {P Q : ℝ × ℝ} {t c : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hP : P.2 ≤ c)
    (hQ : Q.2 ≤ c) : (segPoint P Q t).2 ≤ c := by
  simp only [segPoint]
  nlinarith [ht.1, ht.2]

/-- The height of a point of a segment is at least the bound of the heights of its ends. -/
theorem le_segPoint_snd {P Q : ℝ × ℝ} {t c : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hP : c ≤ P.2)
    (hQ : c ≤ Q.2) : c ≤ (segPoint P Q t).2 := by
  simp only [segPoint]
  nlinarith [ht.1, ht.2]

/-- Two segments on the two sides of a horizontal line, neither of them in the line, meet at most
in ends of both. -/
theorem ends_of_snd_le {P Q P' Q' : ℤ × ℤ} {c : ℤ} (hP : P.2 ≤ c) (hQ : Q.2 ≤ c)
    (hP' : c ≤ P'.2) (hQ' : c ≤ Q'.2) (hne : P.2 ≠ c ∨ Q.2 ≠ c) (hne' : P'.2 ≠ c ∨ Q'.2 ≠ c)
    {t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ht' : t' ∈ Set.Icc (0 : ℝ) 1)
    (heq : segPoint (realPoint P) (realPoint Q) t = segPoint (realPoint P') (realPoint Q') t') :
    (t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) := by
  have key : ∀ (u v : ℤ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ u → 0 ≤ v → (u ≠ 0 ∨ v ≠ 0) →
      (1 - s) * (u : ℝ) + s * v = 0 → s = 0 ∨ s = 1 := by
    intro u v s hs hu hv huv e
    have hu' : (0 : ℝ) ≤ u := by exact_mod_cast hu
    have hv' : (0 : ℝ) ≤ v := by exact_mod_cast hv
    have e1 := mul_nonneg (sub_nonneg.2 hs.2) hu'
    have e2 := mul_nonneg hs.1 hv'
    rcases huv with h | h
    · have : (1 - s) * (u : ℝ) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact Or.inr (by linarith)
      · exact absurd (by exact_mod_cast h') h
    · have : s * (v : ℝ) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact Or.inl h'
      · exact absurd (by exact_mod_cast h') h
  have hy := congrArg Prod.snd heq
  have hle := segPoint_snd_le (P := realPoint P) (Q := realPoint Q) ht (c := (c : ℝ))
    (by simpa [realPoint] using (Int.cast_le (R := ℝ)).2 hP)
    (by simpa [realPoint] using (Int.cast_le (R := ℝ)).2 hQ)
  have hge := le_segPoint_snd (P := realPoint P') (Q := realPoint Q') ht' (c := (c : ℝ))
    (by simpa [realPoint] using (Int.cast_le (R := ℝ)).2 hP')
    (by simpa [realPoint] using (Int.cast_le (R := ℝ)).2 hQ')
  constructor
  · refine key (c - P.2) (c - Q.2) t ht (by omega) (by omega) (by omega) ?_
    simp only [segPoint, realPoint] at hy hle hge
    push_cast
    linarith
  · refine key (P'.2 - c) (Q'.2 - c) t' ht' (by omega) (by omega) (by omega) ?_
    simp only [segPoint, realPoint] at hy hle hge
    push_cast
    linarith

/-- A horizontal and a vertical segment, each with an end in the line of the other, meet at most
in ends of both. -/
theorem ends_of_perpendicular {P Q P' Q' : ℤ × ℤ} (hv : P.1 = Q.1) (hh : P'.2 = Q'.2)
    (hne : P.2 ≠ Q.2) (hne' : P'.1 ≠ Q'.1) (hy : P'.2 = P.2 ∨ P'.2 = Q.2)
    (hx : P.1 = P'.1 ∨ P.1 = Q'.1) {t t' : ℝ}
    (heq : segPoint (realPoint P) (realPoint Q) t = segPoint (realPoint P') (realPoint Q') t') :
    (t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) := by
  have hxe := congrArg Prod.fst heq
  have hye := congrArg Prod.snd heq
  simp only [segPoint, realPoint] at hxe hye
  rw [← hh, sub_self, mul_zero, add_zero] at hye
  rw [← hv, sub_self, mul_zero, add_zero] at hxe
  have hd : (Q.2 : ℝ) - P.2 ≠ 0 := sub_ne_zero.2 fun e => hne (by exact_mod_cast e.symm)
  have hd' : (Q'.1 : ℝ) - P'.1 ≠ 0 := sub_ne_zero.2 fun e => hne' (by exact_mod_cast e.symm)
  constructor
  · rcases hy with e | e
    · rw [e] at hye
      exact Or.inl ((mul_eq_zero.1 (show t * ((Q.2 : ℝ) - P.2) = 0 by linarith)).resolve_right hd)
    · rw [e] at hye
      refine Or.inr ?_
      have := (mul_eq_zero.1 (show (t - 1) * ((Q.2 : ℝ) - P.2) = 0 by linarith)).resolve_right hd
      linarith
  · rcases hx with e | e
    · rw [e] at hxe
      exact Or.inl
        ((mul_eq_zero.1 (show t' * ((Q'.1 : ℝ) - P'.1) = 0 by linarith)).resolve_right hd')
    · rw [e] at hxe
      refine Or.inr ?_
      have := (mul_eq_zero.1
        (show (t' - 1) * ((Q'.1 : ℝ) - P'.1) = 0 by linarith)).resolve_right hd'
      linarith

end StandardForms.TuraevGenusZero
