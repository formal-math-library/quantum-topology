/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.ArcChain

/-!
# Cutting every arc of a chain into equal pieces

When every arc of a list of arcs is cut into `m` arcs of equal parameter length
(`Surface.subdivideArc`), the arc number `m * i + a` of the new list is the piece `a` of the arc
`i`.  If the arcs of the list are the consecutive arcs of a parametrised circle, of equal
length, then so are the arcs of the new list.

## Main statements

* `Surface.length_flatMap_subdivideArc`, `Surface.getElem_flatMap_subdivideArc`: the new list.
* `Surface.flatMap_subdivideArc_apply`: the new list runs along the same parametrised circle.
-/

open Set Function

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- Cutting every arc of a list into `m` pieces multiplies the length by `m`. -/
theorem length_flatMap_subdivideArc (m : ℕ) (l : List C(unitInterval, X)) :
    (l.flatMap (subdivideArc m)).length = m * l.length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.flatMap_cons, List.length_append, ih, length_subdivideArc, List.length_cons]
    ring

/-- The arc number `m * i + a` of the list of the pieces is the piece `a` of the arc `i`. -/
theorem getElem_flatMap_subdivideArc {m : ℕ} (l : List C(unitInterval, X)) {i a : ℕ}
    (hi : i < l.length) (ha : a < m)
    (h : m * i + a < (l.flatMap (subdivideArc m)).length) :
    (l.flatMap (subdivideArc m))[m * i + a] = l[i].comp (subInterval m a ha) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons c l ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [length_subdivideArc]; exact ha)]
      exact getElem_subdivideArc ha
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      have h' : m * i + a < (l.flatMap (subdivideArc m)).length := by
        rw [length_flatMap_subdivideArc]
        calc m * i + a < m * i + m := by omega
          _ = m * (i + 1) := by ring
          _ ≤ m * l.length := Nat.mul_le_mul_left m hi'
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [length_subdivideArc]; nlinarith)]
      simp only [length_subdivideArc]
      have e : m * (i + 1) + a - m = m * i + a := by
        rw [Nat.mul_succ]
        omega
      rw [← ih hi' h']
      congr 1

/-- If the arcs of a list are the consecutive arcs of equal length of a parametrised circle `F`,
then so are their pieces. -/
theorem flatMap_subdivideArc_apply {m : ℕ} (hm : 0 < m) (l : List C(unitInterval, X))
    (F : Circle → X)
    (hl : ∀ (i : ℕ) (hi : i < l.length) (s : unitInterval),
      l[i] s = F (Circle.exp (2 * Real.pi * ((i : ℝ) + s) / l.length)))
    (k : ℕ) (hk : k < (l.flatMap (subdivideArc m)).length) (s : unitInterval) :
    (l.flatMap (subdivideArc m))[k] s =
      F (Circle.exp (2 * Real.pi * ((k : ℝ) + s) / (l.flatMap (subdivideArc m)).length)) := by
  have hlen := length_flatMap_subdivideArc m l
  have hk' : k < m * l.length := hlen ▸ hk
  have hi : k / m < l.length := Nat.div_lt_of_lt_mul hk'
  have ha : k % m < m := Nat.mod_lt k hm
  have hdm : m * (k / m) + k % m = k := Nat.div_add_mod k m
  have h1 := getElem_flatMap_subdivideArc l hi ha (by rw [hdm]; exact hk)
  have h2 : (l.flatMap (subdivideArc m))[k] = l[k / m].comp (subInterval m (k % m) ha) := by
    rw [← h1]
    congr 1
    exact hdm.symm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hl0 : (l.length : ℝ) ≠ 0 := by
    have : 0 < l.length := Nat.zero_lt_of_lt hi
    exact_mod_cast this.ne'
  rw [h2, ContinuousMap.comp_apply, hl _ hi, hlen, coe_subInterval]
  congr 2
  have hk'' : (k : ℝ) = m * ((k / m : ℕ) : ℝ) + ((k % m : ℕ) : ℝ) := by exact_mod_cast hdm.symm
  rw [hk'']
  push_cast
  field_simp
  ring

/-- The pieces of the arcs of a parametrised circle, each with a label: the list of the pairs
runs along the circle and has the given labels. -/
theorem zip_flatMap_subdivideArc {m : ℕ} (hm : 0 < m) (l : List C(unitInterval, X))
    (F : Circle → X)
    (hl : ∀ (i : ℕ) (hi : i < l.length) (s : unitInterval),
      l[i] s = F (Circle.exp (2 * Real.pi * ((i : ℝ) + s) / l.length)))
    {W : Type*} (ws : List W) (hws : ws.length = m * l.length) :
    ((l.flatMap (subdivideArc m)).zip ws).length = m * l.length ∧
      ((l.flatMap (subdivideArc m)).zip ws).map Prod.snd = ws ∧
      ∀ (k : ℕ) (hk : k < ((l.flatMap (subdivideArc m)).zip ws).length) (s : unitInterval),
        ((l.flatMap (subdivideArc m)).zip ws)[k].1 s = F (Circle.exp
          (2 * Real.pi * ((k : ℝ) + s) / ((l.flatMap (subdivideArc m)).zip ws).length)) := by
  have hlen := length_flatMap_subdivideArc m l
  have hz : ((l.flatMap (subdivideArc m)).zip ws).length = m * l.length := by
    rw [List.length_zip, hlen, hws, min_self]
  refine ⟨hz, List.map_snd_zip (by rw [hlen, hws]), fun k hk s => ?_⟩
  rw [List.getElem_zip, hz, ← hlen]
  exact flatMap_subdivideArc_apply hm l F hl k (by rw [hlen, ← hz]; exact hk) s

end Surface
