/-
Five triangulations of the 3-sphere related by a bubble move, a 2–3 move and a lune move.
-/
import Canon.Lemmas.SpineCalculus.MoveModels.Chart
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod

/-!
# Five triangulations of the sphere

In all five the first two coordinates of `ℝ⁴` are differences of labelled weights.

* `doubleB`: two tetrahedra with the vertices `0 1 2 3`, the last weight against the others.
* `bubbled`: the four tetrahedra after a bubble on the face `0 1 2`, with the new vertex `4`.
* `exchanged`: the five tetrahedra after a 2–3 move, with the new edge `3 4`.
* `doubleL`: two tetrahedra with the vertices `0 1 2 3`, the pair `2 3` against the pair `0 1`.
* `opened`: the four tetrahedra after a lune move on the two faces at the edge `0 1`; it has two
  edges `0 1` and two edges `2 3`.
-/

noncomputable section

open Equiv TuraevViro

namespace SpineCalculus.MoveModels

/-- The sign of a sheet: `1` for the first and `-1` for the second. -/
def sheetSign (c : Bool) : ℝ := if c then -1 else 1

/-- The least of the first three weights. -/
def low (y : Fin 5 → ℝ) : ℝ := min (y 0) (min (y 1) (y 2))

/-- The first three weights less their least, from their differences. -/
def rel (a b : ℝ) : Fin 3 → ℝ :=
  ![-(min 0 (min a b)), a - min 0 (min a b), b - min 0 (min a b)]

/-- The weights less their least are found from the differences. -/
theorem rel_sub (y : Fin 5 → ℝ) :
    rel (y 1 - y 0) (y 2 - y 0) = ![y 0 - low y, y 1 - low y, y 2 - low y] := by
  have h : min 0 (min (y 1 - y 0) (y 2 - y 0)) = low y - y 0 := by
    rw [low, min_sub_sub_right]
    exact (congrArg (min · _) (sub_self (y 0)).symm).trans (min_sub_sub_right _ _ _)
  funext i
  fin_cases i <;> simp [rel, h]

/-- The least weight is at most each of the three. -/
theorem low_le (y : Fin 5 → ℝ) : low y ≤ y 0 ∧ low y ≤ y 1 ∧ low y ≤ y 2 :=
  ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

/-- The least weight is one of the three. -/
theorem exists_low (y : Fin 5 → ℝ) : low y = y 0 ∨ low y = y 1 ∨ low y = y 2 := by
  unfold low
  rcases min_choice (y 0) (min (y 1) (y 2)) with h | h
  · exact Or.inl h
  · rcases min_choice (y 1) (y 2) with h' | h' <;> rw [h, h'] <;> simp

/-- Shifted differences are not negative and have the shift as least value. -/
theorem rel_props (a b : ℝ) : (∀ i, 0 ≤ rel a b i) ∧
    min (rel a b 0) (min (rel a b 1) (rel a b 2)) = 0 ∧ rel a b 1 - rel a b 0 = a ∧
      rel a b 2 - rel a b 0 = b := by
  have h0 := min_le_left (0 : ℝ) (min a b)
  have h1 := (min_le_right (0 : ℝ) (min a b)).trans (min_le_left a b)
  have h2 := (min_le_right (0 : ℝ) (min a b)).trans (min_le_right a b)
  refine ⟨fun i => ?_, ?_, by simp [rel], by simp [rel]⟩
  · fin_cases i <;> simp [rel]
  · simp only [rel, Matrix.cons_val]
    rw [← zero_sub, min_sub_sub_right, min_sub_sub_right, sub_self]

/-- Scaling the differences scales the shifted weights. -/
theorem rel_mul {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) (i : Fin 3) :
    rel (c * a) (c * b) i = c * rel a b i := by
  have h : min 0 (min (c * a) (c * b)) = c * min 0 (min a b) := by
    rw [mul_min_of_nonneg _ _ hc, mul_min_of_nonneg _ _ hc, mul_zero]
  fin_cases i <;> simp [rel, h] <;> ring

/-- A positive part scales. -/
theorem max_zero_mul {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : max (c * x) 0 = c * max x 0 := by
  rw [mul_max_of_nonneg _ _ hc, mul_zero]

/-- A negative part scales. -/
theorem max_neg_zero_mul {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    max (-(c * x)) 0 = c * max (-x) 0 := by
  rw [← mul_neg, max_zero_mul hc]

/-- The least weight scales. -/
theorem low_smul {c : ℝ} (hc : 0 ≤ c) (y : Fin 5 → ℝ) : low (c • y) = c * low y := by
  simp [low, mul_min_of_nonneg _ _ hc]

/-- A sheet sign has absolute value one. -/
theorem abs_sheetSign_mul (c : Bool) {x : ℝ} (hx : 0 ≤ x) : |sheetSign c * x| = x := by
  cases c <;> simp [sheetSign, abs_of_nonneg hx]

/-- A number is its absolute value with the sign of its sheet. -/
theorem sheetSign_mul_abs (z : ℝ) : sheetSign (decide (z < 0)) * |z| = z := by
  by_cases h : z < 0 <;> simp [sheetSign, h, abs_of_neg, abs_of_nonneg, not_lt.1]

/-- Different sheets agree only at zero. -/
theorem eq_zero_of_sheetSign {c d : Bool} {x : ℝ} (h : sheetSign c * x = sheetSign d * x)
    (hcd : c ≠ d) : x = 0 := by
  cases c <;> cases d <;> simp [sheetSign] at * <;> linarith

/-- A permutation given by its values and those of its inverse. -/
def permOfValues (f g : Fin 4 → Fin 4) (h : ∀ a, g (f a) = a) (h' : ∀ a, f (g a) = a) :
    Perm (Fin 4) :=
  ⟨f, g, h, h'⟩

/-! ### The doubles -/

/-- The vertices `0 1 2 3`. -/
def fourLabels : Fin 4 → Fin 5 := Fin.castSucc

/-- Only the label `4` is missed. -/
theorem eq_four_of_missed : ∀ k, (∀ a, fourLabels a ≠ k) → k = 4 := by decide

/-- The sheets of two tetrahedra glued side by side have a common zero weight. -/
theorem linked_double : ∀ (t t' : Bool) (S : Finset (Fin 5)),
    (t ≠ t' → (0 : Fin 5) ∉ S ∨ 1 ∉ S ∨ 2 ∉ S ∨ 3 ∉ S) →
      Linked (Equiv.prodComm (Fin 4) Bool) (fun _ => fourLabels) t t' S := by
  decide +kernel

/-- The double with the last weight against the others. -/
@[reducible] def doubleB : SphereChart Bool (Fin 4) where
  side := Equiv.prodComm (Fin 4) Bool
  perm _ := 1
  perm_apex _ := rfl
  lab _ := fourLabels
  lab_injective _ := Fin.castSucc_injective 4
  lab_perm _ _ _ := rfl
  vec c y := !₂[y 1 - y 0, y 2 - y 0, y 3 - low y, sheetSign c * min (low y) (y 3)]
  continuous_vec c := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp [low] <;> fun_prop)
  vec_smul t c y hc := by
    ext i
    fin_cases i <;> simp [low_smul hc, ← mul_min_of_nonneg _ _ hc] <;> ring
  coord u := ![|u 3| + max (-u 2) 0 + rel (u 0) (u 1) 0, |u 3| + max (-u 2) 0 + rel (u 0) (u 1) 1,
    |u 3| + max (-u 2) 0 + rel (u 0) (u 1) 2, |u 3| + max (u 2) 0, 0]
  coord_smul c v hc := by
    funext k
    fin_cases k <;>
      simp [abs_mul, abs_of_nonneg hc, rel_mul hc, max_zero_mul hc, max_neg_zero_mul hc] <;> ring
  coord_vec c y hy hsup := by
    have h4 : y 4 = 0 := hsup 4 (by decide)
    have hl : 0 ≤ low y := le_min (hy 0) (le_min (hy 1) (hy 2))
    funext k
    fin_cases k <;> simp [rel_sub, abs_sheetSign_mul _ (le_min hl (hy 3)), h4] <;>
      simp only [_root_.min_def, _root_.max_def] <;> split_ifs <;> linarith
  vec_face f y hy hsup h0 := by
    have hl : 0 ≤ low y := le_min (hy 0) (le_min (hy 1) (hy 2))
    have hm : min (low y) (y 3) = 0 := by
      refine le_antisymm ?_ (le_min hl (hy 3))
      obtain ⟨a, b, c⟩ := low_le y
      fin_cases f <;> simp [fourLabels] at h0 <;>
        linarith [min_le_left (low y) (y 3), min_le_right (low y) (y 3)]
    simp [hm]
  exists_tet w := by
    obtain ⟨hr, hmin, ha, hb⟩ := rel_props (w 0) (w 1)
    refine ⟨decide (w 3 < 0), fun k => ?_, fun k hk => ?_, ?_⟩
    · fin_cases k <;> simp <;>
        linarith [hr 0, hr 1, hr 2, abs_nonneg (w 3), le_max_right (-w 2) 0, le_max_right (w 2) 0]
    · rw [eq_four_of_missed k hk]; rfl
    · have hl : low ![|w 3| + max (-w 2) 0 + rel (w 0) (w 1) 0,
          |w 3| + max (-w 2) 0 + rel (w 0) (w 1) 1, |w 3| + max (-w 2) 0 + rel (w 0) (w 1) 2,
          |w 3| + max (w 2) 0, 0] = |w 3| + max (-w 2) 0 := by
        simp [low, min_add_add_left, hmin]
      ext i
      fin_cases i <;> simp [hl]
      · linarith [ha]
      · linarith [hb]
      · rcases le_total (w 2) 0 with h | h <;> simp [h] <;> exact sheetSign_mul_abs _
  sep t t' y hy hsup hsup' he S hS := linked_double t t' S fun hne => by
    have hl : 0 ≤ low y := le_min (hy 0) (le_min (hy 1) (hy 2))
    have he3 := congrArg (fun v : Space => v 3) he
    simp [-mul_eq_mul_right_iff] at he3
    have := eq_zero_of_sheetSign he3 hne
    rcases exists_low y with h | h | h <;> rcases min_choice (low y) (y 3) with h' | h' <;>
      simp_all

/-- The double with the pair `2 3` against the pair `0 1`. -/
@[reducible] def doubleL : SphereChart Bool (Fin 4) where
  side := Equiv.prodComm (Fin 4) Bool
  perm _ := 1
  perm_apex _ := rfl
  lab _ := fourLabels
  lab_injective _ := Fin.castSucc_injective 4
  lab_perm _ _ _ := rfl
  vec c y := !₂[y 0 - y 1, y 2 - y 3, min (y 2) (y 3) - min (y 0) (y 1),
    sheetSign c * min (min (y 0) (y 1)) (min (y 2) (y 3))]
  continuous_vec c := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)
  vec_smul t c y hc := by
    ext i
    fin_cases i <;> simp [← mul_min_of_nonneg _ _ hc] <;> ring
  coord u := ![|u 3| + max (-u 2) 0 + max (u 0) 0, |u 3| + max (-u 2) 0 + max (-u 0) 0,
    |u 3| + max (u 2) 0 + max (u 1) 0, |u 3| + max (u 2) 0 + max (-u 1) 0, 0]
  coord_smul c v hc := by
    funext k
    fin_cases k <;> simp [abs_mul, abs_of_nonneg hc, max_zero_mul hc, max_neg_zero_mul hc] <;> ring
  coord_vec c y hy hsup := by
    have h4 : y 4 = 0 := hsup 4 (by decide)
    funext k
    fin_cases k <;>
      simp [abs_sheetSign_mul _ (le_min (le_min (hy 0) (hy 1)) (le_min (hy 2) (hy 3))), h4] <;>
      simp only [_root_.min_def, _root_.max_def] <;> split_ifs <;> linarith
  vec_face f y hy hsup h0 := by
    have hm : min (min (y 0) (y 1)) (min (y 2) (y 3)) = 0 := by
      refine le_antisymm ?_ (le_min (le_min (hy 0) (hy 1)) (le_min (hy 2) (hy 3)))
      fin_cases f <;> simp [fourLabels] at h0 <;> simp [h0]
    simp [hm]
  exists_tet w := by
    refine ⟨decide (w 3 < 0), fun k => ?_, fun k hk => ?_, ?_⟩
    · fin_cases k <;> simp <;>
        linarith [abs_nonneg (w 3), le_max_right (-w 2) 0, le_max_right (w 2) 0,
          le_max_right (-w 1) 0, le_max_right (w 1) 0, le_max_right (-w 0) 0, le_max_right (w 0) 0]
    · rw [eq_four_of_missed k hk]; rfl
    · have h : ∀ a : ℝ, min (max a 0) (max (-a) 0) = 0 := fun a => by
        rcases le_total a 0 with h | h <;> simp [h]
      ext i
      fin_cases i <;> simp [min_add_add_left, h]
      · have : min (max (-w 2) 0) (max (w 2) 0) = 0 := by rw [min_comm]; exact h _
        rw [this, add_zero, sheetSign_mul_abs]
  sep t t' y hy hsup hsup' he S hS := linked_double t t' S fun hne => by
    have he3 := congrArg (fun v : Space => v 3) he
    simp [-mul_eq_mul_right_iff] at he3
    have := eq_zero_of_sheetSign he3 hne
    rcases min_choice (y 0) (y 1) with h | h <;> rcases min_choice (y 2) (y 3) with h₁ | h₁ <;>
      rcases min_choice (min (y 0) (y 1)) (min (y 2) (y 3)) with h' | h' <;> simp_all

/-! ### After the bubble -/

/-- The labels after the bubble: the first index says whether the tetrahedron has the new
vertex. -/
def bubbledLab (t : Bool × Bool) : Fin 4 → Fin 5 :=
  if t.1 then ![1, 0, 2, 4] else fourLabels

/-- The sides after the bubble. -/
def bubbledSide : (Bool × Fin 4) × Bool ≃ (Bool × Bool) × Fin 4 where
  toFun p := (if p.1.2 = 3 then (p.2, p.1.1) else (p.1.1, p.2), p.1.2)
  invFun q := if q.2 = 3 then ((q.1.2, q.2), q.1.1) else ((q.1.1, q.2), q.1.2)
  left_inv := by decide
  right_inv := by decide

/-- The gluings after the bubble. -/
def bubbledPerm (f : Bool × Fin 4) : Perm (Fin 4) :=
  if f.2 = 3 then Equiv.swap 0 1 else 1

/-- Tetrahedra after the bubble that share a point are linked. -/
theorem linked_bubbled : ∀ (t t' : Bool × Bool) (S : Finset (Fin 5)),
    S ⊆ Finset.univ.image (bubbledLab t) ∩ Finset.univ.image (bubbledLab t') →
      (t.2 ≠ t'.2 → (0 : Fin 5) ∉ S ∨ 1 ∉ S ∨ 2 ∉ S) →
        Linked bubbledSide bubbledLab t t' S := by
  decide +kernel

/-- The four tetrahedra after the bubble. -/
@[reducible] def bubbled : SphereChart (Bool × Bool) (Bool × Fin 4) where
  side := bubbledSide
  perm := bubbledPerm
  perm_apex := by decide
  lab := bubbledLab
  lab_injective := by unfold Function.Injective; decide
  lab_perm := by decide
  vec t y := !₂[y 1 - y 0, y 2 - y 0, y 3 - y 4, sheetSign t.2 * low y]
  continuous_vec c := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp [low] <;> fun_prop)
  vec_smul t c y hc := by
    ext i
    fin_cases i <;> simp [low_smul hc] <;> ring
  coord u := ![|u 3| + rel (u 0) (u 1) 0, |u 3| + rel (u 0) (u 1) 1, |u 3| + rel (u 0) (u 1) 2,
    max (u 2) 0, max (-u 2) 0]
  coord_smul c v hc := by
    funext k
    fin_cases k <;>
      simp [abs_mul, abs_of_nonneg hc, rel_mul hc, max_zero_mul hc, max_neg_zero_mul hc] <;> ring
  coord_vec c y hy hsup := by
    have hl : 0 ≤ low y := le_min (hy 0) (le_min (hy 1) (hy 2))
    obtain ⟨c, d⟩ := c
    funext k
    cases c
    · have h4 : y 4 = 0 := hsup 4 (by cases d <;> decide)
      fin_cases k <;> simp [rel_sub, abs_sheetSign_mul _ hl, h4, hy 3]
    · have h3 : y 3 = 0 := hsup 3 (by cases d <;> decide)
      fin_cases k <;> simp [rel_sub, abs_sheetSign_mul _ hl, h3, hy 4]
  vec_face f y hy hsup h0 := by
    obtain ⟨c, o⟩ := f
    have hl : 0 ≤ low y := le_min (hy 0) (le_min (hy 1) (hy 2))
    have hm : o ≠ 3 → low y = 0 := fun ho => by
      refine le_antisymm ?_ hl
      obtain ⟨a, b, e⟩ := low_le y
      cases c <;> fin_cases o <;>
        simp [bubbledSide, bubbledLab, fourLabels] at h0 ho <;> linarith
    by_cases ho : o = 3
    · subst ho; simp [bubbledSide]
    · simp [bubbledSide, ho, hm ho]
  exists_tet w := by
    obtain ⟨hr, hmin, ha, hb⟩ := rel_props (w 0) (w 1)
    refine ⟨(decide (w 2 < 0), decide (w 3 < 0)), fun k => ?_, fun k hk => ?_, ?_⟩
    · fin_cases k <;> simp <;>
        linarith [hr 0, hr 1, hr 2, abs_nonneg (w 3), le_max_right (-w 2) 0, le_max_right (w 2) 0]
    · have hmiss : ∀ (t : Bool × Bool) k, (∀ a, bubbledLab t a ≠ k) →
          k = if t.1 then 3 else 4 := by decide
      rw [hmiss _ k hk]
      by_cases h : w 2 < 0
      · simp [h, h.le]
      · simp [h, not_lt.1 h]
    · have hl : low ![|w 3| + rel (w 0) (w 1) 0, |w 3| + rel (w 0) (w 1) 1,
          |w 3| + rel (w 0) (w 1) 2, max (w 2) 0, max (-w 2) 0] = |w 3| := by
        simp [low, min_add_add_left, hmin]
      ext i
      fin_cases i <;> simp [hl, sheetSign_mul_abs]
      · linarith [ha]
      · linarith [hb]
  sep t t' y hy hsup hsup' he S hS := linked_bubbled t t' S
    (fun k hk => by
      rw [hS] at hk
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨not_forall_not.1 fun h => hk (hsup k h), not_forall_not.1 fun h => hk (hsup' k h)⟩)
    fun hne => by
      have he3 := congrArg (fun v : Space => v 3) he
      simp [-mul_eq_mul_right_iff] at he3
      have := eq_zero_of_sheetSign he3 hne
      rcases exists_low y with h | h | h <;> simp_all

/-! ### After the 2–3 move -/

/-- The labels after the exchange: three new tetrahedra, then the two kept ones. -/
def exchangedLab : Fin 5 → Fin 4 → Fin 5 :=
  ![![3, 0, 2, 4], ![1, 3, 2, 4], ![3, 1, 0, 4], ![0, 1, 2, 3], ![1, 0, 2, 4]]

/-- The sides after the exchange. -/
def exchangedSide : Fin 10 × Bool ≃ Fin 5 × Fin 4 where
  toFun p := if p.2 then
      ![(1, 0), (2, 1), (2, 2), (3, 1), (4, 0), (3, 0), (4, 1), (3, 2), (4, 2), (4, 3)] p.1
    else ![(0, 1), (0, 2), (1, 2), (0, 3), (0, 0), (1, 3), (1, 1), (2, 3), (2, 0), (3, 3)] p.1
  invFun q := ![![(4, false), (0, false), (1, false), (3, false)],
    ![(0, true), (6, false), (2, false), (5, false)],
    ![(8, false), (1, true), (2, true), (7, false)],
    ![(5, true), (3, true), (7, true), (9, false)],
    ![(4, true), (6, true), (8, true), (9, true)]] q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- The gluings after the exchange. -/
def exchangedPerm : Fin 10 → Perm (Fin 4) :=
  ![swap 0 1, swap 1 2, swap 0 1,
    permOfValues ![3, 0, 2, 1] ![1, 3, 2, 0] (by decide) (by decide), 1,
    permOfValues ![1, 3, 2, 0] ![3, 0, 2, 1] (by decide) (by decide), 1,
    permOfValues ![3, 1, 0, 2] ![2, 1, 3, 0] (by decide) (by decide),
    permOfValues ![2, 0, 1, 3] ![1, 2, 0, 3] (by decide) (by decide), swap 0 1]

/-- Tetrahedra after the exchange that share labels are linked. -/
theorem linked_exchanged : ∀ (t t' : Fin 5) (S : Finset (Fin 5)),
    S ⊆ Finset.univ.image (exchangedLab t) ∩ Finset.univ.image (exchangedLab t') →
      Linked exchangedSide exchangedLab t t' S := by
  decide +kernel

/-- The five tetrahedra after the 2–3 move. -/
@[reducible] def exchanged : SphereChart (Fin 5) (Fin 10) where
  side := exchangedSide
  perm := exchangedPerm
  perm_apex := by decide
  lab := exchangedLab
  lab_injective := by unfold Function.Injective; decide
  lab_perm := by decide
  vec _ y := !₂[y 1 - y 0, y 2 - y 0, y 3 - y 4, min (y 3) (y 4) - low y]
  continuous_vec c := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp [low] <;> fun_prop)
  vec_smul t c y hc := by
    ext i
    fin_cases i <;> simp [low_smul hc, ← mul_min_of_nonneg _ _ hc] <;> ring
  coord u := ![max (-u 3) 0 + rel (u 0) (u 1) 0, max (-u 3) 0 + rel (u 0) (u 1) 1,
    max (-u 3) 0 + rel (u 0) (u 1) 2, max (u 3) 0 + max (u 2) 0, max (u 3) 0 + max (-u 2) 0]
  coord_smul c v hc := by
    funext k
    fin_cases k <;> simp [rel_mul hc, max_zero_mul hc, max_neg_zero_mul hc] <;> ring
  coord_vec t y hy hsup := by
    have hl : 0 ≤ low y := le_min (hy 0) (le_min (hy 1) (hy 2))
    have hz : low y = 0 ∨ min (y 3) (y 4) = 0 := by
      obtain ⟨a, b, e⟩ := low_le y
      fin_cases t
      · have := hsup 1 (by decide); left; linarith
      · have := hsup 0 (by decide); left; linarith
      · have := hsup 2 (by decide); left; linarith
      · have := hsup 4 (by decide); right; simp [this, hy 3]
      · have := hsup 3 (by decide); right; simp [this, hy 4]
    funext k
    rcases hz with hz | hz <;> fin_cases k <;>
      simp [rel_sub, hz, hl, le_min (hy 3) (hy 4)] <;>
      rcases le_total (y 3) (y 4) with h | h <;> simp_all
  vec_face _ _ _ _ _ := rfl
  exists_tet w := by
    obtain ⟨hr, hmin, ha, hb⟩ := rel_props (w 0) (w 1)
    obtain ⟨t, ht⟩ : ∃ t : Fin 5, ∀ k, (∀ a, exchangedLab t a ≠ k) →
        ![max (-w 3) 0 + rel (w 0) (w 1) 0, max (-w 3) 0 + rel (w 0) (w 1) 1,
          max (-w 3) 0 + rel (w 0) (w 1) 2, max (w 3) 0 + max (w 2) 0,
          max (w 3) 0 + max (-w 2) 0] k = (0 : ℝ) := by
      have hmiss : ∀ (t k : Fin 5), (∀ a, exchangedLab t a ≠ k) →
          k = ![1, 0, 2, 4, 3] t := by decide
      rcases le_total 0 (w 3) with h | h
      · rcases min_choice (rel (w 0) (w 1) 0) (min (rel (w 0) (w 1) 1) (rel (w 0) (w 1) 2))
          with h' | h'
        · exact ⟨1, fun k hk => by obtain rfl := hmiss _ k hk; simp [h]; linarith⟩
        · rcases min_choice (rel (w 0) (w 1) 1) (rel (w 0) (w 1) 2) with h'' | h''
          · exact ⟨0, fun k hk => by obtain rfl := hmiss _ k hk; simp [h]; linarith⟩
          · exact ⟨2, fun k hk => by obtain rfl := hmiss _ k hk; simp [h]; linarith⟩
      · rcases le_total 0 (w 2) with h' | h'
        · exact ⟨3, fun k hk => by obtain rfl := hmiss _ k hk; simp [h, h']⟩
        · exact ⟨4, fun k hk => by obtain rfl := hmiss _ k hk; simp [h, h']⟩
    refine ⟨t, fun k => ?_, ht, ?_⟩
    · fin_cases k <;> simp <;>
        linarith [hr 0, hr 1, hr 2, le_max_right (-w 2) 0, le_max_right (w 2) 0,
          le_max_right (-w 3) 0, le_max_right (w 3) 0]
    · have hl : low ![max (-w 3) 0 + rel (w 0) (w 1) 0, max (-w 3) 0 + rel (w 0) (w 1) 1,
          max (-w 3) 0 + rel (w 0) (w 1) 2, max (w 3) 0 + max (w 2) 0,
          max (w 3) 0 + max (-w 2) 0] = max (-w 3) 0 := by
        simp [low, min_add_add_left, hmin]
      ext i
      fin_cases i <;> simp [hl, min_add_add_left]
      · linarith [ha]
      · linarith [hb]
      · rcases le_total (w 2) 0 with h | h <;> rcases le_total (w 3) 0 with h' | h' <;>
          simp [h, h']
  sep t t' y hy hsup hsup' _ S hS := linked_exchanged t t' S fun k hk => by
    rw [hS] at hk
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨not_forall_not.1 fun h => hk (hsup k h), not_forall_not.1 fun h => hk (hsup' k h)⟩

/-! ### After the lune move -/

/-- The sides after the lune move: the sides `2`, `3` change the first index, the others the
second. -/
def openedSide : (Bool × Fin 4) × Bool ≃ (Bool × Bool) × Fin 4 where
  toFun p := (if p.1.2 = 2 ∨ p.1.2 = 3 then (p.2, p.1.1) else (p.1.1, p.2), p.1.2)
  invFun q :=
    if q.2 = 2 ∨ q.2 = 3 then ((q.1.2, q.2), q.1.1) else ((q.1.1, q.2), q.1.2)
  left_inv := by decide
  right_inv := by decide

/-- Tetrahedra after the lune move that share a point are linked. -/
theorem linked_opened : ∀ (t t' : Bool × Bool) (S : Finset (Fin 5)),
    (t.1 ≠ t'.1 → (2 : Fin 5) ∉ S ∨ 3 ∉ S) → (t.2 ≠ t'.2 → (0 : Fin 5) ∉ S ∨ 1 ∉ S) →
      Linked openedSide (fun _ => fourLabels) t t' S := by
  decide +kernel

/-- The four tetrahedra after the lune move. -/
@[reducible] def opened : SphereChart (Bool × Bool) (Bool × Fin 4) where
  side := openedSide
  perm _ := 1
  perm_apex := by decide
  lab _ := fourLabels
  lab_injective _ := Fin.castSucc_injective 4
  lab_perm := by decide
  vec t y := !₂[y 0 - y 1, y 2 - y 3, sheetSign t.1 * min (y 2) (y 3),
    sheetSign t.2 * min (y 0) (y 1)]
  continuous_vec c := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)
  vec_smul t c y hc := by
    ext i
    fin_cases i <;> simp [← mul_min_of_nonneg _ _ hc] <;> ring
  coord u := ![|u 3| + max (u 0) 0, |u 3| + max (-u 0) 0,
    |u 2| + max (u 1) 0, |u 2| + max (-u 1) 0, 0]
  coord_smul c v hc := by
    funext k
    fin_cases k <;> simp [abs_mul, abs_of_nonneg hc, max_zero_mul hc, max_neg_zero_mul hc] <;> ring
  coord_vec c y hy hsup := by
    have h4 : y 4 = 0 := hsup 4 (by decide)
    funext k
    fin_cases k <;>
      simp [abs_sheetSign_mul _ (le_min (hy 0) (hy 1)),
        abs_sheetSign_mul _ (le_min (hy 2) (hy 3)), h4] <;>
      simp only [_root_.min_def, _root_.max_def] <;> split_ifs <;> linarith
  vec_face f y hy hsup h0 := by
    obtain ⟨c, o⟩ := f
    fin_cases o <;> simp [openedSide, fourLabels] at h0 <;>
      simp [openedSide, h0, hy 0, hy 1, hy 2, hy 3]
  exists_tet w := by
    refine ⟨(decide (w 2 < 0), decide (w 3 < 0)), fun k => ?_, fun k hk => ?_, ?_⟩
    · fin_cases k <;> simp <;>
        linarith [abs_nonneg (w 3), abs_nonneg (w 2),
          le_max_right (-w 1) 0, le_max_right (w 1) 0, le_max_right (-w 0) 0, le_max_right (w 0) 0]
    · rw [eq_four_of_missed k hk]; rfl
    · have h : ∀ a : ℝ, min (max a 0) (max (-a) 0) = 0 := fun a => by
        rcases le_total a 0 with h | h <;> simp [h]
      ext i
      fin_cases i <;> simp [min_add_add_left, h, sheetSign_mul_abs]
  sep t t' y hy hsup hsup' he S hS := linked_opened t t' S
    (fun hne => by
      have h := congrArg (fun v : Space => v 2) he
      simp [-mul_eq_mul_right_iff] at h
      have := eq_zero_of_sheetSign h hne
      rcases min_choice (y 2) (y 3) with h' | h' <;> simp_all)
    fun hne => by
      have h := congrArg (fun v : Space => v 3) he
      simp [-mul_eq_mul_right_iff] at h
      have := eq_zero_of_sheetSign h hne
      rcases min_choice (y 0) (y 1) with h' | h' <;> simp_all

end SpineCalculus.MoveModels
