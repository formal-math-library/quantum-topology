/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.WordEval

/-!
# A planar star algebra with two different traces

Two vertices are joined by two edges whose weights are inverse to each other.  A bend of a string
is weighted by `2` or by `1 / 2`, according to its edge and to the shading of the region outside
it.  A loop is balanced when its product of these numbers is one.  The functions on balanced
loops form a planar star algebra with lines as spaces without points, loop value `17 / 4` and
positive trace, whose two traces differ: it is the planar algebra of a subfactor that is not
extremal.

## Main definitions

* `PlanarEmbedding.Twisted.starCalculus`: the functions on balanced loops with their operations.
* `PlanarEmbedding.Twisted.operations`: the planar star algebra.

## Main results

* `PlanarEmbedding.Twisted.isPlanarStarAlgebra`: the axioms and the loop value.
* `PlanarEmbedding.Twisted.eval_closeRight_edgeBox`, `eval_closeLeft_edgeBox`: the two closures of
  one box differ.
* `PlanarEmbedding.Twisted.exists_closure_star_mul_pos`: the closure of `star x * x` is positive.
-/

noncomputable section

open scoped ComplexConjugate

namespace PlanarEmbedding.Twisted

/-- The sign of a strand carrying the edge `d` to the right of a region of shading `t`. -/
def sgn (t d : Bool) : ℤ :=
  if t = d then 1 else -1

/-- Seen from the other side the sign changes. -/
theorem sgn_not (t d : Bool) : sgn (!t) d = -sgn t d := by
  cases t <;> cases d <;> rfl

/-- The total sign of the strands of a list, the region on their left having shading `t`. -/
def charge : Bool → List Bool → ℤ
  | _, [] => 0
  | t, d :: l => sgn t d + charge (!t) l

/-- Passing one point at the front. -/
theorem shade_not (t : Bool) (n : ℕ) : shade (!t) n = shade t (n + 1) := by
  rw [Nat.add_comm, shade_add]; rfl

/-- The total sign of a concatenation. -/
theorem charge_append (t : Bool) (u v : List Bool) :
    charge t (u ++ v) = charge t u + charge (shade t u.length) v := by
  induction u generalizing t with
  | nil => simp [charge]
  | cons d u ih => simp [charge, ih, shade_not, add_assoc]

/-- Two strands with one edge cancel. -/
theorem charge_pair (t d : Bool) (r : List Bool) : charge t (d :: d :: r) = charge t r := by
  simp [charge, sgn_not]

/-- The total sign of a list read backwards. -/
theorem charge_reverse (t : Bool) (l : List Bool) :
    charge t l.reverse = charge (shade t (l.length + 1)) l := by
  induction l generalizing t with
  | nil => rfl
  | cons d l ih =>
    rw [List.reverse_cons, charge_append, ih, List.length_reverse, List.length_cons,
      shade_succ t (l.length + 1), shade_succ t l.length]
    simp [charge, add_comm]

/-- The weight of a bend of a strand with edge `d`, the outer region having shading `t`. -/
def wt (t d : Bool) : ℂ :=
  (2 : ℂ) ^ sgn t d

/-- The two weights of a strand are inverse to each other. -/
theorem wt_mul_wt_not (t d : Bool) : wt t d * wt (!t) d = 1 := by
  rw [wt, wt, ← zpow_add₀ two_ne_zero, sgn_not, add_neg_cancel, zpow_zero]

/-- The weights are real. -/
theorem conj_wt (t d : Bool) : conj (wt t d) = wt t d := by
  simp [wt, map_ofNat]

/-- The squared weights add up to `17 / 4` in each shading. -/
theorem sum_wt_mul_wt (t : Bool) : ∑ d, wt t d * wt t d = ((17 / 4 : ℝ) : ℂ) := by
  rw [Fintype.sum_bool]
  cases t <;> simp [wt, sgn] <;> norm_num

/-- The weight of a list of strands. -/
def listWt (t : Bool) (l : List Bool) : ℂ :=
  (2 : ℂ) ^ charge t l

/-- The weight of no strand. -/
theorem listWt_nil (t : Bool) : listWt t [] = 1 := rfl

/-- The weight of a list with a first strand. -/
theorem listWt_cons (t d : Bool) (l : List Bool) :
    listWt t (d :: l) = wt t d * listWt (!t) l :=
  zpow_add₀ two_ne_zero _ _

/-- The weight of a concatenation. -/
theorem listWt_append (t : Bool) (u v : List Bool) :
    listWt t (u ++ v) = listWt t u * listWt (shade t u.length) v := by
  rw [listWt, charge_append, zpow_add₀ two_ne_zero]
  rfl

/-- The functions on lists of edges; the shading is a parameter for use in a calculus. -/
abbrev Space (_s : Bool) : Type :=
  List Bool → ℂ

/-- The balanced loops with `m` strands starting in a region of shading `s`. -/
structure IsLoop (s : Bool) (m : ℕ) (l : List Bool) : Prop where
  length_eq : l.length = m
  even : Even m
  charge_eq : charge s l = 0

/-- A loop read backwards is a loop. -/
theorem IsLoop.reverse {s : Bool} {m : ℕ} {l : List Bool} (h : IsLoop s m l) :
    IsLoop s m l.reverse where
  length_eq := by simp [h.length_eq]
  even := h.even
  charge_eq := by
    have hneg : ∀ (t : Bool) (u : List Bool), charge (!t) u = -charge t u := fun t u => by
      induction u generalizing t with
      | nil => rfl
      | cons d u ih => simp [charge, sgn_not, ih]; ring
    rw [charge_reverse, shade_succ, h.length_eq, shade_even s h.even, hneg, h.charge_eq, neg_zero]

/-- The functions that vanish off the balanced loops with `m` strands. -/
def graded (s : Bool) (m : ℕ) : Submodule ℂ (Space s) where
  carrier := {f | ∀ l, f l ≠ 0 → IsLoop s m l}
  add_mem' := fun {f g} hf hg l h => by
    by_cases h1 : f l = 0
    · exact hg l fun h2 => h (by simp [h1, h2])
    · exact hf l h1
  zero_mem' := fun l h => absurd rfl h
  smul_mem' := fun c f hf l h => hf l fun h1 => h (by simp [h1])

variable {s t : Bool}

/-- A member of a graded piece vanishes off its loops. -/
theorem eq_zero_of_not_isLoop {m : ℕ} {f : Space s} (hf : f ∈ graded s m) {l : List Bool}
    (h : ¬IsLoop s m l) : f l = 0 :=
  not_not.mp fun h' => h (hf l h')

/-- Members of a graded piece are equal when they agree on its loops. -/
theorem ext_loops {m : ℕ} {f g : Space s} (hf : f ∈ graded s m) (hg : g ∈ graded s m)
    (h : ∀ l, IsLoop s m l → f l = g l) : f = g := by
  funext l
  by_cases hl : IsLoop s m l
  · exact h l hl
  · rw [eq_zero_of_not_isLoop hf hl, eq_zero_of_not_isLoop hg hl]

/-- A list that is long enough is split at a given length. -/
theorem exists_split {l : List Bool} {p q : ℕ} (h : l.length = p + q) :
    ∃ a b : List Bool, l = a ++ b ∧ a.length = p ∧ b.length = q :=
  ⟨l.take p, l.drop p, (l.take_append_drop p).symm, by simp; omega, by simp; omega⟩

/-- A list that is long enough is split into three parts of given lengths. -/
theorem exists_split₃ {l : List Bool} {p q r : ℕ} (h : l.length = p + q + r) :
    ∃ a b c : List Bool, l = a ++ (b ++ c) ∧ a.length = p ∧ b.length = q ∧ c.length = r :=
  ⟨l.take p, (l.drop p).take q, (l.drop p).drop q, by simp, by simp; omega, by simp; omega,
    by simp; omega⟩

/-- The empty diagram. -/
def unit (s : Bool) : Space s :=
  fun l => if l = [] then 1 else 0

/-- The empty diagram has no points. -/
theorem unit_mem (s : Bool) : unit s ∈ graded s 0 := fun l h => by
  obtain rfl : l = [] := not_not.mp fun h' => h (if_neg h')
  exact ⟨rfl, ⟨0, rfl⟩, rfl⟩

/-- The value of a local minimum, read on the tail of a list. -/
def cupVal (t : Bool) (g : List Bool → ℂ) : List Bool → ℂ
  | d :: d' :: r => if d' = d then wt t d * g r else 0
  | _ => 0

/-- A local minimum creating the points `p` and `p + 1`. -/
def cup {s : Bool} (p : ℕ) : Space s →ₗ[ℂ] Space s where
  toFun f l := cupVal (shade s p) (fun r => f (l.take p ++ r)) (l.drop p)
  map_add' f g := funext fun l => by
    show _ = cupVal _ _ _ + cupVal _ _ _
    rcases l.drop p with _ | ⟨d, _ | ⟨d', r⟩⟩ <;> simp [cupVal]
    split_ifs <;> ring
  map_smul' c f := funext fun l => by
    show _ = c * cupVal _ _ _
    rcases l.drop p with _ | ⟨d, _ | ⟨d', r⟩⟩ <;> simp [cupVal]
    split_ifs <;> ring

/-- A local maximum joining the points `p` and `p + 1`. -/
def cap {s : Bool} (p : ℕ) : Space s →ₗ[ℂ] Space s where
  toFun f l :=
    if p ≤ l.length then ∑ d, wt (shade s p) d * f (l.take p ++ d :: d :: l.drop p) else 0
  map_add' f g := funext fun l => by
    simp only [Pi.add_apply]
    split_ifs <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := funext fun l => by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp [mul_add, mul_left_comm]

/-- The insertion of a box between the points `p - 1` and `p`. -/
def ins {s t : Bool} (p : ℕ) : Space t →ₗ[ℂ] Space s →ₗ[ℂ] Space s :=
  LinearMap.mk₂ ℂ (fun x y l =>
      if p ≤ l.length then
        ∑ k ∈ Finset.range (l.length - p + 1),
          x ((l.drop p).take k) * y (l.take p ++ (l.drop p).drop k)
      else 0)
    (fun x x' y => funext fun l => by
      simp only [Pi.add_apply]
      split_ifs <;> simp [add_mul, Finset.sum_add_distrib])
    (fun c x y => funext fun l => by
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp [Finset.mul_sum, mul_assoc])
    (fun x y y' => funext fun l => by
      simp only [Pi.add_apply]
      split_ifs <;> simp [mul_add, Finset.sum_add_distrib])
    (fun c x y => funext fun l => by
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp [Finset.mul_sum, mul_left_comm])

/-- A local minimum on a split list. -/
theorem cup_append {p : ℕ} (f : Space s) {a : List Bool} (d d' : Bool) (r : List Bool)
    (ha : a.length = p) :
    cup p f (a ++ d :: d' :: r) = if d' = d then wt (shade s p) d * f (a ++ r) else 0 := by
  subst ha
  simp [cup, cupVal]

/-- A local maximum on a split list. -/
theorem cap_append {p : ℕ} (f : Space s) {a : List Bool} (r : List Bool) (ha : a.length = p) :
    cap p f (a ++ r) = ∑ d, wt (shade s p) d * f (a ++ d :: d :: r) := by
  subst ha
  simp [cap]

/-- The insertion of a box with `j` points on a split list. -/
theorem ins_append {p j : ℕ} {x : Space t} (hx : x ∈ graded t j) (y : Space s) {a b : List Bool}
    (r : List Bool) (ha : a.length = p) (hb : b.length = j) :
    ins p x y (a ++ (b ++ r)) = x b * y (a ++ r) := by
  subst ha hb
  have h1 : a.length ≤ (a ++ (b ++ r)).length := by simp
  simp only [ins, LinearMap.mk₂_apply, List.take_left, List.drop_left]
  rw [if_pos h1, Finset.sum_eq_single b.length]
  · simp
  · intro k hk hkb
    rw [eq_zero_of_not_isLoop hx, zero_mul]
    intro hl
    apply hkb
    have h2 := hl.length_eq
    simp at h2 hk
    omega
  · intro h2
    exact absurd (Finset.mem_range.mpr (by simp)) h2

/-! ### The operations respect the grading -/

/-- A local minimum adds two points. -/
theorem cup_mem {p m : ℕ} {f : Space s} (hf : f ∈ graded s m) (hp : p ≤ m) :
    cup p f ∈ graded s (m + 2) := by
  intro l h
  by_cases hl : p ≤ l.length
  · obtain ⟨a, b, rfl, ha, -⟩ := exists_split (Nat.add_sub_cancel' hl).symm
    match b with
    | [] => exact absurd (by subst ha; simp [cup, cupVal]) h
    | [d] => exact absurd (by subst ha; simp [cup, cupVal]) h
    | d :: d' :: r =>
      rw [cup_append f d d' r ha] at h
      obtain rfl : d' = d := not_not.mp fun h' => h (if_neg h')
      rw [if_pos rfl] at h
      obtain ⟨h1, h2, h3⟩ := hf _ (right_ne_zero_of_mul h)
      refine ⟨by simp at h1 ⊢; omega, h2.add even_two, ?_⟩
      rwa [charge_append, charge_pair, ← charge_append]
  · exfalso
    apply h
    show cupVal _ _ _ = 0
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl

/-- A local maximum removes two points. -/
theorem cap_mem {p m : ℕ} {f : Space s} (hf : f ∈ graded s (m + 2)) :
    cap p f ∈ graded s m := by
  intro l h
  by_cases hp : p ≤ l.length
  · obtain ⟨a, r, rfl, ha, -⟩ := exists_split (Nat.add_sub_cancel' hp).symm
    rw [cap_append f r ha] at h
    obtain ⟨d, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h1, h2, h3⟩ := hf _ (right_ne_zero_of_mul hne)
    refine ⟨by simp at h1 ⊢; omega, (Nat.even_add.mp h2).mpr even_two, ?_⟩
    rwa [charge_append, charge_pair, ← charge_append] at h3
  · exact absurd (if_neg hp) h

/-- An insertion adds the points of the box. -/
theorem ins_mem {p m j : ℕ} {x : Space t} {y : Space s} (ht : t = shade s p)
    (hx : x ∈ graded t j) (hy : y ∈ graded s m) : ins p x y ∈ graded s (m + j) := by
  intro l h
  simp only [ins, LinearMap.mk₂_apply] at h
  split_ifs at h with hp
  · obtain ⟨k, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hb1, hb2, hb3⟩ := hx _ (left_ne_zero_of_mul hne)
    obtain ⟨h1, h2, h3⟩ := hy _ (right_ne_zero_of_mul hne)
    have ha : (l.take p).length = p := by simp; omega
    have hl : l = l.take p ++ ((l.drop p).take k ++ (l.drop p).drop k) := by simp
    refine ⟨by simp at h1 hb1; omega, h2.add hb2, ?_⟩
    rw [charge_append, ha, ← ht] at h3
    rw [hl, charge_append, charge_append, ha, ← ht, hb1, shade_even t hb2, hb3, zero_add]
    exact h3
  · exact absurd rfl h

/-! ### The relations -/

/-- A box inserted into the empty diagram. -/
theorem ins_unit {j : ℕ} {x : Space s} (hx : x ∈ graded s j) : ins 0 x (unit s) = x := by
  refine ext_loops (m := j) (by simpa using ins_mem (p := 0) rfl hx (unit_mem s)) hx
    fun l hL => ?_
  have h := ins_append (p := 0) hx (unit s) (a := []) (b := l) [] rfl hL.length_eq
  simpa [unit] using h

/-- The empty diagram inserted into a box. -/
theorem unit_ins {p m : ℕ} {y : Space s} (ht : t = shade s p) (hy : y ∈ graded s m)
    (hp : p ≤ m) : ins p (unit t) y = y := by
  refine ext_loops (m := m) (by simpa using ins_mem (p := p) ht (unit_mem t) hy) hy
    fun l hL => ?_
  obtain ⟨a, r, rfl, ha, -⟩ :=
    exists_split (show l.length = p + (m - p) by rw [hL.length_eq]; omega)
  simpa [unit] using ins_append (p := p) (unit_mem t) y (b := []) r ha rfl

/-- A box with a local minimum on it, inserted. -/
theorem ins_cup {p q m j : ℕ} {x : Space t} {y : Space s} (ht : t = shade s p)
    (hx : x ∈ graded t j) (hy : y ∈ graded s m) (hp : p ≤ m) (hq : q ≤ j) :
    ins p (cup q x) y = cup (p + q) (ins p x y) := by
  have hc := cup_mem hx hq
  refine ext_loops (m := m + (j + 2)) (ins_mem ht hc hy)
    (by simpa [Nat.add_assoc] using
      cup_mem (p := p + q) (ins_mem (p := p) ht hx hy) (show p + q ≤ m + j by omega))
    fun l hL => ?_
  obtain ⟨a, b, r, rfl, ha, hb, -⟩ :=
    exists_split₃ (show l.length = p + (j + 2) + (m - p) by rw [hL.length_eq]; omega)
  obtain ⟨b₁, b₂, rfl, hb₁, hb₂⟩ := exists_split (show b.length = q + (j - q + 2) by omega)
  rcases b₂ with _ | ⟨d, _ | ⟨d', b₂⟩⟩
  · simp at hb₂
  · simp at hb₂
  simp at hb₂
  rw [ins_append hc y r ha hb, cup_append x d d' b₂ hb₁,
    show a ++ (b₁ ++ d :: d' :: b₂ ++ r) = (a ++ b₁) ++ d :: d' :: (b₂ ++ r) by simp,
    cup_append _ d d' _ (by simp [ha, hb₁]),
    show (a ++ b₁) ++ (b₂ ++ r) = a ++ ((b₁ ++ b₂) ++ r) by simp,
    ins_append hx y r ha (by simp; omega), shade_add, ← ht]
  split_ifs <;> simp [mul_assoc]

/-- A box with a local maximum on it, inserted. -/
theorem ins_cap {p q m j : ℕ} {x : Space t} {y : Space s} (ht : t = shade s p)
    (hx : x ∈ graded t (j + 2)) (hy : y ∈ graded s m) (hp : p ≤ m) (hq : q ≤ j) :
    ins p (cap q x) y = cap (p + q) (ins p x y) := by
  refine ext_loops (m := m + j) (ins_mem ht (cap_mem hx) hy)
    (cap_mem (m := m + j) (by simpa [Nat.add_assoc] using ins_mem (p := p) ht hx hy))
    fun l hL => ?_
  obtain ⟨a, b, r, rfl, ha, hb, -⟩ :=
    exists_split₃ (show l.length = p + j + (m - p) by rw [hL.length_eq]; omega)
  obtain ⟨b₁, b₂, rfl, hb₁, hb₂⟩ := exists_split (show b.length = q + (j - q) by omega)
  rw [ins_append (cap_mem hx) y r ha hb, cap_append x b₂ hb₁,
    show a ++ (b₁ ++ b₂ ++ r) = (a ++ b₁) ++ (b₂ ++ r) by simp,
    cap_append _ _ (by simp [ha, hb₁]), Finset.sum_mul, shade_add, ← ht]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show (a ++ b₁) ++ d :: d :: (b₂ ++ r) = a ++ ((b₁ ++ d :: d :: b₂) ++ r) by simp,
    ins_append hx y r ha (by simp; omega)]
  exact mul_assoc _ _ _

/-- A box inserted into a box that is inserted. -/
theorem ins_ins {u : Bool} {p q m j i : ℕ} {x : Space t} {z : Space u} {y : Space s}
    (ht : t = shade s p) (hu : u = shade t q) (hx : x ∈ graded t j) (hz : z ∈ graded u i)
    (hy : y ∈ graded s m) (hp : p ≤ m) (hq : q ≤ j) :
    ins p (ins q z x) y = ins (p + q) z (ins p x y) := by
  have hu' : u = shade s (p + q) := by rw [shade_add, ← ht, hu]
  refine ext_loops (m := m + (j + i)) (ins_mem ht (ins_mem hu hz hx) hy)
    (by simpa [Nat.add_assoc] using ins_mem (p := p + q) hu' hz (ins_mem (p := p) ht hx hy))
    fun l hL => ?_
  obtain ⟨a, b, r, rfl, ha, hb, -⟩ :=
    exists_split₃ (show l.length = p + (j + i) + (m - p) by rw [hL.length_eq]; omega)
  obtain ⟨b₁, n, b₂, rfl, hb₁, hn, hb₂⟩ :=
    exists_split₃ (show b.length = q + i + (j - q) by omega)
  rw [ins_append (ins_mem hu hz hx) y r ha (by omega), ins_append hz x b₂ hb₁ hn,
    show a ++ (b₁ ++ (n ++ b₂) ++ r) = (a ++ b₁) ++ (n ++ (b₂ ++ r)) by simp,
    ins_append hz _ _ (by simp [ha, hb₁]) hn,
    show (a ++ b₁) ++ (b₂ ++ r) = a ++ ((b₁ ++ b₂) ++ r) by simp,
    ins_append hx y r ha (by simp; omega)]
  exact mul_assoc _ _ _

/-- Boxes inserted side by side in the two orders. -/
theorem ins_comm {u : Bool} {p q m j i : ℕ} {x : Space t} {z : Space u} {y : Space s}
    (ht : t = shade s p) (hu : u = shade s q) (hu' : u = shade s (q + j))
    (hx : x ∈ graded t j) (hz : z ∈ graded u i) (hy : y ∈ graded s m) (hpq : p ≤ q)
    (hq : q ≤ m) :
    ins p x (ins q z y) = ins (q + j) z (ins p x y) := by
  refine ext_loops (m := m + i + j) (ins_mem ht hx (ins_mem hu hz hy))
    (by simpa [Nat.add_right_comm] using
      ins_mem (p := q + j) hu' hz (ins_mem (p := p) ht hx hy))
    fun l hL => ?_
  obtain ⟨a, b, r, rfl, ha, hb, hr⟩ :=
    exists_split₃ (show l.length = p + j + (m + i - p) by rw [hL.length_eq]; omega)
  obtain ⟨c, n, r, rfl, hc, hn, -⟩ :=
    exists_split₃ (show r.length = (q - p) + i + (m - q) by omega)
  rw [ins_append hx _ _ ha hb, show a ++ (c ++ (n ++ r)) = (a ++ c) ++ (n ++ r) by simp,
    ins_append hz y r (by simp; omega) hn,
    show a ++ (b ++ (c ++ (n ++ r))) = (a ++ (b ++ c)) ++ (n ++ r) by simp,
    ins_append hz _ r (by simp; omega) hn,
    show (a ++ (b ++ c)) ++ r = a ++ (b ++ (c ++ r)) by simp, ins_append hx y _ ha hb]
  simp only [List.append_assoc]
  ring

/-- Two local maxima side by side in the two orders. -/
theorem cap_cap {p q m : ℕ} {y : Space s} (hy : y ∈ graded s (m + 4)) (hpq : p ≤ q)
    (hq : q ≤ m) : cap p (cap (q + 2) y) = cap q (cap p y) := by
  refine ext_loops (m := m) (cap_mem (cap_mem (m := m + 2) hy)) (cap_mem (cap_mem (m := m + 2) hy))
    fun l hL => ?_
  obtain ⟨a, c, r, rfl, ha, hc, -⟩ :=
    exists_split₃ (show l.length = p + (q - p) + (m - q) by rw [hL.length_eq]; omega)
  rw [cap_append _ _ ha, show a ++ (c ++ r) = (a ++ c) ++ r by simp,
    cap_append _ r (show (a ++ c).length = q by simp; omega)]
  conv_rhs =>
    enter [2, e]
    rw [List.append_assoc, cap_append y _ ha, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show a ++ d :: d :: (c ++ r) = (a ++ d :: d :: c) ++ r by simp,
    cap_append y r (show (a ++ d :: d :: c).length = q + 2 by simp; omega), Finset.mul_sum,
    shade_add_two]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [mul_left_comm]

/-- A local maximum slid past a box on its right. -/
theorem cap_ins_left {p q m j : ℕ} {x : Space t} {y : Space s} (ht : t = shade s q)
    (hx : x ∈ graded t j) (hy : y ∈ graded s (m + 2)) (hpq : p ≤ q) (hq : q ≤ m) :
    cap p (ins (q + 2) x y) = ins q x (cap p y) := by
  have hins := ins_mem (p := q + 2) (ht.trans (shade_add_two s q).symm) hx hy
  refine ext_loops (m := m + j) (cap_mem (by simpa [Nat.add_right_comm] using hins))
    (ins_mem ht hx (cap_mem hy)) fun l hL => ?_
  obtain ⟨a, r, rfl, ha, hr⟩ :=
    exists_split (show l.length = p + (m + j - p) by rw [hL.length_eq]; omega)
  obtain ⟨c, b, r, rfl, hc, hb, -⟩ :=
    exists_split₃ (show r.length = (q - p) + j + (m - q) by omega)
  rw [cap_append _ _ ha, show a ++ (c ++ (b ++ r)) = (a ++ c) ++ (b ++ r) by simp,
    ins_append hx _ r (by simp; omega) hb, show (a ++ c) ++ r = a ++ (c ++ r) by simp,
    cap_append y _ ha, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show a ++ d :: d :: (c ++ (b ++ r)) = (a ++ d :: d :: c) ++ (b ++ r) by simp,
    ins_append hx y r (by simp; omega) hb]
  simp [mul_left_comm]

/-- A local maximum slid past a box on its left. -/
theorem cap_ins_right {p q m j : ℕ} {x : Space t} {y : Space s} (ht : t = shade s p)
    (hx : x ∈ graded t j) (hy : y ∈ graded s (m + 2)) (hpq : p ≤ q) (hq : q ≤ m) :
    cap (q + j) (ins p x y) = ins p x (cap q y) := by
  refine ext_loops (m := m + j)
    (cap_mem (by simpa [Nat.add_right_comm] using ins_mem (p := p) ht hx hy))
    (ins_mem ht hx (cap_mem hy)) fun l hL => ?_
  obtain ⟨a, b, r, rfl, ha, hb, hr⟩ :=
    exists_split₃ (show l.length = p + j + (m - p) by rw [hL.length_eq]; omega)
  obtain ⟨c, r, rfl, hc, -⟩ := exists_split (show r.length = (q - p) + (m - q) by omega)
  rw [ins_append hx _ _ ha hb, show a ++ (c ++ r) = (a ++ c) ++ r by simp,
    cap_append y r (show (a ++ c).length = q by simp; omega),
    show a ++ (b ++ (c ++ r)) = (a ++ (b ++ c)) ++ r by simp,
    cap_append _ r (show (a ++ (b ++ c)).length = q + j by simp; omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [List.append_assoc]
  rw [ins_append hx y _ ha hb]
  by_cases hj : Even j
  · rw [shade_add_even s q hj]
    ring
  · simp [eq_zero_of_not_isLoop hx fun h : IsLoop t j b => hj h.even]

/-- A zigzag to the right is straight. -/
theorem cap_succ_cup {p m : ℕ} {y : Space s} (hy : y ∈ graded s m) (hp : p + 1 ≤ m) :
    cap (p + 1) (cup p y) = y := by
  refine ext_loops (cap_mem (cup_mem hy (by omega))) hy fun l hL => ?_
  obtain ⟨a, r, rfl, ha, hr⟩ :=
    exists_split (show l.length = p + (m - p) by rw [hL.length_eq]; omega)
  rcases r with _ | ⟨e, r⟩
  · simp at hr; omega
  rw [show a ++ e :: r = (a ++ [e]) ++ r by simp, cap_append _ r (by simp [ha]),
    Finset.sum_eq_single e]
  · rw [show (a ++ [e]) ++ e :: e :: r = a ++ e :: e :: (e :: r) by simp,
      cup_append y e e _ ha, if_pos rfl, ← mul_assoc, shade_succ, mul_comm (wt _ _),
      wt_mul_wt_not, one_mul]
    simp
  · intro d _ hd
    rw [show (a ++ [e]) ++ d :: d :: r = a ++ e :: d :: (d :: r) by simp,
      cup_append y e d _ ha, if_neg hd, mul_zero]
  · exact fun h => absurd (Finset.mem_univ e) h

/-- A zigzag to the left is straight. -/
theorem cap_cup_succ {p m : ℕ} {y : Space s} (hy : y ∈ graded s m) (hp : p + 1 ≤ m) :
    cap p (cup (p + 1) y) = y := by
  refine ext_loops (cap_mem (cup_mem hy (by omega))) hy fun l hL => ?_
  obtain ⟨a, r, rfl, ha, hr⟩ :=
    exists_split (show l.length = p + (m - p) by rw [hL.length_eq]; omega)
  rcases r with _ | ⟨e, r⟩
  · simp at hr; omega
  rw [cap_append _ _ ha, Finset.sum_eq_single e]
  · rw [show a ++ e :: e :: e :: r = (a ++ [e]) ++ e :: e :: r by simp,
      cup_append y _ _ _ (by simp [ha]), if_pos rfl, ← mul_assoc, shade_succ, wt_mul_wt_not,
      one_mul]
    simp
  · intro d _ hd
    rw [show a ++ d :: d :: e :: r = (a ++ [d]) ++ d :: e :: r by simp,
      cup_append y _ _ _ (by simp [ha]), if_neg (Ne.symm hd), mul_zero]
  · exact fun h => absurd (Finset.mem_univ e) h

/-- A contractible loop has the value `17 / 4`. -/
theorem cap_cup_self {p m : ℕ} {y : Space s} (hy : y ∈ graded s m) (hp : p ≤ m) :
    cap p (cup p y) = ((17 / 4 : ℝ) : ℂ) • y := by
  refine ext_loops (cap_mem (cup_mem hy hp)) (Submodule.smul_mem _ _ hy) fun l hL => ?_
  obtain ⟨a, r, rfl, ha, -⟩ :=
    exists_split (show l.length = p + (m - p) by rw [hL.length_eq]; omega)
  rw [cap_append _ r ha, Pi.smul_apply, smul_eq_mul, ← sum_wt_mul_wt (shade s p), Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [cup_append y d _ r ha, if_pos rfl, mul_assoc]

/-! ### Nested extrema and the full turn -/

/-- Nested local maxima on a split list: a sum over the edges of the strands in the middle. -/
theorem contract_append {c b : ℕ} (y : Space s) {a : List Bool} (r : List Bool)
    (ha : a.length = c) :
    contractWith (W := Space) cap (s := s) c b y (a ++ r) =
      ∑ e : Fin b → Bool,
        listWt (shade s c) (List.ofFn e) *
          y (a ++ (List.ofFn e ++ ((List.ofFn e).reverse ++ r))) := by
  induction b generalizing c a r with
  | zero => simp [contractWith, listWt_nil]
  | succ b ih =>
    show cap c (contractWith (W := Space) cap (c + 1) b y) (a ++ r) = _
    rw [cap_append _ r ha, ← (Fin.consEquiv fun _ : Fin (b + 1) => Bool).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [show a ++ d :: d :: r = (a ++ [d]) ++ d :: r by simp, ih _ (by simp [ha]),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [Fin.consEquiv, List.ofFn_succ, listWt_cons, shade_succ, mul_assoc]

/-- Nested local minima on nothing have two points per string. -/
theorem nest_mem (s : Bool) (n : ℕ) :
    nestWith (W := Space) cup unit s n ∈ graded s (n + n) := by
  induction n with
  | zero => exact unit_mem s
  | succ n ih =>
    rw [show n + 1 + (n + 1) = n + n + 2 by omega]
    exact cup_mem ih (by omega)

/-- Nested local minima on nothing on a split list. -/
theorem nest_append {n : ℕ} {a r : List Bool} (ha : a.length = n) (hr : r.length = n) :
    nestWith (W := Space) cup unit s n (a ++ r) = if r = a.reverse then listWt s a else 0 := by
  induction n generalizing a r with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero ha
    obtain rfl := List.eq_nil_of_length_eq_zero hr
    simp [nestWith, unit, listWt_nil]
  | succ n ih =>
    obtain ⟨a, a₂, rfl, ha', ha₂⟩ := exists_split (show a.length = n + 1 by omega)
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp ha₂
    rcases r with _ | ⟨d', r⟩
    · simp at hr
    simp at hr
    show cup n (nestWith (W := Space) cup unit s n) (a ++ [d] ++ d' :: r) = _
    rw [show a ++ [d] ++ d' :: r = a ++ d :: d' :: r by simp, cup_append _ d d' r ha',
      ih ha' hr, listWt_append, ha']
    by_cases h1 : d' = d <;> by_cases h2 : r = a.reverse <;>
      simp [h1, h2, listWt_cons, listWt_nil, mul_comm]

/-- A box turned once is the box, as its loops are balanced. -/
theorem turn {n : ℕ} {x : Space s} (hn : Even n) (hx : x ∈ graded s n) :
    contractWith (W := Space) cap (s := s) n n
      (ins n x (nestWith (W := Space) cup unit s n)) = x := by
  have hmem : ∀ (c b : ℕ) (f : Space s) (m : ℕ), f ∈ graded s (m + (b + b)) →
      contractWith (W := Space) cap (s := s) c b f ∈ graded s m := by
    intro c b f
    induction b generalizing c with
    | zero => intro m hf; simpa [contractWith] using hf
    | succ b ih =>
      intro m hf
      exact cap_mem (ih (c + 1) (m + 2)
        (by rwa [show m + 2 + (b + b) = m + (b + 1 + (b + 1)) by omega]))
  refine ext_loops (hmem _ _ _ _ (by
    rw [show n + (n + n) = n + n + n by omega]
    exact ins_mem (shade_even s hn).symm hx (nest_mem s n))) hx fun l hL => ?_
  have h := contract_append (b := n) (ins n x (nestWith (W := Space) cup unit s n)) (a := l) []
    hL.length_eq
  simp only [List.append_nil] at h
  obtain ⟨e₀, he₀⟩ : ∃ e : Fin n → Bool, List.ofFn e = l := by
    obtain rfl := hL.length_eq
    exact ⟨l.get, List.ofFn_get l⟩
  rw [h, Finset.sum_eq_single e₀]
  · rw [he₀, ins_append hx _ _ hL.length_eq hL.length_eq,
      nest_append hL.length_eq (by simp [hL.length_eq]), if_pos rfl, shade_even s hn,
      mul_left_comm, listWt, hL.charge_eq]
    simp
  · intro e _ hne
    rw [ins_append hx _ _ hL.length_eq (List.length_ofFn ..),
      nest_append hL.length_eq (by simp),
      if_neg (fun h' => hne (List.ofFn_injective ((List.reverse_inj.mp h').trans he₀.symm))),
      mul_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ e₀) h

/-! ### The reflection -/

/-- The reflection: a loop is read backwards and the value conjugated. -/
def adj {s : Bool} : Space s →ₗ⋆[ℂ] Space s where
  toFun f l := conj (f l.reverse)
  map_add' f g := funext fun l => by simp
  map_smul' c f := funext fun l => by simp

/-- The reflected function at a list. -/
theorem adj_apply (f : Space s) (l : List Bool) : adj f l = conj (f l.reverse) := rfl

/-- The reflection keeps the grading. -/
theorem adj_mem {m : ℕ} {f : Space s} (hf : f ∈ graded s m) : adj f ∈ graded s m := by
  intro l h
  have hL := (hf l.reverse fun h0 => h (by simp [adj_apply, h0])).reverse
  rwa [List.reverse_reverse] at hL

/-- Reflected positions in a loop have the same shading. -/
theorem shade_sub {m : ℕ} (hm : Even m) (s : Bool) {p : ℕ} (hp : p ≤ m) :
    shade s (m - p) = shade s p := by
  rw [← shade_add_even s (m - p) (even_two_mul p), show m - p + 2 * p = p + m by omega,
    shade_add_even s p hm]

/-- Reflection of a local minimum. -/
theorem adj_cup {p m : ℕ} {y : Space s} (hy : y ∈ graded s m) (hp : p ≤ m) :
    adj (cup p y) = cup (m - p) (adj y) := by
  refine ext_loops (adj_mem (cup_mem hy hp)) (cup_mem (adj_mem hy) (by omega)) fun l hL => ?_
  obtain ⟨a, b, rfl, ha, hb⟩ :=
    exists_split (show l.length = (m - p) + (p + 2) by rw [hL.length_eq]; omega)
  rcases b with _ | ⟨d, _ | ⟨d', r⟩⟩
  · simp at hb
  · simp at hb
  simp at hb
  rw [adj_apply, show (a ++ d :: d' :: r).reverse = r.reverse ++ d' :: d :: a.reverse by simp,
    cup_append y _ _ _ (show r.reverse.length = p by simp [hb]), cup_append _ _ _ _ ha,
    adj_apply, shade_sub ((Nat.even_add.mp hL.even).mpr even_two) s hp]
  by_cases h1 : d' = d
  · subst h1
    simp [conj_wt]
  · simp [h1, Ne.symm h1]

/-- Reflection of a local maximum. -/
theorem adj_cap {p m : ℕ} {y : Space s} (hy : y ∈ graded s (m + 2)) (hp : p ≤ m) :
    adj (cap p y) = cap (m - p) (adj y) := by
  refine ext_loops (adj_mem (cap_mem hy)) (cap_mem (adj_mem hy)) fun l hL => ?_
  obtain ⟨a, r, rfl, ha, hr⟩ :=
    exists_split (show l.length = (m - p) + p by rw [hL.length_eq]; omega)
  rw [adj_apply, List.reverse_append, cap_append y _ (show r.reverse.length = p by simp [hr]),
    cap_append _ r ha, map_sum, shade_sub hL.even s hp]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [adj_apply, conj_wt]

/-- Reflection of an insertion. -/
theorem adj_ins {p m j : ℕ} {x : Space t} {y : Space s} (ht : t = shade s p)
    (hx : x ∈ graded t j) (hy : y ∈ graded s m) (hp : p ≤ m) :
    adj (ins p x y) = ins (m - p) (adj x) (adj y) := by
  by_cases hm : Even m
  · refine ext_loops (adj_mem (ins_mem ht hx hy))
      (ins_mem (ht.trans (shade_sub hm s hp).symm) (adj_mem hx) (adj_mem hy)) fun l hL => ?_
    obtain ⟨a, b, r, rfl, ha, hb, hr⟩ :=
      exists_split₃ (show l.length = (m - p) + j + p by rw [hL.length_eq]; omega)
    rw [adj_apply, List.reverse_append, List.reverse_append, List.append_assoc,
      ins_append hx y _ (by simp [hr]) (by simp [hb]),
      ins_append (adj_mem hx) _ r ha hb, adj_apply, adj_apply, List.reverse_append, map_mul]
  · have h0 : y = 0 := funext fun l => eq_zero_of_not_isLoop hy fun h => hm h.even
    subst h0
    simp

/-- The functions on balanced loops, with their cups, caps, insertions and reflection, satisfy
the relations of planar isotopy, gluing and mirroring. -/
def starCalculus : StarCalculus Space where
  gr := graded
  unit := unit
  cup p := cup p
  cap p := cap p
  ins p := ins p
  δ := 17 / 4
  unit_mem := unit_mem
  cup_mem hy hp := cup_mem hy hp
  cap_mem hy _ := cap_mem hy
  ins_mem ht hx hy _ := ins_mem ht hx hy
  ins_unit hx := ins_unit hx
  unit_ins ht hy hp := unit_ins ht hy hp
  ins_cup ht hx hy hp hq := ins_cup ht hx hy hp hq
  ins_cap ht hx hy hp hq := ins_cap ht hx hy hp hq
  ins_ins ht hu hx hz hy hp hq := ins_ins ht hu hx hz hy hp hq
  ins_comm ht hu hu' hx hz hy hpq hq := ins_comm ht hu hu' hx hz hy hpq hq
  cap_cap hy hpq hq := cap_cap hy hpq hq
  cap_ins_left ht hx hy hpq hq := cap_ins_left ht hx hy hpq hq
  cap_ins_right ht hx hy hpq hq := cap_ins_right ht hx hy hpq hq
  cap_succ_cup hy hp := cap_succ_cup hy hp
  cap_cup_succ hy hp := cap_cup_succ hy hp
  cap_cup_self hy hp := cap_cup_self hy hp
  turn hn hx := turn hn hx
  adj := adj
  adj_adj x := funext fun l => by simp [adj_apply]
  adj_mem hx := adj_mem hx
  adj_unit s := funext fun l => by
    cases l <;> simp [adj_apply, unit]
  adj_cup hy hp := adj_cup hy hp
  adj_cap hy hp := adj_cap hy hp
  adj_ins ht hx hy hp := adj_ins ht hx hy hp

/-! ### The planar algebra -/

open ShadedPlanar

/-- The spaces: the functions on balanced loops. -/
abbrev Box (c : Colour) : Type :=
  graded c.1 (2 * c.2)

/-- The planar star algebra of the two weighted edges. -/
def operations : Operations Box where
  act {_} {_} {Y} T x :=
    ⟨starCalculus.eval (fun i => (x i).1) T.word (starCalculus.unit Y.1),
      starCalculus.eval_mem (fun i => (x i).2) T.valid (starCalculus.unit_mem _)⟩
  star x := ⟨adj x.1, adj_mem x.2⟩

/-- The axioms of planar star algebras hold and loops count `17 / 4`. -/
theorem isPlanarStarAlgebra :
    IsPlanarStarAlgebra operations ∧ HasLoopValue operations ((17 / 4 : ℝ) : ℂ) :=
  starCalculus.isPlanarStarAlgebra operations (fun _ => Submodule.subtype _)
    (fun _ => Subtype.val_injective) (fun _ x => x.2) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The spaces are finite-dimensional. -/
theorem finiteDimensional (c : Colour) : FiniteDimensional ℂ (Box c) := by
  let R : Box c →ₗ[ℂ] (Fin (2 * c.2) → Bool) → ℂ :=
    (LinearMap.pi fun e => LinearMap.proj (List.ofFn e)) ∘ₗ Submodule.subtype _
  refine FiniteDimensional.of_injective R fun x y h => Subtype.ext (ext_loops x.2 y.2 fun l hl => ?_)
  obtain ⟨e, rfl⟩ : ∃ e : Fin (2 * c.2) → Bool, List.ofFn e = l := by
    have hlen := hl.length_eq
    exact ⟨fun i => l.get (i.cast hlen.symm),
      (List.ofFn_congr hlen l.get).symm.trans (List.ofFn_get l)⟩
  exact congrFun h e

/-- A box without points is its value at the empty loop times the empty diagram. -/
theorem smul_unit (s : Bool) (x : Box (s, 0)) : x.1 [] • unit s = x.1 := by
  funext l
  show x.1 [] * unit s l = x.1 l
  by_cases h : l = []
  · simp [h, unit]
  · rw [eq_zero_of_not_isLoop x.2 fun hl => h (List.eq_nil_of_length_eq_zero hl.length_eq)]
    simp [h, unit]

/-- The value of the closure of a box around the right. -/
theorem eval_closeRight {n : ℕ} {s : Bool} (z : Box (s, n)) :
    starCalculus.eval (fun _ : Unit => z.1) (Slice.disc 0 () :: maxes 0 n) (unit s) [] =
      ∑ e : Fin n → Bool,
        listWt s (List.ofFn e) * z.1 (List.ofFn e ++ (List.ofFn e).reverse) := by
  rw [SliceCalculus.eval_cons, SliceCalculus.eval_maxes]
  show contractWith (W := Space) cap 0 n (ins 0 z.1 (unit s)) [] = _
  rw [ins_unit z.2]
  simpa using contract_append (b := n) z.1 (a := []) [] rfl

/-- The box with value one at the loop that goes out and back along the first edge. -/
def edgeBox : Box (false, 1) :=
  ⟨fun l => if l = [false, false] then 1 else 0, fun l h => by
    obtain rfl : l = [false, false] := not_not.mp fun h' => h (if_neg h')
    exact ⟨rfl, ⟨1, rfl⟩, by simp [charge, sgn]⟩⟩

/-- Around the right the box of the first edge counts two. -/
theorem eval_closeRight_edgeBox :
    starCalculus.eval (fun _ : Unit => edgeBox.1) (Slice.disc 0 () :: maxes 0 1) (unit false) [] =
      2 := by
  rw [eval_closeRight, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  simp [edgeBox, listWt, charge, sgn, Equiv.funUnique, List.ofFn_succ, uniqueElim_const]

/-- Around the left the box of the first edge counts an eighth. -/
theorem eval_closeLeft_edgeBox :
    starCalculus.eval (fun _ : Unit => edgeBox.1)
      (mins 0 1 ++ Slice.disc 1 () :: (maxes 0 1 ++ maxes 0 1)) (unit true) [] = 1 / 8 := by
  show cap 0 (cap 0 (ins (s := true) (t := false) 1 edgeBox.1 (cup 0 (unit true)))) [] = _
  have hc : ∀ (f : Space true) (r : List Bool),
      cap 0 f r = ∑ d, wt true d * f (d :: d :: r) := fun f r => cap_append f (a := []) r rfl
  simp only [hc, Fintype.sum_bool]
  have h : ∀ d e : Bool,
      ins (s := true) (t := false) 1 edgeBox.1 (cup 0 (unit true)) [d, d, e, e] =
        edgeBox.1 [d, e] * cup 0 (unit true) [d, e] := fun d e =>
    ins_append (j := 2) edgeBox.2 _ (a := [d]) (b := [d, e]) [e] rfl rfl
  simp only [h]
  simp [edgeBox, cup, cupVal, unit, wt, sgn]
  norm_num

/-- The closure of the product of the reflected box with the box is positive. -/
theorem exists_closure_star_mul_pos {n : ℕ} (x : Box (false, n)) (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      ∑ e : Fin n → Bool, listWt false (List.ofFn e) *
        starCalculus.eval (fun b : Bool => (bif b then x else operations.star x).1)
          (Slice.disc 0 false :: Slice.disc (2 * n) true :: maxes n n) (unit false)
          (List.ofFn e ++ (List.ofFn e).reverse) = (r : ℂ) := by
  let w : Bool → List Bool → ℝ := fun t l => (2 : ℝ) ^ charge t l
  have hw : ∀ t l, listWt t l = (w t l : ℂ) := fun t l => by simp [listWt, w]
  have hwp : ∀ t l, 0 < w t l := fun t l => zpow_pos two_pos _
  refine ⟨∑ e : Fin n → Bool, ∑ f : Fin n → Bool, w false (List.ofFn e) *
    (w (shade false n) (List.ofFn f) *
      Complex.normSq (x.1 ((List.ofFn f).reverse ++ (List.ofFn e).reverse))), ?_, ?_⟩
  · obtain ⟨l, hl⟩ : ∃ l, x.1 l ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (Subtype.ext (funext h))
    have hlen := (x.2 l hl).length_eq
    obtain ⟨e, f, hef, he, hf⟩ := exists_split
      (show l.reverse.length = n + n by rw [List.length_reverse, hlen, two_mul])
    obtain ⟨e', rfl⟩ : ∃ e' : Fin n → Bool, List.ofFn e' = e := by
      subst he; exact ⟨e.get, List.ofFn_get e⟩
    obtain ⟨f', rfl⟩ : ∃ f' : Fin n → Bool, List.ofFn f' = f := by
      subst hf; exact ⟨f.get, List.ofFn_get f⟩
    refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
      ⟨e', Finset.mem_univ _, Finset.sum_pos' (fun _ _ => ?_) ⟨f', Finset.mem_univ _, ?_⟩⟩
    · exact mul_nonneg (hwp _ _).le (mul_nonneg (hwp _ _).le (Complex.normSq_nonneg _))
    · exact mul_nonneg (hwp _ _).le (mul_nonneg (hwp _ _).le (Complex.normSq_nonneg _))
    · refine mul_pos (hwp _ _) (mul_pos (hwp _ _) (Complex.normSq_pos.2 ?_))
      rwa [← List.reverse_append, ← hef, List.reverse_reverse]
  · push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.mul_sum, ← hw]
    congr 1
    show starCalculus.eval (fun b : Bool => (bif b then x else operations.star x).1)
      (Slice.disc 0 false :: Slice.disc (2 * n) true :: maxes n n) (starCalculus.unit false) _ = _
    rw [SliceCalculus.eval_cons, SliceCalculus.eval_cons, SliceCalculus.eval_maxes]
    show contractWith (W := Space) cap n n (ins (2 * n) x.1 (ins 0 (adj x.1) (unit false))) _ = _
    rw [ins_unit (adj_mem x.2)]
    refine (contract_append (b := n) _ (a := List.ofFn e) _ (List.length_ofFn ..)).trans ?_
    refine Finset.sum_congr rfl fun f _ => ?_
    have hins := ins_append (s := false) (p := 2 * n) x.2 (adj x.1)
      (a := List.ofFn e ++ List.ofFn f) (b := (List.ofFn f).reverse ++ (List.ofFn e).reverse) []
      (by simp [two_mul]) (by simp [two_mul])
    simp only [List.append_nil, List.append_assoc] at hins
    rw [hins, adj_apply, List.reverse_append, hw, Complex.mul_conj]

end PlanarEmbedding.Twisted

end
