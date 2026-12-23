/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.Calculus
import Canon.Lemmas.PlanarAlgebra.Embedding.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt

/-!
# The loops of a weighted bipartite graph as a calculus of cups, caps and insertions

A finite bipartite multigraph is given by its darts: every edge gives two darts, one in each
direction, exchanged by `rev`.  With positive weights of the vertices that form an eigenvector of
the adjacency matrix, the functions on loops carry the operations of planar tangles in standard
form: a local extremum has the square root of the weight of the vertex on its concave side over
that on its convex side as its weight.  The relations of planar isotopy and gluing hold.

## Main definitions

* `PlanarEmbedding.DartGraph`: a finite bipartite multigraph with an eigenvector of weights.
* `PlanarEmbedding.DartGraph.starCalculus`: the functions on its loops with their operations.

## See more

* V. F. R. Jones, *The planar algebra of a bipartite graph*, in: Knots in Hellas '98 (2000).
-/

noncomputable section

open DartWalk

open scoped ComplexConjugate

namespace PlanarEmbedding

universe u v

/-- A finite bipartite multigraph given by darts, with positive weights on the vertices that
form an eigenvector of the adjacency matrix with eigenvalue `δ`. -/
structure DartGraph (V : Type u) (D : Type v) [Fintype D] [DecidableEq V] where
  /-- The start of a dart. -/
  src : D → V
  /-- The end of a dart. -/
  tgt : D → V
  /-- The opposite dart. -/
  rev : D → D
  /-- The side of a vertex. -/
  col : V → Bool
  /-- The weight of a vertex. -/
  lam : V → ℝ
  /-- The eigenvalue. -/
  δ : ℝ
  rev_rev : ∀ d, rev (rev d) = d
  src_rev : ∀ d, src (rev d) = tgt d
  col_tgt : ∀ d, col (tgt d) = !col (src d)
  lam_pos : ∀ v, 0 < lam v
  eigen : ∀ v, ∑ d with src d = v, lam (tgt d) = δ * lam v

namespace DartGraph

variable {V : Type u} {D : Type v} [Fintype D] [DecidableEq V] (G : DartGraph V D)

/-- The opposite dart ends where the dart starts. -/
theorem tgt_rev (d : D) : G.tgt (G.rev d) = G.src d := by
  rw [← G.src_rev (G.rev d), G.rev_rev]

/-- Passing to the opposite dart is an involution. -/
theorem involutive_rev : Function.Involutive G.rev :=
  G.rev_rev

/-! ### Loops and weights -/

/-- The loops of length `m` based at a vertex on the side `s`. -/
structure IsLoop (s : Bool) (m : ℕ) (v : V) (l : List D) : Prop where
  col_eq : G.col v = s
  length_eq : l.length = m
  isWalk : IsWalk G.src G.tgt v l
  endV_eq : DartWalk.endV G.tgt v l = v

/-- The side of the end of a walk. -/
theorem col_endV {v : V} {l : List D} (h : IsWalk G.src G.tgt v l) :
    G.col (DartWalk.endV G.tgt v l) = shade (G.col v) l.length := by
  induction l generalizing v with
  | nil => rfl
  | cons d l ih =>
    obtain ⟨hd, hl⟩ := (isWalk_cons v d l).mp h
    show G.col (DartWalk.endV G.tgt v (d :: l)) = _
    rw [endV_cons, ih hl, G.col_tgt, hd, List.length_cons, Nat.add_comm, shade_add]
    rfl

/-- The weight of a local extremum whose convex side carries the start of the dart and whose
concave side carries its end. -/
def wt (d : D) : ℂ :=
  (Real.sqrt (G.lam (G.tgt d) / G.lam (G.src d)) : ℂ)

/-- The weights are real. -/
@[simp] theorem conj_wt (d : D) : conj (G.wt d) = G.wt d :=
  Complex.conj_ofReal _

/-- The square of the weight is the ratio of the weights of the end and the start. -/
theorem wt_mul_wt (d : D) : G.wt d * G.wt d = (G.lam (G.tgt d) : ℂ) / G.lam (G.src d) := by
  rw [wt, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (div_nonneg (G.lam_pos _).le (G.lam_pos _).le), Complex.ofReal_div]

/-- Opposite darts have inverse weights. -/
theorem wt_mul_wt_rev (d : D) : G.wt d * G.wt (G.rev d) = 1 := by
  rw [wt, wt, ← Complex.ofReal_mul, G.tgt_rev, G.src_rev,
    ← Real.sqrt_mul (div_nonneg (G.lam_pos _).le (G.lam_pos _).le),
    div_mul_div_cancel₀ (G.lam_pos _).ne', div_self (G.lam_pos _).ne', Real.sqrt_one,
    Complex.ofReal_one]

/-- The sum of the squared weights at a vertex is the eigenvalue. -/
theorem sum_wt_mul_wt (v : V) : ∑ d with G.src d = v, G.wt d * G.wt d = (G.δ : ℂ) := by
  have h1 : ∀ d ∈ Finset.univ.filter (fun d => G.src d = v),
      G.wt d * G.wt d = (G.lam (G.tgt d) : ℂ) / G.lam v := fun d hd => by
    rw [G.wt_mul_wt, (Finset.mem_filter.mp hd).2]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, ← Complex.ofReal_sum, G.eigen,
    Complex.ofReal_mul, mul_div_assoc,
    div_self (Complex.ofReal_ne_zero.mpr (G.lam_pos v).ne'), mul_one]

/-- The product of the weights along a list of darts. -/
def wtProd (l : List D) : ℂ :=
  (l.map G.wt).prod

/-- The empty list has weight one. -/
@[simp] theorem wtProd_nil : G.wtProd [] = 1 := rfl

/-- The weight of a list with a first dart. -/
@[simp] theorem wtProd_cons (d : D) (l : List D) :
    G.wtProd (d :: l) = G.wt d * G.wtProd l := rfl

/-- The weight of a concatenation. -/
theorem wtProd_append (a b : List D) : G.wtProd (a ++ b) = G.wtProd a * G.wtProd b := by
  simp [wtProd]

/-- Along a walk the squared weights telescope. -/
theorem wtProd_mul_wtProd {v : V} {l : List D} (h : IsWalk G.src G.tgt v l) :
    G.wtProd l * G.wtProd l = (G.lam (DartWalk.endV G.tgt v l) : ℂ) / G.lam v := by
  induction l generalizing v with
  | nil => simp [(G.lam_pos v).ne']
  | cons d l ih =>
    obtain ⟨hd, hl⟩ := (isWalk_cons v d l).mp h
    rw [G.wtProd_cons, mul_mul_mul_comm, ih hl, G.wt_mul_wt, hd]
    simp only [endV_cons]
    rw [mul_comm, div_mul_div_cancel₀ (Complex.ofReal_ne_zero.mpr (G.lam_pos _).ne')]

/-! ### The graded spaces -/

/-- The functions on vertices and lists of darts; only their values at loops matter.  The
shading is a parameter for use as the family of spaces of a calculus. -/
abbrev Space (_G : DartGraph V D) (_s : Bool) : Type (max u v) :=
  V → List D → ℂ

/-- The functions that vanish outside the loops of length `m` on the side `s`. -/
def graded (s : Bool) (m : ℕ) : Submodule ℂ (G.Space s) where
  carrier := {f | ∀ v l, f v l ≠ 0 → G.IsLoop s m v l}
  add_mem' := fun {f g} hf hg v l h => by
    by_cases h1 : f v l = 0
    · exact hg v l fun h2 => h (by simp [h1, h2])
    · exact hf v l h1
  zero_mem' := fun v l h => absurd rfl h
  smul_mem' := fun c f hf v l h => hf v l fun h1 => h (by simp [h1])

variable {G}

/-- A member of a graded piece vanishes away from its loops. -/
theorem eq_zero_of_not_isLoop {s : Bool} {m : ℕ} {f : G.Space s} (hf : f ∈ G.graded s m) {v : V}
    {l : List D} (h : ¬G.IsLoop s m v l) : f v l = 0 :=
  not_not.mp fun h' => h (hf v l h')

/-- Two members of a graded piece are equal when they agree on its loops. -/
theorem ext_loops {s : Bool} {m : ℕ} {f g : G.Space s} (hf : f ∈ G.graded s m)
    (hg : g ∈ G.graded s m) (h : ∀ v l, G.IsLoop s m v l → f v l = g v l) : f = g := by
  funext v l
  by_cases hl : G.IsLoop s m v l
  · exact h v l hl
  · rw [eq_zero_of_not_isLoop hf hl, eq_zero_of_not_isLoop hg hl]

omit [Fintype D] [DecidableEq V] in
/-- A list that is long enough is split at a given length. -/
theorem exists_split {l : List D} {p q : ℕ} (h : l.length = p + q) :
    ∃ a b : List D, l = a ++ b ∧ a.length = p ∧ b.length = q :=
  ⟨l.take p, l.drop p, (l.take_append_drop p).symm, by simp; omega, by simp; omega⟩

omit [Fintype D] [DecidableEq V] in
/-- A list that is long enough is split into three parts of given lengths. -/
theorem exists_split₃ {l : List D} {p q r : ℕ} (h : l.length = p + q + r) :
    ∃ a b c : List D, l = a ++ (b ++ c) ∧ a.length = p ∧ b.length = q ∧ c.length = r := by
  obtain ⟨a, bc, rfl, ha, hbc⟩ := exists_split (p := p) (q := q + r) (by omega : l.length = p + (q + r))
  obtain ⟨b, c, rfl, hb, hc⟩ := exists_split hbc
  exact ⟨a, b, c, rfl, ha, hb, hc⟩

/-! ### The operations -/

variable (G)

/-- The empty diagram with outer shading `s`: one at the empty loops on the side `s`. -/
def unit (s : Bool) : G.Space s :=
  fun v l => if G.col v = s ∧ l = [] then 1 else 0

/-- The empty diagram has no marked points. -/
theorem unit_mem (s : Bool) : G.unit s ∈ G.graded s 0 := fun v l h => by
  by_cases h' : G.col v = s ∧ l = []
  · exact ⟨h'.1, by simp [h'.2], by simp [h'.2], by simp [h'.2]⟩
  · exact absurd (if_neg h') h

variable [DecidableEq D]

/-- The value of a local minimum, read on the tail of a list. -/
def cupVal (u : V) (g : List D → ℂ) : List D → ℂ
  | d :: d' :: r => if d' = G.rev d ∧ G.src d = u then G.wt d * g r else 0
  | _ => 0

/-- The value of a local minimum is additive. -/
theorem cupVal_add (u : V) (g h : List D → ℂ) :
    ∀ l, G.cupVal u (g + h) l = G.cupVal u g l + G.cupVal u h l
  | d :: d' :: r => by simp only [cupVal, Pi.add_apply]; split_ifs <;> ring
  | [_] => by simp [cupVal]
  | [] => by simp [cupVal]

/-- The value of a local minimum is homogeneous. -/
theorem cupVal_smul (u : V) (c : ℂ) (g : List D → ℂ) :
    ∀ l, G.cupVal u (c • g) l = c * G.cupVal u g l
  | d :: d' :: r => by simp only [cupVal, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  | [_] => by simp [cupVal]
  | [] => by simp [cupVal]

/-- A local minimum creating the points `p` and `p + 1`. -/
def cup {s : Bool} (p : ℕ) : G.Space s →ₗ[ℂ] G.Space s where
  toFun f v l := G.cupVal (DartWalk.endV G.tgt v (l.take p)) (fun r => f v (l.take p ++ r)) (l.drop p)
  map_add' _ _ := funext fun _ => funext fun _ => G.cupVal_add _ _ _ _
  map_smul' c _ := funext fun _ => funext fun _ => G.cupVal_smul _ c _ _

/-- A local maximum joining the points `p` and `p + 1`. -/
def cap {s : Bool} (p : ℕ) : G.Space s →ₗ[ℂ] G.Space s where
  toFun f v l :=
    if p ≤ l.length then
      ∑ d with G.src d = DartWalk.endV G.tgt v (l.take p),
        G.wt d * f v (l.take p ++ d :: G.rev d :: l.drop p)
    else 0
  map_add' f g := funext fun v => funext fun l => by
    simp only [Pi.add_apply]
    split_ifs <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := funext fun v => funext fun l => by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp [Finset.mul_sum, mul_left_comm]

/-- The insertion of a box between the points `p - 1` and `p`. -/
def ins {s t : Bool} (p : ℕ) : G.Space t →ₗ[ℂ] G.Space s →ₗ[ℂ] G.Space s :=
  LinearMap.mk₂ ℂ (fun x y v l =>
      if p ≤ l.length then
        ∑ k ∈ Finset.range (l.length - p + 1),
          x (DartWalk.endV G.tgt v (l.take p)) ((l.drop p).take k) * y v (l.take p ++ (l.drop p).drop k)
      else 0)
    (fun x x' y => funext fun v => funext fun l => by
      simp only [Pi.add_apply]
      split_ifs <;> simp [add_mul, Finset.sum_add_distrib])
    (fun c x y => funext fun v => funext fun l => by
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp [Finset.mul_sum, mul_assoc])
    (fun x y y' => funext fun v => funext fun l => by
      simp only [Pi.add_apply]
      split_ifs <;> simp [mul_add, Finset.sum_add_distrib])
    (fun c x y => funext fun v => funext fun l => by
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp [Finset.mul_sum, mul_left_comm])

variable {G} {s t : Bool}

/-- A local minimum on a split list. -/
theorem cup_append {p : ℕ} (f : G.Space s) (v : V) {a : List D} (d d' : D) (r : List D)
    (ha : a.length = p) :
    G.cup p f v (a ++ d :: d' :: r) =
      if d' = G.rev d ∧ G.src d = DartWalk.endV G.tgt v a then G.wt d * f v (a ++ r) else 0 := by
  subst ha
  simp [cup, cupVal]

/-- Where a local minimum does not vanish, the list has a dart and its opposite at its place. -/
theorem cup_ne_zero {p : ℕ} {f : G.Space s} {v : V} {l : List D} (h : G.cup p f v l ≠ 0)
    (hp : p ≤ l.length ∨ ∀ r, r.length + 2 ≤ l.length → f v r = 0) :
    ∃ a d r, l = a ++ d :: G.rev d :: r ∧ a.length = p ∧ G.src d = DartWalk.endV G.tgt v a ∧
      f v (a ++ r) ≠ 0 := by
  rcases hp with hp | hp
  · obtain ⟨a, b, rfl, ha, -⟩ := exists_split (Nat.add_sub_cancel' hp).symm
    match b with
    | [] => exact absurd (by subst ha; simp [cup, cupVal]) h
    | [d] => exact absurd (by subst ha; simp [cup, cupVal]) h
    | d :: d' :: r =>
      rw [cup_append f v d d' r ha] at h
      by_cases hc : d' = G.rev d ∧ G.src d = DartWalk.endV G.tgt v a
      · rw [if_pos hc] at h
        exact ⟨a, d, r, by rw [hc.1], ha, hc.2, right_ne_zero_of_mul h⟩
      · exact absurd (if_neg hc) h
  · refine absurd ?_ h
    simp only [cup, LinearMap.coe_mk, AddHom.coe_mk]
    rcases hd : l.drop p with _ | ⟨d, _ | ⟨d', r⟩⟩
    · simp [cupVal]
    · simp [cupVal]
    · simp only [cupVal]
      rw [hp _ (by
        have := congrArg List.length hd
        simp at this ⊢
        omega)]
      simp

omit [DecidableEq D] in
/-- A local maximum on a split list. -/
theorem cap_append {p : ℕ} (f : G.Space s) (v : V) {a : List D} (r : List D)
    (ha : a.length = p) :
    G.cap p f v (a ++ r) =
      ∑ d with G.src d = DartWalk.endV G.tgt v a, G.wt d * f v (a ++ d :: G.rev d :: r) := by
  subst ha
  simp [cap]

omit [DecidableEq D] in
/-- The insertion of a box with `j` points on a split list. -/
theorem ins_append {p j : ℕ} {x : G.Space t} (hx : x ∈ G.graded t j) (y : G.Space s) (v : V)
    {a b : List D} (r : List D) (ha : a.length = p) (hb : b.length = j) :
    G.ins p x y v (a ++ (b ++ r)) = x (DartWalk.endV G.tgt v a) b * y v (a ++ r) := by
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

omit [DecidableEq D] in
/-- Where an insertion does not vanish, the list has a loop of the box at its place. -/
theorem ins_ne_zero {p j : ℕ} {x : G.Space t} (hx : x ∈ G.graded t j) {y : G.Space s} {v : V}
    {l : List D} (h : G.ins p x y v l ≠ 0) :
    ∃ a b r, l = a ++ (b ++ r) ∧ a.length = p ∧ G.IsLoop t j (DartWalk.endV G.tgt v a) b ∧
      y v (a ++ r) ≠ 0 := by
  simp only [ins, LinearMap.mk₂_apply] at h
  split_ifs at h with hp
  · obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    refine ⟨l.take p, (l.drop p).take k, (l.drop p).drop k, by simp, by simp; omega,
      hx _ _ (left_ne_zero_of_mul hne), right_ne_zero_of_mul hne⟩
  · exact absurd rfl h

/-! ### The operations respect the grading -/

/-- A local minimum adds two points. -/
theorem cup_mem {p m : ℕ} {f : G.Space s} (hf : f ∈ G.graded s m) (hp : p ≤ m) :
    G.cup p f ∈ G.graded s (m + 2) := by
  intro v l h
  by_cases hl : p ≤ l.length
  · obtain ⟨a, d, r, rfl, ha, hd, hne⟩ := cup_ne_zero h (Or.inl hl)
    have hL := hf v _ hne
    have h1 := hL.isWalk
    have h2 := hL.endV_eq
    have h3 := hL.length_eq
    simp at h1 h2 h3 hd
    refine ⟨hL.col_eq, by simp; omega, ?_, ?_⟩
    · simp [hd, G.src_rev, G.tgt_rev, h1]
    · simp [hd, G.tgt_rev, h2]
  · obtain ⟨a, d, r, rfl, ha, -, -⟩ := cup_ne_zero h (Or.inr fun r hr => by
      refine eq_zero_of_not_isLoop hf fun hL => ?_
      have := hL.length_eq
      omega)
    exact absurd (by simp; omega) hl

omit [DecidableEq D] in
/-- A local maximum removes two points. -/
theorem cap_mem {p m : ℕ} {f : G.Space s} (hf : f ∈ G.graded s (m + 2)) :
    G.cap p f ∈ G.graded s m := by
  intro v l h
  by_cases hp : p ≤ l.length
  · obtain ⟨a, r, rfl, ha, -⟩ := exists_split (Nat.add_sub_cancel' hp).symm
    rw [cap_append f v r ha] at h
    obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hsrc := (Finset.mem_filter.mp hd).2
    have hL := hf v _ (right_ne_zero_of_mul hne)
    have h1 := hL.isWalk
    have h2 := hL.endV_eq
    have h3 := hL.length_eq
    simp at h1 h2 h3 hsrc
    rw [G.tgt_rev, hsrc] at h1 h2
    exact ⟨hL.col_eq, by simp; omega, by simp [h1], by simp [h2]⟩
  · exact absurd (if_neg hp) h

omit [DecidableEq D] in
/-- An insertion adds the points of the box. -/
theorem ins_mem {p m j : ℕ} {x : G.Space t} {y : G.Space s} (hx : x ∈ G.graded t j)
    (hy : y ∈ G.graded s m) : G.ins p x y ∈ G.graded s (m + j) := by
  intro v l h
  obtain ⟨a, b, r, rfl, ha, hB, hne⟩ := ins_ne_zero hx h
  have hL := hy v _ hne
  have h1 := hL.isWalk
  have h2 := hL.endV_eq
  have h3 := hL.length_eq
  have h4 := hB.length_eq
  have h5 := hB.endV_eq
  simp at h1 h2 h3 h5
  exact ⟨hL.col_eq, by simp; omega, by simp [hB.isWalk, h1, h5],
    by simp [h5, h2]⟩

/-! ### The relations -/

omit [DecidableEq D] in
/-- A box inserted into the empty diagram. -/
theorem ins_unit {j : ℕ} {x : G.Space s} (hx : x ∈ G.graded s j) :
    G.ins 0 x (G.unit s) = x := by
  refine ext_loops (m := j) (by simpa using ins_mem (p := 0) hx (G.unit_mem s)) hx fun v l hL => ?_
  have h := ins_append (p := 0) hx (G.unit s) v (a := []) (b := l) [] rfl hL.length_eq
  simp [unit, hL.col_eq] at h
  exact h

omit [DecidableEq D] in
/-- The empty diagram inserted into a box. -/
theorem unit_ins {p m : ℕ} {y : G.Space s} (ht : t = shade s p) (hy : y ∈ G.graded s m)
    (hp : p ≤ m) : G.ins p (G.unit t) y = y := by
  refine ext_loops (m := m) (by simpa using ins_mem (p := p) (G.unit_mem t) hy) hy fun v l hL => ?_
  obtain ⟨a, r, rfl, ha, -⟩ :=
    exists_split (show l.length = p + (m - p) by rw [hL.length_eq]; omega)
  have h := ins_append (p := p) (G.unit_mem t) y v (b := []) r ha rfl
  have h1 := ((isWalk_append _ _ _).mp hL.isWalk).1
  have h2 : G.col (DartWalk.endV G.tgt v a) = t := by rw [col_endV G h1, hL.col_eq, ha, ht]
  simp [unit, h2] at h
  exact h

/-- A box with a local minimum on it, inserted. -/
theorem ins_cup {p q m j : ℕ} {x : G.Space t} {y : G.Space s} (hx : x ∈ G.graded t j)
    (hy : y ∈ G.graded s m) (hp : p ≤ m) (hq : q ≤ j) :
    G.ins p (G.cup q x) y = G.cup (p + q) (G.ins p x y) := by
  have hc := cup_mem hx hq
  refine ext_loops (m := m + (j + 2)) (ins_mem hc hy)
    (by simpa [Nat.add_assoc] using
      cup_mem (p := p + q) (ins_mem (p := p) hx hy) (show p + q ≤ m + j by omega))
    fun v l hL => ?_
  obtain ⟨a, b, r, rfl, ha, hb, -⟩ :=
    exists_split₃ (show l.length = p + (j + 2) + (m - p) by rw [hL.length_eq]; omega)
  obtain ⟨b₁, b₂, rfl, hb₁, hb₂⟩ := exists_split (show b.length = q + (j - q + 2) by omega)
  rcases b₂ with _ | ⟨d, _ | ⟨d', b₂⟩⟩
  · simp at hb₂
  · simp at hb₂
  simp at hb₂
  rw [ins_append hc y v r ha hb, cup_append x _ d d' b₂ hb₁,
    show a ++ (b₁ ++ d :: d' :: b₂ ++ r) = (a ++ b₁) ++ d :: d' :: (b₂ ++ r) by simp,
    cup_append _ v d d' _ (by simp [ha, hb₁]),
    show (a ++ b₁) ++ (b₂ ++ r) = a ++ ((b₁ ++ b₂) ++ r) by simp,
    ins_append hx y v r ha (by simp; omega)]
  simp only [endV_append]
  split_ifs <;> simp [mul_assoc]

omit [DecidableEq D] in
/-- A box with a local maximum on it, inserted. -/
theorem ins_cap {p q m j : ℕ} {x : G.Space t} {y : G.Space s} (hx : x ∈ G.graded t (j + 2))
    (hy : y ∈ G.graded s m) (hp : p ≤ m) (hq : q ≤ j) :
    G.ins p (G.cap q x) y = G.cap (p + q) (G.ins p x y) := by
  refine ext_loops (m := m + j) (ins_mem (cap_mem hx) hy)
    (cap_mem (m := m + j) (by simpa [Nat.add_assoc] using ins_mem (p := p) hx hy))
    fun v l hL => ?_
  obtain ⟨a, b, r, rfl, ha, hb, -⟩ :=
    exists_split₃ (show l.length = p + j + (m - p) by rw [hL.length_eq]; omega)
  obtain ⟨b₁, b₂, rfl, hb₁, hb₂⟩ := exists_split (show b.length = q + (j - q) by omega)
  rw [ins_append (cap_mem hx) y v r ha hb, cap_append x _ b₂ hb₁,
    show a ++ (b₁ ++ b₂ ++ r) = (a ++ b₁) ++ (b₂ ++ r) by simp,
    cap_append _ v _ (by simp [ha, hb₁]), Finset.sum_mul]
  simp only [endV_append]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show (a ++ b₁) ++ d :: G.rev d :: (b₂ ++ r) = a ++ ((b₁ ++ d :: G.rev d :: b₂) ++ r) by simp,
    ins_append hx y v r ha (by simp; omega)]
  exact mul_assoc _ _ _

omit [DecidableEq D] in
/-- A box inserted into a box that is inserted. -/
theorem ins_ins {u : Bool} {p q m j i : ℕ} {x : G.Space t} {z : G.Space u} {y : G.Space s}
    (hx : x ∈ G.graded t j) (hz : z ∈ G.graded u i) (hy : y ∈ G.graded s m) (hp : p ≤ m)
    (hq : q ≤ j) :
    G.ins p (G.ins q z x) y = G.ins (p + q) z (G.ins p x y) := by
  refine ext_loops (m := m + (j + i)) (ins_mem (ins_mem hz hx) hy)
    (by simpa [Nat.add_assoc] using ins_mem (p := p + q) hz (ins_mem (p := p) hx hy))
    fun v l hL => ?_
  obtain ⟨a, b, r, rfl, ha, hb, -⟩ :=
    exists_split₃ (show l.length = p + (j + i) + (m - p) by rw [hL.length_eq]; omega)
  obtain ⟨b₁, n, b₂, rfl, hb₁, hn, hb₂⟩ :=
    exists_split₃ (show b.length = q + i + (j - q) by omega)
  rw [ins_append (ins_mem hz hx) y v r ha (by omega), ins_append hz x _ b₂ hb₁ hn,
    show a ++ (b₁ ++ (n ++ b₂) ++ r) = (a ++ b₁) ++ (n ++ (b₂ ++ r)) by simp,
    ins_append hz _ v _ (by simp [ha, hb₁]) hn,
    show (a ++ b₁) ++ (b₂ ++ r) = a ++ ((b₁ ++ b₂) ++ r) by simp,
    ins_append hx y v r ha (by simp; omega)]
  simp only [endV_append]
  exact mul_assoc _ _ _

omit [DecidableEq D] in
/-- Boxes inserted side by side in the two orders. -/
theorem ins_comm {u : Bool} {p q m j i : ℕ} {x : G.Space t} {z : G.Space u} {y : G.Space s}
    (hx : x ∈ G.graded t j) (hz : z ∈ G.graded u i) (hy : y ∈ G.graded s m) (hpq : p ≤ q)
    (hq : q ≤ m) :
    G.ins p x (G.ins q z y) = G.ins (q + j) z (G.ins p x y) := by
  refine ext_loops (m := m + i + j) (ins_mem hx (ins_mem hz hy))
    (by simpa [Nat.add_right_comm] using ins_mem (p := q + j) hz (ins_mem (p := p) hx hy))
    fun v l hL => ?_
  obtain ⟨a, b, r, rfl, ha, hb, hr⟩ :=
    exists_split₃ (show l.length = p + j + (m + i - p) by rw [hL.length_eq]; omega)
  obtain ⟨c, n, r, rfl, hc, hn, -⟩ :=
    exists_split₃ (show r.length = (q - p) + i + (m - q) by omega)
  rw [ins_append hx _ v _ ha hb, show a ++ (c ++ (n ++ r)) = (a ++ c) ++ (n ++ r) by simp,
    ins_append hz y v r (by simp; omega) hn,
    show a ++ (b ++ (c ++ (n ++ r))) = (a ++ (b ++ c)) ++ (n ++ r) by simp,
    ins_append hz _ v r (by simp; omega) hn,
    show (a ++ (b ++ c)) ++ r = a ++ (b ++ (c ++ r)) by simp, ins_append hx y v _ ha hb]
  simp only [List.append_assoc, endV_append]
  by_cases hB : G.IsLoop t j (DartWalk.endV G.tgt v a) b
  · rw [hB.endV_eq]
    ring
  · rw [eq_zero_of_not_isLoop hx hB]
    simp

omit [DecidableEq D] in
/-- Two local maxima side by side in the two orders. -/
theorem cap_cap {p q m : ℕ} {y : G.Space s} (hy : y ∈ G.graded s (m + 4)) (hpq : p ≤ q)
    (hq : q ≤ m) : G.cap p (G.cap (q + 2) y) = G.cap q (G.cap p y) := by
  refine ext_loops (m := m) (cap_mem (cap_mem (m := m + 2) hy)) (cap_mem (cap_mem (m := m + 2) hy))
    fun v l hL => ?_
  obtain ⟨a, c, r, rfl, ha, hc, -⟩ :=
    exists_split₃ (show l.length = p + (q - p) + (m - q) by rw [hL.length_eq]; omega)
  have hR : ∀ e : D, G.cap p y v ((a ++ c) ++ e :: G.rev e :: r) =
      ∑ d with G.src d = DartWalk.endV G.tgt v a,
        G.wt d * y v (a ++ d :: G.rev d :: (c ++ e :: G.rev e :: r)) := fun e => by
    rw [List.append_assoc, cap_append y v _ ha]
  rw [cap_append _ v _ ha, show a ++ (c ++ r) = (a ++ c) ++ r by simp,
    cap_append _ v r (show (a ++ c).length = q by simp; omega)]
  simp only [hR, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [show a ++ d :: G.rev d :: (c ++ r) = (a ++ d :: G.rev d :: c) ++ r by simp,
    cap_append y v r (show (a ++ d :: G.rev d :: c).length = q + 2 by simp; omega), Finset.mul_sum]
  have h1 : G.src d = DartWalk.endV G.tgt v a := (Finset.mem_filter.mp hd).2
  refine Finset.sum_congr (by simp [G.tgt_rev, h1]) fun e _ => ?_
  simp only [List.append_assoc, List.cons_append]
  ring

omit [DecidableEq D] in
/-- A local maximum slid past a box on its right. -/
theorem cap_ins_left {p q m j : ℕ} {x : G.Space t} {y : G.Space s} (hx : x ∈ G.graded t j)
    (hy : y ∈ G.graded s (m + 2)) (hpq : p ≤ q) (hq : q ≤ m) :
    G.cap p (G.ins (q + 2) x y) = G.ins q x (G.cap p y) := by
  refine ext_loops (m := m + j)
    (cap_mem (by simpa [Nat.add_right_comm] using ins_mem (p := q + 2) hx hy))
    (ins_mem hx (cap_mem hy)) fun v l hL => ?_
  obtain ⟨a, c, r, rfl, ha, hc, hr⟩ :=
    exists_split₃ (show l.length = p + (q - p) + (m + j - q) by rw [hL.length_eq]; omega)
  obtain ⟨b, r, rfl, hb, -⟩ := exists_split (show r.length = j + (m - q) by omega)
  rw [cap_append _ v _ ha, show a ++ (c ++ (b ++ r)) = (a ++ c) ++ (b ++ r) by simp,
    ins_append hx _ v r (show (a ++ c).length = q by simp; omega) hb, List.append_assoc,
    cap_append y v (c ++ r) ha, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [show a ++ d :: G.rev d :: (c ++ (b ++ r)) = (a ++ d :: G.rev d :: c) ++ (b ++ r) by simp,
    ins_append hx y v r (show (a ++ d :: G.rev d :: c).length = q + 2 by simp; omega) hb]
  have h1 : G.src d = DartWalk.endV G.tgt v a := (Finset.mem_filter.mp hd).2
  simp [G.tgt_rev, h1, mul_left_comm]

omit [DecidableEq D] in
/-- A local maximum slid past a box on its left. -/
theorem cap_ins_right {p q m j : ℕ} {x : G.Space t} {y : G.Space s} (hx : x ∈ G.graded t j)
    (hy : y ∈ G.graded s (m + 2)) (hpq : p ≤ q) (hq : q ≤ m) :
    G.cap (q + j) (G.ins p x y) = G.ins p x (G.cap q y) := by
  refine ext_loops (m := m + j)
    (cap_mem (by simpa [Nat.add_right_comm] using ins_mem (p := p) hx hy))
    (ins_mem hx (cap_mem hy)) fun v l hL => ?_
  obtain ⟨a, b, r, rfl, ha, hb, hr⟩ :=
    exists_split₃ (show l.length = p + j + (m - p) by rw [hL.length_eq]; omega)
  obtain ⟨c, r, rfl, hc, -⟩ := exists_split (show r.length = (q - p) + (m - q) by omega)
  rw [ins_append hx _ v _ ha hb, show a ++ (c ++ r) = (a ++ c) ++ r by simp,
    cap_append y v r (show (a ++ c).length = q by simp; omega),
    show a ++ (b ++ (c ++ r)) = (a ++ (b ++ c)) ++ r by simp,
    cap_append _ v r (show (a ++ (b ++ c)).length = q + j by simp; omega), Finset.mul_sum]
  simp only [List.append_assoc]
  by_cases hB : G.IsLoop t j (DartWalk.endV G.tgt v a) b
  · refine Finset.sum_congr (by simp [show DartWalk.endV G.tgt (DartWalk.endV G.tgt v a) b =
      DartWalk.endV G.tgt v a from hB.endV_eq]) fun d _ => ?_
    rw [ins_append hx y v _ ha hb]
    ring
  · rw [Finset.sum_eq_zero (fun d _ => by
      rw [ins_append hx y v _ ha hb, eq_zero_of_not_isLoop hx hB]; simp)]
    simp [eq_zero_of_not_isLoop hx hB]

/-- A zigzag to the right is straight. -/
theorem cap_succ_cup {p m : ℕ} {y : G.Space s} (hy : y ∈ G.graded s m) (hp : p + 1 ≤ m) :
    G.cap (p + 1) (G.cup p y) = y := by
  refine ext_loops (cap_mem (cup_mem hy (by omega))) hy fun v l hL => ?_
  obtain ⟨a, r, rfl, ha, hr⟩ :=
    exists_split (show l.length = p + (m - p) by rw [hL.length_eq]; omega)
  rcases r with _ | ⟨e, r⟩
  · simp at hr; omega
  have he : G.src e = DartWalk.endV G.tgt v a :=
    ((isWalk_cons _ _ _).mp ((isWalk_append _ _ _).mp hL.isWalk).2).1
  rw [show a ++ e :: r = (a ++ [e]) ++ r by simp, cap_append _ v r (by simp [ha]),
    Finset.sum_eq_single (G.rev e)]
  · rw [show (a ++ [e]) ++ G.rev e :: G.rev (G.rev e) :: r = a ++ e :: G.rev e :: (e :: r) by
      simp [G.rev_rev], cup_append y v e (G.rev e) _ ha, if_pos ⟨rfl, he⟩, ← mul_assoc,
      mul_comm (G.wt _), G.wt_mul_wt_rev, one_mul]
    simp
  · intro d _ hd
    rw [show (a ++ [e]) ++ d :: G.rev d :: r = a ++ e :: d :: (G.rev d :: r) by simp,
      cup_append y v e d _ ha, if_neg (fun h => hd h.1), mul_zero]
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [G.src_rev]⟩) h

/-- A zigzag to the left is straight. -/
theorem cap_cup_succ {p m : ℕ} {y : G.Space s} (hy : y ∈ G.graded s m) (hp : p + 1 ≤ m) :
    G.cap p (G.cup (p + 1) y) = y := by
  refine ext_loops (cap_mem (cup_mem hy (by omega))) hy fun v l hL => ?_
  obtain ⟨a, r, rfl, ha, hr⟩ :=
    exists_split (show l.length = p + (m - p) by rw [hL.length_eq]; omega)
  rcases r with _ | ⟨e, r⟩
  · simp at hr; omega
  have he : G.src e = DartWalk.endV G.tgt v a :=
    ((isWalk_cons _ _ _).mp ((isWalk_append _ _ _).mp hL.isWalk).2).1
  rw [cap_append _ v _ ha, Finset.sum_eq_single e]
  · rw [show a ++ e :: G.rev e :: e :: r = (a ++ [e]) ++ G.rev e :: e :: r by simp,
      cup_append y v _ _ _ (by simp [ha]),
      if_pos ⟨(G.rev_rev e).symm, by simp [G.src_rev]⟩, ← mul_assoc, G.wt_mul_wt_rev,
      one_mul]
    simp
  · intro d _ hd
    rw [show a ++ d :: G.rev d :: e :: r = (a ++ [d]) ++ G.rev d :: e :: r by simp,
      cup_append y v _ _ _ (by simp [ha]),
      if_neg (fun h => hd (by rw [h.1, G.rev_rev])), mul_zero]
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩) h

/-- A contractible loop has the eigenvalue as its value. -/
theorem cap_cup_self {p m : ℕ} {y : G.Space s} (hy : y ∈ G.graded s m) (hp : p ≤ m) :
    G.cap p (G.cup p y) = (G.δ : ℂ) • y := by
  refine ext_loops (cap_mem (cup_mem hy hp)) (Submodule.smul_mem _ _ hy) fun v l hL => ?_
  obtain ⟨a, r, rfl, ha, -⟩ :=
    exists_split (show l.length = p + (m - p) by rw [hL.length_eq]; omega)
  rw [cap_append _ v r ha, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    ← G.sum_wt_mul_wt (DartWalk.endV G.tgt v a), Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [cup_append y v d _ r ha, if_pos ⟨rfl, (Finset.mem_filter.mp hd).2⟩, mul_assoc]

/-! ### Nested extrema and the full turn -/

/-- Nested local maxima on a split list: a sum over the walks in the middle. -/
theorem contract_append {c b : ℕ} (y : G.Space s) (v : V) {a : List D} (r : List D)
    (ha : a.length = c) :
    contractWith (W := G.Space) G.cap (s := s) c b y v (a ++ r) =
      ∑ e ∈ walks G.src G.tgt (DartWalk.endV G.tgt v a) b,
        G.wtProd e * y v (a ++ (e ++ (revWalk G.rev e ++ r))) := by
  induction b generalizing c a r with
  | zero => simp [contractWith, sum_walks_zero]
  | succ b ih =>
    show G.cap c (contractWith (W := G.Space) G.cap (c + 1) b y) v (a ++ r) = _
    rw [cap_append _ v r ha, sum_walks_succ]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [show a ++ d :: G.rev d :: r = (a ++ [d]) ++ G.rev d :: r by simp, ih _ (by simp [ha]),
      Finset.mul_sum]
    refine Finset.sum_congr (by simp) fun e _ => ?_
    simp [mul_assoc]

/-- Nested local minima on nothing have the length of two per string. -/
theorem nest_mem (s : Bool) (n : ℕ) :
    nestWith (W := G.Space) G.cup G.unit s n ∈ G.graded s (n + n) := by
  induction n with
  | zero => exact G.unit_mem s
  | succ n ih =>
    rw [show n + 1 + (n + 1) = n + n + 2 by omega]
    exact cup_mem ih (by omega)

/-- Nested local minima on nothing on a split list. -/
theorem nest_append {n : ℕ} {v : V} {a r : List D} (hv : G.col v = s) (ha : a.length = n)
    (hr : r.length = n) (hw : IsWalk G.src G.tgt v a) :
    nestWith (W := G.Space) G.cup G.unit s n v (a ++ r) =
      if r = revWalk G.rev a then G.wtProd a else 0 := by
  induction n generalizing a r with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero ha
    obtain rfl := List.eq_nil_of_length_eq_zero hr
    simp [nestWith, unit, hv]
  | succ n ih =>
    obtain ⟨a, a₂, rfl, ha', ha₂⟩ := exists_split (show a.length = n + 1 by omega)
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp ha₂
    rcases r with _ | ⟨d', r⟩
    · simp at hr
    simp at hr
    obtain ⟨hwa, hwd⟩ := (isWalk_append _ _ _).mp hw
    show G.cup n (nestWith (W := G.Space) G.cup G.unit s n) v (a ++ [d] ++ d' :: r) = _
    rw [show a ++ [d] ++ d' :: r = a ++ d :: d' :: r by simp, cup_append _ v d d' r ha',
      ih ha' hr hwa, revWalk_append, G.wtProd_append]
    have hsrc : G.src d = DartWalk.endV G.tgt v a := hwd.1
    by_cases h1 : d' = G.rev d <;> by_cases h2 : r = revWalk G.rev a <;>
      simp [h1, h2, hsrc, mul_comm]

/-- A box turned once is the box. -/
theorem turn {n : ℕ} {x : G.Space s} (hx : x ∈ G.graded s n) :
    contractWith (W := G.Space) G.cap (s := s) n n
      (G.ins n x (nestWith (W := G.Space) G.cup G.unit s n)) = x := by
  have hmem : ∀ (c b : ℕ) (f : G.Space s) (m : ℕ), f ∈ G.graded s (m + (b + b)) →
      contractWith (W := G.Space) G.cap (s := s) c b f ∈ G.graded s m := by
    intro c b f
    induction b generalizing c with
    | zero => intro m hf; simpa [contractWith] using hf
    | succ b ih =>
      intro m hf
      exact cap_mem (ih (c + 1) (m + 2) (by rwa [show m + 2 + (b + b) = m + (b + 1 + (b + 1)) by omega]))
  refine ext_loops (hmem _ _ _ _ (by
    rw [show n + (n + n) = n + n + n by omega]; exact ins_mem hx (nest_mem s n))) hx
    fun v l hL => ?_
  have h := contract_append (b := n) (G.ins n x (nestWith (W := G.Space) G.cup G.unit s n)) v []
    hL.length_eq
  simp only [List.append_nil] at h
  rw [h, Finset.sum_eq_single l]
  · rw [ins_append hx _ v _ hL.length_eq hL.length_eq,
      nest_append hL.col_eq hL.length_eq (by simp [hL.length_eq]) hL.isWalk, if_pos rfl,
      hL.endV_eq, mul_left_comm, G.wtProd_mul_wtProd hL.isWalk, hL.endV_eq,
      div_self (Complex.ofReal_ne_zero.mpr (G.lam_pos v).ne'), mul_one]
  · intro e he hne
    rw [hL.endV_eq, mem_walks] at he
    rw [ins_append hx _ v _ hL.length_eq he.1,
      nest_append hL.col_eq hL.length_eq (by simp [he.1]) hL.isWalk,
      if_neg (fun h' => hne ((Function.LeftInverse.injective
        (revWalk_revWalk G.involutive_rev)) h')), mul_zero, mul_zero]
  · intro hnot
    exact absurd (mem_walks.mpr ⟨hL.length_eq, by rw [hL.endV_eq]; exact hL.isWalk⟩) hnot

/-! ### The reflection -/

variable (G) in
omit [DecidableEq D] in
/-- The reflection: a loop is traversed backwards and the value conjugated. -/
def adj {s : Bool} : G.Space s →ₗ⋆[ℂ] G.Space s where
  toFun f v l := conj (f v (revWalk G.rev l))
  map_add' f g := funext fun v => funext fun l => by simp
  map_smul' c f := funext fun v => funext fun l => by simp

omit [DecidableEq D] in
/-- The reflected function at a list. -/
theorem adj_apply (f : G.Space s) (v : V) (l : List D) :
    G.adj f v l = conj (f v (revWalk G.rev l)) := rfl

omit [DecidableEq D] in
/-- A loop traversed backwards is a loop. -/
theorem IsLoop.revWalk {m : ℕ} {v : V} {l : List D} (h : G.IsLoop s m v l) :
    G.IsLoop s m v (revWalk G.rev l) := by
  obtain ⟨h1, h2⟩ := isWalk_revWalk G.src_rev G.tgt_rev h.isWalk
  rw [show DartWalk.endV G.tgt v l = v from h.endV_eq] at h1 h2
  exact ⟨h.col_eq, by simp [h.length_eq], h1, h2⟩

omit [DecidableEq D] in
/-- The reflection keeps the grading. -/
theorem adj_mem {m : ℕ} {f : G.Space s} (hf : f ∈ G.graded s m) : G.adj f ∈ G.graded s m := by
  intro v l h
  have hne : f v (DartWalk.revWalk G.rev l) ≠ 0 := fun h0 => h (by simp [adj_apply, h0])
  have hL := (hf v _ hne).revWalk
  rwa [revWalk_revWalk G.involutive_rev] at hL

omit [DecidableEq D] in
/-- The vertex before the last part of a loop is reached by that part backwards. -/
theorem IsLoop.endV_revWalk {m : ℕ} {v : V} {a r : List D} (h : G.IsLoop s m v (a ++ r)) :
    DartWalk.endV G.tgt v (DartWalk.revWalk G.rev r) = DartWalk.endV G.tgt v a := by
  obtain ⟨-, hr⟩ := (isWalk_append _ _ _).mp h.isWalk
  have h2 := (isWalk_revWalk G.src_rev G.tgt_rev hr).2
  have h3 : DartWalk.endV G.tgt (DartWalk.endV G.tgt v a) r = v := by simpa using h.endV_eq
  rwa [h3] at h2

/-- Reflection of a local minimum. -/
theorem adj_cup {p m : ℕ} {y : G.Space s} (hy : y ∈ G.graded s m) (hp : p ≤ m) :
    G.adj (G.cup p y) = G.cup (m - p) (G.adj y) := by
  refine ext_loops (adj_mem (cup_mem hy hp)) (cup_mem (adj_mem hy) (by omega)) fun v l hL => ?_
  obtain ⟨a, b, rfl, ha, hb⟩ :=
    exists_split (show l.length = (m - p) + (p + 2) by rw [hL.length_eq]; omega)
  rcases b with _ | ⟨d, _ | ⟨d', r⟩⟩
  · simp at hb
  · simp at hb
  simp at hb
  obtain ⟨-, hw⟩ := (isWalk_append _ _ _).mp hL.isWalk
  obtain ⟨hd, hd', -⟩ := hw
  rw [adj_apply, show DartWalk.revWalk G.rev (a ++ d :: d' :: r) =
      DartWalk.revWalk G.rev r ++ G.rev d' :: G.rev d :: DartWalk.revWalk G.rev a by
        simp [revWalk_append],
    cup_append y v _ _ _ (by simp [hb]), cup_append _ v _ _ _ ha, adj_apply, revWalk_append]
  have hd2 : G.src (G.rev d') = DartWalk.endV G.tgt v (DartWalk.revWalk G.rev r) := by
    have := IsLoop.endV_revWalk (a := a ++ [d, d']) (r := r) (by simpa using hL)
    rw [this]
    simp [G.src_rev]
  by_cases h1 : d' = G.rev d
  · subst h1
    rw [if_pos ⟨(congrArg G.rev (G.rev_rev d)).symm, hd2⟩, if_pos ⟨rfl, hd⟩]
    simp [G.rev_rev]
  · rw [if_neg (fun h => h1 (h.1.trans (G.rev_rev d')).symm), if_neg (fun h => h1 h.1)]
    simp

omit [DecidableEq D] in
/-- Reflection of a local maximum. -/
theorem adj_cap {p m : ℕ} {y : G.Space s} (hy : y ∈ G.graded s (m + 2)) (hp : p ≤ m) :
    G.adj (G.cap p y) = G.cap (m - p) (G.adj y) := by
  refine ext_loops (adj_mem (cap_mem hy)) (cap_mem (adj_mem hy)) fun v l hL => ?_
  obtain ⟨a, r, rfl, ha, hr⟩ :=
    exists_split (show l.length = (m - p) + p by rw [hL.length_eq]; omega)
  rw [adj_apply, revWalk_append, cap_append y v _ (by simp [hr]), cap_append _ v r ha, map_sum,
    hL.endV_revWalk]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [adj_apply, revWalk_append, G.rev_rev]

omit [DecidableEq D] in
/-- Reflection of an insertion. -/
theorem adj_ins {p m j : ℕ} {x : G.Space t} {y : G.Space s} (hx : x ∈ G.graded t j)
    (hy : y ∈ G.graded s m) (hp : p ≤ m) :
    G.adj (G.ins p x y) = G.ins (m - p) (G.adj x) (G.adj y) := by
  refine ext_loops (adj_mem (ins_mem hx hy)) (ins_mem (adj_mem hx) (adj_mem hy))
    fun v l hL => ?_
  obtain ⟨a, b, r, rfl, ha, hb, hr⟩ :=
    exists_split₃ (show l.length = (m - p) + j + p by rw [hL.length_eq]; omega)
  rw [adj_apply, revWalk_append, revWalk_append, List.append_assoc,
    ins_append hx y v _ (by simp [hr]) (by simp [hb]),
    ins_append (adj_mem hx) _ v r ha hb, adj_apply, adj_apply, revWalk_append, map_mul]
  have hu : DartWalk.endV G.tgt v (DartWalk.revWalk G.rev r) = DartWalk.endV G.tgt (DartWalk.endV G.tgt v a) b := by
    rw [IsLoop.endV_revWalk (a := a ++ b) (r := r) (by simpa using hL)]
    simp
  rw [hu]
  by_cases he : DartWalk.endV G.tgt (DartWalk.endV G.tgt v a) b = DartWalk.endV G.tgt v a
  · rw [he]
  · obtain ⟨hwb, -⟩ := (isWalk_append _ _ _).mp ((isWalk_append _ _ _).mp hL.isWalk).2
    have h2 := (isWalk_revWalk G.src_rev G.tgt_rev hwb).2
    rw [eq_zero_of_not_isLoop hx (v := DartWalk.endV G.tgt (DartWalk.endV G.tgt v a) b) fun hl =>
        he (hl.endV_eq.symm.trans h2),
      eq_zero_of_not_isLoop hx (v := DartWalk.endV G.tgt v a) fun hl => he ?_]
    have hl' := hl.revWalk
    rw [revWalk_revWalk G.involutive_rev] at hl'
    exact hl'.endV_eq

variable (G)

/-- The functions on the loops of a weighted bipartite graph, with their cups, caps, insertions
and reflection, satisfy the relations of planar isotopy, gluing and mirroring. -/
def starCalculus : StarCalculus G.Space where
  gr := G.graded
  unit := G.unit
  cup p := G.cup p
  cap p := G.cap p
  ins p := G.ins p
  δ := G.δ
  unit_mem := G.unit_mem
  cup_mem hy hp := cup_mem hy hp
  cap_mem hy _ := cap_mem hy
  ins_mem _ hx hy _ := ins_mem hx hy
  ins_unit hx := ins_unit hx
  unit_ins ht hy hp := unit_ins ht hy hp
  ins_cup _ hx hy hp hq := ins_cup hx hy hp hq
  ins_cap _ hx hy hp hq := ins_cap hx hy hp hq
  ins_ins _ _ hx hz hy hp hq := ins_ins hx hz hy hp hq
  ins_comm _ _ _ hx hz hy hpq hq := ins_comm hx hz hy hpq hq
  cap_cap hy hpq hq := cap_cap hy hpq hq
  cap_ins_left _ hx hy hpq hq := cap_ins_left hx hy hpq hq
  cap_ins_right _ hx hy hpq hq := cap_ins_right hx hy hpq hq
  cap_succ_cup hy hp := cap_succ_cup hy hp
  cap_cup_succ hy hp := cap_cup_succ hy hp
  cap_cup_self hy hp := cap_cup_self hy hp
  turn _ hx := turn hx
  adj := G.adj
  adj_adj x := funext fun v => funext fun l => by
    rw [adj_apply, adj_apply, revWalk_revWalk G.involutive_rev, Complex.conj_conj]
  adj_mem hx := adj_mem hx
  adj_unit s := funext fun v => funext fun l => by
    cases l <;> simp [adj_apply, unit]
  adj_cup hy hp := adj_cup hy hp
  adj_cap hy hp := adj_cap hy hp
  adj_ins _ hx hy hp := adj_ins hx hy hp

end DartGraph

end PlanarEmbedding

end
