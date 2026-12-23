/-
A move across a triangle as a composite of moves across triangles on which given affine functions
keep their signs.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Join
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Subdividing a triangle move

A triangle move replaces the segment from `a` to `b` of a polygonal path by the two segments
through a third point `c`, where the triangle `a b c` meets the rest of the path in `a` and `b`
only. Given finitely many affine functions, such a move is a composite of a bounded number of
moves across smaller triangles on each of which every function has constant weak sign. A map
which is affine on the closed sign regions of these functions carries each of the small triangles
to a triangle, so no shelling of the image disc is needed.

The moves enter through a relation `R` on paths, written as lists of vertices, which counts
steps. It has to allow the insertion of a point on a segment of the path and the moves across the
small triangles, each in one step.

## Main definitions

* `LowDimensionalTopology.Moves.pathSet`: the union of the segments of a path.

## Main results

* `LowDimensionalTopology.Moves.rel_triangle_of_subdivision`: the move across a triangle takes at most
  `7 ^ N` steps if there are `N` functions.
-/

open Set

namespace LowDimensionalTopology.Moves

private theorem triple_swap {α : Type*} (x y z : α) : ({y, x, z} : Set α) = {x, y, z} :=
  insert_comm y x {z}

private theorem triple_swap_right {α : Type*} (x y z : α) : ({x, z, y} : Set α) = {x, y, z} := by
  rw [pair_comm]

private theorem triple_rotate {α : Type*} (x y z : α) : ({y, z, x} : Set α) = {x, y, z} := by
  rw [triple_swap_right y x z, triple_swap]

private theorem triple_rev {α : Type*} (x y z : α) : ({z, y, x} : Set α) = {x, y, z} := by
  rw [triple_swap y z x, triple_rotate]

variable {P : Type*} [AddCommGroup P] [Module ℝ P]

/-- The union of the segments between consecutive vertices of a list. -/
def pathSet : List P → Set P
  | [] => ∅
  | [_] => ∅
  | x :: y :: l => segment ℝ x y ∪ pathSet (y :: l)

theorem pathSet_append_pair : ∀ (l : List P) (x y : P),
    pathSet (l ++ [x, y]) = pathSet (l ++ [x]) ∪ segment ℝ x y
  | [], x, y => by simp [pathSet]
  | [w], x, y => by simp [pathSet]
  | w :: w' :: l, x, y => by
    have h := pathSet_append_pair (w' :: l) x y
    simp only [List.cons_append, pathSet] at h ⊢
    rw [h, union_assoc]

/-- The points of a triangle have barycentric coordinates. -/
theorem exists_weights_of_mem {x y z p : P} (h : p ∈ convexHull ℝ ({x, y, z} : Set P)) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ p = α • x + β • y + γ • z := by
  rw [convexHull_insert (insert_nonempty y {z}), convexHull_pair, convexJoin_singleton_left]
    at h
  obtain ⟨q, ⟨b, c, hb, hc, hbc, rfl⟩, a, r, ha, hr, har, rfl⟩ := mem_iUnion₂.1 h
  refine ⟨a, r * b, r * c, ha, mul_nonneg hr hb, mul_nonneg hr hc, ?_, ?_⟩
  · linear_combination har + r * hbc
  · module

/-- Barycentric coordinates in a triangle that is not degenerate are unique. -/
theorem eq_of_weights {x y z : P} (hi : AffineIndependent ℝ ![x, y, z])
    {a b c a' b' c' : ℝ} (hs : a + b + c = a' + b' + c')
    (h : a • x + b • y + c • z = a' • x + b' • y + c' • z) : a = a' ∧ b = b' ∧ c = c' := by
  have hw := affineIndependent_iff.1 hi Finset.univ ![a - a', b - b', c - c']
    (by simp [Fin.sum_univ_three]; linarith)
    (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      linear_combination (norm := module) h)
  have h0 := hw 0 (Finset.mem_univ _)
  have h1 := hw 1 (Finset.mem_univ _)
  have h2 := hw 2 (Finset.mem_univ _)
  simp at h0 h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The facts about a triangle `x y z` cut from `z` to a point `d` inside the edge from `x` to
`y`. -/
private theorem cut {x y z d : P} (hi : AffineIndependent ℝ ![x, y, z])
    (hd : d ∈ openSegment ℝ x y) :
    convexHull ℝ ({x, d, z} : Set P) ⊆ convexHull ℝ {x, y, z} ∧
      AffineIndependent ℝ ![x, d, z] ∧ y ∉ convexHull ℝ ({x, d, z} : Set P) ∧
      (∀ p ∈ convexHull ℝ ({x, d, z} : Set P), p ∈ segment ℝ d y → p = d) ∧
      ∀ p ∈ convexHull ℝ ({x, d, z} : Set P), p ∈ segment ℝ y z → p = z := by
  obtain ⟨u, t, hu, ht, hut, rfl⟩ := hd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro p (rfl | rfl | rfl)
    · exact subset_convexHull ℝ _ (by simp)
    · exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) hu.le ht.le hut
    · exact subset_convexHull ℝ _ (by simp)
  · rw [affineIndependent_iff]
    intro s w hs h i hi'
    classical
    let w' : Fin 3 → ℝ := fun j => if j ∈ s then w j else 0
    have hs' : w' 0 + w' 1 + w' 2 = 0 := by
      rw [← Fin.sum_univ_three, Finset.sum_ite_mem, Finset.univ_inter]; exact hs
    have h' : w' 0 • x + w' 1 • (u • x + t • y) + w' 2 • z = 0 := by
      have := Fin.sum_univ_three fun j => w' j • ![x, u • x + t • y, z] j
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at this
      rw [← this, ← h]
      simp [w', ite_smul, Finset.sum_ite_mem, Finset.univ_inter]
    obtain ⟨e0, e1, e2⟩ := eq_of_weights hi (a := w' 0 + w' 1 * u) (b := w' 1 * t) (c := w' 2)
      (a' := 0) (b' := 0) (c' := 0) (by linear_combination hs' + w' 1 * hut)
      (by linear_combination (norm := module) h')
    have e1' : w' 1 = 0 := (mul_eq_zero.1 e1).resolve_right ht.ne'
    rw [e1', zero_mul, add_zero] at e0
    fin_cases i <;> simp_all [w']
  · intro h
    obtain ⟨α, β, γ, hα, hβ, hγ, hs, he⟩ := exists_weights_of_mem h
    obtain ⟨e0, e1, e2⟩ := eq_of_weights hi (a := α + β * u) (b := β * t) (c := γ)
      (a' := 0) (b' := 1) (c' := 0) (by linear_combination hs + β * hut)
      (by linear_combination (norm := module) -he)
    nlinarith [mul_nonneg hβ hu.le]
  · rintro p h ⟨r, s, hr, hs', hrs, rfl⟩
    obtain ⟨α, β, γ, hα, hβ, hγ, hs, he⟩ := exists_weights_of_mem h
    obtain ⟨e0, e1, e2⟩ := eq_of_weights hi (a := α + β * u) (b := β * t) (c := γ)
      (a' := r * u) (b' := r * t + s) (c' := 0)
      (by linear_combination hs + β * hut - r * hut - hrs)
      (by linear_combination (norm := module) -he)
    have hsr : r = β := by nlinarith
    subst hsr
    have hs0 : s = 0 := by linarith
    subst hs0
    rw [add_zero] at hrs
    simp [hrs]
  · rintro p h ⟨r, s, hr, hs', hrs, rfl⟩
    obtain ⟨α, β, γ, hα, hβ, hγ, hs, he⟩ := exists_weights_of_mem h
    obtain ⟨e0, e1, e2⟩ := eq_of_weights hi (a := α + β * u) (b := β * t) (c := γ)
      (a' := 0) (b' := r) (c' := s)
      (by linear_combination hs + β * hut - hrs) (by linear_combination (norm := module) -he)
    have hβ0 : β = 0 := by nlinarith [mul_nonneg hβ hu.le]
    have hr0 : r = 0 := by rw [← e1, hβ0, zero_mul]
    rw [hr0, zero_add] at hrs
    simp [hr0, hrs]

private theorem eq_zero_or_signs (u v w : ℝ) :
    (0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∨ u ≤ 0 ∧ v ≤ 0 ∧ w ≤ 0) ∨ u * v < 0 ∨ v * w < 0 ∨ w * u < 0 := by
  rcases lt_trichotomy u 0 with hu | hu | hu <;> rcases lt_trichotomy v 0 with hv | hv | hv <;>
    rcases lt_trichotomy w 0 with hw | hw | hw <;>
    first
      | exact .inl (.inl ⟨by linarith, by linarith, by linarith⟩)
      | exact .inl (.inr ⟨by linarith, by linarith, by linarith⟩)
      | exact .inr (.inl (by nlinarith))
      | exact .inr (.inr (.inl (by nlinarith)))
      | exact .inr (.inr (.inr (by nlinarith)))

private theorem exists_mem_openSegment_eq_zero (f : P →ᵃ[ℝ] ℝ) {x y : P} (h : f x * f y < 0) :
    ∃ d ∈ openSegment ℝ x y, f d = 0 := by
  have hne : f x - f y ≠ 0 := fun he => by
    rw [sub_eq_zero] at he; rw [he] at h; nlinarith [mul_self_nonneg (f y)]
  refine ⟨AffineMap.lineMap x y (f x / (f x - f y)), ?_, ?_⟩
  · rw [openSegment_eq_image_lineMap]
    refine ⟨_, ?_, rfl⟩
    rcases lt_or_gt_of_ne (sub_ne_zero.1 hne) with hlt | hlt
    · refine ⟨div_pos_of_neg_of_neg (by nlinarith) (by linarith), ?_⟩
      rw [div_lt_one_of_neg (by linarith)]; nlinarith
    · refine ⟨div_pos (by nlinarith) (by linarith), ?_⟩
      rw [div_lt_one (by linarith)]; nlinarith
  · rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
    field_simp
    ring

private theorem forall_sign {x y z : P} (f : P →ᵃ[ℝ] ℝ)
    (h : 0 ≤ f x ∧ 0 ≤ f y ∧ 0 ≤ f z ∨ f x ≤ 0 ∧ f y ≤ 0 ∧ f z ≤ 0) :
    (∀ p ∈ convexHull ℝ ({x, y, z} : Set P), 0 ≤ f p) ∨
      ∀ p ∈ convexHull ℝ ({x, y, z} : Set P), f p ≤ 0 := by
  rcases h with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  · exact .inl fun p hp => convexHull_min (by simp [insert_subset_iff, hx, hy, hz])
      ((convex_Ici (0 : ℝ)).affine_preimage f) hp
  · exact .inr fun p hp => convexHull_min (by simp [insert_subset_iff, hx, hy, hz])
      ((convex_Iic (0 : ℝ)).affine_preimage f) hp

/-- Reordering the vertices keeps a triangle from degenerating. -/
theorem independent_perm {x y z : P} (h : AffineIndependent ℝ ![x, y, z]) :
    AffineIndependent ℝ ![y, x, z] ∧ AffineIndependent ℝ ![x, z, y] := by
  refine ⟨?_, ?_⟩
  · convert h.comp_embedding (Equiv.swap (0 : Fin 3) 1).toEmbedding using 1
    funext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
  · convert h.comp_embedding (Equiv.swap (1 : Fin 3) 2).toEmbedding using 1
    funext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]

/-- The move across a triangle, wherever the segment lies on a path that meets the triangle in
this segment only. -/
private def CanMove (R : ℕ → List P → List P → Prop) (m : ℕ) (x y z : P) : Prop :=
  ∀ pre post, (∀ p ∈ convexHull ℝ ({x, y, z} : Set P),
      p ∈ pathSet (pre ++ [x]) ∪ pathSet (y :: post) → p = x ∨ p = y) →
    R m (pre ++ x :: y :: post) (pre ++ x :: z :: y :: post)

/-- A move across a triangle splits at a point of one of its edges into the moves across the two
halves, with one insertion of a point. -/
private theorem bisect {R : ℕ → List P → List P → Prop} {T : Set P}
    (htrans : ∀ {m m' l l' l''}, R m l l' → R m' l' l'' → R (m + m') l l'')
    (hsymm : ∀ {m l l'}, R m l l' → R m l' l)
    (hins : ∀ {pre post x y z}, segment ℝ x y ⊆ T → z ∈ openSegment ℝ x y →
      R 1 (pre ++ x :: y :: post) (pre ++ x :: z :: y :: post))
    {x y z d : P} (hi : AffineIndependent ℝ ![x, y, z])
    (hT : convexHull ℝ ({x, y, z} : Set P) ⊆ T) {m m' : ℕ} :
    (d ∈ openSegment ℝ x y → CanMove R m x d z → CanMove R m' z y d →
      CanMove R (1 + m + m') x y z) ∧
    (d ∈ openSegment ℝ y z → CanMove R m x y d → CanMove R m' x d z →
      CanMove R (m + m' + 1) x y z) ∧
    (d ∈ openSegment ℝ z x → CanMove R m x y d → CanMove R m' d y z →
      CanMove R (m + m' + 1) x y z) := by
  have hseg : ∀ {p q : P}, p ∈ ({x, y, z} : Set P) → q ∈ ({x, y, z} : Set P) →
      segment ℝ p q ⊆ T :=
    fun hp hq => (segment_subset_convexHull hp hq).trans hT
  refine ⟨fun hd h₁ h₂ pre post hfree => ?_, fun hd h₁ h₂ pre post hfree => ?_,
    fun hd h₁ h₂ pre post hfree => ?_⟩
  · obtain ⟨hsub, -, hy, hdy, -⟩ := cut hi hd
    obtain ⟨hsub', -, hx, -, hxz⟩ := cut (independent_perm hi).1 (openSegment_symm ℝ x y ▸ hd)
    refine htrans (htrans (hins (hseg (by simp) (by simp)) hd)
      (h₁ pre (y :: post) fun p hp hq => ?_)) (hsymm ?_)
    · rw [pathSet, union_comm (segment ℝ d y), ← union_assoc] at hq
      rcases hq with hq | hq
      · rcases hfree p (hsub hp) hq with rfl | rfl
        · exact .inl rfl
        · exact absurd hp hy
      · exact .inr (hdy p hp hq)
    · have h := h₂ (pre ++ [x]) post fun p hp hq => ?_
      · simpa using h
      have hp' : p ∈ convexHull ℝ ({y, d, z} : Set P) := by rwa [triple_rotate z y d]
      have hp'' : p ∈ convexHull ℝ ({x, y, z} : Set P) := by
        rw [triple_swap y x z]; exact hsub' hp'
      rw [List.append_assoc, List.singleton_append, pathSet_append_pair, union_right_comm] at hq
      rcases hq with hq | hq
      · rcases hfree p hp'' hq with rfl | rfl
        · exact absurd hp' hx
        · exact .inr rfl
      · exact .inl (hxz p hp' hq)
  · obtain ⟨hsub, -, hy, hdy, -⟩ :=
      cut (x := z) (y := y) (z := x) (d := d)
        (independent_perm (independent_perm (independent_perm hi).1).2).1
        (openSegment_symm ℝ y z ▸ hd)
    refine htrans (htrans (h₁ pre post fun p hp hq => hfree p ?_ hq)
      (h₂ pre (y :: post) fun p hp hq => ?_)) (hsymm ?_)
    · refine convexHull_min ?_ (convex_convexHull ℝ _) hp
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp),
        segment_subset_convexHull (by simp) (by simp) (openSegment_subset_segment ℝ _ _ hd)⟩
    · have hp' : p ∈ convexHull ℝ ({z, d, x} : Set P) := by rwa [triple_rev x d z]
      rw [pathSet, union_comm (segment ℝ d y), ← union_assoc] at hq
      rcases hq with hq | hq
      · rcases hfree p (triple_rev z y x ▸ hsub hp') hq with rfl | rfl
        · exact .inl rfl
        · exact absurd hp' hy
      · exact .inr (hdy p hp' hq)
    · simpa using hins (pre := pre ++ [x]) (post := post) (hseg (by simp) (by simp))
        (openSegment_symm ℝ y z ▸ hd)
  · obtain ⟨hsub, -, hx, hdx, -⟩ := cut (x := z) (y := x) (z := y) (d := d)
      (independent_perm (independent_perm hi).2).1 hd
    refine htrans (l' := pre ++ x :: d :: z :: y :: post)
      (htrans (h₁ pre post fun p hp hq => hfree p ?_ hq) ?_) (hsymm ?_)
    · refine convexHull_min ?_ (convex_convexHull ℝ _) hp
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp),
        segment_subset_convexHull (by simp) (by simp) (openSegment_subset_segment ℝ _ _ hd)⟩
    · have h := h₂ (pre ++ [x]) post fun p hp hq => ?_
      · simpa using h
      have hp' : p ∈ convexHull ℝ ({z, d, y} : Set P) := by
        rwa [← triple_rotate z d y]
      rw [List.append_assoc, List.singleton_append, pathSet_append_pair, union_right_comm] at hq
      rcases hq with hq | hq
      · rcases hfree p (triple_rotate z x y ▸ hsub hp') hq with rfl | rfl
        · exact absurd hp' hx
        · exact .inr rfl
      · exact .inl (hdx p hp' (segment_symm ℝ x d ▸ hq))
    · simpa using hins (pre := pre) (post := y :: post) (hseg (by simp) (by simp))
        (openSegment_symm ℝ z x ▸ hd)

/-- **A triangle move is a composite of moves in the sign regions of affine functions.** -/
theorem rel_triangle_of_subdivision (R : ℕ → List P → List P → Prop)
    (htrans : ∀ {m m' l l' l''}, R m l l' → R m' l' l'' → R (m + m') l l'')
    (hsymm : ∀ {m l l'}, R m l l' → R m l' l)
    (hmono : ∀ {m m' l l'}, m ≤ m' → R m l l' → R m' l l')
    (s : Finset (P →ᵃ[ℝ] ℝ)) {a b c : P} (habc : AffineIndependent ℝ ![a, b, c])
    (hins : ∀ {pre post x y z}, segment ℝ x y ⊆ convexHull ℝ {a, b, c} →
      z ∈ openSegment ℝ x y → R 1 (pre ++ x :: y :: post) (pre ++ x :: z :: y :: post))
    (hsmall : ∀ {pre post x y z}, AffineIndependent ℝ ![x, y, z] →
      convexHull ℝ ({x, y, z} : Set P) ⊆ convexHull ℝ {a, b, c} →
      (∀ f ∈ s, (∀ p ∈ convexHull ℝ ({x, y, z} : Set P), 0 ≤ f p) ∨
        ∀ p ∈ convexHull ℝ ({x, y, z} : Set P), f p ≤ 0) →
      (∀ p ∈ convexHull ℝ ({x, y, z} : Set P),
        p ∈ pathSet (pre ++ [x]) ∪ pathSet (y :: post) → p = x ∨ p = y) →
      R 1 (pre ++ x :: y :: post) (pre ++ x :: z :: y :: post)) :
    R (7 ^ s.card) [a, b] [a, c, b] := by
  classical
  let T : Set P := convexHull ℝ {a, b, c}
  let Sub : P → P → P → Finset (P →ᵃ[ℝ] ℝ) → Prop := fun x y z t =>
    AffineIndependent ℝ ![x, y, z] ∧ convexHull ℝ ({x, y, z} : Set P) ⊆ T ∧
      ∀ f ∈ s, f ∉ t → (∀ p ∈ convexHull ℝ ({x, y, z} : Set P), 0 ≤ f p) ∨
        ∀ p ∈ convexHull ℝ ({x, y, z} : Set P), f p ≤ 0
  have mono : ∀ {m m' x y z}, m ≤ m' → CanMove R m x y z → CanMove R m' x y z :=
    fun hm h pre post hf => hmono hm (h pre post hf)
  suffices key : ∀ t ⊆ s, ∀ x y z, Sub x y z t → CanMove R (7 ^ t.card) x y z by
    have h := key s subset_rfl a b c ⟨habc, subset_rfl, fun f hf hf' => absurd hf hf'⟩ [] []
    exact h fun p _ hp => by simp [pathSet] at hp
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ x y z ⟨hi, hT, hs⟩ pre post hf
    exact hsmall hi hT (fun f h => hs f h (Finset.notMem_empty f)) hf
  | insert f t hft ih =>
    intro hsub x y z hxyz
    obtain ⟨-, hts⟩ := Finset.insert_subset_iff.1 hsub
    set g := 7 ^ t.card
    have hg : 1 ≤ g := Nat.one_le_pow _ _ (by norm_num)
    have flat : ∀ {x y z}, Sub x y z (insert f t) →
        (0 ≤ f x ∧ 0 ≤ f y ∧ 0 ≤ f z ∨ f x ≤ 0 ∧ f y ≤ 0 ∧ f z ≤ 0) → CanMove R g x y z :=
      fun {x y z} h hf => ih hts x y z ⟨h.1, h.2.1, fun e he het => (eq_or_ne e f).elim
        (fun hef => hef ▸ forall_sign f hf)
        fun hef => h.2.2 e he (by simp [hef, het])⟩
    -- the halves of a triangle
    have halves : ∀ {x y z d : P}, Sub x y z (insert f t) → d ∈ openSegment ℝ x y →
        Sub x d z (insert f t) ∧ Sub z y d (insert f t) := by
      intro x y z d h hd
      obtain ⟨hsub₁, hi₁, -⟩ := cut h.1 hd
      obtain ⟨hsub₂, hi₂, -⟩ := cut (independent_perm h.1).1 (openSegment_symm ℝ x y ▸ hd)
      have hsub₂' : convexHull ℝ ({z, y, d} : Set P) ⊆ convexHull ℝ {x, y, z} := by
        rw [← triple_rotate z y d, triple_swap y x z]
        exact hsub₂
      exact ⟨⟨hi₁, hsub₁.trans h.2.1, fun e he het => (h.2.2 e he het).imp
          (fun k p hp => k p (hsub₁ hp)) fun k p hp => k p (hsub₁ hp)⟩,
        ⟨(independent_perm (independent_perm hi₂).2).1, hsub₂'.trans h.2.1,
          fun e he het => (h.2.2 e he het).imp
            (fun k p hp => k p (hsub₂' hp)) fun k p hp => k p (hsub₂' hp)⟩⟩
    have perm : ∀ {x y z}, Sub x y z (insert f t) → Sub y x z (insert f t) ∧
        Sub x z y (insert f t) := by
      intro x y z h
      refine ⟨⟨(independent_perm h.1).1, ?_, ?_⟩, ⟨(independent_perm h.1).2, ?_, ?_⟩⟩ <;>
        first
          | rw [triple_swap x y z]
          | rw [triple_swap_right x y z]
      exacts [h.2.1, h.2.2, h.2.1, h.2.2]
    -- cutting at a zero of `f` leaves triangles of a smaller kind
    have split : ∀ {m : ℕ} (Q : P → P → P → Prop),
        (∀ {x y z}, Sub x y z (insert f t) → Q x y z → CanMove R m x y z) →
        ∀ {x y z}, Sub x y z (insert f t) →
        (f x * f y < 0 → ∀ d, f d = 0 → Q x d z ∧ Q z y d) →
        (f y * f z < 0 → ∀ d, f d = 0 → Q x y d ∧ Q x d z) →
        (f z * f x < 0 → ∀ d, f d = 0 → Q x y d ∧ Q d y z) →
        (¬ (0 ≤ f x ∧ 0 ≤ f y ∧ 0 ≤ f z ∨ f x ≤ 0 ∧ f y ≤ 0 ∧ f z ≤ 0)) →
        CanMove R (m + m + 1) x y z := by
      intro m Q hQ x y z h k₁ k₂ k₃ hne
      rcases (eq_zero_or_signs (f x) (f y) (f z)).resolve_left hne with hneg | hneg | hneg
      · obtain ⟨d, hd, hfd⟩ := exists_mem_openSegment_eq_zero f hneg
        have hh := halves h hd
        rw [show m + m + 1 = 1 + m + m by omega]
        exact (bisect (R := R) @htrans @hsymm @hins h.1 h.2.1).1 hd (hQ hh.1 (k₁ hneg d hfd).1)
          (hQ hh.2 (k₁ hneg d hfd).2)
      · obtain ⟨d, hd, hfd⟩ := exists_mem_openSegment_eq_zero f hneg
        have hh := halves (perm (perm h).1).2 hd
        exact (bisect (R := R) @htrans @hsymm @hins h.1 h.2.1).2.1 hd
          (hQ (perm (perm hh.1).2).1 (k₂ hneg d hfd).1) (hQ (perm hh.2).2 (k₂ hneg d hfd).2)
      · obtain ⟨d, hd, hfd⟩ := exists_mem_openSegment_eq_zero f hneg
        have hh := halves (perm (perm h).2).1 hd
        exact (bisect (R := R) @htrans @hsymm @hins h.1 h.2.1).2.2 hd
          (hQ (perm hh.2).1 (k₃ hneg d hfd).1) (hQ (perm (perm hh.1).1).2 (k₃ hneg d hfd).2)
    -- with a zero at a vertex, one cut suffices
    have one : ∀ {x y z}, Sub x y z (insert f t) → f x = 0 ∨ f y = 0 ∨ f z = 0 →
        CanMove R (g + g + 1) x y z := by
      intro x y z h h0
      by_cases hne : 0 ≤ f x ∧ 0 ≤ f y ∧ 0 ≤ f z ∨ f x ≤ 0 ∧ f y ≤ 0 ∧ f z ≤ 0
      · exact mono (by omega) (flat h hne)
      refine split (m := g) (fun x y z => 0 ≤ f x ∧ 0 ≤ f y ∧ 0 ≤ f z ∨
        f x ≤ 0 ∧ f y ≤ 0 ∧ f z ≤ 0) (fun hs hf => flat hs hf) h ?_ ?_ ?_ hne <;>
      · intro hneg d hd
        rcases h0 with h0 | h0 | h0 <;>
          first
            | simp [h0] at hneg
            | constructor <;> (rcases mul_neg_iff.1 hneg with ⟨p, q⟩ | ⟨p, q⟩ <;>
                first
                  | exact .inl ⟨by linarith, by linarith, by linarith⟩
                  | exact .inr ⟨by linarith, by linarith, by linarith⟩)
    rw [Finset.card_insert_of_notMem hft, pow_succ]
    by_cases hne : 0 ≤ f x ∧ 0 ≤ f y ∧ 0 ≤ f z ∨ f x ≤ 0 ∧ f y ≤ 0 ∧ f z ≤ 0
    · exact mono (by omega) (flat hxyz hne)
    refine mono (m := g + g + 1 + (g + g + 1) + 1) (by omega) ?_
    refine split (fun x y z => f x = 0 ∨ f y = 0 ∨ f z = 0) (fun hs hf => one hs hf) hxyz
      ?_ ?_ ?_ hne <;>
    · intro _ d hd; simp [hd]

end LowDimensionalTopology.Moves
