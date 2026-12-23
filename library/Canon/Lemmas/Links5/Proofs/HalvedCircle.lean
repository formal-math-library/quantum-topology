/-
A circle with halved edges.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Pi

/-!
# A circle with halved edges

A circle with `n` vertices has `2 * n` vertices after its edges are halved: the old vertices and the
middles of the edges.  A point is given by its weights on the vertices, and it lies on an edge when
only the two ends of an edge carry weight.  For `n` at least three, both circles have the same
points.

## Main results

* `Links5.halfMap`: the map that takes the weights on the `2 * n` vertices to those on the `n`
  vertices.
* `Links5.onEdge_halfMap`, `Links5.halfMap_injOn`, `Links5.exists_halfMap_eq`: it is a bijection
  between the points of the two circles.
-/

namespace Links5

variable {n : ℕ}

/-- The vertex `i` of the circle after the edges are halved. -/
def oldVertex (i : Fin n) : Fin (2 * n) := ⟨2 * i, by omega⟩

/-- The middle of the edge from `i` to the next vertex. -/
def midVertex (i : Fin n) : Fin (2 * n) := ⟨2 * i + 1, by omega⟩

theorem oldVertex_injective : Function.Injective (oldVertex (n := n)) := fun i j h => by
  simpa [oldVertex, Fin.ext_iff] using h

theorem midVertex_injective : Function.Injective (midVertex (n := n)) := fun i j h => by
  simpa [midVertex, Fin.ext_iff] using h

theorem oldVertex_ne_midVertex (i j : Fin n) : oldVertex i ≠ midVertex j := fun h => by
  have := congrArg Fin.val h
  simp only [oldVertex, midVertex] at this
  omega

theorem exists_vertex_eq (a : Fin (2 * n)) : ∃ i, oldVertex i = a ∨ midVertex i = a := by
  refine ⟨⟨a / 2, by omega⟩, ?_⟩
  rcases Nat.even_or_odd' a.val with ⟨k, h | h⟩
  · exact .inl (Fin.ext (by simp only [oldVertex]; omega))
  · exact .inr (Fin.ext (by simp only [midVertex]; omega))

/-- A sum over the vertices of the halved circle. -/
theorem sum_halved (z : Fin (2 * n) → ℝ) :
    ∑ a, z a = ∑ i, z (oldVertex i) + ∑ i, z (midVertex i) := by
  have h : Function.Bijective (Sum.elim oldVertex midVertex : Fin n ⊕ Fin n → Fin (2 * n)) := by
    refine ⟨oldVertex_injective.sumElim midVertex_injective oldVertex_ne_midVertex, fun a => ?_⟩
    obtain ⟨i, h | h⟩ := exists_vertex_eq a
    exacts [⟨.inl i, h⟩, ⟨.inr i, h⟩]
  rw [← h.sum_comp, Fintype.sum_sum_type]
  rfl

variable [NeZero n]

theorem oldVertex_add_one (i : Fin n) : oldVertex i + 1 = midVertex i := by
  refine Fin.ext ?_
  have h := i.2
  rw [Fin.val_add, Fin.val_one']
  simp only [oldVertex, midVertex]
  rw [Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]

theorem midVertex_add_one (i : Fin n) : midVertex i + 1 = oldVertex (i + 1) := by
  refine Fin.ext ?_
  rw [Fin.val_add, Fin.val_one']
  simp only [oldVertex, midVertex]
  rw [Nat.add_mod_mod, Fin.val_add, Fin.val_one', Nat.add_mod_mod, ← Nat.mul_mod_mul_left]
  ring_nf

/-- The weights on the vertices of the circle that describe the same point as weights on the
vertices of the halved circle. -/
noncomputable def halfMap : (Fin (2 * n) → ℝ) →ₗ[ℝ] Fin n → ℝ where
  toFun z k := z (oldVertex k) + (z (midVertex k) + z (midVertex (k - 1))) / 2
  map_add' z w := by
    ext k
    simp only [Pi.add_apply]
    ring
  map_smul' c z := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem halfMap_apply (z : Fin (2 * n) → ℝ) (k : Fin n) :
    halfMap z k = z (oldVertex k) + (z (midVertex k) + z (midVertex (k - 1))) / 2 := rfl

/-- The weights lie on an edge of the circle. -/
def OnEdge {m : ℕ} [NeZero m] (z : Fin m → ℝ) : Prop := ∃ s, ∀ c, z c ≠ 0 → c = s ∨ c = s + 1

/-- The edges of the halved circle, by the middles and the old vertices on them. -/
theorem onEdge_halved_iff {z : Fin (2 * n) → ℝ} : OnEdge z ↔ ∃ i,
    (∀ k, z (midVertex k) ≠ 0 → k = i) ∧ ((∀ k, z (oldVertex k) ≠ 0 → k = i) ∨
      ∀ k, z (oldVertex k) ≠ 0 → k = i + 1) := by
  constructor
  · rintro ⟨s, h⟩
    obtain ⟨i, rfl | rfl⟩ := exists_vertex_eq s
    · rw [oldVertex_add_one] at h
      exact ⟨i, fun k hk => midVertex_injective ((h _ hk).resolve_left
        (oldVertex_ne_midVertex _ _).symm), .inl fun k hk => oldVertex_injective
          ((h _ hk).resolve_right (oldVertex_ne_midVertex _ _))⟩
    · rw [midVertex_add_one] at h
      exact ⟨i, fun k hk => midVertex_injective ((h _ hk).resolve_right
        (oldVertex_ne_midVertex _ _).symm), .inr fun k hk => oldVertex_injective
          ((h _ hk).resolve_left (oldVertex_ne_midVertex _ _))⟩
  · rintro ⟨i, h1, h2 | h2⟩
    · refine ⟨oldVertex i, fun c hc => ?_⟩
      obtain ⟨k, rfl | rfl⟩ := exists_vertex_eq c
      exacts [.inl (h2 k hc ▸ rfl), .inr (by rw [oldVertex_add_one, h1 k hc])]
    · refine ⟨midVertex i, fun c hc => ?_⟩
      obtain ⟨k, rfl | rfl⟩ := exists_vertex_eq c
      exacts [.inr (by rw [midVertex_add_one, h2 k hc]), .inl (h1 k hc ▸ rfl)]

/-- The sum of the weights stays. -/
theorem sum_halfMap (z : Fin (2 * n) → ℝ) : ∑ k, halfMap z k = ∑ a, z a := by
  simp only [halfMap_apply, Finset.sum_add_distrib, ← Finset.sum_div, sum_halved]
  rw [show ∑ k, z (midVertex (k - 1)) = ∑ k, z (midVertex k) from
    (Equiv.subRight (1 : Fin n)).sum_comp fun k => z (midVertex k)]
  ring

theorem halfMap_nonneg {z : Fin (2 * n) → ℝ} (hz : ∀ a, 0 ≤ z a) (k : Fin n) : 0 ≤ halfMap z k :=
  add_nonneg (hz _) (div_nonneg (add_nonneg (hz _) (hz _)) zero_le_two)

/-- A point on an edge of the halved circle lies on an edge of the circle. -/
theorem onEdge_halfMap {z : Fin (2 * n) → ℝ} (h : OnEdge z) : OnEdge (halfMap z) := by
  obtain ⟨i, h1, h2⟩ := onEdge_halved_iff.1 h
  refine ⟨i, fun k hk => ?_⟩
  by_contra! hne
  refine hk ?_
  have h3 : z (midVertex k) = 0 := by_contra fun h => hne.1 (h1 k h)
  have h4 : z (midVertex (k - 1)) = 0 := by_contra fun h => hne.2 (sub_eq_iff_eq_add.1 (h1 _ h))
  have h5 : z (oldVertex k) = 0 := by_contra fun h => h2.elim (fun h2 => hne.1 (h2 k h))
    fun h2 => hne.2 (h2 k h)
  rw [halfMap_apply, h3, h4, h5]
  norm_num

/-- The weight at the middle of an edge is given by the weights at its ends. -/
theorem midVertex_eq_min (hn : 3 ≤ n) {z : Fin (2 * n) → ℝ} (hz : ∀ a, 0 ≤ z a) (h : OnEdge z)
    (k : Fin n) : z (midVertex k) = 2 * min (halfMap z k) (halfMap z (k + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hs1 : ∀ i : Fin (m + 3), i + 1 ≠ i := fun i => by simp
  have hs2 : ∀ i : Fin (m + 3), i + 1 + 1 ≠ i := fun i => by
    rw [add_assoc, Ne, add_eq_left]
    exact ne_of_gt (by simp [Fin.lt_def, Fin.val_add, Nat.mod_eq_of_lt])
  obtain ⟨i, h1, h2⟩ := onEdge_halved_iff.1 h
  have e1 := halfMap_apply z k
  have e2 := halfMap_apply z (k + 1)
  rw [add_sub_cancel_right] at e2
  have p1 := hz (oldVertex k)
  have p2 := hz (midVertex (k - 1))
  have p3 := hz (oldVertex (k + 1))
  have p4 := hz (midVertex (k + 1))
  have key : (z (oldVertex k) = 0 ∧ z (midVertex (k - 1)) = 0) ∨
      (z (oldVertex (k + 1)) = 0 ∧ z (midVertex (k + 1)) = 0) := by
    by_contra! hne
    have h3 : k = i ∨ k = i + 1 := by
      by_cases h3 : z (oldVertex k) = 0
      · exact .inr (sub_eq_iff_eq_add.1 (h1 _ (hne.1 h3)))
      · exact h2.elim (fun h2 => .inl (h2 k h3)) fun h2 => .inr (h2 k h3)
    have h4 : k + 1 = i ∨ k + 1 = i + 1 ∧ ∀ k, z (oldVertex k) ≠ 0 → k = i + 1 := by
      by_cases h4 : z (oldVertex (k + 1)) = 0
      · exact .inl (h1 _ (hne.2 h4))
      · exact h2.elim (fun h2 => .inl (h2 _ h4)) fun h2 => .inr ⟨h2 _ h4, h2⟩
    rcases h4 with h4 | ⟨h4, h5⟩
    · rcases h3 with rfl | rfl
      exacts [hs1 _ h4, hs2 _ h4]
    · obtain rfl := add_right_cancel h4
      have h6 : z (oldVertex k) = 0 := by_contra fun h6 => hs1 k (h5 k h6).symm
      exact hs1 k (sub_eq_iff_eq_add.1 (h1 _ (hne.1 h6))).symm
  rcases key with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [min_eq_left (by linarith)]
    linarith
  · rw [min_eq_right (by linarith)]
    linarith

theorem halfMap_injOn (hn : 3 ≤ n) {z w : Fin (2 * n) → ℝ} (hz : ∀ a, 0 ≤ z a) (hw : ∀ a, 0 ≤ w a)
    (h : OnEdge z) (h' : OnEdge w) (e : halfMap z = halfMap w) : z = w := by
  have h1 : ∀ k, z (midVertex k) = w (midVertex k) := fun k => by
    rw [midVertex_eq_min hn hz h, midVertex_eq_min hn hw h', e]
  funext a
  obtain ⟨k, rfl | rfl⟩ := exists_vertex_eq a
  · have h2 := congrFun e k
    rw [halfMap_apply, halfMap_apply, h1, h1] at h2
    exact add_right_cancel h2
  · exact h1 k

theorem halfMap_single_oldVertex (i : Fin n) (a : ℝ) :
    halfMap (Pi.single (oldVertex i) a) = Pi.single i a := by
  funext k
  simp [halfMap_apply, Pi.single_apply, oldVertex_injective.eq_iff,
    (oldVertex_ne_midVertex _ _).symm]

theorem halfMap_single_midVertex (i : Fin n) (a : ℝ) :
    halfMap (Pi.single (midVertex i) a) = Pi.single i (a / 2) + Pi.single (i + 1) (a / 2) := by
  funext k
  simp [halfMap_apply, Pi.single_apply, midVertex_injective.eq_iff, oldVertex_ne_midVertex,
    sub_eq_iff_eq_add, add_div, ite_div]

/-- Every point on an edge of the circle lies on an edge of the halved circle. -/
theorem exists_halfMap_eq (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (h : OnEdge x) :
    ∃ z, (∀ a, 0 ≤ z a) ∧ OnEdge z ∧ halfMap z = x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨i, h⟩ := h
  have hs : i + 1 ≠ i := by simp
  have h1 : x = Pi.single i (x i) + Pi.single (i + 1) (x (i + 1)) := by
    funext k
    by_cases h2 : k = i
    · subst h2; simp
    by_cases h3 : k = i + 1
    · subst h3; simp [hs]
    · simp [h2, h3, not_not.1 fun h4 => (h k h4).elim h2 h3]
  have hnn : ∀ {a b : Fin (2 * (m + 2))} {p q : ℝ}, 0 ≤ p → 0 ≤ q → ∀ c,
      0 ≤ (Pi.single a p + Pi.single b q : Fin (2 * (m + 2)) → ℝ) c := fun hp hq c => by
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> positivity
  rcases le_total (x (i + 1)) (x i) with h2 | h2
  · refine ⟨Pi.single (oldVertex i) (x i - x (i + 1)) + Pi.single (midVertex i) (2 * x (i + 1)),
      hnn (sub_nonneg.2 h2) (by linarith [hx (i + 1)]), ?_, ?_⟩
    · refine ⟨oldVertex i, fun c hc => ?_⟩
      rw [oldVertex_add_one]
      by_contra! h3
      simp [h3] at hc
    · rw [map_add, halfMap_single_oldVertex, halfMap_single_midVertex, ← add_assoc,
        ← Pi.single_add]
      conv_rhs => rw [h1]
      congr 2 <;> ring
  · refine ⟨Pi.single (midVertex i) (2 * x i) + Pi.single (oldVertex (i + 1)) (x (i + 1) - x i),
      hnn (by linarith [hx i]) (sub_nonneg.2 h2), ?_, ?_⟩
    · refine ⟨midVertex i, fun c hc => ?_⟩
      rw [midVertex_add_one]
      by_contra! h3
      simp [h3] at hc
    · rw [map_add, halfMap_single_oldVertex, halfMap_single_midVertex, add_assoc, ← Pi.single_add]
      conv_rhs => rw [h1]
      congr 2 <;> ring

end Links5
