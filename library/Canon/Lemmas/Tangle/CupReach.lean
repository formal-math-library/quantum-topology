/-
Every crossingless pairing of points on a line is reached from the consecutive pairs by cups and
caps at neighbouring points.
-/
import Canon.Lemmas.Tangle.ClosureSum
import Canon.Lemmas.TemperleyLieb.Ops

/-!
# Reaching the crossingless pairings by cups and caps

A cup and a cap at two neighbouring bottom points turn a crossingless pairing into a crossingless
pairing (`TemperleyLiebB.IsDiagram.cupCapAt`), and every crossingless pairing of `2 N` points on
a line is obtained in this way from the pairing of the consecutive points
(`TemperleyLiebB.isDiagram_induction_cups`, an induction principle).

The induction runs on the total length of the arcs of a pairing.  A pairing other than the
consecutive one has an arc of length at least `2`; below a shortest such arc, from `p` to `q`,
the points are joined in consecutive pairs, so that `p + 1` is joined to `p + 2`.  A cup and a
cap at `p` and `p + 1` give a pairing with shorter arcs, from which the original one is recovered
by a cup and a cap at `p + 1` and `p + 2`.
-/

open Equiv

namespace TemperleyLiebB

variable {m n : ℕ}

/-! ### Cups and caps -/

section Values

variable {α : Type*} [DecidableEq α] {κ : Perm α} {u v : α}

/-- A cup and a cap at `u` and `v` join `u` to `v`. -/
theorem cupCapAt_apply_left (hne : ∀ x, κ x ≠ x) (huv : u ≠ v) : cupCapAt u v κ u = v := by
  change swap (κ u) v (κ (swap (κ u) v u)) = v
  rw [swap_apply_of_ne_of_ne (hne u).symm huv, swap_apply_left]

/-- A cup and a cap at `u` and `v` join `v` to `u`. -/
theorem cupCapAt_apply_right (hinv : ∀ x, κ (κ x) = x) (hne : ∀ x, κ x ≠ x) (huv : u ≠ v) :
    cupCapAt u v κ v = u := by
  change swap (κ u) v (κ (swap (κ u) v v)) = u
  rw [swap_apply_right, hinv, swap_apply_of_ne_of_ne (hne u).symm huv]

/-- A cup and a cap at `u` and `v` join the former partner of `u` to the former partner of
`v`. -/
theorem cupCapAt_apply_apply_left (hne : ∀ x, κ x ≠ x) (huv : u ≠ v) :
    cupCapAt u v κ (κ u) = κ v := by
  change swap (κ u) v (κ (swap (κ u) v (κ u))) = κ v
  rw [swap_apply_left, swap_apply_of_ne_of_ne (fun h => huv (κ.injective h).symm) (hne v)]

/-- A cup and a cap at `u` and `v` join the former partner of `v` to the former partner of
`u`, when `u` and `v` were not joined. -/
theorem cupCapAt_apply_apply_right (hinv : ∀ x, κ (κ x) = x) (hne : ∀ x, κ x ≠ x)
    (huv : u ≠ v) : cupCapAt u v κ (κ v) = κ u := by
  change swap (κ u) v (κ (swap (κ u) v (κ v))) = κ u
  rw [swap_apply_of_ne_of_ne (fun e => huv (κ.injective e).symm) (hne v), hinv,
    swap_apply_right]

/-- A cup and a cap at `u` and `v` do not change the partner of a point other than `u`, `v` and
their former partners. -/
theorem cupCapAt_apply_of_ne (hinv : ∀ x, κ (κ x) = x) {x : α} (hxu : x ≠ u) (hxw : x ≠ κ u)
    (hxv : x ≠ v) (hxz : x ≠ κ v) : cupCapAt u v κ x = κ x := by
  change swap (κ u) v (κ (swap (κ u) v x)) = κ x
  rw [swap_apply_of_ne_of_ne hxw hxv, swap_apply_of_ne_of_ne (fun h => hxu (κ.injective h))
    fun h => hxz (by rw [← h, hinv])]

/-- The values of the pairing obtained by a cup and a cap at the points `u` and `v`: these two
points are joined, their former partners are joined, and nothing else changes. -/
theorem cupCapAt_apply_cases (hinv : ∀ x, κ (κ x) = x) (hne : ∀ x, κ x ≠ x) (huv : u ≠ v)
    (x : α) :
    (x = u ∧ cupCapAt u v κ x = v) ∨ (x = v ∧ cupCapAt u v κ x = u) ∨
      (x = κ u ∧ cupCapAt u v κ x = κ v) ∨ (x = κ v ∧ cupCapAt u v κ x = κ u) ∨
      (x ≠ u ∧ x ≠ v ∧ x ≠ κ u ∧ x ≠ κ v ∧ cupCapAt u v κ x = κ x) := by
  by_cases hxu : x = u
  · exact Or.inl ⟨hxu, by rw [hxu, cupCapAt_apply_left hne huv]⟩
  by_cases hxv : x = v
  · exact Or.inr (Or.inl ⟨hxv, by rw [hxv, cupCapAt_apply_right hinv hne huv]⟩)
  by_cases hxw : x = κ u
  · exact Or.inr (Or.inr (Or.inl ⟨hxw, by rw [hxw, cupCapAt_apply_apply_left hne huv]⟩))
  by_cases hxz : x = κ v
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hxz, ?_⟩)))
    rw [hxz, cupCapAt_apply_apply_right hinv hne huv]
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hxu, hxv, hxw, hxz,
      cupCapAt_apply_of_ne hinv hxu hxw hxv hxz⟩)))

/-- A cup and a cap at `u` and `v`, followed by a cup and a cap at `v` and its former partner,
give the pairing back. -/
theorem cupCapAt_cupCapAt (hinv : ∀ x, κ (κ x) = x) (hne : ∀ x, κ x ≠ x) (huv : u ≠ v) :
    cupCapAt v (κ v) (cupCapAt u v κ) = κ := by
  have hwz : κ u ≠ κ v := fun e => huv (κ.injective e)
  refine Equiv.ext fun x => ?_
  change swap (cupCapAt u v κ v) (κ v) (cupCapAt u v κ (swap (cupCapAt u v κ v) (κ v) x)) = κ x
  rw [cupCapAt_apply_right hinv hne huv]
  by_cases hxu : x = u
  · rw [hxu, swap_apply_left, cupCapAt_apply_apply_right hinv hne huv,
      swap_apply_of_ne_of_ne (hne u) hwz]
  by_cases hxz : x = κ v
  · rw [hxz, swap_apply_right, cupCapAt_apply_left hne huv,
      swap_apply_of_ne_of_ne huv.symm (hne v).symm, hinv]
  by_cases hxv : x = v
  · rw [hxv, swap_apply_of_ne_of_ne huv.symm (hne v).symm, cupCapAt_apply_right hinv hne huv,
      swap_apply_left]
  by_cases hxw : x = κ u
  · rw [hxw, swap_apply_of_ne_of_ne (hne u) hwz, cupCapAt_apply_apply_left hne huv,
      swap_apply_right, hinv]
  · rw [swap_apply_of_ne_of_ne hxu hxz, cupCapAt_apply_of_ne hinv hxu hxw hxv hxz,
      swap_apply_of_ne_of_ne (fun e => hxw (by rw [← e, hinv])) fun e => hxv (κ.injective e)]

end Values

/-- In a crossingless pairing, a point that lies between the two ends of an arc is joined to a
point between the two ends of that arc. -/
theorem IsDiagram.between_of_between {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsDiagram f)
    {x y : Fin m ⊕ Fin n}
    (h : boundaryPos x < boundaryPos y ∧ boundaryPos y < boundaryPos (f x) ∨
      boundaryPos (f x) < boundaryPos y ∧ boundaryPos y < boundaryPos x) :
    boundaryPos x < boundaryPos (f y) ∧ boundaryPos (f y) < boundaryPos (f x) ∨
      boundaryPos (f x) < boundaryPos (f y) ∧ boundaryPos (f y) < boundaryPos x := by
  obtain ⟨hinv, hne, hni⟩ := hf
  have h1 : ¬ (boundaryPos x < boundaryPos y ∧ boundaryPos y < boundaryPos (f x) ∧
      boundaryPos (f x) < boundaryPos (f y)) := fun e => hni x y e.1 e.2.1 e.2.2
  have h2 : ¬ (boundaryPos (f y) < boundaryPos x ∧ boundaryPos x < boundaryPos y ∧
      boundaryPos y < boundaryPos (f x)) := fun e =>
    hni (f y) x e.1 (by rw [hinv]; exact e.2.1) (by rw [hinv]; exact e.2.2)
  have h3 : ¬ (boundaryPos (f x) < boundaryPos y ∧ boundaryPos y < boundaryPos x ∧
      boundaryPos x < boundaryPos (f y)) := fun e =>
    hni (f x) y e.1 (by rw [hinv]; exact e.2.1) (by rw [hinv]; exact e.2.2)
  have h4 : ¬ (boundaryPos (f y) < boundaryPos (f x) ∧ boundaryPos (f x) < boundaryPos y ∧
      boundaryPos y < boundaryPos x) := fun e =>
    hni (f y) (f x) e.1 (by rw [hinv]; exact e.2.1) (by rw [hinv, hinv]; exact e.2.2)
  have d1 : boundaryPos (f y) ≠ boundaryPos x := fun e => by
    have e' := boundaryPos_injective e
    rw [← e', hinv] at h
    omega
  have d2 : boundaryPos (f y) ≠ boundaryPos (f x) := fun e => by
    have e' : y = x := by rw [← hinv y, boundaryPos_injective e, hinv]
    rw [e'] at h
    omega
  omega

/-- In a crossingless pairing, a point lies between the two ends of an arc exactly when the
point joined to it does. -/
theorem IsDiagram.between_iff {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsDiagram f)
    (x y : Fin m ⊕ Fin n) :
    (boundaryPos x < boundaryPos y ∧ boundaryPos y < boundaryPos (f x) ∨
      boundaryPos (f x) < boundaryPos y ∧ boundaryPos y < boundaryPos x) ↔
    (boundaryPos x < boundaryPos (f y) ∧ boundaryPos (f y) < boundaryPos (f x) ∨
      boundaryPos (f x) < boundaryPos (f y) ∧ boundaryPos (f y) < boundaryPos x) := by
  refine ⟨hf.between_of_between, fun h => ?_⟩
  have h' := hf.between_of_between (x := x) (y := f y) h
  rwa [hf.1] at h'

/-- A cup and a cap at two neighbouring bottom points turn a crossingless pairing into a
crossingless pairing. -/
theorem IsDiagram.cupCapAt {m n : ℕ} {κ : Perm (Fin m ⊕ Fin n)} (hκ : IsDiagram ⇑κ) (k : ℕ)
    (hk : k + 1 < m) :
    IsDiagram ⇑(cupCapAt (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩) (Sum.inl ⟨k + 1, hk⟩) κ) := by
  have hinv := hκ.1
  have hne := hκ.2.1
  have huv : (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩ : Fin m ⊕ Fin n) ≠ Sum.inl ⟨k + 1, hk⟩ := by
    intro h
    have h' := congrArg Fin.val (Sum.inl_injective h)
    simp only at h'
    omega
  have hpu : boundaryPos (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩ : Fin m ⊕ Fin n) = k := rfl
  have hpv : boundaryPos (Sum.inl ⟨k + 1, hk⟩ : Fin m ⊕ Fin n) = k + 1 := rfl
  generalize (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩ : Fin m ⊕ Fin n) = u at huv hpu ⊢
  generalize (Sum.inl ⟨k + 1, hk⟩ : Fin m ⊕ Fin n) = v at huv hpv ⊢
  have hcases := cupCapAt_apply_cases hinv hne huv
  refine ⟨fun x => ?_, fun x hx => ?_, fun x y h1 h2 h3 => ?_⟩
  · change swap (κ u) v (κ (swap (κ u) v (swap (κ u) v (κ (swap (κ u) v x))))) = x
    rw [swap_apply_self, hinv, swap_apply_self]
  · have hx' : swap (κ u) v (κ (swap (κ u) v x)) = x := hx
    have hx'' := congrArg (swap (κ u) v) hx'
    rw [swap_apply_self] at hx''
    exact hne _ hx''
  · have hother : ∀ y, y ≠ u → y ≠ v → y ≠ κ u → y ≠ κ v →
        boundaryPos y ≠ k ∧ boundaryPos y ≠ k + 1 ∧ boundaryPos (κ y) ≠ k ∧
          boundaryPos (κ y) ≠ k + 1 := by
      intro y hyu hyv hyw hyz
      refine ⟨fun h => hyu (boundaryPos_injective (h.trans hpu.symm)),
        fun h => hyv (boundaryPos_injective (h.trans hpv.symm)),
        fun h => hyw ?_, fun h => hyz ?_⟩
      · rw [← hinv y, boundaryPos_injective (h.trans hpu.symm)]
      · rw [← hinv y, boundaryPos_injective (h.trans hpv.symm)]
    rcases hcases x with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨hxu, hxv, hxw, hxz, hx⟩
    · rw [hx] at h2
      omega
    · rw [hx] at h2
      omega
    · rcases hcases y with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ |
        ⟨hyu, hyv, hyw, hyz, hy⟩
      · rw [hx, hy] at h3
        rw [hx] at h2
        omega
      · rw [hx, hy] at h3
        rw [hx] at h2
        omega
      · exact lt_irrefl _ h1
      · rw [hx] at h2
        exact lt_irrefl _ h2
      · rw [hx] at h2 h3
        rw [hy] at h3
        have n1 := hκ.between_iff u y
        have n2 := hκ.between_iff v y
        have hd := hother y hyu hyv hyw hyz
        omega
    · rcases hcases y with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ |
        ⟨hyu, hyv, hyw, hyz, hy⟩
      · rw [hx, hy] at h3
        rw [hx] at h2
        omega
      · rw [hx, hy] at h3
        rw [hx] at h2
        omega
      · rw [hx] at h2
        exact lt_irrefl _ h2
      · exact lt_irrefl _ h1
      · rw [hx] at h2 h3
        rw [hy] at h3
        have n1 := hκ.between_iff u y
        have n2 := hκ.between_iff v y
        have hd := hother y hyu hyv hyw hyz
        omega
    · have hdx := hother x hxu hxv hxw hxz
      rcases hcases y with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ |
        ⟨hyu, hyv, hyw, hyz, hy⟩
      · rw [hx, hy] at h3
        rw [hx] at h2
        omega
      · rw [hx, hy] at h3
        rw [hx] at h2
        omega
      · rw [hx] at h2 h3
        rw [hy] at h3
        have n1 := hκ.between_iff u x
        have n2 := hκ.between_iff v x
        omega
      · rw [hx] at h2 h3
        rw [hy] at h3
        have n1 := hκ.between_iff u x
        have n2 := hκ.between_iff v x
        omega
      · rw [hx] at h2 h3
        rw [hy] at h3
        exact hκ.2.2 x y h1 h2 h3

/-! ### The induction -/

/-- Two functions that agree outside four distinct points have sums that differ by their values
at these points. -/
theorem sum_add_eq_of_eq_off_four {α : Type*} [Fintype α] [DecidableEq α] {f g : α → ℕ}
    {u v w z : α} (huv : u ≠ v) (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z)
    (hwz : w ≠ z) (h : ∀ x, x ≠ u → x ≠ v → x ≠ w → x ≠ z → f x = g x) :
    ∑ x, f x + (g u + g v + g w + g z) = ∑ x, g x + (f u + f v + f w + f z) := by
  have hS : ∀ e : α → ℕ, ∑ x ∈ ({u, v, w, z} : Finset α), e x = e u + e v + e w + e z := by
    intro e
    rw [Finset.sum_insert (by simp [huv, huw, huz]), Finset.sum_insert (by simp [hvw, hvz]),
      Finset.sum_insert (by simp [hwz]), Finset.sum_singleton]
    ring
  have hf := Finset.sum_sdiff (f := f) (Finset.subset_univ ({u, v, w, z} : Finset α))
  have hg := Finset.sum_sdiff (f := g) (Finset.subset_univ ({u, v, w, z} : Finset α))
  have hfg : ∑ x ∈ Finset.univ \ {u, v, w, z}, f x = ∑ x ∈ Finset.univ \ {u, v, w, z}, g x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := (Finset.mem_sdiff.1 hx).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
    exact h x hx'.1 hx'.2.1 hx'.2.2.1 hx'.2.2.2
  rw [hS] at hf hg
  omega

variable {N : ℕ}

/-- The total length of the arcs of a pairing of `2 N` points on a line, each arc counted at
both of its ends. -/
def arcLength (κ : Perm (Fin (2 * N) ⊕ Fin 0)) : ℕ :=
  ∑ x, (boundaryPos x - boundaryPos (κ x) + (boundaryPos (κ x) - boundaryPos x))

/-- A cup and a cap at the points `p` and `p + 1` shorten the arcs, when `p + 1` was joined to
`p + 2` and `p` to a point beyond. -/
theorem arcLength_cupCapAt {κ : Perm (Fin (2 * N) ⊕ Fin 0)} (hinv : ∀ x, κ (κ x) = x)
    (hne : ∀ x, κ x ≠ x) {u v : Fin (2 * N) ⊕ Fin 0} {p : ℕ} (hu : boundaryPos u = p)
    (hv : boundaryPos v = p + 1) (hz : boundaryPos (κ v) = p + 1 + 1)
    (hq : p + 1 + 1 < boundaryPos (κ u)) : arcLength (cupCapAt u v κ) + 4 = arcLength κ := by
  have hpos : ∀ {x y : Fin (2 * N) ⊕ Fin 0}, boundaryPos x ≠ boundaryPos y → x ≠ y :=
    fun h e => h (congrArg _ e)
  have huv : u ≠ v := hpos (by omega)
  have key := sum_add_eq_of_eq_off_four
    (f := fun x => boundaryPos x - boundaryPos (cupCapAt u v κ x) +
      (boundaryPos (cupCapAt u v κ x) - boundaryPos x))
    (g := fun x => boundaryPos x - boundaryPos (κ x) + (boundaryPos (κ x) - boundaryPos x))
    huv (hpos (by omega) : u ≠ κ u) (hpos (by omega) : u ≠ κ v) (hpos (by omega) : v ≠ κ u)
    (hpos (by omega) : v ≠ κ v) (hpos (by omega) : κ u ≠ κ v)
    (fun x hxu hxv hxw hxz => by rw [cupCapAt_apply_of_ne hinv hxu hxw hxv hxz])
  change arcLength (cupCapAt u v κ) + _ = arcLength κ + _ at key
  simp only [cupCapAt_apply_left hne huv, cupCapAt_apply_right hinv hne huv,
    cupCapAt_apply_apply_left hne huv, cupCapAt_apply_apply_right hinv hne huv, hinv] at key
  omega

/-- A crossingless pairing of `2 N` points on a line in which every point is joined to a
neighbour is the pairing of the consecutive points. -/
theorem IsDiagram.eq_cupsPerm_of_adjacent {κ : Perm (Fin (2 * N) ⊕ Fin 0)} (hκ : IsDiagram ⇑κ)
    (h : ∀ x, boundaryPos (κ x) ≤ boundaryPos x + 1 ∧ boundaryPos x ≤ boundaryPos (κ x) + 1) :
    κ = cupsPerm N := by
  have key : ∀ (i : ℕ) (hi : i < 2 * N), boundaryPos (κ (Sum.inl ⟨i, hi⟩)) =
      if i % 2 = 0 then i + 1 else i - 1 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have hadj := h (Sum.inl ⟨i, hi⟩)
      have hpi : boundaryPos (Sum.inl ⟨i, hi⟩ : Fin (2 * N) ⊕ Fin 0) = i := rfl
      have hfix : boundaryPos (κ (Sum.inl ⟨i, hi⟩)) ≠ i := fun e =>
        hκ.2.1 _ (boundaryPos_injective (e.trans hpi.symm))
      rw [hpi] at hadj
      by_cases hev : i % 2 = 0
      · rw [if_pos hev]
        by_contra hc
        have hc' : boundaryPos (κ (Sum.inl ⟨i, hi⟩)) = i - 1 ∧ 1 ≤ i := by omega
        have hi1 : i - 1 < 2 * N := by omega
        have hk : κ (Sum.inl ⟨i, hi⟩) = Sum.inl ⟨i - 1, hi1⟩ := boundaryPos_injective hc'.1
        have hback : κ (Sum.inl ⟨i - 1, hi1⟩) = Sum.inl ⟨i, hi⟩ := by rw [← hk, hκ.1]
        have hih := ih (i - 1) (by omega) hi1
        rw [hback, if_neg (by omega), hpi] at hih
        omega
      · rw [if_neg hev]
        have hi1 : i - 1 < 2 * N := by omega
        have hih := ih (i - 1) (by omega) hi1
        rw [if_pos (by omega)] at hih
        have hk : κ (Sum.inl ⟨i - 1, hi1⟩) = Sum.inl ⟨i, hi⟩ :=
          boundaryPos_injective (hih.trans (by rw [hpi]; omega))
        have hk' : κ (Sum.inl ⟨i, hi⟩) = Sum.inl ⟨i - 1, hi1⟩ := by rw [← hk, hκ.1]
        rw [hk']
        rfl
  refine Equiv.ext fun x => ?_
  rcases x with j | j
  · exact boundaryPos_injective ((key j.val j.isLt).trans rfl)
  · exact isEmptyElim j

/-- A crossingless pairing of `2 N` points on a line in which some point is not joined to a
neighbour has an arc from a point `p` to a point beyond `p + 2` below which `p + 1` is joined
to `p + 2`: below a shortest arc of length at least `2` all arcs join neighbours. -/
theorem IsDiagram.exists_arc_over_adjacent {κ : Perm (Fin (2 * N) ⊕ Fin 0)}
    (hκ : IsDiagram ⇑κ)
    (h : ¬ ∀ x, boundaryPos (κ x) ≤ boundaryPos x + 1 ∧ boundaryPos x ≤ boundaryPos (κ x) + 1) :
    ∃ (p : ℕ) (hp : p + 1 + 1 < 2 * N),
      p + 1 + 1 < boundaryPos (κ (Sum.inl ⟨p, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hp)⟩)) ∧
        κ (Sum.inl ⟨p + 1, Nat.lt_of_succ_lt hp⟩) = Sum.inl ⟨p + 1 + 1, hp⟩ := by
  classical
  have hex : ∃ d, 2 ≤ d ∧ ∃ x, boundaryPos (κ x) = boundaryPos x + d := by
    obtain ⟨x, hx⟩ := not_forall.1 h
    by_cases hlt : boundaryPos x + 1 < boundaryPos (κ x)
    · exact ⟨boundaryPos (κ x) - boundaryPos x, by omega, x, by omega⟩
    · refine ⟨boundaryPos x - boundaryPos (κ x), ?_, κ x, ?_⟩
      · have := hx
        omega
      · rw [hκ.1]
        have := hx
        omega
  have hmin : ∀ d', (2 ≤ d' ∧ ∃ x, boundaryPos (κ x) = boundaryPos x + d') → Nat.find hex ≤ d' :=
    fun d' hd' => Nat.find_min' hex hd'
  obtain ⟨hd2, x, hx⟩ := Nat.find_spec hex
  generalize Nat.find hex = d at hmin hd2 hx
  rcases x with i | i
  · have hq := boundaryPos_lt (κ (Sum.inl i))
    have hpi : boundaryPos (Sum.inl i : Fin (2 * N) ⊕ Fin 0) = i.val := rfl
    rw [hpi] at hx
    have hp1 : i.val + 1 < 2 * N := by omega
    have hpr : boundaryPos (Sum.inl ⟨i.val + 1, hp1⟩ : Fin (2 * N) ⊕ Fin 0) = i.val + 1 := rfl
    have hs1 : boundaryPos (κ (Sum.inl ⟨i.val + 1, hp1⟩)) ≠ i.val + 1 := fun e =>
      hκ.2.1 _ (boundaryPos_injective (e.trans hpr.symm))
    have hbet := hκ.between_of_between (x := Sum.inl i) (y := Sum.inl ⟨i.val + 1, hp1⟩)
      (Or.inl ⟨by rw [hpi, hpr]; omega, by rw [hpr, hx]; omega⟩)
    rw [hpi, hx] at hbet
    have hs2 : i.val + 1 < boundaryPos (κ (Sum.inl ⟨i.val + 1, hp1⟩)) ∧
        boundaryPos (κ (Sum.inl ⟨i.val + 1, hp1⟩)) < i.val + d := by omega
    have hs3 : boundaryPos (κ (Sum.inl ⟨i.val + 1, hp1⟩)) = i.val + 1 + 1 := by
      by_contra hne
      have hle := hmin (boundaryPos (κ (Sum.inl ⟨i.val + 1, hp1⟩)) - (i.val + 1))
        ⟨by omega, Sum.inl ⟨i.val + 1, hp1⟩, by rw [hpr]; omega⟩
      omega
    have hp : i.val + 1 + 1 < 2 * N := by omega
    exact ⟨i.val, hp, by rw [hx]; omega, boundaryPos_injective hs3⟩
  · exact isEmptyElim i

/-- **Every crossingless pairing of `2 N` points on a line is reached from the pairing of the
consecutive points by cups and caps at neighbouring points.**  A property of pairings that holds
for the pairing of the consecutive points, and that passes from a crossingless pairing to the
pairing obtained by a cup and a cap at two neighbouring points, holds for every crossingless
pairing. -/
theorem isDiagram_induction_cups {N : ℕ} {P : Perm (Fin (2 * N) ⊕ Fin 0) → Prop}
    (h0 : P (cupsPerm N))
    (hstep : ∀ (κ : Perm (Fin (2 * N) ⊕ Fin 0)) (k : ℕ) (hk : k + 1 < 2 * N), IsDiagram ⇑κ → P κ →
      P (cupCapAt (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩) (Sum.inl ⟨k + 1, hk⟩) κ))
    (κ : Perm (Fin (2 * N) ⊕ Fin 0)) (hκ : IsDiagram ⇑κ) : P κ := by
  induction hM : arcLength κ using Nat.strong_induction_on generalizing κ with
  | _ M ih =>
    by_cases hadj : ∀ x, boundaryPos (κ x) ≤ boundaryPos x + 1 ∧
        boundaryPos x ≤ boundaryPos (κ x) + 1
    · rw [hκ.eq_cupsPerm_of_adjacent hadj]
      exact h0
    · obtain ⟨p, hp, hq, hv⟩ := hκ.exists_arc_over_adjacent hadj
      have hκ1 := hκ.cupCapAt p (Nat.lt_of_succ_lt hp)
      have hlen := arcLength_cupCapAt hκ.1 hκ.2.1
        (u := Sum.inl ⟨p, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hp)⟩)
        (v := Sum.inl ⟨p + 1, Nat.lt_of_succ_lt hp⟩) (p := p) rfl rfl (by rw [hv]; rfl) hq
      have huv : (Sum.inl ⟨p, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hp)⟩ :
          Fin (2 * N) ⊕ Fin 0) ≠ Sum.inl ⟨p + 1, Nat.lt_of_succ_lt hp⟩ := by
        intro e
        have e' := congrArg Fin.val (Sum.inl_injective e)
        simp only at e'
        omega
      have hback := cupCapAt_cupCapAt hκ.1 hκ.2.1 huv
      rw [hv] at hback
      have hP1 := ih _ (by omega) _ hκ1 rfl
      have hP := hstep _ (p + 1) hp hκ1 hP1
      rwa [hback] at hP

end TemperleyLiebB
