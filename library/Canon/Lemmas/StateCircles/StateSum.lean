import Canon.Lemmas.StateCircles.ThreeTransitions
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# State sums at loop value `-2`

Setting of `Canon.Lemmas.StateCircles.Basic`: darts `H`, an edge involution `α`, two smoothings
`a`, `b` of a family of crossings (`IsSmoothingPair α a b cr`) that differ at every dart. The
composite `a ∘ b` is the third pairing at each crossing: both strands pass through. Its closed
curves are the components of the link diagram.

* `triPairing a b cr g`: the pairing that uses `a`, `b` or `a ∘ b` at a crossing `c` according to
  `g c = 0, 1, 2`;
* `sum_neg_two_pow_update`: the three-term identity at one crossing, for any choice elsewhere;
* `sum_powerset_neg_two_pow`: summing `(-2) ^ (closed curves)` over the two smoothings of the
  crossings in `U` gives `(-1) ^ |U|` times the value where the crossings of `U` are passed
  through;
* `sum_states_neg_two_pow`: `∑ over states of (-2) ^ circles = (-1) ^ (crossings) *
  (-2) ^ (components)`;
* `sum_states_card_mul_neg_two_pow`: the first moment `∑ |T| (-2) ^ circles(T)` as a sum over
  crossings of the counts with one crossing smoothed;
* `numCircles_smoothOne_mixed`, `numCircles_smoothOne_self`: smoothing one crossing of the
  diagram merges two components, or splits one (if the smoothing respects a two-colouring
  "in/out" of the darts), or keeps the number of components.

Nothing here uses planarity.
-/

open Finset

namespace StateCircles

variable {H C : Type*}

/-- The pairing of darts that uses the smoothing `a` at the crossings `c` with `g c = 0`, the
smoothing `b` where `g c = 1`, and the composite `a ∘ b` (both strands pass through the
crossing) where `g c = 2`. -/
def triPairing (a b : H → H) (cr : H → C) (g : C → Fin 3) : H → H :=
  fun d => if g (cr d) = 0 then a d else if g (cr d) = 1 then b d else a (b d)

theorem triPairing_zero {a b : H → H} {cr : H → C} {g : C → Fin 3} {d : H} (h : g (cr d) = 0) :
    triPairing a b cr g d = a d := by
  simp [triPairing, h]

theorem triPairing_one {a b : H → H} {cr : H → C} {g : C → Fin 3} {d : H} (h : g (cr d) = 1) :
    triPairing a b cr g d = b d := by
  simp [triPairing, h]

theorem triPairing_two {a b : H → H} {cr : H → C} {g : C → Fin 3} {d : H} (h : g (cr d) = 2) :
    triPairing a b cr g d = a (b d) := by
  simp [triPairing, h]

theorem triPairing_congr {a b : H → H} {cr : H → C} {g g' : C → Fin 3} {d : H}
    (h : g (cr d) = g' (cr d)) : triPairing a b cr g d = triPairing a b cr g' d := by
  simp [triPairing, h]

theorem statePairing_eq_triPairing [DecidableEq C] (a b : H → H) (cr : H → C) (T : Finset C) :
    statePairing a b cr T = triPairing a b cr (fun c => if c ∈ T then 0 else 1) := by
  funext d
  by_cases h : cr d ∈ T <;> simp [statePairing, triPairing, h]

theorem triPairing_const_two (a b : H → H) (cr : H → C) :
    triPairing a b cr (fun _ => 2) = a ∘ b := by
  funext d
  simp [triPairing]

section Pair

variable {α a b : H → H} {cr : H → C}

theorem IsSmoothingPair.cr_triPairing (hS : IsSmoothingPair α a b cr) (g : C → Fin 3) (d : H) :
    cr (triPairing a b cr g d) = cr d := by
  unfold triPairing
  split_ifs
  · exact hS.cr_a d
  · exact hS.cr_b d
  · rw [hS.cr_a, hS.cr_b]

theorem IsSmoothingPair.triPairing_triPairing (hS : IsSmoothingPair α a b cr) (g : C → Fin 3)
    (d : H) : triPairing a b cr g (triPairing a b cr g d) = d := by
  have hc := hS.cr_triPairing g d
  by_cases h0 : g (cr d) = 0
  · rw [triPairing_zero (by rw [hc]; exact h0), triPairing_zero h0, hS.a_a]
  by_cases h1 : g (cr d) = 1
  · rw [triPairing_one (by rw [hc]; exact h1), triPairing_one h1, hS.b_b]
  have h2 : g (cr d) = 2 := by
    have := (g (cr d)).isLt
    apply Fin.ext
    have h0' : (g (cr d)).val ≠ 0 := fun h => h0 (Fin.ext h)
    have h1' : (g (cr d)).val ≠ 1 := fun h => h1 (Fin.ext h)
    change (g (cr d)).val = 2
    omega
  rw [triPairing_two (by rw [hc]; exact h2), triPairing_two h2, hS.a_b (a (b d)), hS.a_a,
    hS.b_b]

theorem IsSmoothingPair.triPairing_ne (hS : IsSmoothingPair α a b cr) (hne : ∀ d, a d ≠ b d)
    (g : C → Fin 3) (d : H) : triPairing a b cr g d ≠ d := by
  unfold triPairing
  split_ifs
  · exact hS.a_ne d
  · exact hS.b_ne d
  · intro h
    apply hne d
    have := congrArg a h
    rw [hS.a_a] at this
    exact this.symm

/-- **The three-term identity at one crossing**, for an arbitrary choice of pairings at the
other crossings: the counts `(-2) ^ (closed curves)` for the two smoothings and for passing
through add up to zero. -/
theorem sum_neg_two_pow_update [Finite H] [DecidableEq C] (hS : IsSmoothingPair α a b cr)
    (hne : ∀ d, a d ≠ b d) (g : C → Fin 3) (d₀ : H) :
    (-2 : ℤ) ^ numCircles α (triPairing a b cr (Function.update g (cr d₀) 0)) +
      (-2) ^ numCircles α (triPairing a b cr (Function.update g (cr d₀) 1)) +
      (-2) ^ numCircles α (triPairing a b cr (Function.update g (cr d₀) 2)) = 0 := by
  have hoff : ∀ (k : Fin 3) (x : H), x ≠ d₀ → x ≠ a d₀ → x ≠ b d₀ → x ≠ a (b d₀) →
      triPairing a b cr (Function.update g (cr d₀) k) x =
        triPairing a b cr (Function.update g (cr d₀) 0) x := by
    intro k x h1 h2 h3 h4
    apply triPairing_congr
    have hx : cr x ≠ cr d₀ := by
      intro h
      rcases hS.fibre d₀ x h with h' | h' | h' | h'
      · exact h1 h'
      · exact h2 h'
      · exact h3 h'
      · exact h4 h'
    rw [Function.update_of_ne hx, Function.update_of_ne hx]
  have hat : ∀ (k : Fin 3) (x : H), cr x = cr d₀ →
      Function.update g (cr d₀) k (cr x) = k := by
    intro k x hx
    rw [hx, Function.update_self]
  have c1 : cr (a d₀) = cr d₀ := hS.cr_a d₀
  have c2 : cr (b d₀) = cr d₀ := hS.cr_b d₀
  have c3 : cr (a (b d₀)) = cr d₀ := by rw [hS.cr_a, hS.cr_b]
  have hab : a (b d₀) ≠ d₀ := by
    intro h
    apply hne d₀
    have := congrArg a h
    rw [hS.a_a] at this
    exact this.symm
  refine three_transitions α _ _ _ d₀ (a d₀) (b d₀) (a (b d₀)) hS.α_α hS.α_ne
    (hS.triPairing_triPairing _) (hS.triPairing_ne hne _)
    (hS.a_ne d₀).symm (hS.b_ne d₀).symm hab.symm (hne d₀) ?_ (hS.a_ne (b d₀)).symm
    ⟨?_, ?_⟩ (hoff 1) ⟨?_, ?_, ?_, ?_⟩ (hoff 2) ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact hS.b_ne d₀ (by
      have := congrArg a h
      rw [hS.a_a, hS.a_a] at this
      exact this.symm)
  · exact triPairing_zero (hat 0 d₀ rfl)
  · rw [triPairing_zero (hat 0 _ c2)]
  · exact triPairing_one (hat 1 d₀ rfl)
  · rw [triPairing_one (hat 1 _ c2), hS.b_b]
  · rw [triPairing_one (hat 1 _ c1), hS.a_b]
  · rw [triPairing_one (hat 1 _ c3), ← hS.a_b, hS.b_b]
  · exact triPairing_two (hat 2 d₀ rfl)
  · rw [triPairing_two (hat 2 _ c3), ← hS.a_b (b d₀), hS.b_b, hS.a_a]
  · rw [triPairing_two (hat 2 _ c1), ← hS.a_b, hS.a_a]
  · rw [triPairing_two (hat 2 _ c2), hS.b_b]

end Pair

section Sums

variable {α a b : H → H} {cr : H → C} [Finite H] [DecidableEq C]

/-- **Summing over the smoothings of a set of crossings.** Let `U` be a set of crossings and let
`g` choose a pairing at every other crossing. The sum of `(-2) ^ (closed curves)` over the
`2 ^ |U|` ways of smoothing the crossings of `U` (by `a` on `T ⊆ U`, by `b` on `U \ T`) equals
`(-1) ^ |U|` times the value for the pairing that passes through every crossing of `U`. -/
theorem sum_powerset_neg_two_pow (hS : IsSmoothingPair α a b cr) (hne : ∀ d, a d ≠ b d)
    (hsurj : Function.Surjective cr) (U : Finset C) (g : C → Fin 3) :
    ∑ T ∈ U.powerset, (-2 : ℤ) ^ numCircles α
        (triPairing a b cr (fun c => if c ∈ U then (if c ∈ T then 0 else 1) else g c)) =
      (-1) ^ U.card *
        (-2) ^ numCircles α (triPairing a b cr (fun c => if c ∈ U then 2 else g c)) := by
  induction U using Finset.induction_on generalizing g with
  | empty => simp
  | insert v U hv ih =>
    rw [Finset.sum_powerset_insert hv]
    have e1 : ∀ T ∈ U.powerset,
        (fun c => if c ∈ insert v U then (if c ∈ T then (0 : Fin 3) else 1) else g c) =
          (fun c => if c ∈ U then (if c ∈ T then (0 : Fin 3) else 1)
            else Function.update g v 1 c) := by
      intro T hT
      have hvT : v ∉ T := fun h => hv (Finset.mem_powerset.mp hT h)
      funext c
      by_cases hc : c = v
      · subst hc; simp [hv, hvT]
      · by_cases hcU : c ∈ U <;> simp [hc, hcU]
    have e0 : ∀ T ∈ U.powerset,
        (fun c => if c ∈ insert v U then (if c ∈ insert v T then (0 : Fin 3) else 1) else g c) =
          (fun c => if c ∈ U then (if c ∈ T then (0 : Fin 3) else 1)
            else Function.update g v 0 c) := by
      intro T _
      funext c
      by_cases hc : c = v
      · subst hc; simp [hv]
      · by_cases hcU : c ∈ U <;> simp [hc, hcU]
    have s1 : ∑ T ∈ U.powerset, (-2 : ℤ) ^ numCircles α (triPairing a b cr
          (fun c => if c ∈ insert v U then (if c ∈ T then 0 else 1) else g c)) =
        ∑ T ∈ U.powerset, (-2 : ℤ) ^ numCircles α (triPairing a b cr
          (fun c => if c ∈ U then (if c ∈ T then 0 else 1) else Function.update g v 1 c)) :=
      Finset.sum_congr rfl fun T hT => by rw [e1 T hT]
    have s0 : ∑ T ∈ U.powerset, (-2 : ℤ) ^ numCircles α (triPairing a b cr
          (fun c => if c ∈ insert v U then (if c ∈ insert v T then 0 else 1) else g c)) =
        ∑ T ∈ U.powerset, (-2 : ℤ) ^ numCircles α (triPairing a b cr
          (fun c => if c ∈ U then (if c ∈ T then 0 else 1) else Function.update g v 0 c)) :=
      Finset.sum_congr rfl fun T hT => by rw [e0 T hT]
    rw [s1, s0, ih, ih]
    obtain ⟨d₀, rfl⟩ := hsurj v
    have key := sum_neg_two_pow_update hS hne (fun c => if c ∈ U then 2 else g c) d₀
    have f0 : (fun c => if c ∈ U then (2 : Fin 3) else Function.update g (cr d₀) 0 c) =
        Function.update (fun c => if c ∈ U then 2 else g c) (cr d₀) 0 := by
      funext c
      by_cases hc : c = cr d₀
      · subst hc; simp [hv]
      · simp [hc]
    have f1 : (fun c => if c ∈ U then (2 : Fin 3) else Function.update g (cr d₀) 1 c) =
        Function.update (fun c => if c ∈ U then 2 else g c) (cr d₀) 1 := by
      funext c
      by_cases hc : c = cr d₀
      · subst hc; simp [hv]
      · simp [hc]
    have f2 : (fun c => if c ∈ insert (cr d₀) U then (2 : Fin 3) else g c) =
        Function.update (fun c => if c ∈ U then 2 else g c) (cr d₀) 2 := by
      funext c
      by_cases hc : c = cr d₀
      · subst hc; simp
      · simp [hc]
    rw [f0, f1, f2, Finset.card_insert_of_notMem hv, pow_succ]
    linear_combination (-1 : ℤ) ^ U.card * key

/-- **The state sum at loop value `-2`.** Summing `(-2) ^ (closed curves)` over all states (`a`
on `T`, `b` off `T`) gives `(-1) ^ (number of crossings)` times `(-2) ^ (closed curves of
a ∘ b)`, i.e. of the diagram with every crossing passed through. -/
theorem sum_states_neg_two_pow [Fintype C] (hS : IsSmoothingPair α a b cr)
    (hne : ∀ d, a d ≠ b d) (hsurj : Function.Surjective cr) :
    ∑ T : Finset C, (-2 : ℤ) ^ numCircles α (statePairing a b cr T) =
      (-1) ^ Fintype.card C * (-2) ^ numCircles α (a ∘ b) := by
  have h := sum_powerset_neg_two_pow hS hne hsurj (Finset.univ : Finset C) (fun _ => 2)
  rw [Finset.powerset_univ, Finset.card_univ] at h
  simp only [Finset.mem_univ, if_true] at h
  rw [triPairing_const_two] at h
  rw [← h]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [statePairing_eq_triPairing]

/-- **First moment of the state sum at loop value `-2`.** The sum over all states of
`|T| * (-2) ^ (closed curves)`, `T` the set of crossings smoothed by `a`, is
`- (-1) ^ (number of crossings)` times the sum over the crossings `v` of `(-2) ^ (closed curves)`
for the pairing that smooths `v` by `a` and passes through all other crossings. -/
theorem sum_states_card_mul_neg_two_pow [Fintype C] (hS : IsSmoothingPair α a b cr)
    (hne : ∀ d, a d ≠ b d) (hsurj : Function.Surjective cr) :
    ∑ T : Finset C, (T.card : ℤ) * (-2 : ℤ) ^ numCircles α (statePairing a b cr T) =
      -((-1) ^ Fintype.card C *
        ∑ v : C, (-2 : ℤ) ^ numCircles α (triPairing a b cr (fun c => if c = v then 0 else 2)))
      := by
  have hcard : ∀ T : Finset C, (T.card : ℤ) = ∑ v : C, if v ∈ T then (1 : ℤ) else 0 := by
    intro T
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hone : ∀ v : C, ∑ T : Finset C,
      (if v ∈ T then (-2 : ℤ) ^ numCircles α (statePairing a b cr T) else 0) =
        -((-1) ^ Fintype.card C *
          (-2 : ℤ) ^ numCircles α (triPairing a b cr (fun c => if c = v then 0 else 2))) := by
    intro v
    have hins : (Finset.univ : Finset C) = insert v (Finset.univ.erase v) :=
      (Finset.insert_erase (Finset.mem_univ v)).symm
    have hv : v ∉ (Finset.univ : Finset C).erase v := Finset.notMem_erase v _
    rw [← Finset.powerset_univ, hins, Finset.sum_powerset_insert hv]
    have z : ∑ T ∈ ((Finset.univ : Finset C).erase v).powerset,
        (if v ∈ T then (-2 : ℤ) ^ numCircles α (statePairing a b cr T) else 0) = 0 := by
      refine Finset.sum_eq_zero fun T hT => ?_
      have : v ∉ T := fun h => hv (Finset.mem_powerset.mp hT h)
      simp [this]
    rw [z, zero_add]
    have h := sum_powerset_neg_two_pow hS hne hsurj ((Finset.univ : Finset C).erase v)
      (fun _ => 0)
    have e : ∀ T ∈ ((Finset.univ : Finset C).erase v).powerset,
        (if v ∈ insert v T then (-2 : ℤ) ^ numCircles α (statePairing a b cr (insert v T))
          else 0) =
        (-2 : ℤ) ^ numCircles α (triPairing a b cr (fun c =>
          if c ∈ (Finset.univ : Finset C).erase v then (if c ∈ T then 0 else 1) else 0)) := by
      intro T _
      rw [if_pos (Finset.mem_insert_self v T), statePairing_eq_triPairing]
      congr 3
      funext c
      by_cases hc : c = v
      · subst hc; simp
      · simp [hc]
    rw [Finset.sum_congr rfl e, h]
    have e2 : (fun c => if c ∈ (Finset.univ : Finset C).erase v then (2 : Fin 3) else 0) =
        (fun c => if c = v then 0 else 2) := by
      funext c
      by_cases hc : c = v
      · subst hc; simp
      · simp [hc]
    have hpos : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨v⟩
    rw [e2, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card C = k + 1 := ⟨Fintype.card C - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ]
    ring
  calc ∑ T : Finset C, (T.card : ℤ) * (-2 : ℤ) ^ numCircles α (statePairing a b cr T)
      = ∑ T : Finset C, ∑ v : C,
          (if v ∈ T then (-2 : ℤ) ^ numCircles α (statePairing a b cr T) else 0) := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [hcard T, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> simp
    _ = ∑ v : C, ∑ T : Finset C,
          (if v ∈ T then (-2 : ℤ) ^ numCircles α (statePairing a b cr T) else 0) :=
        Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_congr rfl fun v _ => hone v, Finset.sum_neg_distrib, Finset.mul_sum]

end Sums

section SmoothOne

variable {α a b : H → H} {cr : H → C} [Finite H] [DecidableEq C]

/-- Smoothing one crossing of the diagram (pairing `a` at the crossing of `d₀`, passing through
everywhere else), compared with the diagram itself (`a ∘ b` everywhere): the three possible
outcomes. Either the two strands at the crossing lie on different components, which the
smoothing merges; or they lie on one component, which the smoothing `a` splits (and then every
two-colouring of the darts reversed by `α` and by `a ∘ b` has `ι (a d₀) ≠ ι d₀`); or they lie on
one component, which the smoothing `a` does not split (and then `ι (b d₀) ≠ ι d₀`). -/
theorem numCircles_smoothOne_cases (hS : IsSmoothingPair α a b cr) (hne : ∀ d, a d ≠ b d)
    (d₀ : H) :
    (numCircles α (triPairing a b cr (fun c => if c = cr d₀ then 0 else 2)) =
        numCircles α (a ∘ b) + 1 ∧ circleSetoid α (a ∘ b) d₀ (a d₀) ∧
      (∀ ι : H → Bool, (∀ x, ι (α x) = !ι x) → (∀ x, ι (a (b x)) = !ι x) →
        ι (a d₀) = !ι d₀)) ∨
    (numCircles α (triPairing a b cr (fun c => if c = cr d₀ then 0 else 2)) + 1 =
        numCircles α (a ∘ b) ∧ ¬ circleSetoid α (a ∘ b) d₀ (a d₀)) ∨
    (numCircles α (triPairing a b cr (fun c => if c = cr d₀ then 0 else 2)) =
        numCircles α (a ∘ b) ∧ circleSetoid α (a ∘ b) d₀ (a d₀) ∧
      (∀ ι : H → Bool, (∀ x, ι (α x) = !ι x) → (∀ x, ι (a (b x)) = !ι x) →
        ι (b d₀) = !ι d₀)) := by
  have e0 : (fun c => if c = cr d₀ then (0 : Fin 3) else 2) =
      Function.update (fun _ => 2) (cr d₀) 0 := by
    funext c
    by_cases hc : c = cr d₀
    · subst hc; simp
    · simp [hc]
  have e2 : a ∘ b = triPairing a b cr (Function.update (fun _ => 2) (cr d₀) 2) := by
    rw [Function.update_eq_self_iff.mpr rfl, triPairing_const_two]
  rw [e0, e2]
  have hoff : ∀ (k : Fin 3) (x : H), x ≠ d₀ → x ≠ a d₀ → x ≠ a (b d₀) → x ≠ b d₀ →
      triPairing a b cr (Function.update (fun _ => 2) (cr d₀) k) x =
        triPairing a b cr (Function.update (fun _ => 2) (cr d₀) 0) x := by
    intro k x h1 h2 h3 h4
    apply triPairing_congr
    have hx : cr x ≠ cr d₀ := by
      intro h
      rcases hS.fibre d₀ x h with h' | h' | h' | h'
      · exact h1 h'
      · exact h2 h'
      · exact h4 h'
      · exact h3 h'
    rw [Function.update_of_ne hx, Function.update_of_ne hx]
  have hat : ∀ (k : Fin 3) (x : H), cr x = cr d₀ →
      Function.update (fun _ : C => (2 : Fin 3)) (cr d₀) k (cr x) = k := by
    intro k x hx
    rw [hx, Function.update_self]
  have c1 : cr (a d₀) = cr d₀ := hS.cr_a d₀
  have c2 : cr (b d₀) = cr d₀ := hS.cr_b d₀
  have c3 : cr (a (b d₀)) = cr d₀ := by rw [hS.cr_a, hS.cr_b]
  have hab : a (b d₀) ≠ d₀ := by
    intro h
    apply hne d₀
    have := congrArg a h
    rw [hS.a_a] at this
    exact this.symm
  have hX : ∀ x, triPairing a b cr (Function.update (fun _ => 2) (cr d₀) 2) x = a (b x) := by
    intro x
    rw [Function.update_eq_self_iff.mpr rfl, triPairing_const_two]; rfl
  have key := three_transitions_cases α
    (triPairing a b cr (Function.update (fun _ => 2) (cr d₀) 0))
    (triPairing a b cr (Function.update (fun _ => 2) (cr d₀) 2))
    (triPairing a b cr (Function.update (fun _ => 2) (cr d₀) 1))
    d₀ (a d₀) (a (b d₀)) (b d₀) hS.α_α hS.α_ne
    (hS.triPairing_triPairing _) (hS.triPairing_ne hne _)
    (hS.a_ne d₀).symm hab.symm (hS.b_ne d₀).symm
    (fun h => hS.b_ne d₀ (by
      have := congrArg a h
      rw [hS.a_a, hS.a_a] at this
      exact this.symm))
    (hne d₀) (hS.a_ne (b d₀))
    ⟨triPairing_zero (hat 0 d₀ rfl), by rw [triPairing_zero (hat 0 _ c3), hS.a_a]⟩
    (hoff 2)
    ⟨by rw [hX], by rw [hX, ← hS.a_b (b d₀), hS.b_b, hS.a_a],
      by rw [hX, ← hS.a_b, hS.a_a], by rw [hX, hS.b_b]⟩
    (hoff 1)
    ⟨triPairing_one (hat 1 d₀ rfl), by rw [triPairing_one (hat 1 _ c2), hS.b_b],
      by rw [triPairing_one (hat 1 _ c1), hS.a_b],
      by rw [triPairing_one (hat 1 _ c3), ← hS.a_b, hS.b_b]⟩
  have hcol : ∀ ι : H → Bool, (∀ x, ι (a (b x)) = !ι x) →
      ∀ x, x ≠ d₀ → x ≠ a d₀ → x ≠ a (b d₀) → x ≠ b d₀ →
        ι (triPairing a b cr (Function.update (fun _ => 2) (cr d₀) 0) x) = !ι x := by
    intro ι h x h1 h2 h3 h4
    rw [← hoff 2 x h1 h2 h3 h4, hX]
    exact h x
  rcases key with ⟨n1, _, rel, col⟩ | ⟨n1, _, nrel⟩ | ⟨n1, n2, rel, col⟩
  · exact Or.inl ⟨n1.symm, rel, fun ι h h' => col ι h (hcol ι h')⟩
  · exact Or.inr (Or.inl ⟨n1, nrel⟩)
  · exact Or.inr (Or.inr ⟨by omega, rel, fun ι h h' => col ι h (hcol ι h')⟩)

/-- Smoothing a crossing whose two strands lie on different components of the diagram merges
them: the number of closed curves drops by one. -/
theorem numCircles_smoothOne_mixed (hS : IsSmoothingPair α a b cr) (hne : ∀ d, a d ≠ b d)
    (d₀ : H) (hmix : ¬ circleSetoid α (a ∘ b) d₀ (a d₀)) :
    numCircles α (triPairing a b cr (fun c => if c = cr d₀ then 0 else 2)) + 1 =
      numCircles α (a ∘ b) := by
  rcases numCircles_smoothOne_cases hS hne d₀ with ⟨_, rel, _⟩ | ⟨n, _⟩ | ⟨_, rel, _⟩
  · exact absurd rel hmix
  · exact n
  · exact absurd rel hmix

/-- Smoothing a crossing whose two strands lie on one component of the diagram, given a
two-colouring `ι` of the darts ("incoming/outgoing") reversed by the edge involution and by
passing through a crossing: if the smoothing `a` joins darts of different colours at the
crossing (it respects the orientation), the component splits in two; otherwise the number of
closed curves does not change. -/
theorem numCircles_smoothOne_self (hS : IsSmoothingPair α a b cr) (hne : ∀ d, a d ≠ b d)
    (d₀ : H) (hself : circleSetoid α (a ∘ b) d₀ (a d₀)) (ι : H → Bool)
    (hια : ∀ x, ι (α x) = !ι x) (hιX : ∀ x, ι (a (b x)) = !ι x) :
    (ι (a d₀) = !ι d₀ →
      numCircles α (triPairing a b cr (fun c => if c = cr d₀ then 0 else 2)) =
        numCircles α (a ∘ b) + 1) ∧
    (ι (a d₀) = ι d₀ →
      numCircles α (triPairing a b cr (fun c => if c = cr d₀ then 0 else 2)) =
        numCircles α (a ∘ b)) := by
  have hb : ι (b d₀) = !ι (a d₀) := by
    have := hιX (a d₀)
    rwa [← hS.a_b, hS.a_a] at this
  rcases numCircles_smoothOne_cases hS hne d₀ with ⟨n, _, col⟩ | ⟨_, nrel⟩ | ⟨n, _, col⟩
  · refine ⟨fun _ => n, fun h => ?_⟩
    have := col ι hια hιX
    rw [h] at this
    cases hι : ι d₀ <;> simp [hι] at this
  · exact absurd hself nrel
  · refine ⟨fun h => ?_, fun _ => n⟩
    have := col ι hια hιX
    rw [hb, h] at this
    cases hι : ι d₀ <;> simp [hι] at this

end SmoothOne

end StateCircles
