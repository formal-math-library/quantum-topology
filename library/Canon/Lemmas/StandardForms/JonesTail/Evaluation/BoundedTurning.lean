/-
Turnings of link diagrams of bounded size.
-/
import Canon.Lemmas.ColoredJones.Tail.NahmPotential
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Centred turnings of bounded size

The cycle sums of a function odd on the edges of a map are those of such a function whose values
are bounded in terms of the number of darts and of the cycle sums: each cycle sum is carried to a
chosen cycle of its piece along a shortest path.  So every alternating code has a centred turning
with values bounded by a function of its number of crossings.

## Main results

* `StandardForms.JonesTail.exists_odd_cycleSum_abs_le`: the bounded function.
* `StandardForms.JonesTail.exists_centredTurning_abs_le`: the bounded centred turning.
-/

open Finset Equiv CombinatorialMapB

namespace StandardForms.JonesTail

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The indicator of the cycle of a point. -/
def cycleInd (f : Perm X) (a z : X) : ℤ := if f.SameCycle z a then 1 else 0

/-- Two points are linked when they lie on one cycle or on one edge. -/
def linkGraph (f α : Perm X) : SimpleGraph X :=
  SimpleGraph.fromRel fun a b => f.SameCycle a b ∨ α a = b

/-- Along a walk the difference of the indicators of its ends is the cycle sum of a function odd
on the edges, at most the length of the walk in absolute value. -/
theorem exists_odd_cycleSum_walk {f α : Perm X} (hα : ∀ x, α (α x) = x) :
    ∀ {a b : X} (w : (linkGraph f α).Walk a b), ∃ τ : X → ℤ, (∀ x, τ (α x) = -τ x) ∧
      (∀ x, |τ x| ≤ w.length) ∧ ∀ z, cycleSum f τ z = cycleInd f a z - cycleInd f b z
  | a, _, .nil => ⟨0, by simp, by simp, by simp [cycleSum]⟩
  | a, c, .cons (v := b) h p => by
    obtain ⟨τ, h1, h2, h3⟩ := exists_odd_cycleSum_walk hα p
    by_cases hab : f.SameCycle a b
    · refine ⟨τ, h1, fun x => (h2 x).trans (by simp), fun z => ?_⟩
      rw [h3, cycleInd, cycleInd, cycleInd]
      congr 1
      exact if_congr ⟨fun h => h.trans hab.symm, fun h => h.trans hab⟩ rfl rfl
    · have hne : a ≠ b := fun e => hab (e ▸ Perm.SameCycle.refl f a)
      have hαab : α a = b := by
        rcases h.2 with (h | h) | (h | h)
        · exact absurd h hab
        · exact h
        · exact absurd h.symm hab
        · rw [← h, hα]
      have hαba : α b = a := by rw [← hαab, hα]
      let δ : X → ℤ := fun x => (if a = x then 1 else 0) - if b = x then 1 else 0
      refine ⟨fun x => τ x + δ x, fun x => ?_, fun x => ?_, fun z => ?_⟩
      · have e1 : a = α x ↔ b = x := ⟨fun h => by rw [← hαab, h, hα],
          fun h => by rw [← h, hαba]⟩
        have e2 : b = α x ↔ a = x := ⟨fun h => by rw [← hαba, h, hα],
          fun h => by rw [← h, hαab]⟩
        simp only [δ, h1, e1, e2]
        ring
      · have hd : |δ x| ≤ 1 := by
          simp only [δ]
          split_ifs with ha hb <;> simp_all
        calc |τ x + δ x| ≤ |τ x| + |δ x| := abs_add_le _ _
          _ ≤ (p.length : ℤ) + 1 := add_le_add (h2 x) hd
          _ = _ := by simp
      · have hs : cycleSum f δ z = cycleInd f a z - cycleInd f b z := by
          simp [cycleSum, δ, cycleInd, sum_sub_distrib, sum_ite_eq]
        have ha : cycleSum f (fun x => τ x + δ x) z = cycleSum f τ z + cycleSum f δ z :=
          sum_add_distrib
        rw [ha, h3, hs]
        ring

omit [Fintype X] [DecidableEq X] in
/-- Points of one piece are joined by a walk. -/
theorem reachable_linkGraph {f α : Perm X} {a b : X}
    (h : (Perm.SameCycle.setoid f ⊔ Perm.SameCycle.setoid α) a b) :
    (linkGraph f α).Reachable a b := by
  let R : Setoid X := ⟨(linkGraph f α).Reachable,
    ⟨fun a => SimpleGraph.Reachable.refl a, fun h => h.symm, fun h h' => h.trans h'⟩⟩
  have step : ∀ a b : X, (f.SameCycle a b ∨ α a = b) → R a b := fun a b hab => by
    change (linkGraph f α).Reachable a b
    by_cases e : a = b
    · exact e ▸ SimpleGraph.Reachable.refl a
    · exact SimpleGraph.Adj.reachable ⟨e, Or.inl hab⟩
  refine (sup_le (fun a b hab => step a b (Or.inl hab)) (fun a b hab => ?_) :
    Perm.SameCycle.setoid f ⊔ Perm.SameCycle.setoid α ≤ R) h
  exact Perm.SameCycle.rel_of_forall_rel_apply R.iseqv (fun a => step a _ (Or.inr rfl)) hab

open Classical in
/-- **Bounded functions with given cycle sums**: the cycle sums of a function odd on the edges
are those of such a function bounded by the square of the number of points times a bound of the
cycle sums. -/
theorem exists_odd_cycleSum_abs_le {f α : Perm X} (hα : ∀ x, α (α x) = x) (τ₀ : X → ℤ)
    (h₀ : ∀ x, τ₀ (α x) = -τ₀ x) (C : ℕ) (hC : ∀ x, |cycleSum f τ₀ x| ≤ C) :
    ∃ τ : X → ℤ, (∀ x, τ (α x) = -τ x) ∧
      (∀ x, cycleSum f τ x = cycleSum f τ₀ x) ∧
      ∀ x, |τ x| ≤ ((Fintype.card X ^ 2 * C : ℕ) : ℤ) := by
  set P := Perm.SameCycle.setoid f ⊔ Perm.SameCycle.setoid α
  let rep : X → X := fun a => (Quotient.mk P a).out
  have hrep : ∀ a, P a (rep a) := fun a => Setoid.symm' _ (Quotient.mk_out a)
  have hrα : ∀ a, rep (α a) = rep a := fun a => congrArg Quotient.out (Quotient.sound
    ((le_sup_right : Perm.SameCycle.setoid α ≤ P)
      (Perm.SameCycle.refl α a).apply_left))
  have hrf : ∀ {a b}, f.SameCycle a b → rep a = rep b := fun h => congrArg Quotient.out
    (Quotient.sound ((le_sup_left : Perm.SameCycle.setoid f ≤ P) h))
  have hout := sameCycle_out f
  have hw : ∀ a : X, ∃ τ : X → ℤ, (∀ x, τ (α x) = -τ x) ∧
      (∀ x, |τ x| ≤ (Fintype.card X : ℤ)) ∧
      ∀ z, cycleSum f τ z = cycleInd f a z - cycleInd f (rep a) z := fun a => by
    obtain ⟨w⟩ := reachable_linkGraph (hrep a)
    obtain ⟨τ, h1, h2, h3⟩ := exists_odd_cycleSum_walk hα w.bypass
    exact ⟨τ, h1, fun x => (h2 x).trans
      (by exact_mod_cast (w.bypass_isPath.length_lt).le), h3⟩
  choose t t1 t2 t3 using hw
  let c : Quotient (Perm.SameCycle.setoid f) → ℤ := fun q => cycleSum f τ₀ q.out
  refine ⟨fun x => ∑ q, c q * t q.out x, fun x => ?_, fun z => ?_, fun x => ?_⟩
  · simp [t1, sum_neg_distrib]
  · have e : cycleSum f (fun x => ∑ q, c q * t q.out x) z =
        ∑ q, c q * (cycleInd f q.out z - cycleInd f (rep q.out) z) := by
      simp only [cycleSum]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [← mul_sum, ← cycleSum, t3]
    have group : ∀ g : X → ℤ, (∀ {a b}, f.SameCycle a b → g a = g b) →
        ∑ q, c q * g q.out = ∑ y, τ₀ y * g y := by
      intro g hg
      rw [← sum_fiberwise univ (Quotient.mk (Perm.SameCycle.setoid f)) fun y => τ₀ y * g y]
      refine sum_congr rfl fun q _ => ?_
      simp only [c, cycleSum, sum_mul]
      refine sum_congr (filter_congr fun y _ => ?_) fun y hy => ?_
      · constructor
        · exact fun h => (Quotient.sound h.symm).trans (Quotient.out_eq q)
        · rintro rfl
          exact hout y
      · rw [mem_filter] at hy
        rw [← hy.2, hg (hout y)]
    have h1 : ∑ q, c q * cycleInd f q.out z = cycleSum f τ₀ z := by
      rw [group (fun a => cycleInd f a z) fun {a b} h =>
        if_congr ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩ rfl rfl]
      simp [cycleSum, cycleInd, sum_filter]
    have h2 : ∑ q, c q * cycleInd f (rep q.out) z = 0 := by
      rw [group (fun a => cycleInd f (rep a) z) fun {a b} h => by rw [hrf h]]
      have h' : ∑ y, τ₀ y * cycleInd f (rep y) z = -∑ y, τ₀ y * cycleInd f (rep y) z := by
        conv_lhs => rw [← Equiv.sum_comp α]
        simp [h₀, hrα, sum_neg_distrib]
      omega
    rw [e]
    simp only [mul_sub, sum_sub_distrib, h1, h2, sub_zero]
  · calc |∑ q, c q * t q.out x| ≤ ∑ q, |c q * t q.out x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q : Quotient (Perm.SameCycle.setoid f), (C : ℤ) * Fintype.card X :=
          sum_le_sum fun q _ => by
            rw [abs_mul]
            exact mul_le_mul (hC _) (t2 _ _) (abs_nonneg _) (Int.natCast_nonneg _)
      _ = Fintype.card (Quotient (Perm.SameCycle.setoid f)) * ((C : ℤ) * Fintype.card X) := by
          simp
      _ ≤ Fintype.card X * ((C : ℤ) * Fintype.card X) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Fintype.card_quotient_le _) (by positivity)
      _ = _ := by push_cast; ring

/-- The bound on the values of a centred turning of a code with `c` crossings. -/
def turningBound (c : ℕ) : ℕ := (4 * c) ^ 2 * (4 * c + 4)

open Diagram PD in
/-- **An alternating code has a bounded centred turning.** -/
theorem exists_centredTurning_abs_le (D : PD) (h : D.IsAlternating) :
    ∃ τ, D.IsCentredTurning τ ∧ ∀ d, |τ d| ≤ (turningBound D.numCrossings : ℤ) := by
  obtain ⟨τ₀, hτ₀⟩ := exists_centredTurning h
  have hφ : ∀ x : D.Dart, ∀ σ : D.Dart → ℤ,
      cycleSum D.nextCorner (fun e => σ e - 1) x =
        cycleSum D.nextCorner σ x - (univ.filter fun y => D.nextCorner.SameCycle x y).card := by
    intro x σ
    simp [cycleSum, sum_sub_distrib]
  have hcard : Fintype.card D.Dart = 4 * D.numCrossings := by
    simp [Diagram.PD.Dart, Diagram.PD.Crossing, mul_comm]
  have hface : ∀ x, cycleSum D.nextCorner (fun e => τ₀ e - 1) x = 4 ∨
      cycleSum D.nextCorner (fun e => τ₀ e - 1) x = -4 := hτ₀.1.face
  obtain ⟨τ, h1, h2, h3⟩ := exists_odd_cycleSum_abs_le (f := D.nextCorner) (α := D.edgePerm)
    (fun x => D.edge_edge x) τ₀ hτ₀.1.odd (4 * D.numCrossings + 4) (fun x => by
      have hle : ((univ.filter fun y => D.nextCorner.SameCycle x y).card : ℤ) ≤
          4 * D.numCrossings := by
        exact_mod_cast (card_le_univ _).trans hcard.le
      have := hφ x τ₀
      rw [abs_le]
      rcases hface x with h4 | h4 <;> omega)
  refine ⟨τ, ⟨⟨{ hτ₀.1.toIsAngled with odd := h1 }, fun x => ?_⟩, fun d hd => ?_⟩, fun d => ?_⟩
  · have e : cycleSum D.nextCorner (fun e => τ e - 1) x =
        cycleSum D.nextCorner (fun e => τ₀ e - 1) x := by rw [hφ, hφ, h2]
    have := hface x
    rw [← e] at this
    exact this
  · rw [hφ, h2, ← hφ]
    exact hτ₀.2 d hd
  · refine (h3 d).trans (le_of_eq ?_)
    rw [hcard, turningBound]

end StandardForms.JonesTail
