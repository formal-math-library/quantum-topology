/-
Finite circular orders as permutations with one orbit.
-/
import Mathlib.Data.Fintype.Order
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Circular

/-!
# The successors in a finite circular order

On a finite type a circular order is the same as a permutation with one orbit: it sends each point
`a` to the next one, with no point strictly between them.

## Main results

* `CircularOrder.existsUnique_perm`: a finite circular order has one such permutation.
* `CircularOrder.exists_pow_apply_eq`: it has one orbit.
* `CircularOrder.existsUnique_of_perm`: a permutation with one orbit comes from one circular order.
-/

namespace CircularOrder

variable {α : Type*}

section

variable [CircularOrder α]

/-- Three different points are in one of the two senses. -/
private theorem sbtw_or_sbtw {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    sbtw a b c ∨ sbtw a c b := by
  rcases btw_total a b c with h | h
  · exact .inl (h.sbtw_of_not_btw fun h' => by
      rcases h.antisymm h' with h | h | h <;> contradiction)
  · exact .inr (h.sbtw_of_not_btw fun h' => by
      rcases h.antisymm h' with h | h | h <;> simp_all).cyclic_right

/-- Every point of a finite circular order has a next one. -/
private theorem exists_cIoo_eq_empty [Finite α] (a : α) :
    ∃ b, Set.cIoo a b = ∅ ∧ (b = a → Subsingleton α) := by
  by_cases h : ∃ y, y ≠ a
  · have : IsTrans α (sbtw a) := ⟨fun _ _ _ h h' => h.trans_right h'⟩
    have : Std.Irrefl (sbtw a) := ⟨fun _ => sbtw_irrefl_right⟩
    obtain ⟨b, hb, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl (sbtw a)).has_min {y | y ≠ a} h
    exact ⟨b, Set.eq_empty_of_forall_notMem fun x hx =>
      hmin x (fun e => sbtw_irrefl_left (e ▸ hx)) hx, fun e => absurd e hb⟩
  · push Not at h
    exact ⟨a, Set.eq_empty_of_forall_notMem fun x => sbtw_irrefl_left_right,
      fun _ => ⟨fun x y => (h x).trans (h y).symm⟩⟩

/-- The successor map has one orbit. -/
private theorem exists_iterate_eq [Finite α] {f : α → α}
    (hf : ∀ a, Set.cIoo a (f a) = ∅ ∧ (f a = a → Subsingleton α)) (a b : α) :
    ∃ n : ℕ, f^[n] a = b := by
  by_contra h
  have : IsTrans α (fun x y => sbtw b y x) := ⟨fun _ _ _ h h' => h'.trans_right h⟩
  have : Std.Irrefl (fun x y => sbtw b y x) := ⟨fun _ => sbtw_irrefl_right⟩
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl
    (fun x y => sbtw b y x)).has_min (Set.range fun n => f^[n] a) ⟨a, 0, rfl⟩
  have hb (m : ℕ) : b ≠ f^[m] a := fun e => h ⟨m, e.symm⟩
  have hs : f^[n + 1] a = f (f^[n] a) := Function.iterate_succ_apply' f n a
  rcases sbtw_or_sbtw (hb n) (fun e => hb n (((hf _).2 (hs.symm.trans e.symm)).elim _ _))
    (hb (n + 1)).symm with h' | h'
  · exact hmin _ ⟨n + 1, rfl⟩ h'
  · exact (Set.eq_empty_iff_forall_notMem.1 (hf _).1 b) (hs ▸ h'.cyclic_right)

/-- **A finite circular order has one successor map**, a permutation: no point lies strictly
between `a` and `σ a`, and a point follows itself only if it is the only one. -/
theorem existsUnique_perm [Finite α] : ∃! σ : Equiv.Perm α,
    ∀ a, Set.cIoo a (σ a) = ∅ ∧ (σ a = a → Subsingleton α) := by
  choose f hf using exists_cIoo_eq_empty (α := α)
  have hsurj : Function.Surjective f := fun b => by
    obtain ⟨n, hn⟩ := exists_iterate_eq hf (f b) b
    exact ⟨f^[n] b, (Function.Commute.iterate_self f n b).symm.trans hn⟩
  refine ⟨.ofBijective f (Finite.surjective_iff_bijective.1 hsurj), hf, fun σ hσ =>
    Equiv.ext fun a => ?_⟩
  by_contra hne
  change σ a ≠ f a at hne
  rcases sbtw_or_sbtw (fun e => hne (((hσ a).2 e.symm).elim _ _)) hne
    (fun e => hne (((hf a).2 e).elim _ _)) with h | h
  · exact (Set.eq_empty_iff_forall_notMem.1 (hf a).1 _) h
  · exact (Set.eq_empty_iff_forall_notMem.1 (hσ a).1 _) h

/-- The successor map of a finite circular order has one orbit. -/
theorem exists_pow_apply_eq [Finite α] {σ : Equiv.Perm α}
    (hσ : ∀ a, Set.cIoo a (σ a) = ∅ ∧ (σ a = a → Subsingleton α)) (a b : α) :
    ∃ n : ℕ, (σ ^ n) a = b := by
  simpa only [Equiv.Perm.iterate_eq_pow] using exists_iterate_eq hσ a b

end

/-- In a circular order with the successor map `σ` the points `a`, `b` and `σ b` are in this
sense. -/
private theorem sbtw_apply [CircularOrder α] {σ : Equiv.Perm α}
    (hσ : ∀ a b, ∃ n : ℕ, (σ ^ n) a = b) (hc : ∀ a x, ¬ sbtw a x (σ a)) {a b : α} (hab : a ≠ b)
    (hb : σ b ≠ a) : sbtw a b (σ b) := by
  have hbb : b ≠ σ b := fun e => by
    obtain ⟨n, hn⟩ := hσ b a
    exact hab (hn.symm.trans (Function.IsFixedPt.perm_pow e.symm n))
  exact (sbtw_or_sbtw hab hbb hb).resolve_right fun h => hc b a h.cyclic_right

/-- A point that `b` separates from `a` follows `b` or another such point. -/
private theorem eq_or_sbtw [CircularOrder α] {σ : Equiv.Perm α} (hc : ∀ a x, ¬ sbtw a x (σ a))
    {a b y : α} (h : sbtw a b (σ y)) : a ≠ y ∧ (b = y ∨ sbtw a b y) := by
  have hay : a ≠ y := fun e => hc a b (e ▸ h)
  refine ⟨hay, or_iff_not_imp_left.2 fun hby => ?_⟩
  exact (sbtw_or_sbtw (fun e => sbtw_irrefl_left (e ▸ h)) hby hay.symm).resolve_right fun h' =>
    hc _ _ (h.cyclic_left.trans_right h'.cyclic_right).cyclic_right

/-- The circular orders with a given successor map agree. -/
private theorem sbtw_of_sbtw {σ : Equiv.Perm α} (hσ : ∀ a b, ∃ n : ℕ, (σ ^ n) a = b)
    (c c' : CircularOrder α) (hc : ∀ a x, ¬ c.sbtw a x (σ a)) (hc' : ∀ a x, ¬ c'.sbtw a x (σ a))
    {a b x : α} (h : c.sbtw a b x) : c'.sbtw a b x := by
  obtain ⟨n, rfl⟩ := hσ b x
  induction n with
  | zero => exact absurd h (@sbtw_irrefl_right _ (_) _ _)
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply] at h ⊢
    have hya : σ ((σ ^ n) b) ≠ a := fun e => @sbtw_irrefl_left_right _ (_) a b (e ▸ h)
    obtain ⟨hay, hby | h'⟩ := @eq_or_sbtw _ c _ hc _ _ _ h
    · rw [← hby] at hay hya ⊢
      exact sbtw_apply hσ hc' hay hya
    · exact (ih h').trans_right (sbtw_apply hσ hc' hay hya)

/-- Circular orders with the same strict betweenness agree. -/
private theorem eq_of_sbtw_iff {c c' : CircularOrder α}
    (h : ∀ a b x, c.sbtw a b x ↔ c'.sbtw a b x) : c = c' := by
  have hb : c.btw = c'.btw := funext fun a => funext fun b => funext fun x => propext <|
    (@btw_iff_not_sbtw _ c _ _ _).trans <| (not_congr (h x b a)).trans
      (@btw_iff_not_sbtw _ c' _ _ _).symm
  have hs : c.sbtw = c'.sbtw := funext fun a => funext fun b => funext fun x => propext (h a b x)
  obtain @⟨@⟨@⟨⟨b⟩, ⟨s⟩, _, _, _, _⟩, _⟩, _⟩ := c
  obtain @⟨@⟨@⟨⟨b'⟩, ⟨s'⟩, _, _, _, _⟩, _⟩, _⟩ := c'
  obtain rfl : b = b' := hb
  obtain rfl : s = s' := hs
  rfl

/-- A permutation of a finite type with one orbit moves along a numbering of the points, and from
the last point to the first. -/
private theorem exists_numbering {σ : Equiv.Perm α} (hσ : ∀ a b, ∃ n : ℕ, (σ ^ n) a = b) :
    ∃ e : α → ℕ, Function.Injective e ∧
      ∀ a, e (σ a) = e a + 1 ∨ e (σ a) = 0 ∧ ∀ b, e b ≤ e a := by
  classical
  rcases isEmpty_or_nonempty α with h | ⟨⟨o⟩⟩
  · exact ⟨h.elim, fun a => h.elim a, fun a => h.elim a⟩
  let e a := Nat.find (hσ o a)
  have he a : (σ ^ e a) o = a := Nat.find_spec (hσ o a)
  have hmin {a n} (h : (σ ^ n) o = a) : e a ≤ n := Nat.find_min' _ h
  have hnext a : (σ ^ (e a + 1)) o = σ a := by rw [pow_succ', Equiv.Perm.mul_apply, he]
  refine ⟨e, fun a b h => by rw [← he a, ← he b, h], fun a => ?_⟩
  rcases hk : e (σ a) with _ | k
  · refine .inr ⟨rfl, fun b => ?_⟩
    by_contra! hb
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hb
    have h₀ : σ a = o := by rw [← he (σ a), hk, pow_zero, Equiv.Perm.one_apply]
    have := hmin (a := b) (n := m) (by
      rw [← he b, hm, pow_add, Equiv.Perm.mul_apply, hnext, h₀])
    omega
  · have h₁ := hmin (a := a) (n := k) (σ.injective (by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hk, he]))
    have h₂ := hmin (hnext a)
    omega

/-- **A permutation of a finite type with one orbit is the successor map of one circular order.** -/
theorem existsUnique_of_perm {σ : Equiv.Perm α} (hσ : ∀ a b, ∃ n : ℕ, (σ ^ n) a = b) :
    ∃! c : CircularOrder α, ∀ a x, ¬ c.sbtw a x (σ a) := by
  obtain ⟨e, he, hs⟩ := exists_numbering hσ
  let _ : LinearOrder α := LinearOrder.lift' e he
  have hL (a x : α) : ¬ (LinearOrder.toCircularOrder α).sbtw a x (σ a) := fun h => by
    change e a < e x ∧ e x < e (σ a) ∨ e x < e (σ a) ∧ e (σ a) < e a ∨
      e (σ a) < e a ∧ e a < e x at h
    rcases hs a with h' | ⟨h', hm⟩
    · omega
    · have := hm x
      omega
  exact ⟨LinearOrder.toCircularOrder α, hL, fun c hc => eq_of_sbtw_iff fun a b x =>
    ⟨sbtw_of_sbtw hσ c (LinearOrder.toCircularOrder α) hc hL,
      sbtw_of_sbtw hσ (LinearOrder.toCircularOrder α) c hL hc⟩⟩

end CircularOrder
