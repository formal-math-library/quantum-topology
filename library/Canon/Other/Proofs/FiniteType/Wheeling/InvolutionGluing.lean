import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.OrderOfElement

/-!
# Joining the arcs of an involution

An involution `ι` without fixed points pairs the points of a finite set into arcs; a second
involution `g` says which endpoints are glued to each other. Following arcs and glueings from an
unglued point ends at another unglued point, which gives the pairing of the unglued points.
-/

namespace Canon.FiniteType

variable {α : Type*} [Fintype α] [DecidableEq α] {ι g : Equiv.Perm α}

omit [DecidableEq α] in
/-- Starting from `ι a` and moving by glue, then cross the arc, an unglued `a` reaches an
unglued point. -/
theorem exists_iterate_mem_unglued (hι : Function.Involutive ι) (hg : Function.Involutive g)
    {a : α} (ha : g a = a) : ∃ k : ℕ, g (((ι * g) ^ k) (ι a)) = ((ι * g) ^ k) (ι a) := by
  refine ⟨orderOf (ι * g) - 1, ?_⟩
  have h := pow_orderOf_eq_one (ι * g)
  rw [← Nat.sub_add_cancel (orderOf_pos (ι * g)), pow_succ'] at h
  have h' : ((ι * g) ^ (orderOf (ι * g) - 1)) (ι a) = a := by
    have := congrFun (congrArg DFunLike.coe h) (ι a)
    rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.Perm.mul_apply] at this
    rw [← hg (((ι * g) ^ (orderOf (ι * g) - 1)) (ι a))]
    erw [hι.injective this]
    rw [ha]
  rw [h', ha]

/-- The unglued point at the other end of the arc through the unglued point `a`. -/
def glueEnd (hι : Function.Involutive ι) (hg : Function.Involutive g) (a : {x // g x = x}) :
    {x // g x = x} :=
  ⟨((ι * g) ^ Nat.find (exists_iterate_mem_unglued hι hg a.2)) (ι a),
    Nat.find_spec (exists_iterate_mem_unglued hι hg a.2)⟩

variable (hι : Function.Involutive ι) (hg : Function.Involutive g)

/-- `glueEnd` is the first unglued point on the path: the description by the number of steps. -/
theorem glueEnd_eq_of_forall {a : {x // g x = x}} {k : ℕ} {b : α} (hb : g b = b)
    (hk : ((ι * g) ^ k) (ι a) = b)
    (hlt : ∀ j < k, g (((ι * g) ^ j) (ι a)) ≠ ((ι * g) ^ j) (ι a)) :
    glueEnd hι hg a = ⟨b, hb⟩ := by
  ext
  change ((ι * g) ^ Nat.find (exists_iterate_mem_unglued hι hg a.2)) (ι a) = b
  rw [(Nat.find_eq_iff (exists_iterate_mem_unglued hι hg a.2)).2 ⟨by rw [hk, hb], hlt⟩]
  exact hk

/-- The path from the other end is the same path backwards. -/
theorem glueEnd_involutive : Function.Involutive (glueEnd hι hg) := by
  intro a
  set k := Nat.find (exists_iterate_mem_unglued hι hg a.2)
  set p : ℕ → α := fun j ↦ ((ι * g) ^ j) (ι a)
  have hp : ∀ j, p (j + 1) = ι (g (p j)) := fun j ↦ by
    simp [p, pow_succ', Equiv.Perm.mul_apply]
  have hback : ∀ j, j + 1 ≤ k → ((ι * g) ^ j) (ι (p k)) = g (p (k - 1 - j)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [pow_zero, Equiv.Perm.one_apply, Nat.sub_zero]
      have := hp (k - 1)
      rw [Nat.sub_add_cancel hj] at this
      rw [this, hι]
    | succ j ih =>
      intro hj
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), Equiv.Perm.mul_apply, hg,
        show k - 1 - j = k - 1 - (j + 1) + 1 by omega, hp, hι]
  refine glueEnd_eq_of_forall hι hg a.2 (k := k) ?_ fun j hj h ↦ ?_
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · change ((ι * g) ^ k) (ι (p k)) = (a : α)
      simp [hk, p, hι (a : α)]
    · change ((ι * g) ^ k) (ι (p k)) = (a : α)
      obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have h := hback m (by omega)
      rw [hm, pow_succ', Equiv.Perm.mul_apply]
      rw [hm] at h
      rw [h, Equiv.Perm.mul_apply, hg, show m + 1 - 1 - m = 0 by omega]
      simp [p, hι (a : α)]
  · change g (((ι * g) ^ j) (ι (p k))) = ((ι * g) ^ j) (ι (p k)) at h
    rw [hback j (by omega), hg] at h
    exact Nat.find_min (exists_iterate_mem_unglued hι hg a.2) (show k - 1 - j < k by omega) h.symm

/-- The pairing of the unglued points after the arcs of `ι` are joined by `g`. -/
def glueArcs : Equiv.Perm {x // g x = x} :=
  (glueEnd_involutive hι hg).toPerm _

/-- Joining arcs leaves no arc with only one end. -/
theorem glueArcs_apply_ne (hι' : ∀ x, ι x ≠ x) (a : {x // g x = x}) :
    glueArcs hι hg a ≠ a := by
  intro h
  set k := Nat.find (exists_iterate_mem_unglued hι hg a.2)
  set p : ℕ → α := fun j ↦ ((ι * g) ^ j) (ι a)
  have hp : ∀ j, p (j + 1) = ι (g (p j)) := fun j ↦ by
    simp [p, pow_succ', Equiv.Perm.mul_apply]
  have hk : p k = a := congrArg Subtype.val h
  have hne : ∀ j < k, g (p j) ≠ p j := fun j hj ↦
    Nat.find_min (exists_iterate_mem_unglued hι hg a.2) hj
  have hsymm : ∀ j, j < k → g (p j) = p (k - 1 - j) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 := hp (k - 1)
      rw [Nat.sub_add_cancel hj, hk] at h1
      have h2 : p 0 = g (p (k - 1)) := by
        have h3 := congrArg ι h1
        rw [hι] at h3
        simpa [p] using h3
      rw [h2, hg, Nat.sub_zero]
    | succ j ih =>
      intro hj
      have h1 := hp j
      rw [ih (by omega), show k - 1 - j = k - 1 - (j + 1) + 1 by omega,
        hp (k - 1 - (j + 1)), hι] at h1
      rw [h1, hg]
  rcases Nat.even_or_odd' k with ⟨i, hi | hi⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [hi, mul_zero, p, pow_zero, Equiv.Perm.one_apply] at hk
      exact hι' _ hk
    · have h1 := hsymm (i - 1) (by omega)
      have h2 := hp (i - 1)
      rw [show k - 1 - (i - 1) = i by omega] at h1
      rw [Nat.sub_add_cancel hi0, h1] at h2
      exact hι' (p i) h2.symm
  · have h1 := hsymm i (by omega)
    rw [show k - 1 - i = i by omega] at h1
    exact hne i (by omega) h1

section Transport

variable {β : Type*} [Fintype β] [DecidableEq β] {ι' g' : Equiv.Perm β}
  (hι₂ : Function.Involutive ι') (hg₂ : Function.Involutive g')

/-- Joining arcs commutes with every bijection that carries arcs to arcs and glueings to
glueings. -/
theorem glueArcs_map (e : α ≃ β) (heι : ∀ x, e (ι x) = ι' (e x))
    (heg : ∀ x, e (g x) = g' (e x)) (a : {x // g x = x}) :
    (glueArcs hι₂ hg₂ ⟨e a, by rw [← heg, a.2]⟩ : β) = e (glueArcs hι hg a) := by
  have hpow : ∀ j : ℕ, ((ι' * g') ^ j) (ι' (e a)) = e (((ι * g) ^ j) (ι a)) := by
    intro j
    induction j with
    | zero => simp [heι]
    | succ j ih => simp [pow_succ', Equiv.Perm.mul_apply, ih, heι, heg]
  have hb : g' (e (glueEnd hι hg a)) = e (glueEnd hι hg a) := by
    rw [← heg, (glueEnd hι hg a).2]
  refine congrArg Subtype.val
    (glueEnd_eq_of_forall hι₂ hg₂ hb (hpow _) fun j hj h ↦ ?_)
  rw [hpow, ← heg] at h
  exact Nat.find_min (exists_iterate_mem_unglued hι hg a.2) hj (e.injective h)

end Transport

end Canon.FiniteType
