import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Ring.Units
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# Non-degenerate quadratic forms with a fermion on groups of order four

Let `G` be an abelian group of order four and `q : G → kˣ` a non-degenerate quadratic form with
values in the units of a field of characteristic other than two, with an element `f` of square
one at which `q` is `-1`.  The two elements outside `{1, f}` have the same value `ω`, an eighth
root of unity, and `ω` determines the form: the square of such an element is `1` exactly when
`ω ^ 4 = 1`, and `f` otherwise.

* `TensorCat.FermionFour.exists_gen`: such an element `a` exists, with its properties.
* `TensorCat.FermionFour.exists_mulEquiv`: two forms with the same `ω` are isometric.
-/

universe u v w

namespace TensorCat

/-- A non-degenerate quadratic form on an abelian group of order four with a chosen element `f`
of square one and value `-1`. -/
structure FermionFour {G : Type v} [CommGroup G] {k : Type u} [Field k] (q : G → kˣ) (f : G) :
    Prop where
  /-- The group has four elements. -/
  card_eq : Nat.card G = 4
  /-- The form takes the same value on inverse elements. -/
  map_inv : ∀ g, q g⁻¹ = q g
  /-- The polar form is multiplicative. -/
  polar_mul : ∀ g g' h, q (g * g' * h) / (q (g * g') * q h) =
    q (g * h) / (q g * q h) * (q (g' * h) / (q g' * q h))
  /-- The polar form has trivial kernel. -/
  radical : ∀ g, (∀ h, q (g * h) = q g * q h) → g = 1
  /-- The fermion has square one. -/
  fermion_mul_self : f * f = 1
  /-- The value at the fermion is `-1`. -/
  fermion_value : q f = -1
  /-- The characteristic is not two. -/
  two_ne_zero : (2 : k) ≠ 0

namespace FermionFour

variable {G : Type v} [CommGroup G] {k : Type u} [Field k] {q : G → kˣ} {f : G}

/-- The form is `1` at the identity. -/
theorem map_one (h : FermionFour q f) : q 1 = 1 := by
  have e := h.polar_mul 1 1 1
  simp only [mul_one, div_mul_eq_div_div, div_self', one_div] at e
  exact inv_eq_one.mp (left_eq_mul.mp e)

/-- The square of an element has the fourth power of its value. -/
theorem map_mul_self (h : FermionFour q f) (a : G) : q (a * a) = q a ^ 4 := by
  have e := h.polar_mul a a a⁻¹
  rw [mul_assoc, mul_inv_cancel, mul_one, h.map_inv, h.map_one, div_mul_eq_div_div_swap,
    div_self', one_div, one_div, ← mul_inv_rev, inv_inj] at e
  rw [e]
  simp [pow_succ, mul_assoc]

/-- The fermion is not the identity. -/
theorem fermion_ne_one (h : FermionFour q f) : f ≠ 1 := fun e => by
  have h1 := congrArg Units.val (h.fermion_value.symm.trans (by rw [e, h.map_one]))
  apply h.two_ne_zero
  rw [show (2 : k) = 1 + 1 by norm_num]
  simp only [Units.val_neg, Units.val_one] at h1
  exact neg_eq_iff_add_eq_zero.mp h1

/-- Multiplying an element outside `{1, f}` by the fermion does not change the value. -/
theorem map_fermion_mul (h : FermionFour q f) {a : G} (ha : a ≠ 1) (hf : a ≠ f) :
    q (f * a) = q a := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [h.card_eq]; decide)
  have := Fintype.ofFinite G
  -- the polar with the fermion
  let b : G → kˣ := fun g => q (f * g) / (q f * q g)
  have hb : ∀ g g', b (g * g') = b g * b g' := fun g g' => by
    have e := h.polar_mul g g' f
    simpa only [b, mul_comm f, mul_comm (q f)] using e
  have hb1 : b f = 1 := by
    simp [b, h.fermion_mul_self, h.map_one, h.fermion_value]
  have hbf : ∀ g, b g = 1 ∨ b g = -1 := fun g => by
    have e := h.polar_mul f f g
    rw [h.fermion_mul_self, h.map_one, one_mul, one_mul, div_self'] at e
    have e' : ((b g : k) * b g) = 1 := by rw [← Units.val_mul, ← e, Units.val_one]
    rcases mul_self_eq_one_iff.mp e' with h1 | h1
    · exact Or.inl (Units.ext (by simpa using h1))
    · exact Or.inr (Units.ext (by simpa using h1))
  obtain ⟨g, hg⟩ : ∃ g, b g ≠ 1 := by
    by_contra! hall
    exact h.fermion_ne_one (h.radical f fun g => div_eq_one.mp (hall g))
  have hg1 : g ≠ 1 := by
    rintro rfl
    have e := hb 1 1
    rw [mul_one] at e
    exact hg (left_eq_mul.mp e)
  have hgf : g ≠ f := by rintro rfl; exact hg hb1
  have hcard : ({1, f, g, f * g} : Finset G) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [← Nat.card_eq_fintype_card, h.card_eq]
    have h1 : f ≠ f * g := fun e => hg1 (left_eq_mul.mp e)
    have h2 : g ≠ f * g := fun e => h.fermion_ne_one (mul_eq_right.mp e.symm)
    have h3 : (1 : G) ≠ f * g := fun e =>
      hgf (mul_left_cancel (a := f) (e.symm.trans h.fermion_mul_self.symm))
    rw [Finset.card_insert_of_notMem (by simp [h.fermion_ne_one.symm, hg1.symm, h3]),
      Finset.card_insert_of_notMem (by simp [hgf.symm, h1]),
      Finset.card_insert_of_notMem (by simp [h2]), Finset.card_singleton]
  have hab : b a = -1 := by
    have ha' : a ∈ ({1, f, g, f * g} : Finset G) := hcard ▸ Finset.mem_univ a
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
    rcases ha' with e | e | e | e
    · exact absurd e ha
    · exact absurd e hf
    · exact e ▸ (hbf g).resolve_left hg
    · rw [e, hb, hb1, one_mul]; exact (hbf g).resolve_left hg
  have e := div_eq_iff_eq_mul.mp hab
  rw [h.fermion_value] at e
  rw [e, neg_mul, one_mul, neg_mul, one_mul, neg_neg]

/-- An element outside `{1, f}` exists; with `1` and `f` it gives all elements. -/
theorem exists_gen (h : FermionFour q f) :
    ∃ a : G, a ≠ 1 ∧ a ≠ f ∧ ∀ g, g = 1 ∨ g = f ∨ g = a ∨ g = f * a := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [h.card_eq]; decide)
  have := Fintype.ofFinite G
  obtain ⟨a, ha⟩ : ∃ a, a ∉ ({1, f} : Finset G) := by
    by_contra! hall
    have e : Finset.card (Finset.univ : Finset G) ≤ 2 :=
      (Finset.card_le_card fun g _ => hall g).trans Finset.card_le_two
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h.card_eq] at e
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  refine ⟨a, ha.1, ha.2, fun g => ?_⟩
  have hu : ({1, f, a, f * a} : Finset G) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [← Nat.card_eq_fintype_card, h.card_eq]
    have h1 : f ≠ f * a := fun e => ha.1 (left_eq_mul.mp e)
    have h2 : a ≠ f * a := fun e => h.fermion_ne_one (mul_eq_right.mp e.symm)
    have h3 : (1 : G) ≠ f * a := fun e =>
      ha.2 (mul_left_cancel (a := f) (e.symm.trans h.fermion_mul_self.symm))
    rw [Finset.card_insert_of_notMem (by simp [h.fermion_ne_one.symm, Ne.symm ha.1, h3]),
      Finset.card_insert_of_notMem (by simp [Ne.symm ha.2, h1]),
      Finset.card_insert_of_notMem (by simp [h2]), Finset.card_singleton]
  simpa using (hu ▸ Finset.mem_univ g : g ∈ ({1, f, a, f * a} : Finset G))

/-- All elements outside `{1, f}` have the same value. -/
theorem map_eq (h : FermionFour q f) {a b : G} (ha : a ≠ 1) (haf : a ≠ f) (hb : b ≠ 1)
    (hbf : b ≠ f) : q b = q a := by
  obtain ⟨c, hc, hcf, hall⟩ := h.exists_gen
  have key : ∀ g, g ≠ 1 → g ≠ f → q g = q c := fun g hg hgf => by
    rcases hall g with e | e | e | e
    · exact absurd e hg
    · exact absurd e hgf
    · rw [e]
    · rw [e, h.map_fermion_mul hc hcf]
  rw [key a ha haf, key b hb hbf]

/-- The square of an element outside `{1, f}` is `1` or `f`. -/
theorem mul_self_eq (h : FermionFour q f) {a : G} (ha : a ≠ 1) (haf : a ≠ f) :
    a * a = 1 ∨ a * a = f := by
  obtain ⟨c, hc, hcf, hall⟩ := h.exists_gen
  rcases hall (a * a) with e | e | e | e
  · exact Or.inl e
  · exact Or.inr e
  all_goals
    rcases hall a with e' | e' | e' | e'
    · exact absurd e' ha
    · exact absurd e' haf
    · subst e'
      first
        | exact absurd (mul_eq_left.mp e) ha
        | exact absurd (mul_right_cancel e) haf
    · subst e'
      first
        | exact absurd (mul_eq_left.mp e) ha
        | (refine absurd ?_ haf
           have e2 : (f * c) * (f * c) = (f * c) * f := by
             rw [e]; rw [mul_comm f c, mul_assoc, h.fermion_mul_self, mul_one]
           exact mul_left_cancel e2)

/-- The fourth power of the value decides the square: `1` when it is `1`, else `f`. -/
theorem mul_self_eq_one_iff (h : FermionFour q f) {a : G} (ha : a ≠ 1) (haf : a ≠ f) :
    a * a = 1 ↔ q a ^ 4 = 1 := by
  rw [← h.map_mul_self]
  refine ⟨fun e => by rw [e, h.map_one], fun e => (h.mul_self_eq ha haf).resolve_right ?_⟩
  intro e'
  rw [e', h.fermion_value] at e
  apply h.two_ne_zero
  rw [show (2 : k) = 1 + 1 by norm_num]
  exact neg_eq_iff_add_eq_zero.mp (by simpa using congrArg Units.val e)

/-- The common value is an eighth root of unity. -/
theorem map_pow_eight (h : FermionFour q f) {a : G} (ha : a ≠ 1) (haf : a ≠ f) :
    q a ^ 8 = 1 := by
  rw [show 8 = 4 * 2 by rfl, pow_mul, ← h.map_mul_self]
  rcases h.mul_self_eq ha haf with e | e
  · rw [e, h.map_one, one_pow]
  · rw [e, h.fermion_value, neg_one_sq]

variable {H : Type w} [CommGroup H] {r : H → kˣ} {f' : H}

/-- **The value outside `{1, f}` determines the form.** Two forms with the same value there are
carried to each other by an isomorphism of groups, which takes the fermion to the fermion. -/
theorem exists_mulEquiv (h : FermionFour q f) (h' : FermionFour r f') {a : G} (ha : a ≠ 1)
    (haf : a ≠ f) {a' : H} (ha' : a' ≠ 1) (haf' : a' ≠ f') (hω : r a' = q a) :
    ∃ e : G ≃* H, e f = f' ∧ ∀ g, r (e g) = q g := by
  classical
  let φ : G → H := fun g => if g = 1 then 1 else if g = f then f' else if g = a then a' else f' * a'
  have hall : ∀ g, g = 1 ∨ g = f ∨ g = a ∨ g = f * a := fun g => by
    obtain ⟨c, hc, hcf, hall⟩ := h.exists_gen
    have hff := h.fermion_mul_self
    rcases hall a with e | e | e | e
    · exact absurd e ha
    · exact absurd e haf
    · exact e ▸ hall g
    · have hca : c = f * a := by rw [e, ← mul_assoc, hff, one_mul]
      rcases hall g with e' | e' | e' | e'
      · exact Or.inl e'
      · exact Or.inr (Or.inl e')
      · exact Or.inr (Or.inr (Or.inr (e'.trans hca)))
      · exact Or.inr (Or.inr (Or.inl (e'.trans e.symm)))
  have ne1 : f ≠ 1 := h.fermion_ne_one
  have n1 : f * a ≠ 1 := fun e =>
    haf (mul_left_cancel (a := f) (e.trans h.fermion_mul_self.symm))
  have n2 : f * a ≠ f := fun e => ha (mul_eq_left.mp e)
  have n3 : f * a ≠ a := fun e => ne1 (mul_eq_right.mp e)
  have φ1 : φ 1 = 1 := if_pos rfl
  have φf : φ f = f' := by simp [φ, ne1]
  have φa : φ a = a' := by simp [φ, ha, haf]
  have φfa : φ (f * a) = f' * a' := by simp [φ, n1, n2, n3]
  have hsq : a * a = 1 ∧ a' * a' = 1 ∨ a * a = f ∧ a' * a' = f' := by
    by_cases h4 : q a ^ 4 = 1
    · exact Or.inl ⟨(h.mul_self_eq_one_iff ha haf).mpr h4,
        (h'.mul_self_eq_one_iff ha' haf').mpr (by rw [hω]; exact h4)⟩
    · exact Or.inr ⟨(h.mul_self_eq ha haf).resolve_left
          fun e => h4 ((h.mul_self_eq_one_iff ha haf).mp e),
        (h'.mul_self_eq ha' haf').resolve_left
          fun e => h4 (by rw [← hω]; exact (h'.mul_self_eq_one_iff ha' haf').mp e)⟩
  have hmul : ∀ g g', φ (g * g') = φ g * φ g' := by
    have ff := h.fermion_mul_self
    have ff' := h'.fermion_mul_self
    rcases hsq with ⟨s, s'⟩ | ⟨s, s'⟩ <;>
    · intro g g'
      have hl : ∀ x, f * (f * x) = x := fun x => by rw [← mul_assoc, ff, one_mul]
      have hl' : ∀ x, f' * (f' * x) = x := fun x => by rw [← mul_assoc, ff', one_mul]
      rcases hall g with e | e | e | e <;> rcases hall g' with e' | e' | e' | e' <;>
        simp [e, e', φ1, φf, φa, φfa, hl, hl', ff, ff', s, s', mul_comm a f, mul_comm a' f',
          mul_assoc, mul_left_comm a f, mul_left_comm a' f']
  have hinj : Function.Injective φ := fun g g' e => by
    have m1 : f' * a' ≠ 1 := fun e =>
      haf' (mul_left_cancel (a := f') (e.trans h'.fermion_mul_self.symm))
    have m2 : f' * a' ≠ f' := fun e => ha' (mul_eq_left.mp e)
    have m3 : f' * a' ≠ a' := fun e => h'.fermion_ne_one (mul_eq_right.mp e)
    have m0 := h'.fermion_ne_one
    rcases hall g with e₁ | e₁ | e₁ | e₁ <;> rcases hall g' with e₂ | e₂ | e₂ | e₂ <;>
      rw [e₁, e₂] at e <;> rw [e₁, e₂] <;> simp only [φ1, φf, φa, φfa] at e <;>
      first | rfl | exact absurd e (by first | assumption | exact Ne.symm ‹_›)
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [h.card_eq]; decide)
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [h'.card_eq]; decide)
  have hbij : Function.Bijective φ := by
    have := Fintype.ofFinite G
    have := Fintype.ofFinite H
    rw [Fintype.bijective_iff_injective_and_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, h.card_eq, h'.card_eq]
    exact ⟨hinj, rfl⟩
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' φ hmul) hbij, φf, fun g => ?_⟩
  show r (φ g) = q g
  rcases hall g with rfl | rfl | rfl | rfl
  · rw [φ1, h'.map_one, h.map_one]
  · rw [φf, h'.fermion_value, h.fermion_value]
  · rw [φa, hω]
  · rw [φfa, h'.map_fermion_mul ha' haf', h.map_fermion_mul ha haf, hω]

end FermionFour

end TensorCat
