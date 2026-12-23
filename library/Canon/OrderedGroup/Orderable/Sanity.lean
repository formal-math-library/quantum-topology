import Canon.OrderedGroup.Orderable
import Canon.Lemmas.OrderedGroup.Cone
import Canon.Lemmas.OrderedGroup.KleinBottle
import Canon.Lemmas.Braid.Dehornoy.BiInvariant
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Cardinality

/-!
# Tests for orderable groups

The integers, the rationals and the reals are bi-orderable; the non-zero reals under
multiplication and the group with two elements are not left-orderable; the Klein bottle group
is left-orderable but not bi-orderable. Left-orderable groups have no torsion, are the groups
with a positive cone, and are the groups with a right-invariant strict total order; subgroups,
direct products (by the lexicographic order) and extensions of left-orderable groups are
left-orderable. For every left-invariant strict total order the elements above `1` are the
inverses of the elements below `1` and are closed under products, every element lies strictly
between its two translates by a non-trivial element and by the inverse of that element, and
comparing inverses in the opposite direction gives a right-invariant order. The free abelian
group of rank two is bi-ordered by the dot product with a vector of the real plane exactly when
the slope of the vector is irrational, and different slopes give different orders, so that it
has uncountably many bi-orders. In Mathlib's terms the left-orderable groups are the groups
with a linear order for which `MulLeftStrictMono` holds.

For a strict total order invariant on both sides inequalities can be multiplied; bi-orderable
groups have unique roots, an element commutes with another as soon as a non-trivial power of it
does, and no product of conjugates of a non-trivial element is trivial; the lexicographic order
of an extension is invariant on both sides exactly when conjugation preserves the order of the
kernel.
-/

namespace Group

namespace OrderableSanity

variable {G : Type*} [Group G]

/-- A commutative group with a linear order for which multiplication is strictly monotone is
bi-orderable. -/
theorem biOrderable_of_linearOrder {A : Type*} [CommGroup A] [LinearOrder A]
    [MulLeftStrictMono A] : BiOrderable A :=
  ⟨(· < ·), inferInstance, fun f _ _ h => mul_lt_mul_right h f, fun f g h hgh => by
    rw [mul_comm g f, mul_comm h f]
    exact mul_lt_mul_right hgh f⟩

/-- The integers are bi-orderable. -/
theorem biOrderable_int : BiOrderable (Multiplicative ℤ) :=
  biOrderable_of_linearOrder

/-- The rationals are bi-orderable. -/
theorem biOrderable_rat : BiOrderable (Multiplicative ℚ) :=
  biOrderable_of_linearOrder

/-- The reals are bi-orderable. -/
theorem biOrderable_real : BiOrderable (Multiplicative ℝ) :=
  biOrderable_of_linearOrder

/-- A bi-orderable group is left-orderable. -/
theorem leftOrderable_of_biOrderable (h : BiOrderable G) : LeftOrderable G := by
  obtain ⟨lt, h1, h2, _⟩ := h
  exact ⟨lt, h1, h2⟩

/-- The integers are left-orderable. -/
theorem leftOrderable_int : LeftOrderable (Multiplicative ℤ) :=
  leftOrderable_of_biOrderable biOrderable_int

/-- The trivial group is bi-orderable. -/
theorem biOrderable_of_subsingleton [Subsingleton G] : BiOrderable G :=
  ⟨fun _ _ => False, LeftInvariantOrder.isStrictTotalOrder_of _ (fun _ h => h)
    (fun _ _ _ h _ => h) (fun a b => Or.inr (Or.inl (Subsingleton.elim a b))),
    fun _ _ _ h => h, fun _ _ _ h => h⟩

/-- A left-orderable group has no torsion. -/
theorem eq_one_of_pow_eq_one (h : LeftOrderable G) {g : G} {k : ℕ} (hk : k ≠ 0)
    (hg : g ^ k = 1) : g = 1 := by
  obtain ⟨lt, h1, h2⟩ := h
  exact LeftInvariantOrder.eq_one_of_pow_eq_one h2 hk hg

/-- The multiplicative group of the non-zero reals is not left-orderable, because `-1` has
order two. -/
theorem not_leftOrderable_units_real : ¬LeftOrderable ℝˣ := by
  intro h
  have h1 : (-1 : ℝˣ) = 1 := eq_one_of_pow_eq_one h (k := 2) (by norm_num) (by norm_num)
  have h3 : ((-1 : ℝˣ) : ℝ) = ((1 : ℝˣ) : ℝ) := by rw [h1]
  rw [Units.val_neg, Units.val_one] at h3
  linarith

/-- The multiplicative group of the non-zero reals is not bi-orderable. -/
theorem not_biOrderable_units_real : ¬BiOrderable ℝˣ :=
  fun h => not_leftOrderable_units_real (leftOrderable_of_biOrderable h)

/-- The group with two elements is not left-orderable. -/
theorem not_leftOrderable_zmod_two : ¬LeftOrderable (Multiplicative (ZMod 2)) := by
  intro h
  have h1 : Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
    eq_one_of_pow_eq_one h (k := 2) (by norm_num) (by decide)
  exact absurd h1 (by decide)

/-- The group with two elements is not bi-orderable. -/
theorem not_biOrderable_zmod_two : ¬BiOrderable (Multiplicative (ZMod 2)) :=
  fun h => not_leftOrderable_zmod_two (leftOrderable_of_biOrderable h)

/-! ### Every left-invariant strict total order -/

/-- A group is left-orderable exactly when it carries a transitive relation such that any two
elements `x`, `y` satisfy exactly one of `x < y`, `y < x`, `x = y`, and that is invariant under
multiplication on the left. -/
theorem leftOrderable_iff_exists_trans_exactlyOne :
    LeftOrderable G ↔ ∃ lt : G → G → Prop, (∀ x y z : G, lt x y → lt y z → lt x z) ∧
      (∀ x y : G, (lt x y ∧ ¬lt y x ∧ x ≠ y) ∨ (¬lt x y ∧ lt y x ∧ x ≠ y) ∨
        (¬lt x y ∧ ¬lt y x ∧ x = y)) ∧ ∀ f g h : G, lt g h → lt (f * g) (f * h) := by
  constructor
  · rintro ⟨lt, hlt, hl⟩
    have hirr : ∀ a, ¬lt a a := fun a => Std.Irrefl.irrefl (r := lt) a
    have htr : ∀ a b c, lt a b → lt b c → lt a c := fun a b c => IsTrans.trans (r := lt) a b c
    refine ⟨lt, htr, fun x y => ?_, hl⟩
    by_cases h1 : lt x y
    · refine Or.inl ⟨h1, fun h2 => hirr _ (htr _ _ _ h1 h2), ?_⟩
      rintro rfl
      exact hirr _ h1
    · by_cases h2 : lt y x
      · refine Or.inr (Or.inl ⟨h1, h2, ?_⟩)
        rintro rfl
        exact hirr _ h2
      · exact Or.inr (Or.inr ⟨h1, h2, Std.Trichotomous.trichotomous (r := lt) _ _ h1 h2⟩)
  · rintro ⟨lt, htr, htri, hl⟩
    refine ⟨lt, LeftInvariantOrder.isStrictTotalOrder_of lt (fun a h => ?_) htr
      (fun a b => ?_), hl⟩
    · rcases htri a a with h' | h' | h'
      · exact h'.2.2 rfl
      · exact h'.2.2 rfl
      · exact h'.1 h
    · rcases htri a b with h' | h' | h'
      · exact Or.inl h'.1
      · exact Or.inr (Or.inr h'.2.1)
      · exact Or.inr (Or.inl h'.2.2)

/-- Problem 1.1 (1): a left-invariant strict total order `lt` on a group shows that the group
is left-orderable, and for it an element is above `1` exactly when its inverse is below `1`. -/
theorem leftOrderable_and_one_lt_iff_inv_lt_one (lt : G → G → Prop)
    (hlt : IsStrictTotalOrder G lt) (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h)) :
    LeftOrderable G ∧ ∀ g : G, lt 1 g ↔ lt g⁻¹ 1 := by
  refine ⟨⟨lt, hlt, hl⟩, fun g => ?_⟩
  have h := LeftInvariantOrder.one_lt_inv_iff hl g⁻¹
  rwa [inv_inv] at h

/-- Problem 1.1 (2): for a left-invariant strict total order `lt` on a group, which shows that
the group is left-orderable, the product of two elements above `1` is above `1`. -/
theorem leftOrderable_and_one_lt_mul (lt : G → G → Prop)
    (hlt : IsStrictTotalOrder G lt) (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h)) :
    LeftOrderable G ∧ ∀ g h : G, lt 1 g → lt 1 h → lt 1 (g * h) :=
  ⟨⟨lt, hlt, hl⟩, fun _ _ hg hh => LeftInvariantOrder.cone_mul hl hg hh⟩

/-- Problem 1.4: for a left-invariant strict total order `lt` on a group, which shows that the
group is left-orderable, and for `f ≠ 1`, every element `g` lies strictly between `f * g` and
`f⁻¹ * g`, and strictly between `g * f` and `g * f⁻¹`. -/
theorem leftOrderable_and_strictly_between (lt : G → G → Prop)
    (hlt : IsStrictTotalOrder G lt) (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h)) :
    LeftOrderable G ∧ ∀ f g : G, f ≠ 1 →
      ((lt (f * g) g ∧ lt g (f⁻¹ * g)) ∨ (lt (f⁻¹ * g) g ∧ lt g (f * g))) ∧
        ((lt (g * f) g ∧ lt g (g * f⁻¹)) ∨ (lt (g * f⁻¹) g ∧ lt g (g * f))) := by
  refine ⟨⟨lt, hlt, hl⟩, fun f g hf => ⟨?_, ?_⟩⟩
  · by_cases h1 : lt (f * g) g
    · have h2 := hl f⁻¹ _ _ h1
      rw [inv_mul_cancel_left] at h2
      exact Or.inl ⟨h1, h2⟩
    · by_cases h2 : lt g (f * g)
      · have h3 := hl f⁻¹ _ _ h2
        rw [inv_mul_cancel_left] at h3
        exact Or.inr ⟨h3, h2⟩
      · exact absurd (mul_eq_right.1 (Std.Trichotomous.trichotomous (r := lt) _ _ h1 h2)) hf
  · by_cases h1 : lt f 1
    · have h2 := hl g _ _ h1
      have h3 := hl g _ _ (hl f⁻¹ _ _ h1)
      rw [mul_one] at h2
      rw [inv_mul_cancel, mul_one, mul_one] at h3
      exact Or.inl ⟨h2, h3⟩
    · by_cases h2 : lt 1 f
      · have h3 := hl g _ _ h2
        have h4 := hl g _ _ (hl f⁻¹ _ _ h2)
        rw [mul_one] at h3
        rw [inv_mul_cancel, mul_one, mul_one] at h4
        exact Or.inr ⟨h4, h3⟩
      · exact absurd (Std.Trichotomous.trichotomous (r := lt) _ _ h1 h2) hf

/-- Problem 1.2: for a left-invariant strict total order `lt` on a group, which shows that the
group is left-orderable, the relation that puts `g` below `h` when `h⁻¹` is below `g⁻¹` is a
strict total order invariant under multiplication on the right, and it has the same elements
above `1` as `lt`. -/
theorem leftOrderable_and_rightInvariant_recipe (lt : G → G → Prop)
    (hlt : IsStrictTotalOrder G lt) (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h)) :
    LeftOrderable G ∧ IsStrictTotalOrder G (fun g h => lt h⁻¹ g⁻¹) ∧
      (∀ f g h : G, lt h⁻¹ g⁻¹ → lt (h * f)⁻¹ (g * f)⁻¹) ∧ ∀ g : G, lt g⁻¹ 1⁻¹ ↔ lt 1 g := by
  refine ⟨⟨lt, hlt, hl⟩, LeftInvariantOrder.isStrictTotalOrder_of _ ?_ ?_ ?_, ?_, ?_⟩
  · exact fun a => Std.Irrefl.irrefl (r := lt) a⁻¹
  · exact fun a b c hab hbc => IsTrans.trans (r := lt) _ _ _ hbc hab
  · intro a b
    by_cases h1 : lt b⁻¹ a⁻¹
    · exact Or.inl h1
    · by_cases h2 : lt a⁻¹ b⁻¹
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl (inv_injective
          (Std.Trichotomous.trichotomous (r := lt) _ _ h2 h1)))
  · intro f g h hgh
    rw [mul_inv_rev, mul_inv_rev]
    exact hl f⁻¹ _ _ hgh
  · intro g
    have h := LeftInvariantOrder.one_lt_inv_iff hl g⁻¹
    rw [inv_inv] at h
    rw [inv_one]
    exact h.symm

/-- A group is left-orderable exactly when it has a positive cone: a subset closed under
products such that every element `g` satisfies exactly one of `g = 1`, `g ∈ P`, `g⁻¹ ∈ P`. -/
theorem leftOrderable_iff_exists_cone :
    LeftOrderable G ↔ ∃ P : Set G, (∀ a ∈ P, ∀ b ∈ P, a * b ∈ P) ∧
      ∀ g : G, (g = 1 ∧ g ∉ P ∧ g⁻¹ ∉ P) ∨ (g ≠ 1 ∧ g ∈ P ∧ g⁻¹ ∉ P) ∨
        (g ≠ 1 ∧ g ∉ P ∧ g⁻¹ ∈ P) := by
  constructor
  · rintro ⟨lt, h1, h2⟩
    exact ⟨{g | lt 1 g}, fun a ha b hb => LeftInvariantOrder.cone_mul h2 ha hb,
      fun g => LeftInvariantOrder.cone_trichotomy h2 g⟩
  · rintro ⟨P, h1, h2⟩
    obtain ⟨lt, h3, h4, _⟩ := LeftInvariantOrder.exists_of_cone P h1 h2
    exact ⟨lt, h3, h4⟩

/-- A group is bi-orderable exactly when it has a positive cone that is invariant under
conjugation. -/
theorem biOrderable_iff_exists_cone :
    BiOrderable G ↔ ∃ P : Set G, (∀ a ∈ P, ∀ b ∈ P, a * b ∈ P) ∧
      (∀ g : G, (g = 1 ∧ g ∉ P ∧ g⁻¹ ∉ P) ∨ (g ≠ 1 ∧ g ∈ P ∧ g⁻¹ ∉ P) ∨
        (g ≠ 1 ∧ g ∉ P ∧ g⁻¹ ∈ P)) ∧ ∀ g : G, ∀ a ∈ P, g * a * g⁻¹ ∈ P := by
  constructor
  · rintro ⟨lt, h1, h2, h3⟩
    exact ⟨{g | lt 1 g}, fun a ha b hb => LeftInvariantOrder.cone_mul h2 ha hb,
      fun g => LeftInvariantOrder.cone_trichotomy h2 g,
      fun g a ha => BiInvariantOrder.one_lt_conj h2 h3 g ha⟩
  · rintro ⟨P, h1, h2, h3⟩
    obtain ⟨lt, h4, h5, h6⟩ := LeftInvariantOrder.exists_of_cone P h1 h2
    refine ⟨lt, h4, h5, fun f g h hgh => ?_⟩
    rw [h6] at hgh ⊢
    have h7 := h3 f⁻¹ _ hgh
    rw [inv_inv] at h7
    rw [mul_inv_rev, mul_assoc, ← mul_assoc g⁻¹]
    rwa [mul_assoc, mul_assoc, ← mul_assoc g⁻¹] at h7

/-- A group is left-orderable exactly when it has a strict total order that is invariant under
multiplication on the right. -/
theorem leftOrderable_iff_exists_rightInvariant :
    LeftOrderable G ↔ ∃ lt : G → G → Prop, IsStrictTotalOrder G lt ∧
      ∀ f g h : G, lt g h → lt (g * f) (h * f) := by
  constructor
  · rintro ⟨lt, h1, h2⟩
    obtain ⟨lt', h3, h4, _⟩ := LeftInvariantOrder.exists_rightInvariant h2
    exact ⟨lt', h3, h4⟩
  · rintro ⟨lt, h1, h2⟩
    refine ⟨fun g h => lt h⁻¹ g⁻¹, LeftInvariantOrder.isStrictTotalOrder_of _ ?_ ?_ ?_, ?_⟩
    · exact fun a => Std.Irrefl.irrefl (r := lt) a⁻¹
    · exact fun a b c hab hbc => IsTrans.trans (r := lt) _ _ _ hbc hab
    · intro a b
      by_cases h3 : lt b⁻¹ a⁻¹
      · exact Or.inl h3
      · by_cases h4 : lt a⁻¹ b⁻¹
        · exact Or.inr (Or.inr h4)
        · exact Or.inr (Or.inl (inv_injective
            (Std.Trichotomous.trichotomous (r := lt) _ _ h4 h3)))
    · intro f g h hgh
      rw [mul_inv_rev, mul_inv_rev]
      exact h2 f⁻¹ _ _ hgh

/-- In a bi-orderable group an element that is conjugate to its inverse is trivial. -/
theorem eq_one_of_conj_eq_inv (h : BiOrderable G) {g x : G} (hx : g * x * g⁻¹ = x⁻¹) :
    x = 1 := by
  obtain ⟨lt, h1, h2, h3⟩ := h
  exact BiInvariantOrder.eq_one_of_conj_eq_inv h2 h3 hx

/-- Problem 1.19: a strict total order `lt` on a group that is invariant under multiplication on
both sides shows that the group is bi-orderable, and inequalities for it can be multiplied: if
`g₁` is below `h₁` and `g₂` is below `h₂`, then `g₁ * g₂` is below `h₁ * h₂`. -/
theorem biOrderable_and_mul_lt_mul (lt : G → G → Prop) (hlt : IsStrictTotalOrder G lt)
    (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h))
    (hr : ∀ f g h : G, lt g h → lt (g * f) (h * f)) :
    BiOrderable G ∧ ∀ g₁ h₁ g₂ h₂ : G, lt g₁ h₁ → lt g₂ h₂ → lt (g₁ * g₂) (h₁ * h₂) :=
  ⟨⟨lt, hlt, hl, hr⟩, fun _ h₁ g₂ _ h1 h2 =>
    IsTrans.trans (r := lt) _ _ _ (hr g₂ _ _ h1) (hl h₁ _ _ h2)⟩

/-- Problem 1.20: bi-orderable groups have unique roots: two elements with the same `n`-th
power, for some `n > 0`, are equal. -/
theorem eq_of_pow_eq_pow (h : BiOrderable G) {g g' : G} {n : ℕ} (hn : 0 < n)
    (hg : g ^ n = g' ^ n) : g = g' := by
  obtain ⟨lt, hlt, hl, hr⟩ := h
  have key : ∀ a b : G, lt a b → ∀ k : ℕ, lt (a ^ (k + 1)) (b ^ (k + 1)) := by
    intro a b hab k
    induction k with
    | zero => simpa using hab
    | succ k ih =>
      rw [pow_succ a (k + 1), pow_succ b (k + 1)]
      exact IsTrans.trans (r := lt) _ _ _ (hr a _ _ ih) (hl (b ^ (k + 1)) _ _ hab)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  by_contra hne
  rcases trichotomous_of lt g g' with h1 | h1 | h1
  · have h2 := key _ _ h1 k
    rw [hg] at h2
    exact Std.Irrefl.irrefl (r := lt) _ h2
  · exact hne h1
  · have h2 := key _ _ h1 k
    rw [hg] at h2
    exact Std.Irrefl.irrefl (r := lt) _ h2

/-- Problem 1.21: in a bi-orderable group a power `g ^ n`, with `n > 0`, commutes with an
element `x` exactly when `g` commutes with `x`. -/
theorem commute_pow_iff (h : BiOrderable G) {g x : G} {n : ℕ} (hn : 0 < n) :
    Commute (g ^ n) x ↔ Commute g x := by
  refine ⟨fun hc => ?_, fun hc => hc.pow_left n⟩
  have h1 : (x * g * x⁻¹) ^ n = g ^ n := by
    rw [conj_pow, ← hc.eq, mul_inv_cancel_right]
  have h2 := eq_of_pow_eq_pow h hn h1
  have h3 : x * g * x⁻¹ * x = g * x := congrArg (· * x) h2
  rw [inv_mul_cancel_right] at h3
  exact h3.symm

/-- Problem 1.21, the general form: in a bi-orderable group, if a power of `g` and a power of
`x` with non-zero integer exponents commute, then `g` and `x` commute. -/
theorem commute_of_commute_zpow (h : BiOrderable G) {g x : G} {m n : ℤ} (hn : n ≠ 0)
    (hm : m ≠ 0) (hc : Commute (g ^ n) (x ^ m)) : Commute g x := by
  have key : ∀ (a b : G) (k : ℤ), k ≠ 0 → Commute (a ^ k) b → Commute a b := by
    intro a b k hk hab
    have hpos : 0 < k.natAbs := Int.natAbs_pos.2 hk
    refine (commute_pow_iff h hpos).1 ?_
    rcases Int.natAbs_eq k with h' | h'
    · rw [h', zpow_natCast] at hab
      exact hab
    · rw [h', zpow_neg, zpow_natCast] at hab
      exact (Commute.inv_left_iff).1 hab
  exact (key x g m hm (key g (x ^ m) n hn hc).symm).symm

/-- Problem 1.22: bi-orderable groups have no generalised torsion: a product of conjugates
`c * g * c⁻¹` of a non-trivial element `g`, with at least one factor, is not trivial. -/
theorem prod_conj_ne_one (h : BiOrderable G) {g : G} (hg : g ≠ 1) {l : List G} (hl : l ≠ []) :
    (l.map fun c => c * g * c⁻¹).prod ≠ 1 := by
  obtain ⟨lt, hlt, hl', hr⟩ := h
  have pos : ∀ r : G → G → Prop, (∀ a b c, r a b → r b c → r a c) →
      (∀ f g h : G, r g h → r (f * g) (f * h)) → (∀ f g h : G, r g h → r (g * f) (h * f)) →
        r 1 g → ∀ l : List G, l ≠ [] → r 1 (l.map fun c => c * g * c⁻¹).prod := by
    intro r htr hrl hrr hy l
    induction l with
    | nil => exact fun h => absurd rfl h
    | cons c l ih =>
      intro _
      have hc : r 1 (c * g * c⁻¹) := by
        have h1 := hrr c⁻¹ _ _ (hrl c _ _ hy)
        rwa [mul_one, mul_inv_cancel] at h1
      rcases eq_or_ne l [] with rfl | hne
      · simpa using hc
      · have h3 := hrl (c * g * c⁻¹) _ _ (ih hne)
        rw [mul_one] at h3
        simpa using htr _ _ _ hc h3
  have hirr : ∀ a, ¬lt a a := fun a => Std.Irrefl.irrefl (r := lt) a
  have htr : ∀ a b c, lt a b → lt b c → lt a c := fun a b c => IsTrans.trans (r := lt) a b c
  intro h0
  rcases trichotomous_of lt 1 g with h1 | h1 | h1
  · have h2 := pos lt htr hl' hr h1 l hl
    rw [h0] at h2
    exact hirr _ h2
  · exact hg h1.symm
  · have h2 := pos (fun a b => lt b a) (fun a b c hab hbc => htr _ _ _ hbc hab)
      (fun f a b hab => hl' f _ _ hab) (fun f a b hab => hr f _ _ hab) h1 l hl
    rw [h0] at h2
    exact hirr _ h2

/-- A group that embeds in a left-orderable group is left-orderable; in particular subgroups
of left-orderable groups are left-orderable. -/
theorem leftOrderable_of_injective {H : Type*} [Group H] (h : LeftOrderable H)
    (φ : G →* H) (hφ : Function.Injective φ) : LeftOrderable G := by
  obtain ⟨lt, h1, h2⟩ := h
  refine ⟨fun a b => lt (φ a) (φ b), BiInvariantOrder.isStrictTotalOrder_comap lt φ hφ,
    fun f g h hgh => ?_⟩
  simpa only [map_mul] using h2 (φ f) _ _ hgh

/-- A group that embeds in a bi-orderable group is bi-orderable. -/
theorem biOrderable_of_injective {H : Type*} [Group H] (h : BiOrderable H)
    (φ : G →* H) (hφ : Function.Injective φ) : BiOrderable G := by
  obtain ⟨lt, h1, h2, h3⟩ := h
  refine ⟨fun a b => lt (φ a) (φ b), BiInvariantOrder.isStrictTotalOrder_comap lt φ hφ,
    fun f g h hgh => ?_, fun f g h hgh => ?_⟩
  · simpa only [map_mul] using h2 (φ f) _ _ hgh
  · simpa only [map_mul] using h3 (φ f) _ _ hgh

/-- A subgroup of a left-orderable group is left-orderable. -/
theorem leftOrderable_subgroup (h : LeftOrderable G) (S : Subgroup G) : LeftOrderable S :=
  leftOrderable_of_injective h S.subtype S.subtype_injective

/-- A subgroup of a bi-orderable group is bi-orderable. -/
theorem biOrderable_subgroup (h : BiOrderable G) (S : Subgroup G) : BiOrderable S :=
  biOrderable_of_injective h S.subtype S.subtype_injective

/-- The direct product of two left-orderable groups is left-orderable, by the lexicographic
order. -/
theorem leftOrderable_prod {H : Type*} [Group H] (hG : LeftOrderable G)
    (hH : LeftOrderable H) : LeftOrderable (G × H) := by
  obtain ⟨ltG, h1, h2⟩ := hG
  obtain ⟨ltH, h3, h4⟩ := hH
  refine ⟨Prod.Lex ltG ltH, {}, fun f g h hgh => ?_⟩
  rw [Prod.lex_iff] at hgh ⊢
  rcases hgh with h | ⟨h, h'⟩
  · exact Or.inl (h2 _ _ _ h)
  · exact Or.inr ⟨by rw [Prod.fst_mul, Prod.fst_mul, h], h4 _ _ _ h'⟩

/-- The direct product of two bi-orderable groups is bi-orderable, by the lexicographic
order. -/
theorem biOrderable_prod {H : Type*} [Group H] (hG : BiOrderable G)
    (hH : BiOrderable H) : BiOrderable (G × H) := by
  obtain ⟨ltG, h1, h2, h2'⟩ := hG
  obtain ⟨ltH, h3, h4, h4'⟩ := hH
  refine ⟨Prod.Lex ltG ltH, {}, fun f g h hgh => ?_, fun f g h hgh => ?_⟩
  · rw [Prod.lex_iff] at hgh ⊢
    rcases hgh with h | ⟨h, h'⟩
    · exact Or.inl (h2 _ _ _ h)
    · exact Or.inr ⟨by rw [Prod.fst_mul, Prod.fst_mul, h], h4 _ _ _ h'⟩
  · rw [Prod.lex_iff] at hgh ⊢
    rcases hgh with h | ⟨h, h'⟩
    · exact Or.inl (h2' _ _ _ h)
    · exact Or.inr ⟨by rw [Prod.fst_mul, Prod.fst_mul, h], h4' _ _ _ h'⟩

/-- Example 1.6 with its order: the lexicographic order of two left-invariant strict total
orders `ltG`, `ltH` on groups `G`, `H`, which compares the first components by `ltG` and, when
these are equal, the second components by `ltH`, is a left-invariant strict total order on the
direct product, which is therefore left-orderable. -/
theorem leftOrderable_prod_and_lex {H : Type*} [Group H] (ltG : G → G → Prop)
    (hG : IsStrictTotalOrder G ltG) (hlG : ∀ f g h : G, ltG g h → ltG (f * g) (f * h))
    (ltH : H → H → Prop) (hH : IsStrictTotalOrder H ltH)
    (hlH : ∀ f g h : H, ltH g h → ltH (f * g) (f * h)) :
    LeftOrderable (G × H) ∧ IsStrictTotalOrder (G × H) (Prod.Lex ltG ltH) ∧
      (∀ f g h : G × H, Prod.Lex ltG ltH g h → Prod.Lex ltG ltH (f * g) (f * h)) ∧
        ∀ g h : G × H, Prod.Lex ltG ltH g h ↔ ltG g.1 h.1 ∨ g.1 = h.1 ∧ ltH g.2 h.2 := by
  have key : ∀ f g h : G × H, Prod.Lex ltG ltH g h → Prod.Lex ltG ltH (f * g) (f * h) := by
    intro f g h hgh
    rw [Prod.lex_iff] at hgh ⊢
    rcases hgh with h | ⟨h, h'⟩
    · exact Or.inl (hlG _ _ _ h)
    · exact Or.inr ⟨by rw [Prod.fst_mul, Prod.fst_mul, h], hlH _ _ _ h'⟩
  exact ⟨⟨Prod.Lex ltG ltH, {}, key⟩, {}, key, fun g h => Prod.lex_iff⟩

/-- Example 1.6 with its order, for bi-orders: the lexicographic order of two strict total
orders `ltG`, `ltH` on groups `G`, `H` that are invariant under multiplication on both sides is
a strict total order on the direct product that is invariant on both sides, so that the direct
product is bi-orderable. -/
theorem biOrderable_prod_and_lex {H : Type*} [Group H] (ltG : G → G → Prop)
    (hG : IsStrictTotalOrder G ltG) (hlG : ∀ f g h : G, ltG g h → ltG (f * g) (f * h))
    (hrG : ∀ f g h : G, ltG g h → ltG (g * f) (h * f))
    (ltH : H → H → Prop) (hH : IsStrictTotalOrder H ltH)
    (hlH : ∀ f g h : H, ltH g h → ltH (f * g) (f * h))
    (hrH : ∀ f g h : H, ltH g h → ltH (g * f) (h * f)) :
    BiOrderable (G × H) ∧ IsStrictTotalOrder (G × H) (Prod.Lex ltG ltH) ∧
      (∀ f g h : G × H, Prod.Lex ltG ltH g h → Prod.Lex ltG ltH (f * g) (f * h)) ∧
        ∀ f g h : G × H, Prod.Lex ltG ltH g h → Prod.Lex ltG ltH (g * f) (h * f) := by
  have keyl : ∀ f g h : G × H, Prod.Lex ltG ltH g h → Prod.Lex ltG ltH (f * g) (f * h) := by
    intro f g h hgh
    rw [Prod.lex_iff] at hgh ⊢
    rcases hgh with h | ⟨h, h'⟩
    · exact Or.inl (hlG _ _ _ h)
    · exact Or.inr ⟨by rw [Prod.fst_mul, Prod.fst_mul, h], hlH _ _ _ h'⟩
  have keyr : ∀ f g h : G × H, Prod.Lex ltG ltH g h → Prod.Lex ltG ltH (g * f) (h * f) := by
    intro f g h hgh
    rw [Prod.lex_iff] at hgh ⊢
    rcases hgh with h | ⟨h, h'⟩
    · exact Or.inl (hrG _ _ _ h)
    · exact Or.inr ⟨by rw [Prod.fst_mul, Prod.fst_mul, h], hrH _ _ _ h'⟩
  exact ⟨⟨Prod.Lex ltG ltH, {}, keyl, keyr⟩, {}, keyl, keyr⟩

/-- The free abelian group of rank two is bi-orderable. -/
theorem biOrderable_int_prod_int : BiOrderable (Multiplicative ℤ × Multiplicative ℤ) :=
  biOrderable_prod biOrderable_int biOrderable_int

/-- A finite left-orderable group is trivial. -/
theorem subsingleton_of_finite (h : LeftOrderable G) [Finite G] : Subsingleton G := by
  have key : ∀ g : G, g = 1 := fun g =>
    eq_one_of_pow_eq_one h Nat.card_pos.ne' pow_card_eq_one'
  exact ⟨fun a b => by rw [key a, key b]⟩

/-- A left-invariant strict total order is invariant on both sides exactly when it is invariant
under conjugation: a group is bi-orderable exactly when it has a left-invariant strict total
order that is invariant under conjugation. -/
theorem biOrderable_iff_exists_conj :
    BiOrderable G ↔ ∃ lt : G → G → Prop, IsStrictTotalOrder G lt ∧
      (∀ f g h : G, lt g h → lt (f * g) (f * h)) ∧
        ∀ f g h : G, lt g h → lt (f * g * f⁻¹) (f * h * f⁻¹) := by
  constructor
  · rintro ⟨lt, h1, h2, h3⟩
    exact ⟨lt, h1, h2, fun f g h hgh => h3 f⁻¹ _ _ (h2 f _ _ hgh)⟩
  · rintro ⟨lt, h1, h2, h3⟩
    refine ⟨lt, h1, h2, fun f g h hgh => ?_⟩
    have h4 := h2 f _ _ (h3 f⁻¹ _ _ hgh)
    rwa [inv_inv, mul_assoc, mul_assoc, mul_inv_cancel_left, mul_inv_cancel_left] at h4

/-- An extension of a left-orderable group by a left-orderable group is left-orderable: if the
kernel and the range of a homomorphism are left-orderable, so is its domain. -/
theorem leftOrderable_of_ker {H : Type*} [Group H] (p : G →* H) (hH : LeftOrderable H)
    (hK : LeftOrderable p.ker) : LeftOrderable G := by
  obtain ⟨PH, hmulH, htriH⟩ := leftOrderable_iff_exists_cone.1 hH
  obtain ⟨PK, hmulK, htriK⟩ := leftOrderable_iff_exists_cone.1 hK
  refine leftOrderable_iff_exists_cone.2
    ⟨{g | p g ∈ PH ∨ ∃ h : g ∈ p.ker, (⟨g, h⟩ : p.ker) ∈ PK}, ?_, ?_⟩
  · rintro a (ha | ⟨ha, ha'⟩) b (hb | ⟨hb, hb'⟩)
    · exact Or.inl (by rw [map_mul]; exact hmulH _ ha _ hb)
    · exact Or.inl (by rw [map_mul, MonoidHom.mem_ker.1 hb, mul_one]; exact ha)
    · exact Or.inl (by rw [map_mul, MonoidHom.mem_ker.1 ha, one_mul]; exact hb)
    · exact Or.inr ⟨mul_mem ha hb, hmulK _ ha' _ hb'⟩
  · intro g
    have hone : (1 : H) ∉ PH := by
      rcases htriH 1 with h | h | h
      · exact h.2.1
      · exact absurd rfl h.1
      · exact absurd rfl h.1
    rcases htriH (p g) with h | h | h
    · have hg : g ∈ p.ker := MonoidHom.mem_ker.2 h.1
      have hinv : (⟨g, hg⟩ : p.ker)⁻¹ = ⟨g⁻¹, inv_mem hg⟩ := rfl
      have hmem : ∀ x : G, p x ∉ PH → (x ∈ {g | p g ∈ PH ∨ ∃ h : g ∈ p.ker,
          (⟨g, h⟩ : p.ker) ∈ PK} ↔ ∃ h : x ∈ p.ker, (⟨x, h⟩ : p.ker) ∈ PK) :=
        fun x hx => ⟨fun h => h.resolve_left hx, Or.inr⟩
      have h1 : p g ∉ PH := h.2.1
      have h2 : p g⁻¹ ∉ PH := by rw [map_inv]; exact h.2.2
      rw [hmem g h1, hmem g⁻¹ h2]
      rcases htriK ⟨g, hg⟩ with k | k | k
      · refine Or.inl ⟨congrArg Subtype.val k.1, fun ⟨_, h'⟩ => k.2.1 h', fun ⟨_, h'⟩ => k.2.2 ?_⟩
        rw [hinv]
        exact h'
      · refine Or.inr (Or.inl
          ⟨fun h' => k.1 (Subtype.ext h'), ⟨hg, k.2.1⟩, fun ⟨_, h'⟩ => k.2.2 ?_⟩)
        rw [hinv]
        exact h'
      · refine Or.inr (Or.inr ⟨fun h' => k.1 (Subtype.ext h'), fun ⟨_, h'⟩ => k.2.1 h',
          ⟨inv_mem hg, ?_⟩⟩)
        rw [← hinv]
        exact k.2.2
    · have hg : g ≠ 1 := fun h' => h.1 (by rw [h', map_one])
      refine Or.inr (Or.inl ⟨hg, Or.inl h.2.1, ?_⟩)
      rintro (h' | ⟨h', -⟩)
      · rw [map_inv] at h'
        exact h.2.2 h'
      · exact h.1 (by simpa using MonoidHom.mem_ker.1 h')
    · have hg : g ≠ 1 := fun h' => h.1 (by rw [h', map_one])
      refine Or.inr (Or.inr ⟨hg, ?_, Or.inl (by rw [map_inv]; exact h.2.2)⟩)
      rintro (h' | ⟨h', -⟩)
      · exact h.2.1 h'
      · exact h.1 (MonoidHom.mem_ker.1 h')

/-- Problem 1.23: let `p` be a homomorphism from `G` to a group `H`, with kernel `K`, let `ltH`
be a strict total order of `H` invariant under multiplication on both sides and `ltK` a strict
total order of `K` invariant under multiplication on the left. The recipe of Problem 1.8 puts
`g` below `g'` when `p g` is below `p g'`, or when `g⁻¹ * g'` lies in `K` and is above `1`
there. This relation is a strict total order of `G` invariant under multiplication on the left;
it is invariant under multiplication on the right exactly when conjugation by every element of
`G` preserves the order of `K`; and in that case `G` is bi-orderable. -/
theorem biOrderable_of_ker_of_conj {H : Type*} [Group H] (p : G →* H)
    (ltH : H → H → Prop) (hH : IsStrictTotalOrder H ltH)
    (hHl : ∀ f g h : H, ltH g h → ltH (f * g) (f * h))
    (hHr : ∀ f g h : H, ltH g h → ltH (g * f) (h * f))
    (ltK : p.ker → p.ker → Prop) (hK : IsStrictTotalOrder p.ker ltK)
    (hKl : ∀ f g h : p.ker, ltK g h → ltK (f * g) (f * h))
    (lt : G → G → Prop)
    (hlt : ∀ g g' : G, lt g g' ↔
      ltH (p g) (p g') ∨ ∃ h : g⁻¹ * g' ∈ p.ker, ltK 1 ⟨g⁻¹ * g', h⟩) :
    IsStrictTotalOrder G lt ∧ (∀ f g h : G, lt g h → lt (f * g) (f * h)) ∧
      ((∀ f g h : G, lt g h → lt (g * f) (h * f)) ↔
        ∀ (g : G) (k k' : p.ker),
          ltK k k' → ltK (MulAut.conjNormal g k) (MulAut.conjNormal g k')) ∧
        ((∀ (g : G) (k k' : p.ker),
          ltK k k' → ltK (MulAut.conjNormal g k) (MulAut.conjNormal g k')) → BiOrderable G) := by
  have hirrH : ∀ a, ¬ltH a a := fun a => Std.Irrefl.irrefl (r := ltH) a
  have htrH : ∀ a b c, ltH a b → ltH b c → ltH a c := fun a b c => IsTrans.trans (r := ltH) a b c
  have hirrK : ∀ a, ¬ltK a a := fun a => Std.Irrefl.irrefl (r := ltK) a
  obtain ⟨P, hP⟩ : ∃ P : G → Prop, ∀ x, P x ↔ ∃ h : x ∈ p.ker, ltK 1 ⟨x, h⟩ :=
    ⟨_, fun _ => Iff.rfl⟩
  have hlt' : ∀ g g' : G, lt g g' ↔ ltH (p g) (p g') ∨ P (g⁻¹ * g') := by
    intro g g'
    rw [hlt, hP]
  have hPker : ∀ x, P x → p x = 1 := fun x hx => MonoidHom.mem_ker.1 ((hP x).1 hx).1
  have hPone : ¬P 1 := by
    rw [hP]
    rintro ⟨h, h'⟩
    exact hirrK 1 h'
  have hPmul : ∀ a b, P a → P b → P (a * b) := by
    intro a b ha hb
    obtain ⟨ha, ha'⟩ := (hP a).1 ha
    obtain ⟨hb, hb'⟩ := (hP b).1 hb
    exact (hP _).2 ⟨mul_mem ha hb, LeftInvariantOrder.cone_mul hKl ha' hb'⟩
  have hPtri : ∀ x, p x = 1 → x = 1 ∨ P x ∨ P x⁻¹ := by
    intro x hx
    have hx' : x ∈ p.ker := MonoidHom.mem_ker.2 hx
    rcases trichotomous_of ltK 1 ⟨x, hx'⟩ with h | h | h
    · exact Or.inr (Or.inl ((hP x).2 ⟨hx', h⟩))
    · exact Or.inl (congrArg Subtype.val h).symm
    · exact Or.inr (Or.inr ((hP _).2 ⟨inv_mem hx', (LeftInvariantOrder.one_lt_inv_iff hKl _).2 h⟩))
  have hleft : ∀ f g h : G, lt g h → lt (f * g) (f * h) := by
    intro f a b hab
    rw [hlt'] at hab ⊢
    rcases hab with h | h
    · left
      rw [map_mul, map_mul]
      exact hHl _ _ _ h
    · right
      rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  have hsto : IsStrictTotalOrder G lt := by
    refine LeftInvariantOrder.isStrictTotalOrder_of _ ?_ ?_ ?_
    · intro a h
      rw [hlt', inv_mul_cancel] at h
      exact h.elim (hirrH _) hPone
    · intro a b c hab hbc
      rw [hlt'] at hab hbc ⊢
      rcases hab with h1 | h1 <;> rcases hbc with h2 | h2
      · exact Or.inl (htrH _ _ _ h1 h2)
      · have e := hPker _ h2
        rw [map_mul, map_inv, inv_mul_eq_one] at e
        exact Or.inl (e ▸ h1)
      · have e := hPker _ h1
        rw [map_mul, map_inv, inv_mul_eq_one] at e
        exact Or.inl (e ▸ h2)
      · have h3 := hPmul _ _ h1 h2
        rw [mul_assoc, mul_inv_cancel_left] at h3
        exact Or.inr h3
    · intro a b
      rcases trichotomous_of ltH (p a) (p b) with h | h | h
      · exact Or.inl ((hlt' _ _).2 (Or.inl h))
      · have e : p (a⁻¹ * b) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
        rcases hPtri _ e with h' | h' | h'
        · exact Or.inr (Or.inl (inv_mul_eq_one.1 h'))
        · exact Or.inl ((hlt' _ _).2 (Or.inr h'))
        · rw [mul_inv_rev, inv_inv] at h'
          exact Or.inr (Or.inr ((hlt' _ _).2 (Or.inr h')))
      · exact Or.inr (Or.inr ((hlt' _ _).2 (Or.inl h)))
  have hiff : (∀ f g h : G, lt g h → lt (g * f) (h * f)) ↔
      ∀ (g : G) (k k' : p.ker),
        ltK k k' → ltK (MulAut.conjNormal g k) (MulAut.conjNormal g k') := by
    constructor
    · intro hright g k k' hkk'
      have h1 : ltK 1 (k⁻¹ * k') := by
        have h := hKl k⁻¹ _ _ hkk'
        rwa [inv_mul_cancel] at h
      have h2 : P ((k⁻¹ * k' : p.ker) : G) := (hP _).2 ⟨(k⁻¹ * k').2, h1⟩
      have h3 : lt 1 ((k⁻¹ * k' : p.ker) : G) := by
        rw [hlt', inv_one, one_mul]
        exact Or.inr h2
      have h4 := hright g⁻¹ _ _ (hleft g _ _ h3)
      rw [mul_one, mul_inv_cancel, hlt', inv_one, one_mul, map_one] at h4
      have h5 : p (g * ((k⁻¹ * k' : p.ker) : G) * g⁻¹) = 1 := by
        rw [map_mul, map_mul, MonoidHom.mem_ker.1 (k⁻¹ * k').2, mul_one, map_inv,
          mul_inv_cancel]
      rw [h5] at h4
      obtain ⟨h6, h7⟩ := (hP _).1 (h4.resolve_left (hirrH 1))
      have h8 : (⟨g * ((k⁻¹ * k' : p.ker) : G) * g⁻¹, h6⟩ : p.ker) =
          MulAut.conjNormal g (k⁻¹ * k') := Subtype.ext (by rw [MulAut.conjNormal_apply])
      rw [h8] at h7
      have h9 := hKl (MulAut.conjNormal g k) _ _ h7
      rwa [mul_one, ← map_mul, mul_inv_cancel_left] at h9
    · intro hconj f a b hab
      rw [hlt'] at hab ⊢
      rcases hab with h | h
      · left
        rw [map_mul, map_mul]
        exact hHr _ _ _ h
      · right
        obtain ⟨h1, h2⟩ := (hP _).1 h
        have h3 := hconj f⁻¹ _ _ h2
        rw [map_one] at h3
        have h4 : P ((MulAut.conjNormal f⁻¹ (⟨a⁻¹ * b, h1⟩ : p.ker) : p.ker) : G) :=
          (hP _).2 ⟨(MulAut.conjNormal f⁻¹ (⟨a⁻¹ * b, h1⟩ : p.ker)).2, h3⟩
        rw [MulAut.conjNormal_apply, inv_inv] at h4
        have e : (a * f)⁻¹ * (b * f) = f⁻¹ * (a⁻¹ * b) * f := by group
        rw [e]
        exact h4
  exact ⟨hsto, hleft, hiff, fun hconj => ⟨lt, hsto, hleft, hiff.2 hconj⟩⟩

/-- The Klein bottle group is left-orderable. The group is written out as the semidirect
product of the integers with the integers in which the generator of the second factor acts on
the first factor by inversion. -/
theorem leftOrderable_kleinBottleGroup :
    LeftOrderable (Multiplicative ℤ ⋊[zpowersHom (MulAut (Multiplicative ℤ))
      (MulEquiv.inv (Multiplicative ℤ))] Multiplicative ℤ) :=
  KleinBottleGroup.exists_leftInvariant

/-- The Klein bottle group, written out as the same semidirect product, is not bi-orderable:
the generator of the second factor conjugates the generator of the first to its inverse. -/
theorem not_biOrderable_kleinBottleGroup :
    ¬BiOrderable (Multiplicative ℤ ⋊[zpowersHom (MulAut (Multiplicative ℤ))
      (MulEquiv.inv (Multiplicative ℤ))] Multiplicative ℤ) :=
  KleinBottleGroup.not_exists_biInvariant

/-! ### The orders of the free abelian group of rank two by a dot product -/

/-- The relation on the free abelian group of rank two that compares two elements by their dot
products with a vector `v` of the real plane. -/
def dotLT (v : ℝ × ℝ) (m n : Multiplicative ℤ × Multiplicative ℤ) : Prop :=
  (m.1.toAdd : ℝ) * v.1 + (m.2.toAdd : ℝ) * v.2 < (n.1.toAdd : ℝ) * v.1 + (n.2.toAdd : ℝ) * v.2

/-- The dot-product relation is invariant under multiplication on the left. -/
theorem dotLT_mul_left (v : ℝ × ℝ) (f : Multiplicative ℤ × Multiplicative ℤ)
    {m n : Multiplicative ℤ × Multiplicative ℤ} (h : dotLT v m n) : dotLT v (f * m) (f * n) := by
  simp only [dotLT, Prod.fst_mul, Prod.snd_mul, toAdd_mul, Int.cast_add] at h ⊢
  linarith

/-- The dot-product relation is invariant under multiplication on the right. -/
theorem dotLT_mul_right (v : ℝ × ℝ) (f : Multiplicative ℤ × Multiplicative ℤ)
    {m n : Multiplicative ℤ × Multiplicative ℤ} (h : dotLT v m n) : dotLT v (m * f) (n * f) := by
  simp only [dotLT, Prod.fst_mul, Prod.snd_mul, toAdd_mul, Int.cast_add] at h ⊢
  linarith

/-- An integer vector orthogonal to a vector of irrational slope is zero. -/
theorem eq_zero_of_dot_eq_zero {v : ℝ × ℝ} (hv : Irrational (v.2 / v.1)) {x y : ℤ}
    (h : (x : ℝ) * v.1 + (y : ℝ) * v.2 = 0) : x = 0 ∧ y = 0 := by
  have hv1 : v.1 ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hv
    exact not_irrational_zero hv
  have hy : y = 0 := by
    by_contra hy
    have hy' : (y : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy
    apply hv
    refine ⟨(-x : ℤ) / (y : ℤ), ?_⟩
    push_cast
    field_simp
    linarith
  refine ⟨?_, hy⟩
  rw [hy, Int.cast_zero, zero_mul, add_zero] at h
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hv1)

/-- The dot-product relation with a vector of irrational slope is a strict total order. -/
theorem dotLT_isStrictTotalOrder {v : ℝ × ℝ} (hv : Irrational (v.2 / v.1)) :
    IsStrictTotalOrder (Multiplicative ℤ × Multiplicative ℤ) (dotLT v) := by
  refine LeftInvariantOrder.isStrictTotalOrder_of _ (fun a h => lt_irrefl _ h)
    (fun a b c h h' => lt_trans h h') ?_
  intro a b
  rcases lt_trichotomy ((a.1.toAdd : ℝ) * v.1 + (a.2.toAdd : ℝ) * v.2)
    ((b.1.toAdd : ℝ) * v.1 + (b.2.toAdd : ℝ) * v.2) with h | h | h
  · exact Or.inl h
  · refine Or.inr (Or.inl ?_)
    have h0 : ((a.1.toAdd - b.1.toAdd : ℤ) : ℝ) * v.1 + ((a.2.toAdd - b.2.toAdd : ℤ) : ℝ) * v.2
        = 0 := by
      push_cast
      linarith
    obtain ⟨h1, h2⟩ := eq_zero_of_dot_eq_zero hv h0
    exact Prod.ext (Multiplicative.toAdd.injective (sub_eq_zero.mp h1))
      (Multiplicative.toAdd.injective (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr h)

/-- For a vector of rational slope, or a vertical one, the dot-product relation is not a strict
total order: a non-trivial element has dot product zero with it. -/
theorem not_isStrictTotalOrder_dotLT {v : ℝ × ℝ} (hv : ¬Irrational (v.2 / v.1)) :
    ¬IsStrictTotalOrder (Multiplicative ℤ × Multiplicative ℤ) (dotLT v) := by
  intro h
  have key : ∃ m : Multiplicative ℤ × Multiplicative ℤ, m ≠ 1 ∧
      (m.1.toAdd : ℝ) * v.1 + (m.2.toAdd : ℝ) * v.2 = 0 := by
    by_cases hv1 : v.1 = 0
    · refine ⟨(Multiplicative.ofAdd 1, 1), ?_, ?_⟩
      · intro h1
        have := congrArg (fun p => p.1.toAdd) h1
        simp at this
      · simp [hv1]
    · simp only [Irrational, Set.mem_range, not_not] at hv
      obtain ⟨q, hq⟩ := hv
      refine ⟨(Multiplicative.ofAdd (-q.num), Multiplicative.ofAdd (q.den : ℤ)), ?_, ?_⟩
      · intro h1
        have := congrArg (fun p => p.2.toAdd) h1
        simp at this
      · have hq' : v.2 = q * v.1 := by
          rw [hq]
          field_simp
        have hnum : (q : ℝ) * q.den = q.num := by
          exact_mod_cast Rat.mul_den_eq_num q
        simp only [toAdd_ofAdd, Int.cast_neg, Int.cast_natCast, hq']
        have hring : -(q.num : ℝ) * v.1 + (q.den : ℝ) * ((q : ℝ) * v.1)
            = v.1 * ((q : ℝ) * q.den - q.num) := by ring
        rw [hring, hnum, sub_self, mul_zero]
  obtain ⟨m, hm, h0⟩ := key
  have h1 : ¬dotLT v m 1 := by
    simp [dotLT, h0]
  have h2 : ¬dotLT v 1 m := by
    simp [dotLT, h0]
  exact hm (h.trichotomous m 1 h1 h2)

/-- Vectors of different irrational slopes give different orders. -/
theorem dotLT_injective {s s' : ℝ} (hs : Irrational s) (hs' : Irrational s')
    (h : dotLT (1, s) = dotLT (1, s')) : s = s' := by
  by_contra hne
  wlog hlt : s < s' generalizing s s'
  · exact this hs' hs h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hden : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.den_pos
  have hnum : (q : ℝ) * q.den = q.num := by
    exact_mod_cast Rat.mul_den_eq_num q
  have h1 : dotLT (1, s) (Multiplicative.ofAdd (-q.num), Multiplicative.ofAdd (q.den : ℤ)) 1 := by
    simp only [dotLT, toAdd_ofAdd, Int.cast_neg, Int.cast_natCast, toAdd_one, Prod.fst_one,
      Prod.snd_one, Int.cast_zero, mul_one, zero_mul, add_zero]
    nlinarith
  rw [h] at h1
  simp only [dotLT, toAdd_ofAdd, Int.cast_neg, Int.cast_natCast, toAdd_one, Prod.fst_one,
    Prod.snd_one, Int.cast_zero, mul_one, zero_mul, add_zero] at h1
  nlinarith

/-- The free abelian group of rank two is bi-orderable by the dot product with a vector `v` of
the real plane: the dot-product relation is invariant under multiplication on both sides, and
it is a strict total order exactly when the slope of `v` is irrational. -/
theorem biOrderable_int_prod_int_dotLT (v : ℝ × ℝ) :
    BiOrderable (Multiplicative ℤ × Multiplicative ℤ) ∧
      (∀ f g h, dotLT v g h → dotLT v (f * g) (f * h)) ∧
      (∀ f g h, dotLT v g h → dotLT v (g * f) (h * f)) ∧
      (IsStrictTotalOrder (Multiplicative ℤ × Multiplicative ℤ) (dotLT v) ↔
        Irrational (v.2 / v.1)) :=
  ⟨biOrderable_int_prod_int, fun f _ _ h => dotLT_mul_left v f h,
    fun f _ _ h => dotLT_mul_right v f h,
    ⟨fun h => by_contra fun hv => not_isStrictTotalOrder_dotLT hv h, dotLT_isStrictTotalOrder⟩⟩

/-- The free abelian group of rank two is bi-orderable in uncountably many ways: the strict
total orders on it that are invariant under multiplication on both sides form an uncountable
set, because vectors of different irrational slopes give different orders. -/
theorem biOrderable_int_prod_int_not_countable :
    BiOrderable (Multiplicative ℤ × Multiplicative ℤ) ∧
      ¬Set.Countable {lt : Multiplicative ℤ × Multiplicative ℤ →
          Multiplicative ℤ × Multiplicative ℤ → Prop |
        IsStrictTotalOrder (Multiplicative ℤ × Multiplicative ℤ) lt ∧
          (∀ f g h, lt g h → lt (f * g) (f * h)) ∧ ∀ f g h, lt g h → lt (g * f) (h * f)} := by
  refine ⟨biOrderable_int_prod_int, fun hc => ?_⟩
  have hmem : Set.MapsTo (fun s : ℝ => dotLT (1, s)) {s : ℝ | Irrational s}
      {lt : Multiplicative ℤ × Multiplicative ℤ → Multiplicative ℤ × Multiplicative ℤ → Prop |
        IsStrictTotalOrder (Multiplicative ℤ × Multiplicative ℤ) lt ∧
          (∀ f g h, lt g h → lt (f * g) (f * h)) ∧ ∀ f g h, lt g h → lt (g * f) (h * f)} :=
    fun s hs =>
    ⟨dotLT_isStrictTotalOrder (v := (1, s)) (by simpa using hs),
      fun f _ _ h => dotLT_mul_left _ f h, fun f _ _ h => dotLT_mul_right _ f h⟩
  have hinj : Set.InjOn (fun s : ℝ => dotLT (1, s)) {s : ℝ | Irrational s} :=
    fun s hs s' hs' h => dotLT_injective hs hs' h
  have hirr : {s : ℝ | Irrational s}.Countable := hmem.countable_of_injOn hinj hc
  have huniv : (Set.univ : Set ℝ) = {s : ℝ | Irrational s} ∪ Set.range ((↑) : ℚ → ℝ) := by
    ext x
    exact ⟨fun _ => (em (x ∈ Set.range ((↑) : ℚ → ℝ))).symm, fun _ => Set.mem_univ x⟩
  apply Cardinal.not_countable_real
  rw [huniv]
  exact hirr.union (Set.countable_range _)

/-- Link with Mathlib: a group is left-orderable exactly when some linear order on it makes
multiplication on the left strictly monotone (`MulLeftStrictMono`). -/
theorem leftOrderable_iff_exists_linearOrder :
    LeftOrderable G ↔ ∃ _ : LinearOrder G, MulLeftStrictMono G := by
  classical
  constructor
  · rintro ⟨lt, hlt, h⟩
    let _ := hlt
    exact ⟨linearOrderOfSTO lt, ⟨fun f g k hgk => h f g k hgk⟩⟩
  · rintro ⟨_, h⟩
    exact ⟨(· < ·), inferInstance, fun f g k hgk => mul_lt_mul_right hgk f⟩

/-- Link with Mathlib: a group is bi-orderable exactly when some linear order on it makes
multiplication strictly monotone on both sides (`MulLeftStrictMono` and `MulRightStrictMono`). -/
theorem biOrderable_iff_exists_linearOrder :
    BiOrderable G ↔ ∃ _ : LinearOrder G, MulLeftStrictMono G ∧ MulRightStrictMono G := by
  classical
  constructor
  · rintro ⟨lt, hlt, h, h'⟩
    let _ := hlt
    exact ⟨linearOrderOfSTO lt, ⟨fun f g k hgk => h f g k hgk⟩, ⟨fun f g k hgk => h' f g k hgk⟩⟩
  · rintro ⟨_, h, h'⟩
    exact ⟨(· < ·), inferInstance, fun f g k hgk => mul_lt_mul_right hgk f,
      fun f g k hgk => mul_lt_mul_left hgk f⟩

end OrderableSanity

end Group
