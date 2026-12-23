import Canon.Lemmas.OrderedGroup.Cone
import Canon.Lemmas.Braid.Dehornoy.BiInvariant
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# The Klein bottle group

The fundamental group of the Klein bottle is the semidirect product of two infinite cyclic
groups in which a generator of the second inverts the first. With `y` a generator of the first
factor and `x` a generator of the second one it has the relation `x * y * x⁻¹ = y⁻¹`.

This group has a strict total order invariant under multiplication on the left, but none that
is invariant on both sides. Both facts are stated for bare relations.
-/

namespace KleinBottleGroup

/-- The action of the integers on themselves in which `1` acts by inversion. -/
def twist : Multiplicative ℤ →* MulAut (Multiplicative ℤ) :=
  zpowersHom (MulAut (Multiplicative ℤ)) (MulEquiv.inv (Multiplicative ℤ))

end KleinBottleGroup

/-- The Klein bottle group, as the semidirect product of the integers with the integers in
which a generator of the second factor inverts the first factor. -/
abbrev KleinBottleGroup : Type :=
  Multiplicative ℤ ⋊[KleinBottleGroup.twist] Multiplicative ℤ

namespace KleinBottleGroup

open SemidirectProduct

/-- The generator of the second factor, which inverts the first factor. -/
def x : KleinBottleGroup := inr (Multiplicative.ofAdd 1)

/-- The generator of the first factor. -/
def y : KleinBottleGroup := inl (Multiplicative.ofAdd 1)

/-- The defining relation of the Klein bottle group. -/
theorem x_mul_y_mul_x_inv : x * y * x⁻¹ = y⁻¹ := by
  have h : twist (Multiplicative.ofAdd 1) = MulEquiv.inv (Multiplicative ℤ) := by
    simp [twist]
  rw [x, y, ← map_inv, ← inl_aut, h, ← map_inv]
  rfl

/-- The generator `y` is not trivial. -/
theorem y_ne_one : y ≠ 1 := by
  intro h
  have h1 : (y : KleinBottleGroup).left = (1 : KleinBottleGroup).left := by rw [h]
  exact absurd h1 (by decide)

/-- The elements above `1`: those with positive second coordinate, and those with trivial
second coordinate and positive first coordinate. -/
def cone : Set KleinBottleGroup :=
  {g | 0 < g.right.toAdd ∨ (g.right.toAdd = 0 ∧ 0 < g.left.toAdd)}

/-- The product of two elements of the cone lies in the cone. -/
theorem cone_mul (a : KleinBottleGroup) (ha : a ∈ cone) (b : KleinBottleGroup) (hb : b ∈ cone) :
    a * b ∈ cone := by
  rcases ha with ha | ⟨ha, ha'⟩
  · rcases hb with hb | ⟨hb, _⟩
    · left
      rw [mul_right, toAdd_mul]
      omega
    · left
      rw [mul_right, toAdd_mul]
      omega
  · rcases hb with hb | ⟨hb, hb'⟩
    · left
      rw [mul_right, toAdd_mul]
      omega
    · right
      have h1 : a.right = 1 := Multiplicative.toAdd.injective ha
      refine ⟨by rw [mul_right, toAdd_mul]; omega, ?_⟩
      rw [mul_left, h1, map_one, MulAut.one_apply, toAdd_mul]
      omega

/-- Every element is exactly one of the following three: trivial, in the cone, or the inverse of
an element of the cone. -/
theorem cone_trichotomy (g : KleinBottleGroup) :
    (g = 1 ∧ g ∉ cone ∧ g⁻¹ ∉ cone) ∨ (g ≠ 1 ∧ g ∈ cone ∧ g⁻¹ ∉ cone) ∨
      (g ≠ 1 ∧ g ∉ cone ∧ g⁻¹ ∈ cone) := by
  have hne : ∀ h : KleinBottleGroup, h.right.toAdd ≠ 0 ∨ h.left.toAdd ≠ 0 → h ≠ 1 := by
    rintro h hh rfl
    simp at hh
  have hmem : ∀ h : KleinBottleGroup,
      h ∈ cone ↔ 0 < h.right.toAdd ∨ (h.right.toAdd = 0 ∧ 0 < h.left.toAdd) := fun _ => Iff.rfl
  have hinv_right : (g⁻¹).right.toAdd = -g.right.toAdd := by
    rw [inv_right, toAdd_inv]
  rcases lt_trichotomy g.right.toAdd 0 with hr | hr | hr
  · refine Or.inr (Or.inr ⟨hne g (Or.inl (by omega)), ?_, ?_⟩)
    · rw [hmem]; omega
    · rw [hmem]; left; omega
  · have h1 : g.right = 1 := Multiplicative.toAdd.injective hr
    have hinv_left : (g⁻¹).left.toAdd = -g.left.toAdd := by
      rw [inv_left, h1, inv_one, map_one, MulAut.one_apply, toAdd_inv]
    rcases lt_trichotomy g.left.toAdd 0 with hl | hl | hl
    · refine Or.inr (Or.inr ⟨hne g (Or.inr (by omega)), ?_, ?_⟩)
      · rw [hmem]; omega
      · rw [hmem]; right; omega
    · refine Or.inl ⟨?_, ?_, ?_⟩
      · have h2 : g.left = 1 := Multiplicative.toAdd.injective hl
        ext
        · rw [h2]; rfl
        · rw [h1]; rfl
      · rw [hmem]; omega
      · rw [hmem]; omega
    · refine Or.inr (Or.inl ⟨hne g (Or.inr (by omega)), ?_, ?_⟩)
      · rw [hmem]; right; omega
      · rw [hmem]; omega
  · refine Or.inr (Or.inl ⟨hne g (Or.inl (by omega)), ?_, ?_⟩)
    · rw [hmem]; left; omega
    · rw [hmem]; omega

/-- The Klein bottle group has a strict total order that is invariant under multiplication on
the left. -/
theorem exists_leftInvariant :
    ∃ lt : KleinBottleGroup → KleinBottleGroup → Prop, IsStrictTotalOrder KleinBottleGroup lt ∧
      ∀ f g h : KleinBottleGroup, lt g h → lt (f * g) (f * h) := by
  obtain ⟨lt, h1, h2, _⟩ := LeftInvariantOrder.exists_of_cone cone cone_mul cone_trichotomy
  exact ⟨lt, h1, h2⟩

/-- The Klein bottle group has no strict total order that is invariant under multiplication on
both sides, because `y` is conjugate to its inverse. -/
theorem not_exists_biInvariant :
    ¬∃ lt : KleinBottleGroup → KleinBottleGroup → Prop,
      IsStrictTotalOrder KleinBottleGroup lt ∧
        (∀ f g h : KleinBottleGroup, lt g h → lt (f * g) (f * h)) ∧
          ∀ f g h : KleinBottleGroup, lt g h → lt (g * f) (h * f) := by
  rintro ⟨lt, h1, h2, h3⟩
  exact y_ne_one (BiInvariantOrder.eq_one_of_conj_eq_inv h2 h3 x_mul_y_mul_x_inv)

end KleinBottleGroup
