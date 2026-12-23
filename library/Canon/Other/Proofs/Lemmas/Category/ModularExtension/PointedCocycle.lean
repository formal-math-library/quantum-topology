import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Abel

/-!
# Abelian cocycles on the groups of order four

The labels of the simple objects of a pointed minimal modular extension of super vector spaces are
the pairs of parities, under the group law in which the square of `a = (0, 1)` is `e` times
`f = (1, 0)`. An abelian cocycle on this group whose diagonal is trivial is trivial as soon as six
of its values are, and six values can be prescribed by a change of bases.
-/

namespace Canon.PointedCocycle

/-- The product of two labels, the square of `(false, true)` being `(e, false)`. -/
@[reducible]
def op (e : Bool) (x y : Bool × Bool) : Bool × Bool :=
  (xor (xor x.1 y.1) (e && x.2 && y.2), xor x.2 y.2)

/-- The fermion label. -/
abbrev f : Bool × Bool := (true, false)

/-- An odd label. -/
abbrev a : Bool × Bool := (false, true)

/-- The other odd label. -/
abbrev b : Bool × Bool := (true, true)

/-- The pentagon and hexagon equations for 6j-symbols `w` and braiding scalars `c` of a pointed
category with the group law `op e`, with the normalisation at the unit. -/
structure IsAbelianCocycle {A : Type*} [CommGroup A] (e : Bool)
    (w : Bool × Bool → Bool × Bool → Bool × Bool → A) (c : Bool × Bool → Bool × Bool → A) :
    Prop where
  unit_left : ∀ y z, w (false, false) y z = 1
  unit_mid : ∀ x z, w x (false, false) z = 1
  unit_right : ∀ x y, w x y (false, false) = 1
  c_left : ∀ x, c (false, false) x = 1
  c_right : ∀ x, c x (false, false) = 1
  pentagon : ∀ x y z u,
    w (op e x y) z u * w x y (op e z u) = w x y z * w x (op e y z) u * w y z u
  hexagon : ∀ x y z,
    w x y z * c x (op e y z) * w y z x = c x y * w y x z * c x z
  hexagon_inv : ∀ x y z,
    w x y z * (c (op e y z) x)⁻¹ * w y z x = (c y x)⁻¹ * w y x z * (c z x)⁻¹

variable {A : Type*} [CommGroup A] {e : Bool}
  {w w' : Bool × Bool → Bool × Bool → Bool × Bool → A} {c c' : Bool × Bool → Bool × Bool → A}

theorem eq_or (x : Bool × Bool) : x = (false, false) ∨ x = f ∨ x = a ∨ x = b := by
  rcases x with ⟨_ | _, _ | _⟩ <;> simp

/-- An abelian cocycle with trivial diagonal and trivial normalised values is trivial. -/
theorem IsAbelianCocycle.eq_one (h : IsAbelianCocycle e w c) (d₁ : c f f = 1) (d₀ : c a a = 1)
    (d₂ : c b b = 1) (n₀ : w b f a = 1) (n₁ : c a f = 1) (n₂ : c f b = 1) (n₃ : w f f a = 1)
    (n₄ : w b a f = 1) (n₅ : w a b a = 1) :
    (∀ x y z, w x y z = 1) ∧ ∀ x y, c x y = 1 := by
  have s0 : w f f f = 1 := by
    have := h.hexagon f f f
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, d₁] using this
  have s1 : w a a a = 1 := by
    have := h.hexagon a a a
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, d₀, n₁] using this
  have s2 : w b b b = 1 := by
    have := h.hexagon_inv b b b
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, d₂, n₂] using this
  have s3 : w f f b = 1 := by
    have := h.pentagon f f f a
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, n₃, s0] using this
  have s4 : c a b = 1 := by
    have := h.hexagon a a b
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, d₀, n₁, n₅] using this
  have s5 : w b a b = 1 := by
    have := h.hexagon_inv b a b
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, d₂, n₂, s4] using this
  have s6 : w a f a = 1 := by
    have := h.hexagon a a f
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, d₀, n₁, s4] using this
  have s7 : w b f b = 1 := by
    have := h.hexagon_inv b f b
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, d₂, n₂, s4] using this
  have s8 : w a f f = 1 := by
    have := h.pentagon a f f b
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, s3, s6, s7] using this
  have s9 : w b f f = 1 := by
    have := h.pentagon a f f f
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, s0, s8] using this
  have s10 : w b b f = 1 := by
    have := h.pentagon b a f f
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, n₄, s0, s8] using this
  have s11 : w f a f = 1 := by
    have := h.hexagon a f f
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, n₁, n₃, s8] using this
  have s12 : c f a = 1 := by
    have := h.hexagon f a f
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, d₁, n₂, s11] using this
  have s13 : c b a = 1 := by
    have := h.hexagon_inv a a b
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, d₀, n₅, s12] using this
  have s14 : w f b f = 1 := by
    have := h.hexagon f f b
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, d₁, n₂, s12] using this
  have s15 : c b f = 1 := by
    have := h.hexagon b f b
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, d₂, s13, s7] using this
  have s16 : w a f b = 1 := by
    have := h.pentagon a f f a
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, n₀, n₃, s8] using this
  have s17 : w a b b = 1 := by
    have := h.pentagon a b a f
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, n₄, n₅, s11, s8] using this
  have s18 : w f a b = 1 := by
    have := h.pentagon f a b b
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, s11, s17, s2, s3] using this
  have s19 : w f b b = 1 := by
    have := h.pentagon f f a b
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, n₃, s0, s18] using this
  have s20 : w b b a = 1 := by
    have := h.pentagon b b a b
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, s10, s18, s5, s7] using this
  have s21 : w a a f = 1 := by
    have := h.pentagon a a f b
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, s1, s16, s17, s3] using this
  have s22 : w a a b = 1 := by
    have := h.pentagon a a a b
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, s1, s16, s18, s21] using this
  have s23 : w a b f = 1 := by
    have := h.pentagon a a f f
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, s0, s21, s8] using this
  have s24 : w b a a = 1 := by
    have := h.pentagon b a a b
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, n₄, s18, s22, s7] using this
  have s25 : w f a a = 1 := by
    have := h.pentagon f a a a
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, n₃, s1, s11, s24] using this
  have s26 : w f b a = 1 := by
    have := h.pentagon f f a a
    cases e <;> simpa [op, h.unit_left, h.unit_mid, h.unit_right, h.c_left, h.c_right,
        @eq_comm A 1, n₃, s0, s25] using this
  refine ⟨fun x y z => ?_, fun x y => ?_⟩
  · rcases eq_or x with rfl | rfl | rfl | rfl <;> rcases eq_or y with rfl | rfl | rfl | rfl <;>
      rcases eq_or z with rfl | rfl | rfl | rfl <;>
      first | exact h.unit_left _ _ | exact h.unit_mid _ _ | exact h.unit_right _ _ | assumption
  · rcases eq_or x with rfl | rfl | rfl | rfl <;> rcases eq_or y with rfl | rfl | rfl | rfl <;>
      first | exact h.c_left _ | exact h.c_right _ | assumption

/-- Two abelian cocycles with the same diagonal and the same normalised values are equal. -/
theorem IsAbelianCocycle.ext (h : IsAbelianCocycle e w c) (h' : IsAbelianCocycle e w' c')
    (d₁ : c f f = c' f f) (d₀ : c a a = c' a a) (d₂ : c b b = c' b b)
    (n₀ : w b f a = w' b f a) (n₁ : c a f = c' a f) (n₂ : c f b = c' f b)
    (n₃ : w f f a = w' f f a) (n₄ : w b a f = w' b a f) (n₅ : w a b a = w' a b a) :
    (∀ x y z, w x y z = w' x y z) ∧ ∀ x y, c x y = c' x y := by
  have hq : IsAbelianCocycle e (fun x y z => w x y z / w' x y z) fun x y => c x y / c' x y :=
    { unit_left := fun y z => by simp [h.unit_left, h'.unit_left]
      unit_mid := fun x z => by simp [h.unit_mid, h'.unit_mid]
      unit_right := fun x y => by simp [h.unit_right, h'.unit_right]
      c_left := fun x => by simp [h.c_left, h'.c_left]
      c_right := fun x => by simp [h.c_right, h'.c_right]
      pentagon := fun x y z u => by
        simp only [div_mul_div_comm, h.pentagon x y z u, h'.pentagon x y z u]
      hexagon := fun x y z => by
        simp only [div_mul_div_comm, h.hexagon x y z, h'.hexagon x y z]
      hexagon_inv := fun x y z => by
        simp only [inv_div', div_mul_div_comm, h.hexagon_inv x y z, h'.hexagon_inv x y z] }
  obtain ⟨hw, hc⟩ := hq.eq_one (div_eq_one.2 d₁) (div_eq_one.2 d₀) (div_eq_one.2 d₂)
    (div_eq_one.2 n₀) (div_eq_one.2 n₁) (div_eq_one.2 n₂) (div_eq_one.2 n₃) (div_eq_one.2 n₄)
    (div_eq_one.2 n₅)
  exact ⟨fun x y z => div_eq_one.1 (hw x y z), fun x y => div_eq_one.1 (hc x y)⟩

/-- The change of 6j-symbols under the rescaling `u` of the bases. -/
abbrev gaugeSymbol (e : Bool) (u : Bool × Bool → Bool × Bool → A)
    (w : Bool × Bool → Bool × Bool → Bool × Bool → A) (x y z : Bool × Bool) : A :=
  u (op e x y) z * u x y * (u y z)⁻¹ * (u x (op e y z))⁻¹ * w x y z

/-- The change of braiding scalars under the rescaling `u` of the bases. -/
abbrev gaugeBraiding (u : Bool × Bool → Bool × Bool → A) (c : Bool × Bool → Bool × Bool → A)
    (x y : Bool × Bool) : A :=
  u x y * (u y x)⁻¹ * c x y

/-- A rescaling that is one at the unit gives the six normalised values any given ones. -/
theorem exists_gauge (e : Bool) (w w' : Bool × Bool → Bool × Bool → Bool × Bool → A)
    (c c' : Bool × Bool → Bool × Bool → A) :
    ∃ u : Bool × Bool → Bool × Bool → A,
      (∀ x, u (false, false) x = 1) ∧ (∀ x, u x (false, false) = 1) ∧
      gaugeSymbol e u w b f a = w' b f a ∧ gaugeBraiding u c a f = c' a f ∧
      gaugeBraiding u c f b = c' f b ∧ gaugeSymbol e u w f f a = w' f f a ∧
      gaugeSymbol e u w b a f = w' b a f ∧ gaugeSymbol e u w a b a = w' a b a := by
  let uaa := w' b f a / w b f a
  let uaf := c' a f / c a f
  let ufb := c' f b / c f b
  let uff := w' f f a / w f f a * ufb
  let uba := w' b a f / w b a f * uaf * (if e then 1 else uff⁻¹)
  let uab := w' a b a / w a b a * uba * (if e then 1 else uaf)
  let u : Bool × Bool → Bool × Bool → A
    | (false, true), (false, true) => uaa
    | (false, true), (true, false) => uaf
    | (true, false), (true, true) => ufb
    | (true, false), (true, false) => uff
    | (true, true), (false, true) => uba
    | (false, true), (true, true) => uab
    | _, _ => 1
  refine ⟨u, fun x => ?_, fun x => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases eq_or x with rfl | rfl | rfl | rfl <;> rfl
  · rcases eq_or x with rfl | rfl | rfl | rfl <;> rfl
  all_goals
    cases e <;> simp [gaugeSymbol, gaugeBraiding, op, u, uaa, uaf, ufb, uff, uba, uab] <;>
      (refine Additive.ofMul.injective ?_; simp only [ofMul_mul, ofMul_div]; abel)

end Canon.PointedCocycle
