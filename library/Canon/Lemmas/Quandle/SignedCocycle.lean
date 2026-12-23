/-
Quandle 2-cocycles on elements of a quandle with a sign.
-/
import Canon.Lemmas.Diagram.QuandleColouring

/-!
# Signed elements of a quandle and 2-cocycles

An oriented colouring of a diagram gives an element of a quandle `X` to each dart, and the
orientation gives it a sign.  The signed elements form a quandle with a good involution, the
change of sign, so that the colourings of `Canon.Lemmas.Diagram.QuandleColouring` apply: a
negative element acts by the inverse action.  A 2-cocycle `φ` of `X` extends to the signed
elements; with this extension the weight of a crossing does not depend on the dart from which the
crossing is read, and the three Reidemeister moves become identities between weights.

## Main results

* `Quandle.Signed.weight_inv_left`, `Quandle.Signed.weight_act_inv`,
  `Quandle.Signed.weight_cocycle`: the identities of the extended cocycle;
* `Quandle.Signed.crossingWeight_step`: the weight of a crossing read from the next dart;
* `Quandle.Signed.crossingWeight_flip`: the product of the weights at a triangle is unchanged by
  the third move.
-/

open Quandles Diagram.PD

namespace Quandle

/-- An element of a quandle with a sign. -/
@[ext]
structure Signed (X : Type*) where
  /-- The element. -/
  colour : X
  /-- Whether the sign is positive. -/
  positive : Bool

namespace Signed

variable {X : Type*} [Quandle X] {G : Type*} [CommGroup G]

/-- A positive element acts as its element does and a negative one by the inverse action. -/
instance : Quandle (Signed X) where
  act h x := ⟨if h.positive then h.colour ◃ x.colour else h.colour ◃⁻¹ x.colour, x.positive⟩
  invAct h x := ⟨if h.positive then h.colour ◃⁻¹ x.colour else h.colour ◃ x.colour, x.positive⟩
  self_distrib := by
    rintro ⟨a, ba⟩ ⟨b, bb⟩ ⟨x, bx⟩
    refine Signed.ext ?_ rfl
    cases ba <;> cases bb <;> simp only [Bool.false_eq_true, if_false, if_true]
    · apply (Rack.left_cancel a).1
      rw [Rack.act_invAct_eq]
      apply (Rack.left_cancel b).1
      rw [Rack.act_invAct_eq]
      conv_rhs => rw [← Rack.act_invAct_eq a b, ← Shelf.self_distrib]
      simp only [Rack.act_invAct_eq]
    · apply (Rack.left_cancel a).1
      rw [Rack.act_invAct_eq, Shelf.self_distrib, Rack.act_invAct_eq, Rack.act_invAct_eq]
    · apply (Rack.left_cancel (a ◃ b)).1
      rw [← Shelf.self_distrib, Rack.act_invAct_eq, Rack.act_invAct_eq]
    · exact Shelf.self_distrib
  left_inv := by
    rintro ⟨a, ba⟩ ⟨x, bx⟩
    cases ba <;> simp [Rack.invAct_act_eq, Rack.act_invAct_eq]
  right_inv := by
    rintro ⟨a, ba⟩ ⟨x, bx⟩
    cases ba <;> simp [Rack.invAct_act_eq, Rack.act_invAct_eq]
  fix := by
    rintro ⟨a, ba⟩
    cases ba <;> simp [Quandle.fix, Quandle.fix_inv]

/-- The change of sign is a good involution. -/
def flipSign : GoodInvolution (Signed X) where
  inv x := ⟨x.colour, !x.positive⟩
  inv_inv := by rintro ⟨x, bx⟩; simp
  act_inv _ _ := rfl
  inv_act := by
    rintro ⟨a, ba⟩ ⟨x, bx⟩
    refine Signed.ext ?_ rfl
    cases ba <;> rfl

/-- The extension of a 2-cochain to signed elements: the value at an element and an element
acting on it, the element being first moved to the right of the one that acts, and inverted when
the two signs agree. -/
def weight (φ : X → X → G) (x h : Signed X) : G :=
  if x.positive == h.positive then
    (φ (if h.positive then x.colour else h.colour ◃⁻¹ x.colour) h.colour)⁻¹
  else φ (if h.positive then x.colour else h.colour ◃⁻¹ x.colour) h.colour

variable {φ : X → X → G}

theorem weight_inv_left (x h : Signed X) :
    weight φ (flipSign.inv x) h = (weight φ x h)⁻¹ := by
  obtain ⟨x, bx⟩ := x
  obtain ⟨h, bh⟩ := h
  cases bx <;> cases bh <;> simp [weight, flipSign]

theorem weight_act_inv (x h : Signed X) :
    weight φ (h ◃ x) (flipSign.inv h) = (weight φ x h)⁻¹ := by
  obtain ⟨x, bx⟩ := x
  obtain ⟨h, bh⟩ := h
  cases bx <;> cases bh <;> simp [weight, flipSign, Shelf.act, Rack.invAct_act_eq]

theorem weight_inv_inv (x h : Signed X) :
    weight φ (flipSign.inv (h ◃ x)) (flipSign.inv h) = weight φ x h := by
  rw [weight_inv_left, weight_act_inv, inv_inv]

theorem weight_self (hd : ∀ x, φ x x = 1) (x : Signed X) : weight φ x x = 1 := by
  obtain ⟨x, bx⟩ := x
  cases bx <;> simp [weight, hd, Quandle.fix_inv]

theorem weight_self_inv (hd : ∀ x, φ x x = 1) (x : Signed X) :
    weight φ x (flipSign.inv x) = 1 := by
  have h := weight_act_inv (φ := φ) x x
  rwa [Quandle.fix, weight_self hd, inv_one] at h

/-- The cocycle identity for the extended cocycle. -/
theorem weight_cocycle (hc : ∀ x y z, φ x z * φ (z ◃ x) (z ◃ y) = φ x y * φ (y ◃ x) z)
    (x y z : Signed X) :
    weight φ x z * weight φ (z ◃ x) (z ◃ y) = weight φ x y * weight φ (y ◃ x) z := by
  obtain ⟨x, bx⟩ := x
  obtain ⟨y, bz'⟩ := y
  obtain ⟨z, bz⟩ := z
  cases bz' <;> cases bz
  · obtain ⟨v, rfl⟩ : ∃ v, z ◃ v = y := ⟨z ◃⁻¹ y, Rack.act_invAct_eq _ _⟩
    obtain ⟨u, rfl⟩ : ∃ u, z ◃ (v ◃ u) = x :=
      ⟨v ◃⁻¹ (z ◃⁻¹ x), by rw [Rack.act_invAct_eq, Rack.act_invAct_eq]⟩
    have e : (z ◃ v) ◃⁻¹ (z ◃ (v ◃ u)) = z ◃ u := by
      rw [Shelf.self_distrib, Rack.invAct_act_eq]
    have := hc u v z
    cases bx <;> simp [weight, Shelf.act, e, Rack.invAct_act_eq] <;>
      first
        | (rw [mul_comm (φ (v ◃ u) z), mul_comm (φ (z ◃ u) (z ◃ v))]; exact this.symm)
        | (rw [← mul_inv, ← mul_inv, inv_inj, mul_comm (φ (v ◃ u) z),
            mul_comm (φ (z ◃ u) (z ◃ v))]; exact this.symm)
  · obtain ⟨u, rfl⟩ : ∃ u, y ◃ u = x := ⟨y ◃⁻¹ x, Rack.act_invAct_eq _ _⟩
    have e : (z ◃ y) ◃⁻¹ (z ◃ (y ◃ u)) = z ◃ u := by
      rw [Shelf.self_distrib, Rack.invAct_act_eq]
    have := hc u y z
    cases bx <;> simp [weight, Shelf.act, e, Rack.invAct_act_eq] <;>
      (rw [← eq_inv_mul_iff_mul_eq] at this
       rw [this]
       simp [mul_comm, mul_left_comm, mul_assoc])
  · obtain ⟨u, rfl⟩ : ∃ u, z ◃ u = x := ⟨z ◃⁻¹ x, Rack.act_invAct_eq _ _⟩
    obtain ⟨v, rfl⟩ : ∃ v, z ◃ v = y := ⟨z ◃⁻¹ y, Rack.act_invAct_eq _ _⟩
    have e : z ◃⁻¹ ((z ◃ v) ◃ (z ◃ u)) = v ◃ u := by
      rw [← Shelf.self_distrib, Rack.invAct_act_eq]
    have := hc u v z
    cases bx <;> simp [weight, Shelf.act, e, Rack.invAct_act_eq] <;>
      (rw [← eq_inv_mul_iff_mul_eq] at this
       rw [this]
       simp [mul_comm, mul_left_comm, mul_assoc])
  · have := hc x y z
    cases bx <;> simp [weight, Shelf.act]
    · exact this
    · rw [← mul_inv, ← mul_inv, inv_inj]; exact this

/-- The weight of a crossing from the signed elements at three successive darts, `o` telling
whether the first lies on the overcrossing strand. -/
def crossingWeight (φ : X → X → G) (o : Bool) (v₀ v₁ v₂ : Signed X) : G :=
  if o then weight φ v₁ v₂ else weight φ v₀ v₁

/-- The weight of a crossing can be read from the next dart. -/
theorem crossingWeight_step {o : Bool} {v₀ v₁ v₂ v₃ : Signed X}
    (h : QuandleCrossingRule flipSign o v₀ v₁ v₂ v₃) :
    crossingWeight φ (!o) v₁ v₂ v₃ = crossingWeight φ o v₀ v₁ v₂ := by
  unfold QuandleCrossingRule at h
  cases o <;> simp only [Bool.not_false, Bool.not_true, crossingWeight, Bool.false_eq_true,
    if_false, if_true] at h ⊢
  · rw [h.1, h.2, weight_inv_inv]

/-- The weight of the crossing of a curl is trivial. -/
theorem crossingWeight_curl (hd : ∀ x, φ x x = 1) {o : Bool} {v₀ v₁ v₂ v₃ : Signed X}
    (h : QuandleCrossingRule flipSign o v₀ v₁ v₂ v₃) (he : v₁ = flipSign.inv v₀) :
    crossingWeight φ o v₀ v₁ v₂ = 1 := by
  unfold QuandleCrossingRule at h
  cases o <;> simp only [crossingWeight, Bool.false_eq_true, if_false, if_true] at h ⊢
  · rw [he, weight_self_inv hd]
  · rw [h.1, ← he, weight_self hd]

/-- Two strands over the third. -/
private theorem weight_flip_two (hc : ∀ x y z, φ x z * φ (z ◃ x) (z ◃ y) = φ x y * φ (y ◃ x) z)
    (Q₀ Q₁ Q₂ : Signed X) :
    weight φ Q₀ Q₂ * weight φ Q₁ Q₀ * (weight φ Q₁ Q₂)⁻¹ =
      weight φ Q₀ Q₂ * weight φ (Q₂ ◃ Q₁) (Q₂ ◃ Q₀) * (weight φ (Q₀ ◃ Q₁) Q₂)⁻¹ := by
  rw [mul_assoc, mul_assoc, mul_right_inj, mul_inv_eq_iff_eq_mul, mul_right_comm,
    eq_mul_inv_iff_mul_eq, mul_comm (weight φ (Q₂ ◃ Q₁) (Q₂ ◃ Q₀))]
  exact (weight_cocycle hc Q₁ Q₀ Q₂).symm

/-- One strand over the other two. -/
private theorem weight_flip_one (hc : ∀ x y z, φ x z * φ (z ◃ x) (z ◃ y) = φ x y * φ (y ◃ x) z)
    (Q₀ Q₁ Q₂ : Signed X) :
    weight φ Q₀ Q₂ * (weight φ Q₀ Q₁)⁻¹ * (weight φ Q₁ Q₂)⁻¹ =
      weight φ (Q₁ ◃ Q₀) Q₂ * (weight φ (Q₂ ◃ Q₀) (Q₂ ◃ Q₁))⁻¹ * (weight φ Q₁ Q₂)⁻¹ := by
  rw [mul_left_inj, mul_inv_eq_iff_eq_mul, mul_right_comm, eq_mul_inv_iff_mul_eq,
    mul_comm (weight φ (Q₁ ◃ Q₀) Q₂)]
  exact weight_cocycle hc Q₀ Q₁ Q₂

private theorem crossingWeight_flip_cases
    (hc : ∀ x y z, φ x z * φ (z ◃ x) (z ◃ y) = φ x y * φ (y ◃ x) z) {y : Bool}
    {P₀ P₁ P₂ Q₀ Q₁ Q₂ S₀ S₁ S₂ : Signed X}
    (h₀ : QuandleCrossingRule flipSign true (flipSign.inv Q₂) Q₀ S₂ P₀)
    (h₁ : QuandleCrossingRule flipSign y (flipSign.inv Q₀) Q₁ S₀ P₁)
    (h₂ : QuandleCrossingRule flipSign false (flipSign.inv Q₁) Q₂ S₁ P₂) :
    crossingWeight φ true (flipSign.inv Q₂) Q₀ S₂ * crossingWeight φ y (flipSign.inv Q₀) Q₁ S₀ *
        crossingWeight φ false (flipSign.inv Q₁) Q₂ S₁ =
      crossingWeight φ true P₂ S₀ (flipSign.inv P₂) *
        crossingWeight φ y P₀ S₁ (if y then flipSign.inv P₀ else flipSign.inv (S₁ ◃ P₀)) *
          crossingWeight φ false P₁ S₂ (flipSign.inv (S₂ ◃ P₁)) := by
  unfold QuandleCrossingRule at h₀ h₁ h₂
  simp only [crossingWeight, Bool.false_eq_true, if_false, if_true, flipSign.inv_inv,
    flipSign.act_inv] at h₀ h₁ h₂ ⊢
  obtain ⟨e, e'⟩ := h₀
  subst S₂ P₀
  obtain ⟨e, e'⟩ := h₂
  subst P₂ S₁
  cases y <;> simp only [Bool.false_eq_true, if_false, if_true, flipSign.inv_inv,
    flipSign.act_inv] at h₁ ⊢ <;> obtain ⟨e, e'⟩ := h₁ <;> subst S₀ P₁ <;>
    simp only [weight_inv_left]
  · exact weight_flip_one hc Q₀ Q₁ Q₂
  · exact weight_flip_two hc Q₀ Q₁ Q₂

/-- The product of the weights at a triangle is unchanged by the third move. -/
theorem crossingWeight_flip (hc : ∀ x y z, φ x z * φ (z ◃ x) (z ◃ y) = φ x y * φ (y ◃ x) z)
    {x y z : Bool} (h : ¬(x = y ∧ y = z)) {P₀ P₁ P₂ Q₀ Q₁ Q₂ S₀ S₁ S₂ : Signed X}
    (h₀ : QuandleCrossingRule flipSign x (flipSign.inv Q₂) Q₀ S₂ P₀)
    (h₁ : QuandleCrossingRule flipSign y (flipSign.inv Q₀) Q₁ S₀ P₁)
    (h₂ : QuandleCrossingRule flipSign z (flipSign.inv Q₁) Q₂ S₁ P₂) :
    crossingWeight φ x (flipSign.inv Q₂) Q₀ S₂ * crossingWeight φ y (flipSign.inv Q₀) Q₁ S₀ *
        crossingWeight φ z (flipSign.inv Q₁) Q₂ S₁ =
      crossingWeight φ x P₂ S₀ (if x then flipSign.inv P₂ else flipSign.inv (S₀ ◃ P₂)) *
        crossingWeight φ y P₀ S₁ (if y then flipSign.inv P₀ else flipSign.inv (S₁ ◃ P₀)) *
          crossingWeight φ z P₁ S₂ (if z then flipSign.inv P₁ else flipSign.inv (S₂ ◃ P₁)) := by
  have rot : ∀ a b c : G, a * b * c = b * c * a := fun a b c => by
    rw [mul_assoc a b c, mul_comm a]
  have rot' : ∀ a b c : G, a * b * c = c * a * b := fun a b c => (rot c a b).symm
  cases x <;> cases y <;> cases z
  · exact absurd ⟨rfl, rfl⟩ h
  · rw [rot', rot' (crossingWeight φ false P₂ _ _)]
    exact crossingWeight_flip_cases hc h₂ h₀ h₁
  · rw [rot, rot (crossingWeight φ false P₂ _ _)]
    exact crossingWeight_flip_cases hc h₁ h₂ h₀
  · rw [rot, rot (crossingWeight φ false P₂ _ _)]
    exact crossingWeight_flip_cases hc h₁ h₂ h₀
  · exact crossingWeight_flip_cases hc h₀ h₁ h₂
  · rw [rot', rot' (crossingWeight φ true P₂ _ _)]
    exact crossingWeight_flip_cases hc h₂ h₀ h₁
  · exact crossingWeight_flip_cases hc h₀ h₁ h₂
  · exact absurd ⟨rfl, rfl⟩ h

end Signed

end Quandle
