/-
Laws of the diagram operations of `Canon.TemperleyLieb.Compose` and of their linear
extensions: associativity, units, reflection.
-/
import Canon.TemperleyLieb.Compose
import Canon.Lemmas.TemperleyLieb.StackLaws

namespace TemperleyLiebB

namespace Diagram

variable {l m n p q : ℕ}

/-- The pairing of a diagram is an involution without fixed points. -/
theorem isPairing (a : Diagram m n) : IsPairing a.1 ∅ :=
  ⟨a.2.1, fun w => by simpa using a.2.2.1 w⟩

/-- Two diagrams with the same pairing function are equal. -/
theorem ext {a b : Diagram m n} (h : a.1 = b.1) : a = b :=
  Subtype.ext h

/-- Stacking diagrams is associative. -/
theorem comp_assoc (a : Diagram l m) (b : Diagram m p) (c : Diagram p q) :
    (a.comp b).comp c = a.comp (b.comp c) :=
  Subtype.ext (stack_assoc a.isPairing b.isPairing c.isPairing).2

/-- The loops closed when three diagrams are stacked do not depend on the order of stacking. -/
theorem loops_assoc (a : Diagram l m) (b : Diagram m p) (c : Diagram p q) :
    a.loops b + (a.comp b).loops c = b.loops c + a.loops (b.comp c) :=
  (stack_assoc a.isPairing b.isPairing c.isPairing).1

/-- The identity diagram is a left unit for stacking. -/
theorem id_comp (a : Diagram l m) : (Diagram.id l).comp a = a :=
  Subtype.ext (stack_idPartner_left a.isPairing).2

/-- The identity diagram is a right unit for stacking. -/
theorem comp_id (a : Diagram l m) : a.comp (Diagram.id m) = a :=
  Subtype.ext (stack_idPartner_right a.isPairing).2

/-- Stacking on the identity diagram closes no loop. -/
theorem loops_id_left (a : Diagram l m) : (Diagram.id l).loops a = 0 :=
  (stack_idPartner_left a.isPairing).1

/-- Stacking the identity diagram on a diagram closes no loop. -/
theorem loops_id_right (a : Diagram l m) : a.loops (Diagram.id m) = 0 :=
  (stack_idPartner_right a.isPairing).1

/-- Reflection reverses the order of stacking. -/
theorem flip_comp (a : Diagram l m) (b : Diagram m p) : (a.comp b).flip = b.flip.comp a.flip :=
  Subtype.ext (stack_flipPartner a.isPairing b.isPairing).2.symm

/-- Reflection keeps the number of closed loops. -/
theorem loops_flip (a : Diagram l m) (b : Diagram m p) : b.flip.loops a.flip = a.loops b :=
  (stack_flipPartner a.isPairing b.isPairing).1

/-- Reflecting twice gives the diagram back. -/
theorem flip_flip (a : Diagram m n) : a.flip.flip = a := by
  apply Subtype.ext
  funext w
  simp [flip, flipPartner]

/-- The identity diagram is its own reflection. -/
theorem flip_id (n : ℕ) : (Diagram.id n).flip = Diagram.id n := by
  apply Subtype.ext
  funext w
  rcases w with w | w <;> rfl

end Diagram

variable {k : Type*} [CommRing k] {l m n p q : ℕ}

/-- Composition of two diagrams with coefficients. -/
theorem compose_single_single (δ : k) (a : Diagram l m) (b : Diagram m p) (r s : k) :
    compose δ (Finsupp.single a r) (Finsupp.single b s) =
      Finsupp.single (a.comp b) (r * s * δ ^ a.loops b) := by
  simp [compose, mul_assoc]

/-- Composition of linear combinations of diagrams is associative. -/
theorem compose_assoc (δ : k) (x : Diagram l m →₀ k) (y : Diagram m p →₀ k)
    (z : Diagram p q →₀ k) : compose δ (compose δ x y) z = compose δ x (compose δ y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
    | single b s =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
      | single c t =>
        rw [compose_single_single, compose_single_single, compose_single_single,
          compose_single_single, Diagram.comp_assoc]
        congr 1
        have := Diagram.loops_assoc a b c
        calc r * s * δ ^ a.loops b * t * δ ^ (a.comp b).loops c
            = r * s * t * δ ^ (a.loops b + (a.comp b).loops c) := by rw [pow_add]; ring
          _ = r * s * t * δ ^ (b.loops c + a.loops (b.comp c)) := by rw [this]
          _ = r * (s * t * δ ^ b.loops c) * δ ^ a.loops (b.comp c) := by rw [pow_add]; ring

/-- The identity diagram is a left unit for composition. -/
theorem compose_id_left (δ : k) (x : Diagram l m →₀ k) :
    compose δ (Finsupp.single (Diagram.id l) 1) x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    rw [compose_single_single, Diagram.id_comp, Diagram.loops_id_left]
    simp

/-- The identity diagram is a right unit for composition. -/
theorem compose_id_right (δ : k) (x : Diagram l m →₀ k) :
    compose δ x (Finsupp.single (Diagram.id m) 1) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    rw [compose_single_single, Diagram.comp_id, Diagram.loops_id_right]
    simp

/-- Reflection of a diagram with a coefficient. -/
theorem flipLin_single (a : Diagram m n) (r : k) :
    flipLin (Finsupp.single a r) = Finsupp.single a.flip r := by
  simp [flipLin]

/-- Reflection reverses composition. -/
theorem flipLin_compose (δ : k) (x : Diagram l m →₀ k) (y : Diagram m p →₀ k) :
    flipLin (compose δ x y) = compose δ (flipLin y) (flipLin x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
    | single b s =>
      rw [compose_single_single, flipLin_single, flipLin_single, flipLin_single,
        compose_single_single, Diagram.flip_comp, Diagram.loops_flip, mul_comm s r]

/-- Reflecting twice is the identity. -/
theorem flipLin_flipLin (x : Diagram m n →₀ k) : flipLin (flipLin x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r => rw [flipLin_single, flipLin_single, Diagram.flip_flip]

end TemperleyLiebB
