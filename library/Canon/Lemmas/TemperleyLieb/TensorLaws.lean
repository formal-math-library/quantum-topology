/-
Laws of juxtaposition of Temperley–Lieb diagrams and of its bilinear extension: interchange
with stacking, identities.
-/
import Canon.TemperleyLieb.Compose
import Canon.Lemmas.TemperleyLieb.ComposeLaws
import Canon.Lemmas.TemperleyLieb.Interchange

namespace TemperleyLiebB

namespace Diagram

variable {l m p l' m' p' : ℕ}

/-- Interchange law for diagrams: stacking two juxtapositions gives the juxtaposition of the
two stacks. -/
theorem tensor_comp (a : Diagram l m) (b : Diagram m p) (a' : Diagram l' m') (b' : Diagram m' p') :
    (a.tensor a').comp (b.tensor b') = (a.comp b).tensor (a'.comp b') :=
  Subtype.ext (stack_tensorPartner a.isPairing b.isPairing a'.isPairing b'.isPairing).2

/-- The loops closed when two juxtapositions are stacked are those closed in the two halves. -/
theorem loops_tensor (a : Diagram l m) (b : Diagram m p) (a' : Diagram l' m') (b' : Diagram m' p') :
    (a.tensor a').loops (b.tensor b') = a.loops b + a'.loops b' :=
  (stack_tensorPartner a.isPairing b.isPairing a'.isPairing b'.isPairing).1

/-- Identity diagrams side by side form an identity diagram. -/
theorem tensor_id (a b : ℕ) : (Diagram.id a).tensor (Diagram.id b) = Diagram.id (a + b) :=
  Subtype.ext (tensorPartner_idPartner a b)

end Diagram

variable {k : Type*} [CommRing k] {l m n p l' m' n' p' : ℕ}

/-- Juxtaposition of two diagrams with coefficients. -/
theorem tensorLin_single_single (a : Diagram m n) (b : Diagram m' n') (r s : k) :
    tensorLin (Finsupp.single a r) (Finsupp.single b s) = Finsupp.single (a.tensor b) (r * s) := by
  simp [tensorLin]

/-- Interchange law: composing two juxtapositions gives the juxtaposition of the two
composites. -/
theorem compose_tensorLin (δ : k) (x : Diagram l m →₀ k) (y : Diagram m p →₀ k)
    (x' : Diagram l' m' →₀ k) (y' : Diagram m' p' →₀ k) :
    compose δ (tensorLin x x') (tensorLin y y') =
      tensorLin (compose δ x y) (compose δ x' y') := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
    | single b s =>
      induction x' using Finsupp.induction_linear with
      | zero => simp
      | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
      | single a' r' =>
        induction y' using Finsupp.induction_linear with
        | zero => simp
        | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
        | single b' s' =>
          rw [tensorLin_single_single, tensorLin_single_single, compose_single_single,
            compose_single_single, compose_single_single, tensorLin_single_single,
            Diagram.tensor_comp, Diagram.loops_tensor, pow_add]
          congr 1
          ring

/-- The juxtaposition of two identity morphisms is an identity morphism. -/
theorem tensorLin_id_id (a b : ℕ) :
    tensorLin (Finsupp.single (Diagram.id a) (1 : k)) (Finsupp.single (Diagram.id b) 1) =
      Finsupp.single (Diagram.id (a + b)) 1 := by
  rw [tensorLin_single_single, Diagram.tensor_id, mul_one]

end TemperleyLiebB
