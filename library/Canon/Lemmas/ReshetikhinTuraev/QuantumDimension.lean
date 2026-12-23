/-
The quantum dimension as the value of a closed loop.
-/
import Canon.Lemmas.QuantumInvariant.UnknotValue
import Canon.Lemmas.ReshetikhinTuraev.FramedClosure
import Canon.Lemmas.StatementNotions.Dichromatic.DottedUnknot
import Canon.TensorCat.QuantumDimension

/-!
# The quantum dimension is the value of a closed loop

* `TensorCat.quantumDimension_eq_of_isFramedClosure`: the value of every diagram of the unknot with
  the framing `0`.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits ReshetikhinTuraev
open scoped Manifold

namespace TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The quantum dimension is the value of a closed loop.** For every braid whose closure is the
unknot with the framing `0`, the value of this diagram with the label `X` is the quantum dimension
of `X`. -/
theorem quantumDimension_eq_of_isFramedClosure (hθ : IsRibbon θ) {X : C}
    (hX : Function.Bijective (algebraMap k (End X))) {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {e : Fin 1 → Component w}
    (hw : Braid.IsFramedClosure w ⟨Knot.unknot.toSphere, fun _ => 0⟩ e) :
    quantumDimension k θ X =
      endScalar k (braidClosureValue.colouredTrace θ (fun _ : Unit => X) w fun _ => ()) := by
  have h := colouredTrace_of_isFramedClosure (k := k) (fun _ : Unit => X) hθ (fun _ => hX)
    Braid.isFramedClosure_nil_unknot hw (.refl _) fun _ => ()
  simp only [sub_self, zpow_zero, Finset.prod_const_one, one_smul] at h
  rw [quantumDimension, if_pos hθ]
  exact congrArg (endScalar k)
    ((StatementNotions.colouredTrace_unknot _ hθ.1 _).symm.trans h.symm)

end TensorCat
