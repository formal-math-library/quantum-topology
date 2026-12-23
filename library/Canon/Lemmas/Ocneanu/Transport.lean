/-
Transport of the constraints of a multifusion category to a reference category with the same
fusion data.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Canon.Lemmas.Ocneanu.Pullback
import Canon.Lemmas.Ocneanu.FusionEquivalence
import Canon.TensorCat.Simples
import Canon.Lemmas.TensorCat.Functor

/-!
# Transport of constraints

A multifusion category with the fusion data of a reference category `C` is tensor equivalent
to `C` with other constraints on the same tensor product.
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsMultifusion k C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsMultifusion k D]

/-- **Transport of constraints.**  A multifusion category `D` with the fusion data of `C` is
tensor equivalent to `C` with other constraints on the same tensor product. -/
theorem exists_constraint_of_simpleClass_equiv (σ : SimpleClass C ≃ SimpleClass D)
    (hσ : ∀ a b c : SimpleClass C,
      fusionCoeff k (σ a).out (σ b).out (σ c).out = fusionCoeff k a.out b.out c.out)
    (hunit : ∀ a : SimpleClass C,
      Module.finrank k ((σ a).out ⟶ 𝟙_ D) = Module.finrank k (a.out ⟶ 𝟙_ C)) :
    ∃ x : Constraint C, IsTensorEquivalent k D (Twisted x) := by
  obtain ⟨F, hA, hL, hE, μ, hμ, ⟨ε⟩⟩ := exists_equivalence_of_simpleClass_equiv k σ hσ hunit
  obtain ⟨x, ⟨hM⟩⟩ := exists_constraint_of_fullyFaithful F μ hμ ε
  let F' : Twisted x ⥤ D := F
  have hA' : F'.Additive := hA
  have hL' : F'.Linear k := hL
  have hE' : F'.IsEquivalence := hE
  have hM' : F'.Monoidal := hM
  exact ⟨x, IsTensorEquivalent.symm ⟨F', hM', IsTensorFunctor.of_isEquivalence (k := k) F', hE'⟩⟩

end TensorCat.Ocneanu
