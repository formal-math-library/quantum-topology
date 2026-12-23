import Canon.Other.Proofs.Lemmas.Category.RegularSemisimple
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# A category all of whose objects are projective is semisimple

In a linear abelian category with finite-dimensional spaces of morphisms in which all objects are
projective, every morphism has a generalised inverse, so the category is semisimple.
-/

open CategoryTheory Limits

namespace Canon

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

include k in
/-- If all objects are projective and the spaces of morphisms are finite-dimensional, the category
is semisimple. -/
theorem isSemisimpleCategory_of_forall_projective [∀ A B : C, Module.Finite k (A ⟶ B)]
    (hC : ∀ X : C, Projective X) : IsSemisimpleCategory C := by
  refine isSemisimpleCategory_of_generalisedInverse k fun {A B} f => ?_
  have := hC (Abelian.image f)
  have := hC (cokernel (Abelian.image.ι f))
  obtain ⟨s, hs⟩ : ∃ s, s ≫ Abelian.factorThruImage f = 𝟙 _ :=
    ⟨Projective.factorThru (𝟙 _) (Abelian.factorThruImage f), Projective.factorThru_comp _ _⟩
  let S : ShortComplex C :=
    ShortComplex.mk (Abelian.image.ι f) (cokernel.π (Abelian.image.ι f)) (cokernel.condition _)
  let sp := ShortComplex.Splitting.ofExactOfSection S
    (ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel _))
    (Projective.factorThru (𝟙 _) (cokernel.π (Abelian.image.ι f)))
    (Projective.factorThru_comp _ _) inferInstance
  refine ⟨sp.r ≫ s, ?_⟩
  calc f ≫ (sp.r ≫ s) ≫ f = Abelian.factorThruImage f ≫ (S.f ≫ sp.r) ≫
        (s ≫ Abelian.factorThruImage f) ≫ Abelian.image.ι f := by
          simp [S]
    _ = f := by simp [sp.f_r, hs, S]

end Canon
