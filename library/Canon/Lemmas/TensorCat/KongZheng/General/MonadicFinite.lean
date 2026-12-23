/-
A linear category that is monadic over a finite abelian category is finite abelian.
-/
import Canon.Lemmas.CategoryTheory.Adjunction.Linear
import Canon.Lemmas.TensorCat.Dual.MonadAlgebra
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Monad.Monadicity
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# Finite abelian categories through a conservative right adjoint

Let `V : E ⥤ A` be a linear functor to a finite abelian category that has a left adjoint and
reflects isomorphisms, and suppose that `E` has cokernels and `V` preserves them. Then `V` is
monadic by Beck's theorem, the monad is right exact, and so `E` is a finite abelian category.

* `TensorCat.IsFiniteAbelian.of_conservative`: this statement.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits Preadditive

universe w v u u'

section Coequalizer

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] (F : C ⥤ D)
  [F.Additive]

/-- An additive functor that preserves the cokernel of `f - g` preserves the coequalizer of `f` and
`g`. -/
theorem preservesCoequalizer_of_preservesCokernel_sub {X Y : C} (f g : X ⟶ Y)
    [PreservesColimit (parallelPair (f - g) 0) F] : PreservesColimit (parallelPair f g) F := by
  refine ⟨fun {c} i => ⟨?_⟩⟩
  have w : (f - g) ≫ Cofork.π c = 0 := by rw [sub_comp, Cofork.condition, sub_self]
  let j := isColimitCoforkMapOfIsColimit' F w (isColimitCokernelCoforkOfCofork i)
  refine IsColimit.ofIsoColimit ?_ ((Cocone.functoriality _ F).mapIso (Cofork.isoCoforkOfπ c).symm)
  refine (isColimitMapCoconeCoforkEquiv F (Cofork.condition c)).symm
    (Cofork.IsColimit.mk' _ fun s => ?_)
  let l := CokernelCofork.IsColimit.desc' j s.π (by simp [s.condition])
  exact ⟨l.1, l.2, fun {m} hm => Cofork.IsColimit.hom_ext j (hm.trans l.2.symm)⟩

end Coequalizer

variable (k : Type w) [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [IsFiniteAbelian k A] {E : Type u'} [Category.{v} E] [Preadditive E] [Linear k E]

/-- A linear category with cokernels is finite abelian if it has a linear functor to a finite
abelian category that has a left adjoint, preserves cokernels and reflects isomorphisms. -/
theorem IsFiniteAbelian.of_conservative [HasCokernels E] (V : E ⥤ A) [V.Additive] [V.Linear k]
    [V.IsRightAdjoint] [V.ReflectsIsomorphisms]
    [∀ {X Y : E} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) V] : IsFiniteAbelian k E := by
  obtain ⟨aA, haA⟩ := IsLocallyFinite.abelian (k := k) (C := A)
  subst haA
  let adj := Adjunction.ofIsRightAdjoint V
  have : V.leftAdjoint.Additive := adj.left_adjoint_additive
  have : V.leftAdjoint.Linear k := adj.left_adjoint_linear
  have : Monad.HasCoequalizerOfIsSplitPair V := ⟨fun f g _ => hasCoequalizer_of_hasCokernel f g⟩
  have : Monad.PreservesColimitOfIsSplitPair V :=
    ⟨fun f g _ => preservesCoequalizer_of_preservesCokernel_sub V f g⟩
  let hV := Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms adj
  have hK : (Monad.comparison adj).IsEquivalence := hV.eqv
  -- the monad is linear and right exact
  have : Functor.Additive (adj.toMonad : A ⥤ A) :=
    inferInstanceAs (V.leftAdjoint ⋙ V).Additive
  have : Functor.Linear k (adj.toMonad : A ⥤ A) :=
    inferInstanceAs ((V.leftAdjoint ⋙ V).Linear k)
  have : PreservesFiniteColimits (adj.toMonad : A ⥤ A) := by
    have : ∀ {X Y : A} (f : X ⟶ Y),
        PreservesColimit (parallelPair f 0) (V.leftAdjoint ⋙ V) := by
      intro X Y f
      have := adj.leftAdjoint_preservesColimits.{0, 0}
      have : PreservesColimit (parallelPair f 0 ⋙ V.leftAdjoint) V :=
        preservesColimit_of_iso_diagram V (K₁ := parallelPair (V.leftAdjoint.map f) 0)
          (parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp) (by simp))
      infer_instance
    exact Functor.preservesFiniteColimits_of_preservesCokernels (V.leftAdjoint ⋙ V)
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := A)
  obtain ⟨Z, _, hZ⟩ := exists_projective_detecting_isZero
    (IsLocallyFinite.hasFiniteLength (k := k) (C := A))
    (IsFiniteAbelian.finite_simples (k := k) (C := A))
  let := MonadAlgebra.linear k adj.toMonad
  have := MonadAlgebra.isFiniteAbelian k adj.toMonad (IsLocallyFinite.finite_hom (k := k)) Z hZ
  have : (Monad.comparison adj ⋙ adj.toMonad.forget).Additive := ⟨V.map_add⟩
  have : (Monad.comparison adj ⋙ adj.toMonad.forget).Linear k := ⟨fun f r => V.map_smul r f⟩
  have : (Monad.comparison adj).Additive := MonadAlgebra.additive_of_comp_forget _ _
  have : (Monad.comparison adj).Linear k := MonadAlgebra.linear_of_comp_forget k _ _
  have : (Monad.comparison adj).asEquivalence.functor.Additive := ‹(Monad.comparison adj).Additive›
  have : (Monad.comparison adj).asEquivalence.functor.Linear k := ‹(Monad.comparison adj).Linear k›
  exact (isFiniteAbelian_congr k (Monad.comparison adj).asEquivalence).2 ‹_›

end TensorCat
