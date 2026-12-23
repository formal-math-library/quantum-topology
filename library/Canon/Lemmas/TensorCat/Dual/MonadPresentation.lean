/-
Extension of natural transformations from the free algebras of a monad, and cokernels of
natural transformations.
-/
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Monad.Coequalizer

/-!
# Functors on the algebras of a monad are determined on free algebras

Every algebra of a monad `T` is the coequalizer of two morphisms of free algebras (the Beck
coequalizer). A functor on the algebras that preserves coequalizers is therefore determined
by its restriction to the free algebras.

* `TensorCat.MonadAlgebra.freeMul T m`: the multiplication of the monad, as a morphism of
  free algebras.
* `TensorCat.MonadAlgebra.exists_natTrans_of_free`: a natural transformation between the
  restrictions to free algebras of two functors, the first of which preserves coequalizers,
  extends to the functors when it is compatible with the multiplication of the monad.
* `TensorCat.nonempty_isColimit_cokernel_π_app`: the cokernel of a natural transformation
  between functors into an abelian category is computed objectwise.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe v u v' u'

namespace MonadAlgebra

variable {M : Type u} [Category.{v} M] (T : Monad M) {L : Type u'} [Category.{v'} L]

/-- The structure map of an algebra of a monad, as a morphism of algebras from the free
algebra on its underlying object, is an epimorphism. -/
theorem epi_freeCoequalizer_π (X : T.Algebra) : Epi (Monad.FreeCoequalizer.π X) :=
  epi_of_isColimit_cofork (Monad.beckAlgebraCoequalizer X)

/-- The multiplication of a monad, as a morphism of free algebras. -/
def freeMul (m : M) : T.free.obj (T.obj m) ⟶ T.free.obj m where
  f := T.μ.app m
  h := T.assoc m

/-- A natural transformation between the restrictions to free algebras of two functors on
the algebras of a monad, the first of which preserves coequalizers, extends to a natural
transformation of the functors as soon as it is compatible with the multiplication of the
monad. -/
theorem exists_natTrans_of_free (G G' : T.Algebra ⥤ L)
    [PreservesColimitsOfShape WalkingParallelPair G] (φ : T.free ⋙ G ⟶ T.free ⋙ G')
    (hφ : ∀ m : M, G.map (freeMul T m) ≫ φ.app m = φ.app (T.obj m) ≫ G'.map (freeMul T m)) :
    ∃ θ : G ⟶ G', ∀ m : M, θ.app (T.free.obj m) = φ.app m := by
  have hc : ∀ X : T.Algebra, IsColimit (Cofork.ofπ (G.map (Monad.FreeCoequalizer.π X))
      (show G.map (Monad.FreeCoequalizer.topMap X) ≫ G.map (Monad.FreeCoequalizer.π X) =
        G.map (Monad.FreeCoequalizer.bottomMap X) ≫ G.map (Monad.FreeCoequalizer.π X) by
        rw [← G.map_comp, ← G.map_comp, Monad.FreeCoequalizer.condition])) := fun X =>
    isColimitCoforkMapOfIsColimit G _ (Monad.beckAlgebraCoequalizer X)
  have hepi : ∀ X : T.Algebra, Epi (G.map (Monad.FreeCoequalizer.π X)) := fun X =>
    epi_of_isColimit_cofork (hc X)
  have hbot : ∀ X : T.Algebra, Monad.FreeCoequalizer.bottomMap X = freeMul T X.A := fun X => rfl
  have hnat : ∀ {m m' : M} (f : m ⟶ m'), G.map (T.free.map f) ≫ φ.app m' =
      φ.app m ≫ G'.map (T.free.map f) := fun f => φ.naturality f
  have key : ∀ X : T.Algebra, ∃ t : G.obj X ⟶ G'.obj X,
      G.map (Monad.FreeCoequalizer.π X) ≫ t =
        φ.app X.A ≫ G'.map (Monad.FreeCoequalizer.π X) := by
    intro X
    have h : G.map (Monad.FreeCoequalizer.topMap X) ≫
        (φ.app X.A ≫ G'.map (Monad.FreeCoequalizer.π X)) =
      G.map (Monad.FreeCoequalizer.bottomMap X) ≫
        (φ.app X.A ≫ G'.map (Monad.FreeCoequalizer.π X)) := by
      rw [hbot, reassoc_of% (hφ X.A), ← hbot, ← G'.map_comp,
        ← Monad.FreeCoequalizer.condition, G'.map_comp]
      exact (reassoc_of% (hnat X.a)) _
    exact ⟨(hc X).desc (Cofork.ofπ _ h), (hc X).fac (Cofork.ofπ _ h) WalkingParallelPair.one⟩
  choose t ht using key
  have hπ : ∀ {X Y : T.Algebra} (f : X ⟶ Y),
      Monad.FreeCoequalizer.π X ≫ f = T.free.map f.f ≫ Monad.FreeCoequalizer.π Y := fun f =>
    Monad.Algebra.Hom.ext f.h.symm
  refine ⟨{ app := t, naturality := fun X Y f => ?_ }, fun m => ?_⟩
  · have := hepi X
    rw [← cancel_epi (G.map (Monad.FreeCoequalizer.π X)), ← G.map_comp_assoc, hπ,
      G.map_comp_assoc, ht, reassoc_of% (hnat f.f), ← G'.map_comp, ← hπ, G'.map_comp,
      reassoc_of% (ht X)]
  · have := hepi (T.free.obj m)
    rw [← cancel_epi (G.map (Monad.FreeCoequalizer.π (T.free.obj m))), ht]
    exact (hφ m).symm

end MonadAlgebra

section Cokernel

variable {J : Type u} [Category.{v} J] {L : Type u'} [Category.{v'} L] [Abelian L]

/-- The components of the cokernel projection of a natural transformation between functors
into an abelian category are cokernels of the components of the transformation. -/
theorem nonempty_isColimit_cokernel_π_app {H₁ H₀ : J ⥤ L} (δ : H₁ ⟶ H₀) (j : J) :
    ∃ w : δ.app j ≫ (cokernel.π δ).app j = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ ((cokernel.π δ).app j) w)) := by
  have w : δ.app j ≫ (cokernel.π δ).app j = 0 := by
    rw [← NatTrans.comp_app, cokernel.condition]
    rfl
  exact ⟨w, ⟨isColimitCoforkMapOfIsColimit' ((evaluation J L).obj j) (cokernel.condition δ)
    (cokernelIsCokernel δ)⟩⟩

end Cokernel

end TensorCat
