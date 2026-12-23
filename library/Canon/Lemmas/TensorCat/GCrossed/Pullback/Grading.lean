/-
The grading of a monoidal preadditive category pulled back along a monoidal equivalence.
-/
import Canon.Lemmas.TensorCat.Grading
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Pulling a grading back along a monoidal equivalence

Let `e : C₀ ≌ D` be an equivalence of monoidal preadditive categories whose functor is monoidal
and additive.  A grading of `D` by a group `G` pulls back to the grading of `C₀` in which an
object is homogeneous of degree `g` when its image under `e.functor` is
(`TensorCat.Grading.pullback`).  The decomposition of an object `X` of `C₀` into homogeneous
objects is the image under `e.inverse` of a decomposition of `e.functor.obj X`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w' v₀ u₀ v u

namespace TensorCat

variable {G : Type w'} [Group G]
  {C₀ : Type u₀} [Category.{v₀} C₀] [Preadditive C₀] [MonoidalCategory C₀]
  {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D]

/-- The grading of `C₀` pulled back along an additive monoidal equivalence `e : C₀ ≌ D`: an
object has degree `g` when its image has. -/
def Grading.pullback (e : C₀ ≌ D) [e.functor.Monoidal] [e.functor.Additive]
    (γ : Grading G D) : Grading G C₀ :=
  haveI := γ.monoidalPreadditive
  haveI : MonoidalPreadditive C₀ := monoidalPreadditive_of_faithful e.functor
  Grading.ofTensorAdditive
    (component := fun g X => γ.component g (e.functor.obj X))
    (tensor_mem := fun hX hY =>
      γ.of_iso (Functor.Monoidal.μIso e.functor _ _) (γ.tensor_mem hX hY))
    (eq_zero_of_ne := fun hgh _ _ hX hY f => e.functor.map_injective <| by
      rw [γ.eq_zero_of_ne hgh hX hY (e.functor.map f), Functor.map_zero])
    (exists_decomposition := fun X => by
      have := e.inverse_additive
      obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨i⟩⟩ := γ.exists_decomposition (e.functor.obj X)
      exact ⟨n, g, e.inverse.obj ∘ Y, e.inverse.mapBicone b,
        fun j => γ.of_iso (e.counitIso.app (Y j)).symm (hY j),
        ⟨isBilimitOfPreserves e.inverse hb⟩, ⟨e.unitIso.app X ≪≫ e.inverse.mapIso i⟩⟩)
    (biproduct_mem := fun g _ _ b hb hY =>
      γ.biproduct_mem g (e.functor.mapBicone b) (isBilimitOfPreserves e.functor hb) hY)

end TensorCat
