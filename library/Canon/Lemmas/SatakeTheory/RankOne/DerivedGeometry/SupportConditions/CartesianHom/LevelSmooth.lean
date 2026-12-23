import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre

/-!
# Fibre powers of a smooth affine map

For a left fibration `f` that is affine with base changes in a set `S` of maps closed under
composition and containing the invertible ones, the images of the tuples over nonempty finite
sets are so too, and the maps between the corepresenting vertices along injections of index sets
lie in `S`.  For a smooth point of a prestack, its levels are smooth points joined by smooth
maps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat (IsStronglyInitial IsInvertibleEdge)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

namespace Prestack

variable {k : Type u} [CommRing k]

/-- Smooth maps of algebras compose. -/
theorem isSmooth_δ_one (t : (animatedAlgebras k) _⦋2⦌)
    (h₂ : animatedAlgebras.IsSmooth ((animatedAlgebras k).δ 2 t))
    (h₀ : animatedAlgebras.IsSmooth ((animatedAlgebras k).δ 0 t)) :
    animatedAlgebras.IsSmooth ((animatedAlgebras k).δ 1 t) := by
  let a := (animatedAlgebras k).δ 1 ((animatedAlgebras k).δ 2 t)
  let b := (animatedAlgebras k).δ 0 ((animatedAlgebras k).δ 2 t)
  let c := (animatedAlgebras k).δ 0 ((animatedAlgebras k).δ 0 t)
  exact animatedAlgebras.IsSmooth.comp
    (e₀₁ := (Edge.mk ((animatedAlgebras k).δ 2 t) rfl rfl : Edge a b))
    (e₁₂ := (Edge.mk ((animatedAlgebras k).δ 0 t)
      (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t).symm rfl : Edge b c))
    (e₀₂ := (Edge.mk ((animatedAlgebras k).δ 1 t)
      (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl t).symm
      (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl t).symm : Edge a c))
    (Edge.CompStruct.mk t rfl rfl rfl) h₂ h₀

end Prestack

end SatakeTheory.RankOne.DerivedGeometry
