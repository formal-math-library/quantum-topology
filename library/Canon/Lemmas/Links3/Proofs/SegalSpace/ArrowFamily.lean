/-
Families of maps of simplicial spaces and diagrams on Segal's category.
-/
import Canon.HigherCat.HoArrow
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Sub
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.UniverseDuals
import Canon.Published2.SegalSpace.MappingSpaceFunctor

/-!
# Families of maps of simplicial spaces and diagrams on Segal's category

In one universe a natural family of functions between the simplices of two simplicial spaces is a
map of simplicial spaces, and the family that it induces on a space of arrows is the induced map of
the official definition. The diagrams of n-uple simplicial spaces of the proofs are the functors out
of Segal's category.

## Main results

* `Published3.Links.ArrowFamily.mapFamily_app`: the maps of spaces of arrows agree.
* `Published3.Links.ArrowFamily.diagram_eq`: the diagrams are the functors on Segal's category.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HigherCat
open BraidedDualizability.BrTensModel.Small BraidedDualizability.FFTEngine Published2.SegalSpace

namespace Published3.Links.ArrowFamily

/-- The diagrams of n-uple simplicial spaces are the functors out of Segal's category `Γ`. -/
theorem diagram_eq (n : ℕ) :
    BraidedDualizability.FFTEngine.Diagram.{u} n =
      (HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :=
  rfl

/-- In one universe the families of functions on simplices are the maps of simplicial sets. -/
def homEquiv (K L : SSet.{u}) : UHom K L ≃ (K ⟶ L) where
  toFun S :=
    { app := fun m => ↾S.app m
      naturality := fun _ _ g => by ext x; exact S.naturality g x }
  invFun f := ⟨fun m => f.app m, fun g x => NatTrans.naturality_apply f g x⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- In one universe the natural families of maps of simplicial sets are the maps of simplicial
spaces. -/
def transEquiv (X Y : SimplicialObject SSet.{u}) : UTrans X Y ≃ (X ⟶ Y) where
  toFun T :=
    { app := fun j => homEquiv _ _ (T.app j)
      naturality := fun _ _ φ => by ext m x; exact T.natural φ m x }
  invFun φ := ⟨fun j => (homEquiv _ _).symm (φ.app j), fun g m x =>
    ConcreteCategory.congr_hom (congr_app (φ.naturality g) m) x⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- On path spaces the family of a map of simplicial sets is the map of paths. -/
theorem paths_app {K L : SSet.{u}} (S : UHom K L) (m : SimplexCategoryᵒᵖ)
    (p : (pathSpace K).obj m) :
    S.paths.app m p = ((ihom Δ[1]).map (homEquiv K L S)).app m p := by
  obtain ⟨m⟩ := m
  obtain ⟨R, rfl⟩ := SSet.yonedaEquiv.surjective p
  rw [UHom.paths_app_yonedaEquiv, ← SSet.yonedaEquiv_comp]
  exact congrArg SSet.yonedaEquiv ((curry_natural_right (uncurry R) (homEquiv K L S)).trans
    (congrArg (· ≫ _) (curry_uncurry R)))

/-- **The maps of spaces of arrows.**  The family on the arrows from `x` to `y` that a map of
simplicial spaces induces is the map of the official functor `mappingSpace`. -/
theorem mapFamily_app {X Y : SimplicialObject SSet.{u}} (T : UTrans X Y) (x y : (X _⦋0⦌) _⦋0⦌)
    (m : SimplexCategoryᵒᵖ) (p : (mapSpace X x y).obj m) :
    (BraidedDualizability.FFTEngine.mapFamily T rfl rfl).app m p =
      (mappingSpace.map (CategoryOfElements.homMk (objectPairs.elementsMk X (x, y))
        (objectPairs.elementsMk Y (objectPairs.map (transEquiv X Y T) (x, y)))
          (transEquiv X Y T) rfl)).app m p := by
  change _ = (mapSpace.map (transEquiv X Y T) x y).app m p
  have h₁ : mapSpace.map (transEquiv X Y T) x y ≫ hoPullback.fst _ _ =
      hoPullback.fst _ _ ≫ (transEquiv X Y T).app (op ⦋1⦌) :=
    hoPullback.map_fst _ _ _ _ _
  have h₂ : mapSpace.map (transEquiv X Y T) x y ≫ hoPullback.snd _ _ =
      hoPullback.snd _ _ ≫ 𝟙 Δ[0] :=
    hoPullback.map_snd _ _ _ _ _
  have h₃ : mapSpace.map (transEquiv X Y T) x y ≫ hoPullback.path _ _ =
      hoPullback.path _ _ ≫ (ihom Δ[1]).map
        ((transEquiv X Y T).app (op ⦋0⦌) ⊗ₘ (transEquiv X Y T).app (op ⦋0⦌)) :=
    hoPullback.map_path _ _ _ _ _
  refine HigherCat.Bridge.hoPullback_simplex_ext _ _ ?_ ?_ ?_
  · exact (UHom.commutes_fst _ _ m p).symm.trans
      (ConcreteCategory.congr_hom (congr_app h₁ m) p).symm
  · exact (UHom.commutes_snd _ _ m p).symm.trans
      (ConcreteCategory.congr_hom (congr_app h₂ m) p).symm
  · exact (UHom.commutes_path _ _ m p).symm.trans ((paths_app _ m _).trans
      (ConcreteCategory.congr_hom (congr_app h₃ m) p).symm)

end Published3.Links.ArrowFamily
