import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.Descent
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalWindow
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.GrassmannianLoops
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OpenChartValues

/-!
# Crystals that are D-modules on windows

A crystal on a prestack in groupoids is a D-module on a window when it vanishes off the level of the
window and is at the points with a root the pullback of a complex with one D-module that is
supported in the closed part.

## Main definitions

* `SatakeTheory.SchemeWindow.Reads`: the condition at one window.
* `SatakeTheory.IsModuleInWindows`: the condition for crystals on the Grassmannian with one label.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry LanglandsStatement
open LanglandsTheory.CrystalPoint (schemePrestack)
open LanglandsTheory.Kashiwara (zeroCrystals)

namespace SatakeTheory

open OpenWindow

/-- **A crystal is a D-module on a window**, in a given degree: it vanishes off the level, and at
the points with a root it is the pullback of a complex with one D-module, supported in the closed
part. -/
structure SchemeWindow.Reads {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k}
    {β : P.baseCenter} (V : SchemeWindow P β) [HasDerivedCategory.{w} (DModule V.scheme.obj)]
    (E : DerivedCategory (DModule V.scheme.obj) ⥤ HoCrystals (schemePrestack V.scheme.obj)) (n : ℤ)
    (J : HoCrystals P) : Prop where
  mem_zeroCrystals : J.as.as ∈ zeroCrystals P V.off
  exists_iso : ∃ M, dModulesOff V.scheme V.compl M ∧ Nonempty ((hoPullback V.toPoints).obj J ≅
    (hoPullback V.toScheme).obj (E.obj ((DerivedCategory.singleFunctor _ n).obj M)))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (P : BorelTorus k H Λ) {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ)
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  (E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    DerivedCategory (DModule Y.obj) ⥤ HoCrystals (schemePrestack Y.obj))

/-- A crystal on the Grassmannian with one label is, over opens with coordinates, a D-module in the
degree below the dimension. -/
def IsModuleInWindows (J : HoCrystals (grassmannianGerbe k H X 0)) : Prop :=
  ∀ ⦃V : X.left.Opens⦄ ⦃s : Γ(X.left, V)⦄ (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s),
    ∃ N, (openSchemeWindow hV hs hH 𝒜 F P hρ N).Reads (E _) (openDim ρ N - 1)
      ((hoPullback (chartedOpenι hH 𝒜 F V)).obj J)

end SatakeTheory

end
