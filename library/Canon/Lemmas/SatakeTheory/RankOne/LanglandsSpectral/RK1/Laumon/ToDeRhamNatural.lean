import Canon.DerivedGeometry.NegatedSheaves
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyComp
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyInvertible
import Canon.Lemmas.DerivedGeometry.ToDeRhamNatural
import Canon.Lemmas.InfinityCat.ConstantCechNerve
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.Monadicity.FinalObjects
import Canon.Lemmas.InfinityCat.PresentableAlgebras.OverObjects

/-!
# The map to the de Rham prestack commutes with self-maps

The map of a prestack to its de Rham prestack is given by lifts along a homotopy, and such lifts
are unique up to homotopy, so it commutes up to homotopy with every self-map of the prestack; the
two composites have naturally equivalent pullbacks of sheaves.

## Main results

* `LanglandsSpectral.RankOne.areNaturallyEquivalent_underlyingPullback_toDeRham`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

omit [Algebra ℚ k] in
/-- A lift along the reduction homotopy commutes with a self-map up to a homotopy over the
algebras. -/
theorem exists_homotopy_toDeRham {q : Y ⟶ deRham Y} (hq : IsToDeRham q) (f : Y ⟶ Y) :
    ∃ h : Y.points ⊗ Δ[1] ⟶ (deRham Y).points, h ≫ (deRham Y).proj = fst _ _ ≫ Y.proj ∧
      ι₀ ≫ h = Hom.points (f ≫ q) ∧ ι₁ ≫ h = Hom.points (q ≫ deRhamMap f) := by
  obtain ⟨θ, hθ, H, hH, H₀, H₁⟩ := hq
  exact exists_homotopy_comp_toDeRham f hθ.2.1 hH H₀ H₁ hH H₀ H₁

/-- **The map to the de Rham prestack commutes with self-maps**, on pullbacks of sheaves. -/
theorem areNaturallyEquivalent_underlyingPullback_toDeRham {q : Y ⟶ deRham Y}
    (hq : IsToDeRham q) (f : Y ⟶ Y) :
    AreNaturallyEquivalent (underlyingPullback (f ≫ q))
      (underlyingPullback (q ≫ deRhamMap f)) :=
  have := quasicategory_dgAlgebra k
  let ⟨h, hh, h₀, h₁⟩ := exists_homotopy_toDeRham hq f
  ⟨pullbackHomotopy h hh, lift_const_pullbackHomotopy _ h hh _ h₀,
    lift_const_pullbackHomotopy _ h hh _ h₁,
    isInvertibleTransformation_pullbackHomotopy (isCoCartesianFamily_moduleFamilyProj k) h hh⟩

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
