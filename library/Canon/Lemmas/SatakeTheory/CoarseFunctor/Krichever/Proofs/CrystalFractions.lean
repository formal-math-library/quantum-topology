import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PushColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ProductSystems
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Sections over charts as fractions

A chart of a curve that contains a point is the locus where a function with a pole at the point and
no other pole does not vanish, with the point.  So the sections of crystals over the chart are the
sections with poles of bounded order at the point, divided by powers of this function.

## Main definitions

* `SatakeTheory.CoarseFunctor.HasFractions`: the sections over a chart are fractions.
-/

universe u

open CategoryTheory SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsSpectral.RankOne AlgebraicGeometry PowerSeries
open LanglandsTheory.CrystalPoint (openDeRham schemePrestack)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours linearColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ (schemePrestack X).deRham} (D : PoleVectors (pullbackColourMap hm x))

/-- **Sections over a chart are fractions.**  The sections with poles of order at most `m * j` at
the point, divided by the `j`-th power of a function, form a system of subsheaves of the sections
over the chart `W`; the coefficients of the fractions are those of the numerators, multiplied by
the `j`-th power of `u`. -/
def HasFractions (W : X.left.Opens) (m : ℕ) (u : k⟦X⟧ˣ) : Prop :=
  ∃ (Q : ℤ ⥤ ColoursQCoh hm (schemePrestack X).deRham)
    (e : ∀ j : ℕ, Q.obj (-j) ≅ D.obj (m * j : ℕ)) (e₀ : Q.obj 0 ≅ D.obj (0 : ℕ)),
    ShrinksOff (openDeRham W) Q ∧
    (∀ {a b : ℤ} (f : a ⟶ b), IsIso ((pullbackColourMap hm (openDeRham W)).map (Q.map f))) ∧
    ∀ j i : ℕ, D.coef (m * j : ℕ) (i - (m * j : ℕ)) ≫ (pullbackColourMap hm x).map
      ((e j).inv ≫ Q.map (homOfLE (neg_nonpos.2 (Int.natCast_nonneg j))) ≫ e₀.hom) =
        ∑ p ∈ Finset.range (i + 1),
          coeff (i - p) ((u ^ j)⁻¹ : k⟦X⟧ˣ).1 • D.coef (0 : ℕ) (p - (0 : ℕ))

end SatakeTheory.CoarseFunctor

end
