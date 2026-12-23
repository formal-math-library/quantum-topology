import Canon.Lemmas.LanglandsStatement.Whittaker.Shriek
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.InjectiveDimension

/-!
# Vanishing of maps between complexes of D-modules

Over a smooth affine scheme with `d` coordinates in characteristic zero, every D-module has
injective dimension at most `d + 1`. So there are no maps from a complex in degrees `≥ a` to the
shift by `i` of a complex in degrees `≤ b` as soon as `b + d + 1 < a + i`.

## Main results

* `SatakeTheory.CoarseFunctor.subsingleton_hom_differentialOperators`
-/

noncomputable section

open CategoryTheory DerivedGeometry

universe w u

namespace SatakeTheory.CoarseFunctor

variable {k B : Type u} [Field k] [CharZero k] [CommRing B] [Algebra k B] [Algebra.Smooth k B]
  {d : ℕ} (c : CoordinateSystem k B (Fin d))

include c

/-- **Vanishing over differential operators.** -/
theorem subsingleton_hom_differentialOperators
    [HasDerivedCategory.{w} (ModuleCat.{u} (differentialOperators k B))]
    (K N : DerivedCategory (ModuleCat.{u} (differentialOperators k B))) {a b i : ℤ}
    [K.IsGE a] [N.IsLE b] (h : b + d + 1 < a + i) : Subsingleton (K ⟶ N⟦i⟧) := by
  have : IsRegularRing B := (Algebra.smooth_iff_isRegularRing k B).1 inferInstance
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have := c.isNoetherianRing_differentialOperators.1
  exact subsingleton_hom_of_isGE_of_isLE (d + 1) (fun I =>
    DifferentialFrame.hasProjectiveDimensionLT c.isCoordinate_differentialFrame
      (fun _ _ => inferInstance) (fun P _ => c.height_add_ringKrullDim_quotient_mvPolynomial P) _)
    K N (a := a) (b := b) (by push_cast; omega)

end SatakeTheory.CoarseFunctor
