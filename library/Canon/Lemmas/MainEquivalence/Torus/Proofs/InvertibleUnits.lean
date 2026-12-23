import Canon.Lemmas.MainEquivalence.Groups.NoRoots
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.InvertibleUnits
import Canon.Lemmas.MainEquivalence.Torus.Proofs.Equivalence

/-!
# The left adjoints of Langlands functors of a torus

A group without roots is a torus.  Its Langlands functors are equivalences, so their left adjoints
are fully faithful.

## Main results

* `SatakeTheory.MainEquivalence.hasInvertibleUnits_of_simpleRoots_eq_empty`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra

namespace SatakeTheory.MainEquivalence

/-- **The left adjoint of each Langlands functor is fully faithful**, for a group without roots. -/
theorem hasInvertibleUnits_of_simpleRoots_eq_empty {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {H Hd Λ : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
    [ConnectedSpace (PrimeSpectrum Hd)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hG : IsReductive k H)
    (hGd : IsReductive k Hd) (hdual : P.IsDual Pd) (h : P.simpleRoots = ∅) :
    HasInvertibleUnits X P Pd := by
  rintro θ BG η L S coeff c hθ hθω hη hL hS ⟨F, χ, e, d, V, _, i, hF, hχ, he, hd, hcoeff⟩ - hc l adj
  have := StableHomotopy.isEquivalence_map (hC := LanglandsStatement.isStableCategory_halfTwisted L)
    (hD := DerivedGeometry.Prestack.isStableCategory_qcoh _) <|
    isEquivalence_of_hasLanglandsLaws hθ hθω hG hGd hdual
      (_root_.MainEquivalence.injective_torus_of_simpleRoots_eq_empty hG P h) hη hL hF hχ he hd V i
      hcoeff hS hc
  have := adj.isEquivalence_left_of_isEquivalence_right
  infer_instance

end SatakeTheory.MainEquivalence
