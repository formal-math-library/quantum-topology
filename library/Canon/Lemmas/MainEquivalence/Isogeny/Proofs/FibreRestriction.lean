import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RootBaseChange
import Canon.Lemmas.MainEquivalence.Isogeny.AutomorphicPullback
import Canon.Lemmas.MainEquivalence.Isogeny.GrassmannianMap

/-!
# Restriction to the affine Grassmannian along an isogeny

If a crystal on the Beilinson–Drinfeld Grassmannian of one point is the pullback of one along a map
of groups, so are the restrictions to the affine Grassmannians at a point of the curve.

## Main results

* `MainEquivalence.fibreRestriction_eq_pullback`: the restrictions at a point of the curve.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsTheory HopfAlgebra
open DerivedGeometry.ClassicalPrestack (dmodPullback)

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)] {φ : H₂ →ₐc[k] H₁}
  {hφ : DetTransfer.{u, u + 1} φ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {hH₂ : IsReductive k H₂} {M : (localHeckeSheaves k H₁ X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
  {N : (localHeckeSheaves k H₂ X) _⦋0⦌}
  {hN : N.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}

/-- **Restrictions to the affine Grassmannian at a point of the curve**, along a map of groups. -/
theorem fibreRestriction_eq_pullback (x : testScheme (CommAlgCat.of k k) ⟶ X)
    (h : grassmannianRestriction M hM =
      (dmodPullback (grassmannianMap hφ 0 hH₂)).app _ (grassmannianRestriction N hN)) :
    fibreRestriction M hM x =
      (dmodPullback (grassmannianFibreMap hφ hH₂ x)).app _ (fibreRestriction N hN x) := by
  have e : dmodPullback (grassmannianMap (X := X) hφ 0 hH₂) ≫
      dmodPullback (grassmannianGerbeAt.inclusion x) =
        dmodPullback (grassmannianGerbeAt.inclusion x) ≫
          dmodPullback (grassmannianFibreMap hφ hH₂ x) :=
    (dmodPullback_comp_eq (grassmannianGerbeAt.inclusion x) (grassmannianMap hφ 0 hH₂)).symm.trans
      (dmodPullback_comp_eq (grassmannianFibreMap hφ hH₂ x) (grassmannianGerbeAt.inclusion x))
  unfold fibreRestriction
  rw [h]
  exact (simplex_app_app e _).trans (simplex_app_app rfl _).symm

end MainEquivalence
