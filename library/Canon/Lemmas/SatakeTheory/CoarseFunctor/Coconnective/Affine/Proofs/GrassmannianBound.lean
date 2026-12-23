import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.Fibre
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusBounds

/-!
# Bounds of the values of a Satake functor on the affine Grassmannian

The values of a Satake functor at representations are bounded at the smooth charts of the affine
Grassmannian at each point of the curve, by one bound for all representations.

## Main results

* `SatakeTheory.CoarseFunctor.hasChartBound_fibreRestriction`: the bound for perverse objects.
* `SatakeTheory.CoarseFunctor.hasChartBound_of_isSatakeMap`: the bound for representations.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom]

/-- **Objects perverse on the Grassmannian of the curve** are bounded on that at a point. -/
theorem hasChartBound_fibreRestriction [IsAlgClosed k] {M : (localHeckeSheaves k H X) _⦋0⦌}
    {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
    (h : IsShiftedPerverse (n := 0) M hM) (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    HasChartBound (grassmannianGerbeAt x) 1 (fibreRestriction M hM x) := by
  obtain ⟨N, hN, hp⟩ := h
  have h₁ : HasChartBound (grassmannianGerbe k H X 0) 1 (grassmannianRestriction M hM) :=
    fun d z hz n hn => by
      have h₀ := (mem_perverseCoconnective_iff_hasChartBound _ _).1 hp.2 d z hz (n - 1) (by lia)
      simpa [perverseShift] using (valueVanishes_iff_of_isShift _ _ hN z (n - 1)).1 h₀
  exact h₁.pullback (grassmannianGerbeAt.inclusion x) fun b b' _ ⟨e⟩ =>
    ⟨(RootedGrassmannianPoint.IsAt (H := H) x).fullyFaithfulι.preimageIso e⟩

/-- **All representations of one factor** go to sheaves with one bound on the Grassmannian at a
point. -/
theorem hasChartBound_of_isSatakeMap [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ} {Hd : Type u}
    [CommRing Hd] [HopfAlgebra k Hd] {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
    {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P Pd η S) {V : PowerRepresentation k Hd 1}
    {F : (representationFamily X BG) _⦋0⦌} (hF : IsGivenByRepresentation X η 0 V F)
    (hM : ((S ≫ (automorphicFamily k H X).ι).app _ F).1 =
      ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    HasChartBound (grassmannianGerbeAt x) 1
      (fibreRestriction ((S ≫ (automorphicFamily k H X).ι).app _ F) hM x) :=
  hasChartBound_fibreRestriction (hS.2.2.1 0 V F hF hM) x

end SatakeTheory.CoarseFunctor

end
