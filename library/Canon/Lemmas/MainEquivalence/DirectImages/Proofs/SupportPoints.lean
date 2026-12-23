import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.GeometricPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.CrystalOfPoint

/-!
# Supports of crystals and geometric points

A crystal on a scheme lives on a subset if the points over algebraically closed fields outside the
subset come from points along which its inverse image is zero.

## Main results

* `SatakeTheory.MainEquivalence.vanishesOff_of_forall_exists`: detection of supports.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry
open DerivedGeometry DerivedGeometry.Prestack LanglandsTheory LanglandsStatement
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Supports are seen at geometric points.** A crystal lives on a subset if the other points with
values in algebraically closed fields come from points along which its inverse image is zero. -/
theorem vanishesOff_of_forall_exists {T : Over (Spec (CommRingCat.of k))} {M : SchemeCrystals T}
    {S : Set T.left} (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (s : testScheme (.of k K) ⟶ T), Disjoint (Set.range s.left) S →
        ∃ (D : CommAlgCat.{u} k) (a : testScheme D ⟶ T) (e : D ⟶ .of k K),
          testHom e ≫ a = s ∧ IsZero ((schemeInverse a).obj M)) :
    vanishesOff T S M := by
  obtain ⟨F, rfl⟩ : ∃ F : (QCoh ((schemeDeRham k).obj T) : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj F : SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj T) : SSet.{u + 1})) = M :=
    SSet.Truncated.HomotopyCategory.mk_surjective M
  refine (vanishesOff_hoObj_iff F).2 fun R p hp hR hS n => ?_
  let W := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj T)
  change (dgPoints.algebra W.deRham).app _ p = algebraVertex R at hp
  let _ : Field R.1.zeroHomology := hR.1.toField
  let K := AlgebraicClosure R.1.zeroHomology
  obtain ⟨f, -⟩ := exists_map_resolvedAlgebra R (IsScalarTower.toAlgHom k R.1.zeroHomology K)
  let A := resolvedAlgebra (CommDGAlgCat.ofAlgebra k K)
  have hA : IsFieldAlgebra A := isFieldAlgebra_resolvedAlgebra K
  obtain ⟨e, he, hea⟩ := exists_edge_of_algebraEdge (S := A) f hp
  have hp' : (dgPoints.algebra W.deRham).app _ ((dgPoints W.deRham : SSet.{u + 1}).δ 0 e) =
      algebraVertex A := by
    rw [SSet.δ_naturality_apply, hea]
    exact (algebraEdge f).tgt_eq
  refine (forall_homologyVanishes_iff_of_fieldEdge F (SSet.Edge.mk e he rfl) hp hp' hR hA n).2 ?_
  obtain ⟨ε, -⟩ := exists_resolution_reducedComponents (CommAlgCat.of k K)
  obtain ⟨y, z, -, hz⟩ := exists_schemePoint_over (A := CommAlgCat.of k K) (R := A) ε hp'
  obtain ⟨x, hx⟩ := nonempty_pointRange hA hp'
  have hxS := hS (ClosedSupport.pointRange_subset
    (ClassicalPrestack.classicalHom (X := W) (SSet.Edge.mk e he rfl)) hx)
  obtain ⟨D, a, e', hs, h0⟩ := h K y (by
    rw [← hz, pointRange_classicalPointAt_dgPointsMap] at hx
    obtain ⟨v, -, rfl⟩ := hx
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨w, rfl⟩
    rwa [show w = v from Subsingleton.elim (α := PrimeSpectrum K) w v])
  have hv := forall_homologyVanishes_of_isZero_sheafPullback ((schemeDeRham k).map a) F h0
    ((dgPointsMap ((schemeDeRham k).map (testHom e'))).app _ z) n
  rw [← NatTrans.comp_app_apply, ← dgPointsMap_comp, ← Functor.map_comp, hs] at hv
  exact hz ▸ hv

end SatakeTheory.MainEquivalence

end
