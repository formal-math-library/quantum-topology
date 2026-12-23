import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartCoefficients
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.AffineFamily
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.AffineSheaves
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.SpectrumFunctions

/-!
# Base change of affine families along maps of algebras

An affine family over an algebra `R` has a base change to every algebra over `R`.

## Main results

* `SatakeTheory.MainEquivalence.AffineFamily.exists_isBaseChange_algebraMap`
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat DerivedGeometry.Prestack
  SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence.AffineFamily

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {R : Type u} [CommRing R]
  [Algebra k R]

/-- **Base change of families** along a given map of algebras. -/
theorem exists_isBaseChange_algebraMap (F : AffineFamily Y R) (R' : Type u) [CommRing R']
    [Algebra k R'] [Algebra R R'] [IsScalarTower k R R'] :
    ∃ F' : AffineFamily Y R', F.IsBaseChange F' := by
  obtain ⟨w, hw, h⟩ := exists_isOverResolution F.isStronglyInitial_point F.proj_point
  obtain ⟨r, hr⟩ := exists_functionAt_eq hw h
  let m : CommAlgCat.of k R ⟶ CommAlgCat.of k R' := CommAlgCat.ofHom
    ((IsScalarTower.toAlgHom k R R').comp (r.trans F.functions.symm).toAlgHom)
  let E := (nerve.edgeMk m).map (resolvedPoints k)
  obtain ⟨e, he, hm⟩ := (leftFibrations_dgPointsAlgebra F.base).exists_lift_edge w E.edge
    (E.src_eq.trans h.symm)
  let B := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ (.of k R'))
  have hx : IsStronglyInitial (Prestack.Spec.identityPoint B) :=
    HomInitial.isStronglyInitial_identity _
  have hB := Prestack.Spec.proj_identityPoint B
  obtain ⟨w', hw', h'⟩ := exists_isOverResolution hx hB
  obtain ⟨r', hr'⟩ := exists_functionAt_eq hw' h'
  obtain ⟨g, hg⟩ := Tori.exists_dgPointsMap_eq hw' (b := (dgPoints F.base : SSet.{u + 1}).δ 0 e)
    ((SSet.δ_naturality_apply _ _ _).trans ((congrArg _ hm).trans (E.tgt_eq.trans h'.symm)))
  have := (factorsFiniteSums_unitObject hx hB).1
  have := isLeftAdjoint_hoPull F.isStronglyInitial_point F.proj_point g
  refine ⟨⟨_, _, hx, hB, g ≫ F.map, _, (F.adj.comp
    (Adjunction.ofIsLeftAdjoint (hoPull g))).ofNatIsoLeft (hoPullComp rfl), r'⟩, g,
      ⟨hoPullComp rfl⟩, fun a => ?_⟩
  have ha : pullFunction g (F.functions a) = r' (algebraMap R R' a) := by
    refine (bijective_functionAt hw' h').1 ((functionAt_pullFunction h h' (.mk e he hg.symm) hm
      (F.functions a)).trans ((congrArg (algebraMap R R') ?_).trans (hr' _).symm))
    obtain ⟨b, hb⟩ := r.surjective (F.functions a)
    exact (AlgEquiv.symm_apply_eq _).2 ((congrArg r ((congrArg _ hb.symm).trans (hr b))).trans hb)
  refine HEq.trans ?_ (heq_of_eq ha)
  exact ((CategoryTheory.comp_eqToHom_heq _ _).trans (eqToHom_comp_heq _ _)).symm

end SatakeTheory.MainEquivalence.AffineFamily
