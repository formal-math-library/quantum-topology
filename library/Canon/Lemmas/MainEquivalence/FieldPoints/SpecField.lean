import Canon.Lemmas.DerivedGeometry.ClassicalInitial
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Localisation
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.PointRing
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# Points over fields

A map out of the algebra of a dg point of a prestack is a map of an affine prestack to it.  The
spectrum of a semifree dg algebra that is a field up to homology has an initial point over the
field.

## Main results

* `SatakeTheory.MainEquivalence.exists_specMap_edge`: maps of algebras as maps of prestacks.
* `SatakeTheory.MainEquivalence.exists_fieldPoint`: the point over the field.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- **Maps out of the algebra of a dg point are maps of prestacks**, with an edge of dg points. -/
theorem exists_specMap_edge {Y : Prestack k} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) (φ : R.1 ⟶ S.1) :
    ∃ v : Spec ((toAnimated k).app _ (algebraVertex S)) ⟶ Y,
      ∃ η : SSet.Edge y ((dgPointsMap v).app _ (Spec.dgIdentityPoint (algebraVertex S))),
        (dgPoints.algebra _).app _ η.edge = (algebraEdge φ).edge := by
  have := animatedAlgebras.quasicategory k
  let T := (toAnimated k).app _ (algebraVertex S)
  have hl : SSet.leftFibrations (dgPoints.algebra Y) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  obtain ⟨e, he₁, he⟩ := hl.exists_lift_edge y (algebraEdge φ).edge
    ((algebraEdge φ).src_eq.trans hy.symm)
  obtain ⟨⟨⟨p, S'⟩, hp⟩, hy'⟩ : ∃ y, (dgPoints Y : SSet.{u + 1}).δ 0 e = y := ⟨_, rfl⟩
  obtain rfl : algebraVertex S = S' :=
    (algebraEdge φ).tgt_eq.symm.trans ((congrArg ((DGAlgebra k).δ 0) he.symm).trans
      ((δ_naturality_apply (dgPoints.algebra Y) 0 e).symm.trans
        (congrArg ((dgPoints.algebra Y).app _) hy')))
  obtain ⟨f, hf, hfp⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Y.2 (Spec T).proj
    (InfinityCat.HomInitial.isStronglyInitial_identity _) p
    (hp.trans (Spec.proj_identityPoint _).symm)
  exact ⟨ObjectProperty.homMk (Over.homMk f hf),
    SSet.Edge.mk e he₁ (hy'.trans (Subtype.ext (Prod.ext hfp.symm rfl))), he⟩

variable [Algebra ℚ k]

/-- **The spectrum of a semifree model of a field is a point over the field.** -/
theorem exists_fieldPoint {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hS : ∀ i : ℤ, i ≠ 0 → (DGModule.self S.1.obj).HomologyVanishes i)
    (hK : IsField S.1.zeroHomology) :
    ∃ (K : CommAlgCat.{u} k) (z : (Spec ((toAnimated k).app _ (algebraVertex S))).points _⦋0⦌),
      IsField K ∧ IsStronglyInitial z ∧
        (Spec ((toAnimated k).app _ (algebraVertex S))).proj.app _ z =
          (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ K) := by
  have := animatedAlgebras.quasicategory k
  let A := (toAnimated k).app _ (algebraVertex S)
  have hA : animatedAlgebras.IsTruncated 0 A := fun n hn =>
    subsingleton_homotopyGroup_toAnimated (algebraVertex S) 0 n (hS n (by omega))
  obtain ⟨K, e, he⟩ := exists_edge_ofAlgebraFunctor_of_isTruncated hA
  obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct he
  obtain ⟨ε, hε, hεe⟩ := (Spec A).2.exists_edge_to_of_invertible (Spec.identityPoint A) e.edge
    (e.tgt_eq.trans (Spec.proj_identityPoint A).symm) ⟨I.ofEq rfl⟩
  have := isIso_edgeMap (animatedAlgebras.piZero k) he
  refine ⟨K, (Spec A).points.δ 1 ε, ?_, ?_, ?_⟩
  · exact ((CommAlgCat.algEquivOfIso ((discreteRingIso K).symm ≪≫ asIso
      (edgeMap (animatedAlgebras.piZero k) e))).trans (zeroHomologyPointRing S).symm).isField hK
  · have hp := (Spec A).2.innerFibration
    have : Quasicategory (Spec A).points := quasicategory_of_innerFibration (Spec A).proj
    obtain ⟨J⟩ := (Spec A).2.isInvertibleEdge_of_map (e := ε) (hεe ▸ ⟨I.ofEq rfl⟩)
    have hz : IsStronglyInitial ((Spec A).points.δ 0 ε) :=
      hε ▸ HomInitial.isStronglyInitial_identity A
    exact hz.of_invStruct (Edge.InvStruct.invStructInv J)
  · exact (δ_naturality_apply (Spec A).proj 1 ε).trans ((congrArg _ hεe).trans e.src_eq)

end SatakeTheory.MainEquivalence
