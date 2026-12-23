/-
The “from” cohomology is the “to” homology for the opposite orientation, with signs.
-/
import Canon.Lemmas.FloerApplications.Sutured.EndomorphismCoefficients
import Canon.Lemmas.MonopoleFloer.BlownUp.GenericSection
import Canon.Lemmas.MonopoleFloer.BlownUp.Orientations
import Canon.Lemmas.MonopoleFloer.Complexes
import Canon.Lemmas.MonopoleFloer.Levels.CheckHomology
import Canon.Lemmas.MonopoleFloer.ModTwo.Matrix
import Canon.Lemmas.MonopoleFloer.Opposite.IntegralHomology
import Canon.Lemmas.MonopoleFloer.Unique

/-!
# Integral duality

The “from” cohomology of a closed oriented three-manifold is, as a group, the “to” homology for the
opposite orientation and the conjugate spin-c structure.  So it does not depend on the data.  This
holds with coefficients in every commutative ring, as the integral complexes determine the others.

## Main results

* `MonopoleFloer.exists_isCheckHomology_of_isHatCohomology`: **duality**.
* `MonopoleFloer.nonempty_linearEquiv_of_isHatCohomology`: the “from” cohomology is unique.
-/

open Manifold MonopoleFloer Set
open FurtherProofs.MonopoleKnot (SliceDatum)
open scoped ContDiff Manifold Polynomial

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- The data of the opposite orientation. -/
theorem IsOver.opposite {D : SliceDatum} [TopologicalSpace.MetrizableSpace D.Slice]
    {o : Manifold.Orientation (𝓡 3) D.Slice} {s : Manifold.VectorFieldClass (𝓡 3) D.Slice}
    (h : D.IsOver o s (.refl (𝓡 3) D.Slice ∞)) :
    D.opposite.IsOver (-o) (SmoothEulerStructure.conj s) (.refl (𝓡 3) D.Slice ∞) := by
  obtain ⟨ho, hu, hs⟩ := isOver_refl_iff.1 h
  exact isOver_refl_iff.2 ⟨fun y => D.areOpposite.orientation D.isLocalFrameOn
    D.opposite.isLocalFrameOn (ho y), hu.neg, hs ▸ (SmoothEulerStructure.conj_mk_eq_mk_neg hu).symm⟩

end FurtherProofs.MonopoleKnot.SliceDatum

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {R : Type*} [CommRing R]

/-- The “from” cohomology is the homology of an integral matrix with coefficients in `R`.  With
integral coefficients this matrix has the “to” homology for the opposite orientation. -/
private theorem exists_matrix [TopologicalSpace.MetrizableSpace Y] {W : ModuleCat.{0} R}
    (hW : IsHatCohomology o s W) :
    ∃ (G : Type) (k : G → G → ℤ) (V : ModuleCat.{0} ℤ[X]), (∀ x, {y | k x y ≠ 0}.Finite) ∧
      (∀ v, matrixEndomorphism k (matrixEndomorphism k v) = 0) ∧
      IsCheckHomology (-o) (SmoothEulerStructure.conj s) V ∧ Nonempty (V ≃+ matrixHomology k) ∧
      Nonempty (matrixHomology (fun x y => (k x y : R)) ≃ₗ[R] W) := by
  borelize Y
  obtain ⟨-, e, he, u, q, ⟨ho, ⟨hu, hs⟩, hus, hq, ha⟩, d, ⟨φ⟩⟩ := hW
  let D : SliceDatum := ⟨Y, e, he, u, hus, hu.2.1, q, hq, univ, fun _ _ _ _ => trivial⟩
  obtain ⟨ho', hu'⟩ := SliceDatum.isOver_refl_iff.1
    (hs ▸ D.isOver_refl ho hu : D.IsOver o s (.refl (𝓡 3) Y ∞)).opposite
  have ha' := D.areOpposite.isAdmissiblePerturbation D.isLocalFrameOn D.opposite.isLocalFrameOn ha
  have h : IsFloerDatum (-o) (SmoothEulerStructure.conj s) D.opposite.isLocalFrameOn
      D.opposite.field D.opposite.perturbation :=
    ⟨ho', hu', D.opposite.contMDiff_field, D.opposite.isTame, ha'⟩
  obtain ⟨d'⟩ := nonempty_orientationData D.opposite.contMDiff_field D.opposite.field_ne_zero
    D.opposite.isTame ha'.1
  obtain ⟨σ, hσ⟩ := exists_isGenericSection D.opposite.contMDiff_field D.opposite.field_ne_zero
    D.opposite.isTame ha' (Classical.arbitrary Y)
  obtain ⟨g⟩ := SliceDatum.nonempty_hatHomology_equiv (D := D) ha d d' R
  obtain ⟨h1, h2, h3⟩ := isComplex_checkMatrix h d'
  obtain ⟨g'⟩ := HeegaardFloer.PolynomialHomology.nonempty_addEquiv
    (commute_checkMapMatrix h d' ⟨σ, hσ⟩).2.2
  refine ⟨_, _, _, h1, h3, ⟨inferInstance, _, D.opposite.isLocalFrameOn, _, _, h, d', _, ⟨σ, hσ⟩,
    ⟨LinearEquiv.refl _ _⟩⟩, ⟨g'.symm⟩, ?_⟩
  have h4 : (fun x y => ((checkMatrix (irreducibleClasses D.opposite.isLocalFrameOn
      D.opposite.field D.opposite.perturbation) (stableClasses _ _ _) (unstableClasses _ _ _)
      (integralRigid d') (integralRigidReducible d') x y : ℤ) : R)) =
        checkMatrix _ _ (unstableClasses _ _ _)
        (fun a b => (integralRigid d' a b : R)) (fun a b => (integralRigidReducible d' a b : R)) :=
    funext₂ fun x y => map_checkMatrix (Int.castRingHom R) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) x y ((h2 x y).subset fun c hc => hc.2)
  rw [h4]
  exact ⟨g.symm.trans φ⟩

/-- **Duality**: the “from” cohomology is, as a group, the “to” homology for the opposite
orientation and the conjugate class. -/
theorem exists_isCheckHomology_of_isHatCohomology [TopologicalSpace.MetrizableSpace Y]
    {W : ModuleCat.{0} ℤ} (hW : IsHatCohomology o s W) : ∃ V : ModuleCat.{0} ℤ[X],
      IsCheckHomology (-o) (SmoothEulerStructure.conj s) V ∧ Nonempty (V ≃+ W) := by
  obtain ⟨G, k, V, -, -, hV, ⟨f⟩, ⟨φ⟩⟩ := exists_matrix hW
  exact ⟨V, hV, ⟨f.trans φ.toAddEquiv⟩⟩

/-- **The “from” cohomology** does not depend on the data. -/
theorem nonempty_linearEquiv_of_isHatCohomology {W W' : ModuleCat.{0} R}
    (hW : IsHatCohomology o s W) (hW' : IsHatCohomology o s W') : Nonempty (W ≃ₗ[R] W') := by
  have := Manifold.metrizableSpace (𝓡 3) Y
  obtain ⟨G, k, V, hk, hd, hV, ⟨f⟩, ⟨φ⟩⟩ := exists_matrix hW
  obtain ⟨G', k', V', hk', hd', hV', ⟨f'⟩, ⟨φ'⟩⟩ := exists_matrix hW'
  obtain ⟨g⟩ := nonempty_linearEquiv_of_isCheckHomology hV hV'
  obtain ⟨m⟩ := FarFloer.nonempty_linearEquiv_of_integral R hd hd'
    (mapRange_matrixEndomorphism hk) (mapRange_matrixEndomorphism hk')
    (f.symm.trans (g.toAddEquiv.trans f'))
  exact ⟨φ.symm.trans (LinearEquiv.trans m φ')⟩

end MonopoleFloer
