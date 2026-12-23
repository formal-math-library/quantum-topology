/-
Half the first Chern class has finite fibres, and at most one point in each without torsion.
-/
import Canon.Lemmas.SeibergWitten.HalfClassFibre.Proofs.Model
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.ClassExists
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedModel

/-!
# The fibres of half the first Chern class

On a closed connected oriented three-manifold finitely many spin-c structures have a given half
Chern class, and at most one if the first homology has no torsion: this is read on a diffeomorphic
manifold over three-space.  (That a structure has at most one class is
`SeibergWitten.IsHalfChernClass.eq`.)

## Main results

* `SeibergWitten.finite_setOf_isHalfChernClass`: finitely many structures of one class.
* `SeibergWitten.subsingleton_setOf_isHalfChernClass`: at most one without torsion.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Manifold Module AlgebraicTopology SingularHomology

noncomputable section

namespace SeibergWitten

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [BoundarylessManifold (𝓡∂ 3) M]

/-- Finitely many structures of one class, and at most one if first homology has no torsion. -/
private theorem finite_and_subsingleton_setOf_isHalfChernClass [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M)
    (c : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) :
    {S | IsHalfChernClass o S c}.Finite ∧
      ((∀ g : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M), IsOfFinAddOrder g → g = 0) →
        {S | IsHalfChernClass o S c}.Subsingleton) := by
  obtain ⟨P, Φ, -, hcpt, hconn, hΦ⟩ := TorsionSide.TorusManifold.exists_closedModel o
  obtain ⟨Ψ, hΨ⟩ := SmoothEulerStructure.exists_pullbackEquiv Φ
  have hpull : ∀ (g : integralH1 P.carrier) {e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x}
      {he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {v : (x : M) → TangentSpace (𝓡∂ 3) x},
      IsTuraevClass o he v (singularHomologyCongr ℤ Φ.toHomeomorph 1 g) →
      ∃ (e' : Fin 3 → P.Field) (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
        (v' : P.Field), (∀ x, v' x = mfderiv (𝓡∂ 3) (𝓡 3) Φ.symm (Φ x) (v (Φ x))) ∧
          IsTuraevClass P.orientation he' v' g := by
    intro g e he v h
    obtain ⟨e', he', v', -, hΦe, hv, hv', -⟩ := exists_pullback_of_diffeomorph he Φ v 0
    exact ⟨e', he', v', hv', (isTuraevClass_iff_of_diffeomorph (he := he) hΦ hΦe hv g).2 h⟩
  have hsurj : ∀ g : integralH1 P.carrier,
      ∃ (e' : Fin 3 → P.Field) (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
        (v' : P.Field), IsTuraevClass P.orientation he' v' g := by
    intro g
    obtain ⟨e, he, v, hv⟩ := exists_isTuraevClass o (singularHomologyCongr ℤ Φ.toHomeomorph 1 g)
    obtain ⟨e', he', v', -, h⟩ := hpull g hv
    exact ⟨e', he', v', h⟩
  let σ := singularHomologyCongr ℤ Φ.toHomeomorph 1
  have hfin := finite_setOf_isTuraevClass P.orientation hsurj
    (σ.toAddEquiv.modTorsionCongr.symm c)
  suffices hsub : {S | IsHalfChernClass o S c} ⊆ Ψ ⁻¹' {S | ∃ (e : Fin 3 → P.Field)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (v : P.Field)
      (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v) (g : integralH1 P.carrier),
      SmoothEulerStructure.mk v hv = S ∧ IsTuraevClass P.orientation he v g ∧
        QuotientAddGroup.mk g = σ.toAddEquiv.modTorsionCongr.symm c} by
    refine ⟨(hfin.preimage Ψ.injective.injOn).subset hsub, fun htor => ?_⟩
    refine ((subsingleton_setOf_isTuraevClass P.orientation hsurj _ fun g hg => ?_).preimage
      Ψ.injective).anti hsub
    exact σ.toAddEquiv.map_eq_zero_iff.1
      (htor _ (σ.toAddEquiv.toAddMonoidHom.isOfFinAddOrder hg))
  rintro S ⟨e, he, v, hv, g, rfl, hg, rfl⟩
  obtain ⟨g', rfl⟩ := (singularHomologyCongr ℤ Φ.toHomeomorph 1).surjective g
  obtain ⟨e', he', v', hv', h⟩ := hpull g' hg
  have hrel : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v' := by
    rw [show v' = _ from funext hv']
    exact SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph hv
  refine ⟨e', he', v', hrel, g', ?_, h, ?_⟩
  · exact (congrArg (Quotient.mk _) (Subtype.ext (funext hv'))).trans (hΨ v hv).symm
  · exact ((singularHomologyCongr ℤ Φ.toHomeomorph 1).toAddEquiv.modTorsionCongr.eq_symm_apply).2
      rfl

/-- **Finitely many spin-c structures have a given half Chern class.** -/
theorem finite_setOf_isHalfChernClass [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)
    (c : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) :
    {S | IsHalfChernClass o S c}.Finite :=
  (finite_and_subsingleton_setOf_isHalfChernClass o c).1

/-- **At most one spin-c structure has a given half Chern class** if the first homology has no
torsion. -/
theorem subsingleton_setOf_isHalfChernClass [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)
    (c : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))
    (htor : ∀ g : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M), IsOfFinAddOrder g → g = 0) :
    {S | IsHalfChernClass o S c}.Subsingleton :=
  (finite_and_subsingleton_setOf_isHalfChernClass o c).2 htor

end SeibergWitten
