/-
Relabellings of a decorated sphere to the sphere of a row of points.
-/
import Canon.Bridge.Proofs.CGP.State.Surface
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.MeridianGeneration
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Relabel
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RowSphere
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SurfaceTransport

/-!
# Relabellings to the sphere of a row

A diffeomorphism of a decorated surface to the sphere of a row of points is a relabelling as soon as
it respects the base points, the marked points with their vectors, the colours, the signs and the
degrees: the classes are determined by their values on the meridians.

## Main results

* `Links5.exists_relabelling_of_diffeomorph`
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Module Canon
open SphereCurves (southPole)
open QuantumGroup.UnrolledSl2 CGP.Bridge

noncomputable section

namespace Links5

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

omit [NeZero r] in
/-- The value of the class of a decorated surface read in the other part of the library on a meridian. -/
theorem toHomologyHom_omega_toOther (S : CGP.DecoratedSurface r) (i : Fin S.toOther.numPoints)
    {γ : C(Circle, S.toOther.Punctured)}
    (hγ : IsPointMeridian S.toOther.surface S.toOther.points (S.toOther.point i).proj γ) :
    RelativeCohomologyOne.toHomologyHom S.toOther.omega (loopHomologyClass γ) =
      if (S.mark i).positive then (S.mark i).degree else -(S.mark i).degree := by
  show RelativeCohomologyOne.toHomologyHom (-RelativeCohomologyOne.map S.markCompl
      S.mapsTo_markCompl (AlgebraicTopology.relativeCohomology.equivOther _ S.cohomologyClass))
      (loopHomologyClass γ) = _
  rw [map_neg, AddMonoidHom.neg_apply, RelativeCohomologyOne.toHomologyHom_map,
    singularHomologyMap_loopHomologyClass,
    AlgebraicTopology.relativeCohomology.toHomologyHom_equivOther_loopHomologyClass,
    S.evalLoop_meridian i hγ]
  cases (S.mark i).positive <;> simp

omit [NeZero r] in
/-- **A diffeomorphism of a decorated surface to the sphere of a row** that carries the base points,
the points and their vectors onto those of the row is a relabelling, if the colours, signs and
degrees agree. -/
theorem exists_relabelling_of_diffeomorph (S : CGP.DecoratedSurface r) (R : SphereRow r)
    (D : S.toOther.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ UnitSphere 2)
    (hD : IsOrientationPreserving S.toOther.surface.orientation (ManifoldOrientation.sphere 2) D)
    (hbase : D '' range S.toOther.basePoint = {southPole})
    (e : Fin S.toOther.numPoints ≃ Fin R.ends.length)
    (hpoint : ∀ p, R.point (e p) = ⟨D (S.toOther.point p).proj,
      differential (𝓡 2) (𝓡 2) D (S.toOther.point p).proj (S.toOther.point p).2⟩)
    (hend : ∀ p, R.ends.get (e p) = (toOtherObj (S.mark p).colour, (S.mark p).positive))
    (hdeg : ∀ p, R.degree (e p) = (S.mark p).degree) :
    ∃ Λ : DecoratedSurface.Relabelling S.toOther R.sphere, Λ.toDiffeomorph = D := by
  have : Subsingleton (singularHomology 1 R.sphere.surface.carrier) :=
    subsingleton_singularHomology_sphere₂
  have : Subsingleton (RealFirstCohomology R.sphere.surface.carrier) :=
    ⟨fun a b => AddMonoidHom.ext fun z => by rw [Subsingleton.elim z 0, map_zero, map_zero]⟩
  have hproj : ∀ p, (R.point (e p)).proj = D (S.toOther.point p).proj := fun p =>
    congrArg Bundle.TotalSpace.proj (hpoint p)
  refine ⟨⟨D, hD, e, hbase.trans (range_const (ι := Fin 1)).symm, hpoint, fun p => ?_, fun p => ?_,
    fun g hg hgD => ?_, Submodule.ext fun a => by simp [Subsingleton.elim a 0]⟩, rfl⟩
  · exact congrArg (fun a => !a.2) (hend p)
  · exact congrArg Prod.fst (hend p)
  refine RelativeCohomologyOne.ext_pointMeridians (S := R.sphere.surface) (finite_range _)
    R.subsingleton_base ?_
  rintro _ ⟨j, rfl⟩ γ hγ
  obtain ⟨p, rfl⟩ := e.surjective j
  have hmer := hγ.map_diffeomorph (X := R.sphere.surface) (Y := S.toOther.surface) D.symm
    hD.symm_diffeomorph (Q := S.toOther.points) (fun y => ?_) g hgD
  · have hmer : IsPointMeridian S.toOther.surface S.toOther.points (S.toOther.point p).proj
        (g.comp γ) := ((congrArg D.symm (hproj p)).trans (D.symm_apply_apply _)) ▸ hmer
    refine (RelativeCohomologyOne.toHomologyHom_map g hg S.toOther.omega _).trans ?_
    refine (congrArg (RelativeCohomologyOne.toHomologyHom S.toOther.omega)
      (singularHomologyMap_loopHomologyClass g γ)).trans
        ((toHomologyHom_omega_toOther S p hmer).trans (Eq.trans ?_
          (R.omega_meridian_eq (e p) γ hγ).symm))
    rw [SphereRow.signedDegree, hend, hdeg]
  · constructor
    · rintro ⟨p, hp⟩
      exact ⟨e p, (hproj p).trans ((congrArg D hp).trans (D.apply_symm_apply y))⟩
    · rintro ⟨j, hj⟩
      obtain ⟨p, rfl⟩ := e.surjective j
      exact ⟨p, (D.symm_apply_apply _).symm.trans (congrArg D.symm ((hproj p).symm.trans hj))⟩

end Links5

end
