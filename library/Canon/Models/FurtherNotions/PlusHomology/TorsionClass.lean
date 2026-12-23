/-
Model: the first Chern class of the structure of the crossings of a diagram of `S² × S¹`.
-/
import Canon.HeegaardFloer.TorsionStructure
import Canon.Models.FurtherTheory.OrientationSystems.SphereCircleMaps
import Canon.Models.FurtherNotions.PlusHomology.StrongAdmissibility

/-!
# When the structure of the crossings is torsion

The crossings of the diagram of genus one of `S² × S¹` belong to a `Spin^c` structure whose first
Chern class pairs with a periodic domain to twice its value outside the two bigons.  Every map to
the circle is dual to such a domain, so the first Chern class is torsion exactly when the basepoint
is outside the bigons too.

## Main result

* `FurtherNotions.PlusHomology.hasTorsionChernClass_iff`: the structure of a crossing.
-/

open scoped Manifold ContDiff
open Set hiding inclusion
open HeegaardFloer FloerAnalysis SeibergWitten
open FurtherTheory.OrientationSystems.SphereCircle
open SphereCircleFinger (offCircles inclusion bigons lowerCircle upperCircle)
open Manifold3.SphereCircle (lower upper)

noncomputable section

namespace FurtherNotions.PlusHomology

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- **The structure of a crossing has torsion first Chern class** exactly when the basepoint is
outside the bigons. -/
theorem hasTorsionChernClass_iff {z : AngleTorus} (hz : inclusion z ∈ offCircles)
    {s : Manifold.VectorFieldClass (𝓡 3) SphereCircleModel.Space} {x : (diagram hz).Generator}
    (hx : x ∈ (diagram hz).spinGenerators s) :
    HasTorsionChernClass SphereCircleModel.orientation s ↔ bigons (inclusion z) = 0 := by
  have hpair : ∀ m : ℤ, HasChernPairing SphereCircleModel.orientation lower upper lowerCircle
      upperCircle (fun y => -(m * bigons (inclusion z)) + m * bigons y) s
        (2 * -(m * bigons (inclusion z))) := fun m => by
    have h := hasChernPairing hz hx (SphereCircleFinger.isPeriodicDomain_add_mul
      (-(m * bigons (inclusion z))) m (neg_add_cancel _))
    rwa [SphereCircleFinger.bigons_outerPoint.2, mul_zero, add_zero] at h
  constructor
  · intro h
    obtain ⟨e, he, v, hv, θ, ho, hvs, hvc, hθ, hθ1, -, hk⟩ := hpair 1
    rw [h e he v hv θ ho hvs hvc hθ hθ1, mul_zero, Int.cast_eq_zero] at hk
    omega
  intro hb e he v hv θ ho hvs hvc hθ hθ1
  borelize SphereCircleModel.Space
  have : LocallyConnectedSpace SphereCircleModel.Space :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  let Θ : C(SphereCircleModel.Space, Circle) :=
    ⟨fun p => ⟨θ p, mem_sphere_zero_iff_norm.2 (hθ1 p)⟩, hθ.continuous.subtype_mk _⟩
  have hd : HasChernPairing.IsDual lower upper lowerCircle upperCircle
      (fun y => -(Circle.degree (Θ.comp fibre) * bigons (inclusion z)) +
        Circle.degree (Θ.comp fibre) * bigons y) θ := isDual_iff.2 ⟨_, fun _ _ => rfl⟩
  obtain ⟨e', he', v', hv', θ', ho', hvs', hvc', hθ', hθ'1, hd', hk⟩ :=
    hpair (Circle.degree (Θ.comp fibre))
  obtain ⟨f, hf, hfθ⟩ := SpinAdmissible.exists_lift_of_isDual
    (SphereCircleFinger.isPointedHeegaardDiagram hz) hθ.continuous hθ'.continuous hθ1 hθ'1 hd hd'
  rw [degree_eq_of_lift _ he ho hθ hθ' hθ'1 hf hfθ hvc hv.2.1]
  refine ((integral_wedgeOne_halfChernForm_eq_of_homologous _ he ho hθ' hθ'1 hvc hv.2.1 hvc'
    hv'.2.1 (Quotient.exact (hvs.trans hvs'.symm))).trans
      (integral_wedgeOne_halfChernForm_eq_of_frames _ he ho he' ho' hθ' hθ'1 hvc' hv'.2.1)).trans ?_
  rw [hb, mul_zero, neg_zero, mul_zero, Int.cast_zero] at hk
  exact (mul_eq_zero.1 hk.symm).resolve_left two_ne_zero

end FurtherNotions.PlusHomology
