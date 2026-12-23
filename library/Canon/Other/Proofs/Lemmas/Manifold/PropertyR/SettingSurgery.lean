import Canon.Other.Proofs.Lemmas.Knot.SmoothRationalSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedConnected
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Setting
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# The surgered manifold of a surgery sphere

It is zero surgery on the knot and it is connected.

## Main results

* `Canon.PropertyR.SurgerySphere.isZeroSurgery`
* `Canon.PropertyR.SurgerySphere.connectedSpace`
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace Canon.PropertyR.SurgerySphere

variable {K : Knot} (S : SurgerySphere K)

/-- The gluing on a circle of radius `r` about the knot. -/
theorem map_tube (z u : Circle) {r : ℝ} (hr : 0 < r) :
    S.map (S.tube (z, (r : ℂ) * u)) = S.newTube (u, (r : ℂ) * z) :=
  (S.gluing.gluing () z _ (mul_ne_zero (mod_cast hr.ne') (Circle.coe_ne_zero u))).trans
    (congrArg S.newTube (by
      simp [exchangeCircles, Complex.arg_real_mul _ hr, Circle.exp_arg, abs_of_pos hr,
        Circle.norm_coe]))

/-- The surgered manifold is zero surgery on the knot. -/
theorem isZeroSurgery : IsZeroSurgery K.1.sphereImage S.surgered.carrier := by
  have hτ : IsOrientedTube (ManifoldOrientation.sphere 3) K.1.sphereImage S.tube :=
    S.seifert.elim fun h _ => h
  have hcore : (⋃ _ : Unit, coreCircle S.tube) = K.1.sphereImage := by
    rw [iUnion_const]
    exact hτ.range_core
  have : CompactSpace SphereThree :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
  refine ⟨fun x => S.tube (x.1, x.2), hτ.isOrientationPreservingTube_restrict,
    S.seifert.isSeifertFramed_restrict.1, S.seifert.isSeifertFramed_restrict.2, ?_⟩
  have hne : (if (1 : ℤ) = 0 then (OnePoint.infty : OnePoint ℚ)
      else ((((0 : ℤ) : ℚ) / (1 : ℤ) : ℚ) : OnePoint ℚ)) = ((0 : ℚ) : OnePoint ℚ) := by simp
  rw [← hne, Slope.ofRat_ite_eq_ofCoprime isCoprime_one_right]
  refine isDehnSurgery_of_openGluing hτ.isOpenEmbedding hτ.range_core
    (S.gluing.newTube_isOpenEmbedding ()) (by simpa [hcore] using S.gluing.contMDiffOn.continuousOn)
    (by simpa [hcore] using S.gluing.injOn)
    (by
      have h := S.gluing.image_compl
      rw [hcore, iUnion_const] at h
      exact h)
    (Homeomorph.prodComm Circle Circle) (fun t r hr => (S.map_tube t.2 t.1 hr).symm) ?_
  have himg : Homeomorph.prodComm Circle Circle '' SolidTorus.meridian =
      linearGluing 0 1 0 1 (by norm_num) '' SolidTorus.meridian := by
    refine image_congr fun x hx => ?_
    obtain ⟨a, b⟩ := x
    obtain rfl : a = 1 := by simpa [SolidTorus.meridian] using hx
    simp [linearGluing]
  rw [himg]
  exact isRepresentedBy_linearGluing _ isCoprime_one_right

/-- The surgered manifold is connected. -/
theorem connectedSpace : ConnectedSpace S.surgered.carrier := by
  have : ConnectedSpace SphereThree := Subtype.connectedSpace (isConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
  exact S.gluing.connectedSpace

end Canon.PropertyR.SurgerySphere
