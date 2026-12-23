import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnknotTwist
import Canon.Other.Proofs.Manifold.Surgery.Gluing

/-!
# Surgery on the unknot with framing `±1`

Surgery on the unit circle with framing `1` or `-1` gives back the three-sphere with its standard
orientation.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Real Canon.SphereThree

namespace Canon.CircleSurgery

/-- The twisted tubes around the unit circle are tubes of the unknot. -/
theorem isOpenTubeFamily_circleTube (f : ℤ) :
    (Link.unlink 1).IsOpenTubeFamily fun _ => circleTube f where
  smooth _ := contDiff_circleTube f
  periodic _ t z := (circleTube_eq_iff _ _ _).2 ⟨rfl, -1, by simp⟩
  deriv_bijective _ p := fderiv_circleTube_bijective f p
  eq_imp i j p q h := ⟨Subsingleton.elim (α := Fin 1) i j, (circleTube_eq_iff _ _ _).1 h⟩
  core i t := by
    obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) _ _
    exact circleTube_zero f t

/-- The twist exhibits the sphere as surgery along the unit circle with framing `±1`. -/
theorem isSurgeryGluing_twist (b : Bool) :
    (Link.unlink 1).IsSurgeryGluing (ManifoldOrientation.sphere 3)
      (fun _ => circleTube (twistFraming b)) (ofCoordMap (twist b)) (fun _ => twistSolid b) := by
  have hU : ∀ q, q ∉ (Link.unlink 1).sphereImage → q.wCoord ≠ 0 := fun q hq => by
    rwa [sphereImage_unlink_one] at hq
  refine
    { tubes := isOpenTubeFamily_circleTube _
      exterior_localDiffeomorph := fun q hq => isLocalDiffeomorphAt_twist b (hU q hq)
      exterior_injective := fun p hp q hq h =>
        (twistDiffeomorph b).toPartialEquiv.injOn (hU p hp) (hU q hq) h
      exterior_oriented := fun x hx => isPositiveFrame_twist b <|
        hU _ fun ⟨y, hy, hyx⟩ => hx (toSphereThree_injective hyx ▸ hy)
      solid_localDiffeomorph := fun _ p => isLocalDiffeomorphAt_twistSolid b p
      solid_periodic := fun _ => twistSolid_add_one b
      gluing := fun _ t u r hr => twistSolid_eq_twist_circleTube b t u hr
      core_eq_imp := fun i j s t h =>
        ⟨Subsingleton.elim (α := Fin 1) i j, exists_int_of_twistSolid_core_eq h⟩
      core_notMem := fun _ t ⟨q, hq, h⟩ => twist_ne_twistSolid_core b (hU q hq) t h
      cover := fun x => ?_ }
  rcases exists_twist_eq_or_twistSolid_core_eq b x with ⟨q, hq, h⟩ | ⟨t, h⟩
  · exact Or.inl ⟨q, by simpa [sphereImage_unlink_one] using hq, h⟩
  · exact Or.inr ⟨⟨0, Nat.zero_lt_one⟩, t, h⟩

/-- Surgery on the unknot with framing `±1` gives the three-sphere with its standard
orientation. -/
theorem isIntegralSurgery_unlink_one (b : Bool) :
    (Link.unlink 1).IsIntegralSurgery (fun _ => twistFraming b)
      (ManifoldOrientation.sphere 3) := by
  refine ⟨_, _, _, ⟨isOpenTubeFamily_circleTube _, fun i => ?_⟩, isSurgeryGluing_twist b⟩
  obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) _ _
  rw [curve_unlink_one]
  exact linkingNumber_circleTube (by cases b <;> simp [twistFraming])

end Canon.CircleSurgery
