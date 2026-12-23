import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.Symm
import Canon.Other.Proofs.Lemmas.Manifold.BorromeanTubes
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.SphereBlowup
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam

/-!
# The trace of a level of the dual knot as a domain of the plane

A level of the dual knot meets the dual tube in meridian discs. Pulled back to the complement of
the knot it spreads out as a domain of the plane with one hole for each point of the dual knot on
the level. Over the point `u` the rim is `(z, r) ↦ (u z ^ n, σ (r) z)` in the tube of the knot,
where `n` is the framing and `σ` squeezes the line into `(-1, 1)`, so a boundary circle winds `n`
times along the knot.

## Main definitions

* `Canon.GordonLuecke.SurgeryPair.dualTrace`
* `Canon.GordonLuecke.SurgeryPair.DualBlowup`

## Main results

* `Canon.GordonLuecke.SurgeryPair.exists_dualBlowup`
-/

noncomputable section

open Set Metric Topology Filter Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

open BorromeanTubes (squeeze)

/-- The squeeze of a point on a line through zero stays on it. -/
private theorem squeeze_ofReal_mul (r : ℝ) (z : Circle) :
    squeeze 1 ((z : ℂ) * r) = ((r / √(1 + r ^ 2) : ℝ) : ℂ) * z := by
  rw [squeeze, OpenPartialHomeomorph.univUnitBall_apply, one_smul, norm_mul, Complex.norm_real,
    Circle.norm_coe, one_mul, Real.norm_eq_abs, sq_abs, Complex.real_smul]
  push_cast
  ring

/-- A power, not zero, of a unit complex number is a local diffeomorphism of the circle. -/
private theorem isLocalDiffeomorph_zpow {n : ℤ} (hn : n ≠ 0) :
    IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun z : Circle => z ^ n := fun z => by
  rw [← Circle.exp_arg z]
  refine IsLocalDiffeomorphAt.of_comp_right (TQFT.isLocalDiffeomorph_circleExp _) ?_
  have h : (fun w : Circle => w ^ n) ∘ Circle.exp = Circle.exp ∘
      ((ContinuousLinearEquiv.smulLeft (Units.mk0 (n : ℝ) (Int.cast_ne_zero.2 hn)) :
        ℝ ≃L[ℝ] ℝ).toDiffeomorph) := funext fun t => by
    show Circle.exp t ^ n = Circle.exp ((n : ℝ) • t)
    rw [smul_eq_mul, ← zsmul_eq_mul, Circle.exp_zsmul]
  rw [h]
  exact TQFT.isLocalDiffeomorph_circleExp.comp (Diffeomorph.isLocalDiffeomorph _) _

namespace SurgeryPair

variable (S : SurgeryPair)

/-- The trace of a level of the dual knot in the complement of the knot. -/
def dualTrace (L : SphereLevel S.dualTube) : Set SphereThree :=
  (coreCircle S.tube)ᶜ ∩ {x | L.side (S.map x) = 0}

/-- The discs over a point of the dual knot, read in the tube of the knot. -/
def dualWrap (u : Circle) (p : Circle × ℂ) : Circle × ℂ :=
  (u * p.1 ^ S.framing, squeeze 1 ((p.1 : ℂ) * p.2))

/-- The trace of a level of the dual knot spread out as a domain of the plane. -/
abbrev DualBlowup (L : SphereLevel S.dualTube) : Type :=
  SphereBlowup S.tube (S.dualTrace L) L.points S.dualWrap

/-- The discs are read by local diffeomorphisms. -/
theorem isLocalDiffeomorph_dualWrap (u : Circle) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (S.dualWrap u) := by
  let shift : Diffeomorph (𝓡 1) (𝓡 1) Circle Circle ∞ :=
    { toEquiv := Equiv.mulLeft u
      contMDiff_toFun := contMDiff_const.mul contMDiff_id
      contMDiff_invFun := contMDiff_const.mul contMDiff_id }
  have h := ((shift.isLocalDiffeomorph.comp (isLocalDiffeomorph_zpow S.framing_ne_zero)).prodMap
    (BorromeanTubes.isLocalDiffeomorph_squeeze one_ne_zero)).comp (discTwist 1).isLocalDiffeomorph
  intro p
  refine (h p).congr_of_eventuallyEq (.of_forall fun q => ?_)
  exact Prod.ext rfl (by simp [discTwist_apply, dualWrap])

variable {S} in
/-- Along a rim the map is the winding rim in the tube of the knot. -/
theorem DualBlowup.toSphere_rim {L : SphereLevel S.dualTube} (B : S.DualBlowup L) {u : Circle}
    (hu : u ∈ L.points) (z : Circle) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    B.toSphere (B.rim u (z, r)) =
      S.tube (u * z ^ S.framing, ((r / √(1 + r ^ 2) : ℝ) : ℂ) * z) := by
  rw [B.toSphere_wrap u hu z r hr, dualWrap, squeeze_ofReal_mul]

/-- The trace of a level of the dual knot has a blown-up domain. -/
theorem exists_dualBlowup (L : SphereLevel S.dualTube) : Nonempty (S.DualBlowup L) := by
  have hd := S.dual_seifert.1
  have h := S.isReciprocalGluing
  let newTube : Circle × ℂ → SphereThree :=
    S.dualTube ∘ Prod.map id (squeeze 1)
  have hsq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (squeeze 1) :=
    BorromeanTubes.isLocalDiffeomorph_squeeze one_ne_zero
  have hσ : IsOpenEmbedding (squeeze 1) := hsq.isLocalHomeomorph.isOpenEmbedding_of_injective
    (BorromeanTubes.injective_squeeze one_ne_zero)
  have hcore : coreCircle newTube = coreCircle S.dualTube := by
    simp [coreCircle, newTube, BorromeanTubes.squeeze_zero]
  have hT : (coreCircle S.tube)ᶜ ∩ S.map ⁻¹' (range fun y => L.collar (y, 0)) = S.dualTrace L := by
    ext x
    simp [dualTrace, L.side_eq_zero_iff]
  rw [DualBlowup, ← hT]
  refine exists_sphereBlowup (σ := newTube) L.points_nonempty S.seifert.1.isOpenEmbedding
    S.seifert.1.isLocalDiffeomorph (hd.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hσ))
    (hd.isLocalDiffeomorph.comp
      ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap hsq))
    L.collar_isOpenEmbedding L.collar_isLocalDiffeomorph (fun z w => ?_)
    (fun x hx => h.isLocalDiffeomorphAt hx) S.injOn_map (by rw [hcore]; exact S.image_map)
    (fun u _ => S.isLocalDiffeomorph_dualWrap u) (fun u _ z r hr => ?_) fun u _ z r hr => ?_
  · rw [← L.side_eq_zero_iff]
    exact L.tube_mem_iff z _ (BorromeanTubes.norm_squeeze_lt one_pos w).le
  · show squeeze 1 ((z : ℂ) * r) ≠ 0
    rw [squeeze_ofReal_mul]
    exact mul_ne_zero (mod_cast (div_pos hr (Real.sqrt_pos.2 (by positivity))).ne')
      (Circle.coe_ne_zero z)
  · have hρ : 0 < r / √(1 + r ^ 2) := div_pos hr (Real.sqrt_pos.2 (by positivity))
    show S.map (S.tube (u * z ^ S.framing, squeeze 1 ((z : ℂ) * r))) =
      S.dualTube (u, squeeze 1 ((r : ℂ) * z))
    rw [mul_comm (r : ℂ) (z : ℂ), squeeze_ofReal_mul, S.map_tube _ _ (mul_ne_zero
      (mod_cast hρ.ne')
      (Circle.coe_ne_zero z)), Complex.arg_real_mul _ hρ, Circle.exp_arg, mul_assoc, zpow_neg,
      mul_inv_cancel, mul_one]

end SurgeryPair

end Canon.GordonLuecke
