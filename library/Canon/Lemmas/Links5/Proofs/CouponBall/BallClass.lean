/-
Classes of the ball without a coupon.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Relative.Homotopy
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.CouponBall

/-!
# Classes of the ball without a coupon

In the ball of the proofs a coupon with its legs is star-shaped about the centre.  So the complement
is pushed outwards to the sphere without the marked points, and a class of the complement is
determined by its restriction to the sphere.

## Main results

* `Links5.mem_image_graph_of_smul`: the coupon with its legs is star-shaped.
* `Links5.eq_of_map_outPunctured_eq`: classes with one restriction to the sphere are equal.
* `Links5.isDiffeomorphic_couponBall`: a diffeomorphism that respects the graphs carries the class
  to the class.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Metric Canon
open Canon.Skein (radialCoupon)
open Canon.CouponBall (legUnit)
open Canon.Manifold.RadialCollar (direction coe_direction)

noncomputable section

namespace Links5

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {t : List (TangleEnd κ)}

/-- The graph of the coupon with its legs is star-shaped about the centre of the ball. -/
theorem mem_image_graph_of_smul (g : Coupon [] t) {z z' : unitBallDomain.Space}
    (hz' : z' ∈ (CouponBall.graph g).image) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : unitBallDomain.val z = s • unitBallDomain.val z') : z ∈ (CouponBall.graph g).image := by
  rcases (CouponBall.mem_image_graph g).1 hz' with ⟨q, hq, rfl⟩ | ⟨i, ρ, hρ, hi⟩
  · rw [CouponBall.val_couponSquare] at h
    set v := radialCoupon q with hv
    let F : ℝ → ℝ := fun a => ‖ballPoint (a • v)‖
    have hF : ContinuousOn F (Icc 0 1) :=
      ((contDiff_ballPoint.continuous.comp (continuous_id.smul continuous_const)).norm).continuousOn
    have hF0 : F 0 = 0 := by simp [F, ballPoint]
    have hF1 : F 1 = ‖ballPoint v‖ := by simp [F]
    obtain ⟨a, ha, haF⟩ := intermediate_value_Icc zero_le_one hF
      (show s * ‖ballPoint v‖ ∈ Icc (F 0) (F 1) by
        rw [hF0, hF1]
        exact ⟨mul_nonneg hs.1 (norm_nonneg _), mul_le_of_le_one_left (norm_nonneg _) hs.2⟩)
    obtain ⟨q', hq', he⟩ := Canon.Skein.smul_radialCoupon hq ha
    refine (CouponBall.mem_image_graph g).2 (Or.inl ⟨q', hq', unitBallDomain.val_injective ?_⟩)
    rw [CouponBall.val_couponSquare, he, h]
    rcases eq_or_ne v 0 with h0 | h0
    · simp [← hv, h0, ballPoint]
    have h1 : 0 ≤ ballFactor (‖a • v‖ ^ 2) := (ballFactor_pos (sq_nonneg _)).le
    have h2 : 0 ≤ ballFactor (‖v‖ ^ 2) := (ballFactor_pos (sq_nonneg _)).le
    have h3 : ballFactor (‖a • v‖ ^ 2) * a * ‖v‖ = s * ballFactor (‖v‖ ^ 2) * ‖v‖ := by
      have := haF
      simp only [F, ballPoint, norm_smul] at this
      rw [Real.norm_of_nonneg (by simpa [norm_smul] using h1), Real.norm_of_nonneg h2,
        Real.norm_of_nonneg ha.1] at this
      rw [norm_smul, Real.norm_of_nonneg ha.1]
      linarith
    rw [← hv, ballPoint, ballPoint, smul_smul, smul_smul,
      mul_right_cancel₀ (norm_ne_zero_iff.2 h0) h3]
  · refine CouponBall.mem_image_graph_of_direction g i ?_
    have h1 : unitBallDomain.val z = (s * ρ) • legUnit t.length i := by rw [h, hi, smul_smul]
    have h2 : 0 ≤ s * ρ := mul_nonneg hs.1 ((CouponBall.portRadius_pos i).le.trans hρ.1)
    conv_rhs => rw [h1, norm_smul, CouponBall.norm_legUnit, mul_one, Real.norm_of_nonneg h2]
    exact h1

section Class

variable {r : ℕ} [r.AtLeastTwo] {R : SphereRow r} {L : UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2}
  (hL : R.IsRayShift L) (g : CouponColour (UnrolledWeightModule r) [] R.ends)
  (hP : ∃ e ∈ R.ends, CategoryTheory.Projective e.1)

/-- **Classes of the ball without the coupon** are determined by their restrictions to the
sphere. -/
theorem eq_of_map_outPunctured_eq
    {c c' : RelativeCohomologyOne (hL.couponBall g hP).Complement
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' (hL.couponBall g hP).basePoints)}
    (h : RelativeCohomologyOne.map (hL.couponBall g hP).outPunctured
        (hL.couponBall g hP).mapsTo_outPunctured c =
      RelativeCohomologyOne.map (hL.couponBall g hP).outPunctured
        (hL.couponBall g hP).mapsTo_outPunctured c') : c = c' := by
  set K := hL.couponBall g hP with hK
  have hne : ∀ z : K.Complement, unitBallDomain.val z.1 ≠ 0 := fun z h0 =>
    z.2 (CouponBall.center_mem_image g h0)
  have hle : ∀ z : K.Complement, ‖unitBallDomain.val z.1‖ ≤ 1 := fun z =>
    mem_closedBall_zero_iff.1 (unitBallDomain.val_mem z.1)
  -- pushed outwards along the radii
  let a : I × K.Complement → ℝ := fun q => 1 - q.1 + q.1 * ‖unitBallDomain.val q.2.1‖⁻¹
  have ha : ∀ q, 1 ≤ a q := fun q => by
    have h1 := (one_le_inv₀ (norm_pos_iff.2 (hne q.2))).2 (hle q.2)
    have := mul_le_mul_of_nonneg_left h1 q.1.2.1
    simp only [a]
    linarith
  have han : ∀ q, ‖a q • unitBallDomain.val q.2.1‖ ≤ 1 := fun q => by
    have h0 := norm_pos_iff.2 (hne q.2)
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (ha q))]
    simp only [a]
    rw [add_mul, mul_assoc, inv_mul_cancel₀ h0.ne', mul_one]
    nlinarith [hle q.2, q.1.2.1, q.1.2.2]
  have hac : Continuous fun q : I × K.Complement => a q • unitBallDomain.val q.2.1 := by
    have h1 : Continuous fun q : I × K.Complement => unitBallDomain.val q.2.1 :=
      unitBallDomain.continuous_val.comp (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous fun q : I × K.Complement => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h2).add
      (h2.mul (h1.norm.inv₀ fun q => norm_ne_zero_iff.2 (hne q.2)))).smul h1
  let pt : I × K.Complement → unitBallDomain.Space := fun q =>
    ⟨a q • unitBallDomain.val q.2.1, mem_closedBall_zero_iff.2 (han q)⟩
  have hpt : ∀ q, unitBallDomain.val (pt q) = a q • unitBallDomain.val q.2.1 := fun q => rfl
  have hoff : ∀ q, pt q ∈ K.graph.imageᶜ := fun q hq => by
    have h0 := zero_lt_one.trans_le (ha q)
    refine q.2.2 (mem_image_graph_of_smul g hq (s := (a q)⁻¹)
      ⟨inv_nonneg.2 h0.le, inv_le_one_of_one_le₀ (ha q)⟩ ?_)
    rw [hpt, inv_smul_smul₀ h0.ne']
  have hptc : Continuous pt := unitBallDomain.isEmbedding_val.continuous_iff.2 hac
  let H : C(I × K.Complement, K.Complement) :=
    ⟨fun q => ⟨pt q, hoff q⟩, hptc.subtype_mk hoff⟩
  have hfix : ∀ q : I × K.Complement, a q = 1 → H q = q.2 := fun q h1 =>
    Subtype.ext (unitBallDomain.val_injective ((hpt q).trans (by rw [h1, one_smul])))
  have hbase : ∀ z : K.Complement, z.1 ∈ K.basePoints → ‖unitBallDomain.val z.1‖ = 1 := by
    rintro z (⟨x, -, -⟩ | ⟨x, -, hx⟩)
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x
    · rw [← hx]
      exact (congrArg norm (hL.val_outFace x)).trans (norm_eq_of_mem_sphere _)
  let ρ := hL.projection g
  have hρ : MapsTo ρ (Subtype.val ⁻¹' K.basePoints) R.sphere.baseSet := hL.mapsTo_projection g
  have hcomp : MapsTo (K.outPunctured.comp ρ) (Subtype.val ⁻¹' K.basePoints)
      (Subtype.val ⁻¹' K.basePoints) := K.mapsTo_outPunctured.comp hρ
  let F : ContinuousMap.Homotopy (ContinuousMap.id K.Complement) (K.outPunctured.comp ρ) :=
    { toContinuousMap := H
      map_zero_left := fun z => hfix (0, z) (by simp [a])
      map_one_left := fun z => Subtype.ext (unitBallDomain.val_injective (by
        refine (hpt (1, z)).trans (Eq.trans ?_ (hL.val_outFace _).symm)
        show _ = ((sphereUpturn.trans L).symm (sphereUpturn.trans L
          (direction (unitBallDomain.val z.1))) : EuclideanSpace ℝ (Fin 3))
        rw [Diffeomorph.symm_apply_apply, coe_direction (hne z)]
        simp [a])) }
  have key : ∀ e : RelativeCohomologyOne K.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' K.basePoints), e = RelativeCohomologyOne.map ρ hρ
        (RelativeCohomologyOne.map K.outPunctured K.mapsTo_outPunctured e) := fun e => by
    rw [RelativeCohomologyOne.map_map]
    conv_lhs => rw [← RelativeCohomologyOne.map_id e]
    exact RelativeCohomologyOne.map_eq_of_homotopy (mapsTo_id _) hcomp F (fun u z hz => by
      show (H (u, z)).1 ∈ K.basePoints
      rw [hfix (u, z) (by simp [a, hbase z hz])]
      exact hz) e
  rw [key c, key c', h]

/-- A cobordism is diffeomorphic to the ball with the coupon as soon as a diffeomorphism respects
the orientations, the boundary and the graphs: it carries the class to the class. -/
theorem isDiffeomorphic_couponBall
    {D : DecoratedCobordism (DecoratedSurface.empty r) R.sphere} (hw : D.weight = 0)
    (φ : D.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ (hL.couponBall g hP).Carrier)
    (ho : IsOrientationPreserving D.bordism.orientation (hL.couponBall g hP).bordism.orientation φ)
    (hout : ∀ y, φ (D.bordism.outFace y) = (hL.couponBall g hP).bordism.outFace y)
    (hg : EmbeddedRibbonGraph.IsCarriedBy φ D.graph (hL.couponBall g hP).graph) :
    D.IsDiffeomorphic (hL.couponBall g hP) := by
  set K := hL.couponBall g hP
  have hfwd : ∀ p : D.Complement, φ p.1 ∉ K.graph.image := fun p hp => p.2 (by
    obtain ⟨x, hx, e⟩ := hg.image_eq.superset hp
    exact φ.injective e ▸ hx)
  have hbwd : ∀ p : K.Complement, φ.symm p.1 ∉ D.graph.image := fun p hp =>
    p.2 (hg.image_eq.subset ⟨_, hp, φ.apply_symm_apply _⟩)
  let fwd : C(D.Complement, K.Complement) :=
    ⟨fun p => ⟨φ p.1, hfwd p⟩, (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let bwd : C(K.Complement, D.Complement) :=
    ⟨fun p => ⟨φ.symm p.1, hbwd p⟩, (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf : MapsTo fwd (Subtype.val ⁻¹' D.basePoints) (Subtype.val ⁻¹' K.basePoints) := by
    rintro z (⟨x, -, -⟩ | ⟨x, hx, e⟩)
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x
    · exact Or.inr ⟨x, hx, (hout x).symm.trans (congrArg φ e)⟩
  have hb : MapsTo bwd (Subtype.val ⁻¹' K.basePoints) (Subtype.val ⁻¹' D.basePoints) := by
    rintro z (⟨x, -, -⟩ | ⟨x, hx, e⟩)
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x
    · exact Or.inr ⟨x, hx, (φ.symm_apply_eq.2 (e.symm.trans (hout x).symm)).symm⟩
  have hclass : K.omega = RelativeCohomologyOne.map bwd hb D.omega := by
    refine eq_of_map_outPunctured_eq hL g hP ?_
    rw [DecoratedCobordism.map_outPunctured_omega, RelativeCohomologyOne.map_map]
    exact (D.omega_outFace _ _ fun y => (φ.symm_apply_eq.2 (hout y.1).symm)).symm
  refine ⟨hw, φ, ho, fun x => isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x,
    hout, hg, fwd, hf, fun _ => rfl, ?_⟩
  rw [hclass, RelativeCohomologyOne.map_map]
  exact (RelativeCohomologyOne.map_congr (g := ContinuousMap.id _)
    (ContinuousMap.ext fun p => Subtype.ext (φ.symm_apply_apply p.1)) _ (mapsTo_id _) _).trans
      (RelativeCohomologyOne.map_id D.omega)

end Class

end Links5

end
