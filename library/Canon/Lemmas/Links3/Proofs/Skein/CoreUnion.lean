import Canon.Bridge.Proofs.Skein.UnionMap
import Canon.Lemmas.Links3.Proofs.Skein.TorusThreaded
import Canon.Lemmas.Skein.CollarActionLevel
import Canon.Other.Proofs.Lemmas.Skein.MeridianAction.CoreOperator

/-!
# Skeins of the torus put next to the core of a tube

Let `τ` be a positively oriented tube in a 3-manifold. A skein of the thickened torus is put next
to the core of `τ` by the operator `Canon.SolidTorus.coreUnion`, and into the end of a manifold by
the official action along a collar, `Skein.collarAction`. When the complement of the core is
embedded in a manifold with the collar `((z, w), t) ↦ τ (z, exp (-t) w)`, the two agree: on a link
off a thin tube both put the link of the torus into that tube.

## Main results

* `Published3.Links.CoreUnion.isCollarOfEnd_of_or`: the collar has the right orientation.
* `Published3.Links.CoreUnion.hom_map_coreUnion_mk`: the two operators agree.
-/

open Set Function Skein Metric
open Skein.OtherBridge (halfUp unitHeight toThickening fromThickening thickeningClass linkClass)
open Canon.SolidTorus (coreComplement coreShift coreUnion tubeProfile isRadialProfile_tubeProfile)
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.CoreUnion

/-- The height in the collar of a tube of a point of the thickened torus of height `t` that is put
into the tube of radius `ε`. -/
def level (ε t : ℝ) : ℝ := halfUp t / 2 - Real.log ε

/-- The collar of the tube at the height `level ε t` has the radius of the shell of the height `t`
inside the tube of radius `ε`. -/
theorem exp_neg_level {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    Real.exp (-level ε t) = ε * tubeProfile (Canon.SolidTorus.shellRadius (unitHeight t)) := by
  have h0 := Real.exp_pos t
  have h1 := Real.exp_pos (-t)
  have e1 : Canon.SolidTorus.shellRadius (unitHeight t) = √(Real.exp (-t)) := by
    show √((1 - Real.sigmoid t) / Real.sigmoid t) = _
    rw [Real.sigmoid_def]
    congr 1
    field_simp
    ring
  have e2 : Real.exp (-t) / (Real.exp (-t) + 2) = Real.exp (-halfUp t) := by
    rw [halfUp, Real.exp_neg (Real.log _), Real.exp_log (by positivity), Real.exp_neg]
    field_simp
  rw [e1, tubeProfile, Real.sq_sqrt h1.le, ← Real.sqrt_div h1.le, e2, ← Real.exp_half, level,
    neg_sub, Real.exp_sub, Real.exp_log hε, div_eq_mul_inv, ← Real.exp_neg, neg_div]

/-- The change of height is smooth. -/
theorem contDiff_level (ε : ℝ) : ContDiff ℝ ∞ (level ε) :=
  (OtherBridge.contDiff_halfUp.div_const 2).sub contDiff_const

/-- The change of height has positive derivative. -/
theorem deriv_level_pos (ε t : ℝ) : 0 < deriv (level ε) t := by
  have h := (((OtherBridge.contDiff_halfUp.differentiable (by simp) t).hasDerivAt).div_const
    2).sub_const (Real.log ε)
  rw [show level ε = fun t => halfUp t / 2 - Real.log ε from rfl, h.deriv]
  exact half_pos (OtherBridge.deriv_halfUp_pos t)

/-- The heights lie in the tube of radius `ε`. -/
theorem neg_log_lt_level (ε t : ℝ) : -Real.log ε < level ε t := by
  have := OtherBridge.halfUp_pos t
  unfold level
  linarith

/-- All heights of the open tube of radius `ε` are taken. -/
theorem exists_level_eq {ε y : ℝ} (h : -Real.log ε < y) : ∃ t, level ε t = y := by
  have h1 : 1 < Real.exp (2 * (y + Real.log ε)) := Real.one_lt_exp_iff.2 (by linarith)
  refine ⟨Real.log ((Real.exp (2 * (y + Real.log ε)) - 1) / 2), ?_⟩
  rw [level, halfUp, Real.exp_log (by linarith), mul_div_cancel₀ _ two_ne_zero, add_sub_cancel,
    Real.log_exp]
  ring

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Canon.ManifoldOrientation I M} {τ : Circle × ℂ → M}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (ho : Canon.IsOrientationPreserving Canon.SolidTorus.orientation o τ)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
include hτ in
/-- A framed link off the core misses a thin tube. -/
theorem exists_pos_forall_notMem (F : Canon.FramedLink I (coreComplement τ)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ p : Circle × ℂ, ‖p.2‖ ≤ ε → τ p ∉ Subtype.val '' F.image := by
  have hC := ((Canon.FramedLink.isCompact_image F).image continuous_subtype_val).isClosed
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℂ))) (hC.isOpen_compl.preimage hτ.continuous) (by
      rintro ⟨z, w⟩ ⟨-, hw⟩ ⟨x, -, hx⟩
      obtain rfl : w = 0 := hw
      exact (Canon.SolidTorus.mem_coreComplement hτ.continuous).1 x.2 ⟨z, hx.symm⟩)
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  exact ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _, fun p hp =>
    huv (mk_mem_prod (hu (mem_univ p.1)) (hεv (mem_ball_zero_iff.2
      ((hp.trans (min_le_left _ _)).trans_lt (half_lt_self hε)))))⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The thickened torus put into the tube of radius `ε`, in the coordinates of the tube. -/
theorem coreShift_toThickening {ε : ℝ} (hε : 0 < ε) (p : (Circle × Circle) × ℝ) :
    (coreShift hτ hi (isRadialProfile_tubeProfile.const_mul hε) (toThickening p) : M) =
      τ (p.1.1, Real.exp (-level ε p.2) • (p.1.2 : ℂ)) := by
  refine congrArg τ (Prod.ext rfl ?_)
  have hr := Canon.SolidTorus.shellRadius_pos (unitHeight p.2).2
  show ((ε * tubeProfile ‖(Canon.SolidTorus.shell (toThickening p)).2‖) /
    ‖(Canon.SolidTorus.shell (toThickening p)).2‖) • _ = _
  rw [Canon.SolidTorus.norm_shell_snd, exp_neg_level hε]
  show _ • Canon.SolidTorus.shellRadius (unitHeight p.2) • (p.1.2 : ℂ) = _
  rw [smul_smul]
  congr 1
  exact div_mul_cancel₀ _ hr.ne'

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P] [T2Space P]
  [BoundarylessManifold J P] {o' : Manifold.Orientation J P}
  {oP : Canon.ManifoldOrientation J P} (hoP : o'.toOther = oP)
  {ι : coreComplement τ → P} (hι : ContMDiff I J ∞ ι) (hιi : Injective ι)
  (hιo : Canon.IsOrientationPreserving (o.restrict (coreComplement τ)) oP ι)
  {e : (Circle × Circle) × ℝ → P} (he : IsCollarOfEnd Surface.torusOrientation o' e)
  (hval : ∀ (p : (Circle × Circle) × ℝ) (x : coreComplement τ),
    (x : M) = τ (p.1.1, Real.exp (-p.2) • (p.1.2 : ℂ)) → ι x = e p)
  {R : Type*} [CommRing R] {A : Rˣ}
  (Ψ : Canon.SkeinModule oP R A →ₗ[R] SkeinModule o' R A)
  (hΨ : ∀ L K, linkClass L = Quotient.mk (FramedLink.isotopySetoid J P) K →
    Ψ (Canon.SkeinModule.mk oP R A L) = SkeinModule.mk o' R A K)

omit [I.Boundaryless] [T2Space P] [BoundarylessManifold J P] in
include hτ hi ho hoP hι hιo hval in
/-- A collar of the end for one of the two orientations is one for the orientation that the
embedding of the complement of the core preserves. -/
theorem isCollarOfEnd_of_or
    (h : IsCollarOfEnd Surface.torusOrientation o' e ∨
      IsCollarOfEnd Surface.torusOrientation (-o') e) :
    IsCollarOfEnd Surface.torusOrientation o' e := by
  subst hoP
  refine h.resolve_right fun he => ?_
  have hp := isRadialProfile_tubeProfile.const_mul one_pos
  have hsm := Canon.SolidTorus.contMDiff_coreShift hτ hi hp
  have hso := Canon.SolidTorus.isOrientationPreserving_coreShift hτ hi ho hp
  rw [← TorusThreaded.toOther_torusOrientation] at hso
  have hj : (fun p : (Circle × Circle) × ℝ => e (p.1, level 1 p.2)) =
      ι ∘ coreShift hτ hi hp ∘ toThickening := funext fun p =>
    (hval (p.1, level 1 p.2) _ (coreShift_toThickening hτ hi one_pos p)).symm
  have h1 := Collar.preserves_level he.1.contMDiff he.2.2.1 (contDiff_level 1) (deriv_level_pos 1)
    ((1, 1), 0)
  rw [hj] at h1
  refine Manifold.Orientation.PreservesAt.not_neg ?_ h1
  refine (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 ?_
  have hs := hsm.comp OtherBridge.contMDiff_toThickening
  exact Canon.PreservesOrientationAt.comp (hιo _) (Canon.PreservesOrientationAt.comp (hso _)
    (OtherBridge.isOrientationPreserving_toThickening _ _) (hsm.mdifferentiableAt (by simp))
    (OtherBridge.contMDiff_toThickening.mdifferentiableAt (by simp)))
    (hι.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))

include hoP hval hΨ in
/-- **Skeins next to the core**: for a homomorphism of skein modules that thickens links, the
operator that puts a link of the torus next to the core becomes the action of its thickening along
the collar. -/
theorem hom_map_coreUnion_mk
    {N : Canon.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Canon.Torus × Canon.openUnitInterval)}
    {N' : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((Circle × Circle) × ℝ)}
    (hN : thickeningClass N = Quotient.mk _ N')
    (x : Canon.SkeinModule (o.restrict (coreComplement τ)) R A) :
    Ψ (Canon.SkeinModule.map R A hι hιi hιo
        (coreUnion hτ hi ho R A (Canon.SkeinAlgebra.mk _ R A N) x)) =
      collarAction he R A (SkeinModule.mk _ R A N')
        (Ψ (Canon.SkeinModule.map R A hι hιi hιo x)) := by
  subst hoP
  induction x using Canon.SkeinModule.induction_on with
  | h0 => simp only [map_zero]
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | hmk r F =>
  simp only [map_smul]
  congr 1
  obtain ⟨ε, hε, hε1, hF⟩ := exists_pos_forall_notMem hτ F
  have hlog : 0 ≤ -Real.log ε := neg_nonneg.2 (Real.log_nonpos hε.le hε1)
  -- the link of the torus inside the thin tube
  set s := coreShift hτ hi (isRadialProfile_tubeProfile.const_mul hε) with hs
  have hsm := Canon.SolidTorus.contMDiff_coreShift hτ hi
    (isRadialProfile_tubeProfile.const_mul hε)
  have hsi := Canon.SolidTorus.coreShift_injective hτ hi
    (isRadialProfile_tubeProfile.const_mul hε)
  have hso := Canon.SolidTorus.isOrientationPreserving_coreShift hτ hi ho
    (isRadialProfile_tubeProfile.const_mul hε)
  let j : (Circle × Circle) × ℝ → P := fun p => e (p.1, level ε p.2)
  have hjs : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) J ∞ j :=
    Collar.contMDiff_level he.1.contMDiff (contDiff_level ε)
  have hji : Injective j := Collar.injective_level he.2.1 (deriv_level_pos ε)
  have hjo : (thickenedOrientation Surface.torusOrientation).Preserves o' j :=
    Collar.preserves_level he.1.contMDiff he.2.2.1 (contDiff_level ε) (deriv_level_pos ε)
  have hjo' := ((thickenedOrientation Surface.torusOrientation).preserves_toOther_iff o' j).2 hjo
  have hjs' : ι ∘ s = j ∘ fromThickening := funext fun q => by
    have h := coreShift_toThickening hτ hi hε (fromThickening q)
    rw [OtherBridge.toThickening_fromThickening] at h
    exact hval ((fromThickening q).1, level ε (fromThickening q).2) (s q) h
  -- the points of the collar at great heights lie in the thin tube
  have hthin : ∀ (p : (Circle × Circle) × ℝ), -Real.log ε ≤ p.2 → ∀ x : coreComplement τ,
      (x : M) = τ (p.1.1, Real.exp (-p.2) • (p.1.2 : ℂ)) → x ∉ F.image := fun p hp x hx hxF => by
    refine hF _ ?_ ⟨x, hxF, hx⟩
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_log hε]
    exact Real.exp_le_exp.2 (by linarith)
  have hd : Disjoint (N.map hsm hsi hso.injective_mfderiv).image F.image := by
    rw [Canon.FramedLink.image_map]
    refine disjoint_left.2 ?_
    rintro _ ⟨q, -, rfl⟩
    have h := coreShift_toThickening hτ hi hε (fromThickening q)
    rw [OtherBridge.toThickening_fromThickening] at h
    exact hthin ((fromThickening q).1, level ε (fromThickening q).2) (neg_log_lt_level _ _).le _ h
  rw [Canon.SolidTorus.coreUnion_mk hτ hi ho R A N hε (fun p hp => hF p hp.le)
    (Canon.FramedLink.support_union _ _ hd), Canon.SkeinModule.map_mk, Canon.SkeinModule.map_mk]
  set K := F.map hι hιi hιo.injective_mfderiv with hK
  -- an open set around the link of the manifold, off the thin tube
  have hcl : IsClosed (e '' {p | -Real.log ε ≤ p.2}) := by
    have h := (he.raise hlog).2.2.2
    have h' : (fun p : (Circle × Circle) × ℝ => e (p.1, p.2 + -Real.log ε)) '' {p | 0 ≤ p.2} =
        e '' {p | -Real.log ε ≤ p.2} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨(p.1, p.2 + -Real.log ε),
          show -Real.log ε ≤ p.2 + -Real.log ε from le_add_of_nonneg_left hp, rfl⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨(p.1, p.2 - -Real.log ε), show 0 ≤ p.2 - -Real.log ε from sub_nonneg.2 hp,
          congrArg e (Prod.ext rfl (sub_add_cancel _ _))⟩
    rwa [h'] at h
  have hKW : K.image ⊆ (e '' {p | -Real.log ε ≤ p.2})ᶜ := by
    rw [hK, Canon.FramedLink.image_map]
    rintro _ ⟨y, hy, rfl⟩ ⟨p, hp, hpy⟩
    have hne : (Real.exp (-p.2) • (p.1.2 : ℂ)) ≠ 0 :=
      smul_ne_zero (Real.exp_pos _).ne' (Circle.coe_ne_zero _)
    have h := hval p ⟨_, Canon.SolidTorus.apply_mem_coreComplement hτ.continuous hi
      (p := (p.1.1, Real.exp (-p.2) • (p.1.2 : ℂ))) hne⟩ rfl
    exact hthin p hp _ rfl (hιi (h.trans hpy) ▸ hy)
  have hjW : range j ⊆ e '' {p | -Real.log ε ≤ p.2} := by
    rintro _ ⟨p, rfl⟩
    exact ⟨(p.1, level ε p.2), (neg_log_lt_level ε p.2).le, rfl⟩
  have hKj : Disjoint K.image (range j) :=
    disjoint_left.2 fun x hx hx' => hKW hx (hjW hx')
  obtain ⟨F', hF', hU⟩ := OtherBridge.exists_unionRight_mk_eq_of_hom Ψ hΨ hjs hji hjo' K hKj
    hcl.isOpen_compl hKW (disjoint_compl_right.mono_left hjW)
  -- the link of the manifold alone
  have hΨK : Ψ (Canon.SkeinModule.mk _ R A K) = SkeinModule.mk o' R A F' := by
    have h := hU _ ∅ (OtherBridge.thickeningClass_emptyLink (I := (𝓡 1).prod (𝓡 1))
      (F := Circle × Circle))
    rw [Canon.SkeinModule.unionMap_mk, SkeinModule.unionRight_mk hjs hji hjo hF'] at h
    rw [← show (((∅ : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((Circle × Circle) × ℝ)).map j :
      FramedLink J P).union F') = F' from FramedLink.ext (by
        rw [FramedLink.coe_map_union hjs hji hjo _ hF', FramedLink.coe_empty, image_empty,
          empty_union]), ← h]
    refine congrArg Ψ (Canon.SkeinModule.mk_eq_mk_of_isIsotopic
      (Canon.FramedLink.isIsotopic_of_support_eq ?_))
    have he : (Canon.FramedLink.emptyLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
        ((Circle × Circle) × Canon.openUnitInterval)).support = ∅ := by
      simp [Canon.FramedLink.support, Canon.FramedLink.emptyLink]
    simp only [Canon.FramedLink.support_union, Canon.FramedLink.support_map, he, image_empty,
      empty_union]
  -- both links together
  have hΨU := hU _ _ hN
  rw [Canon.SkeinModule.unionMap_mk, SkeinModule.unionRight_mk hjs hji hjo hF'] at hΨU
  refine (congrArg Ψ (Canon.SkeinModule.mk_eq_mk_of_isIsotopic
    (Canon.FramedLink.isIsotopic_of_support_eq ?_))).trans (hΨU.trans ?_)
  · simp only [hK, Canon.FramedLink.support_union, Canon.FramedLink.support_map, image_union,
      image_image]
    congr 1
    refine image_congr fun v _ => ?_
    rw [← tangentMap_comp_at v (hι.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp)),
      ← tangentMap_comp_at v (hjs.mdifferentiableAt (by simp))
        (OtherBridge.contMDiff_fromThickening.mdifferentiableAt (by simp)), ← hjs']
  -- the action of the other part of the library, at a great height
  have hc : (1 : ℝ) ≤ -Real.log ε + 1 := by linarith
  have hS : e '' {p | p.2 ∈ Ioi (-Real.log ε)} ⊆ range j := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨t, ht⟩ := exists_level_eq (show -Real.log ε < p.2 from hp)
    exact ⟨(p.1, t), congrArg e (Prod.ext rfl ht)⟩
  obtain ⟨G, hG, hact⟩ := he.exists_collarAction_mk_level R A hc N' (L₂ := F')
    (hF'.mono_left ((image_mono fun p hp => show -Real.log ε < p.2 from
      (lt_add_one _).trans_le hp).trans hS))
  rw [hΨK, hact]
  refine Collar.mk_eq_of_level_family R A he.1.contMDiff he.2.1 he.2.2.1 (contDiff_level ε)
    (Collar.contDiff_lift_add _) (deriv_level_pos ε) (Collar.deriv_lift_add_pos _)
    (S := Ioi (-Real.log ε)) (fun u t => ?_) (hF'.mono_left hS) N'
    (FramedLink.coe_map_union hjs hji hjo N' hF') hG
  have h1 := Collar.one_lt_lift t
  have := Height.lt_mix (h₁ := fun t => Collar.lift t + (-Real.log ε + 1)) (neg_log_lt_level ε t)
    (show -Real.log ε < Collar.lift t + (-Real.log ε + 1) by linarith) u
  show -Real.log ε < _
  linarith

end General

end Published3.Links.CoreUnion
