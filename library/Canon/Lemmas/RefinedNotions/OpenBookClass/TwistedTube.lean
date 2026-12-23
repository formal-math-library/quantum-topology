/-
Dual tubes from a twist along the core of a solid torus.
-/
import Canon.Lemmas.Knot.ThinnedTube
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.TwistedBook

/-!
# Solid tori glued with a twist along the core

Two manifolds have the same points off solid tori, and on the boundary the identification is a twist
along the core, once against the angle.  Then it is changed in the tori to a linear twist, so that
the second manifold is a surgery on the first one, along the core run backwards and turned once.

## Main results

* `RefinedNotions.OpenBookClass.exists_dualTube_of_twist`
-/

open Set Function Filter Topology Manifold Knot Knot.Tube FloerAnalysis
open FurtherProofs.ContactClass (backTurn preservesOrientation_backTurn)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- The argument of an exponential. -/
theorem exists_arg_exp_eq (z : ℂ) : ∃ k : ℤ, (Complex.exp z).arg = z.im + k * (2 * Real.pi) :=
  ⟨-toIocDiv Real.two_pi_pos (-Real.pi) z.im, by
    rw [Complex.arg_exp, toIocMod, zsmul_eq_mul, Int.cast_neg, neg_mul, sub_eq_add_neg]⟩

/-- A shear of the polar coordinates along the core. -/
def coreShear (γ : ℂ → ℝ) (q : ℝ × ℂ) : ℝ × ℂ :=
  (q.1 - q.2.im + γ (Complex.exp q.2), q.2)

variable {γ : ℂ → ℝ}

/-- The shear is smooth. -/
theorem contDiff_coreShear (hγ : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ (coreShear γ) :=
  ((contDiff_fst.sub (Complex.imCLM.contDiff.comp contDiff_snd)).add
    (hγ.comp contDiff_snd.cexp)).prodMk contDiff_snd

/-- The shear has determinant one. -/
theorem det_fderiv_coreShear (hγ : ContDiff ℝ ∞ γ) (q : ℝ × ℂ) :
    (fderiv ℝ (coreShear γ) q).det = 1 := by
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) q :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℂ => γ (Complex.exp p.2) - p.2.im)
      ((fderiv ℝ (fun z : ℂ => γ (Complex.exp z) - z.im) q.2).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) q :=
    (((hγ.comp Complex.contDiff_exp).sub Complex.imCLM.contDiff).differentiable
      (by simp) q.2).hasFDerivAt.comp q hasFDerivAt_snd
  have h3 : HasFDerivAt (coreShear γ) _ q :=
    ((h1.add h2).prodMk hasFDerivAt_snd).congr_of_eventuallyEq (Eventually.of_forall fun p => by
      simp only [coreShear, Pi.add_apply]
      congr 1
      ring)
  rw [h3.fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]

/-- The tube run backwards and turned once in the coordinates of the dual knot. -/
theorem backTurn_dualPolarMap {M : BasedThreeManifold} {L : Link (𝓡 3) M.carrier 1} (T : Tube L)
    (q : ℝ × ℂ) :
    backTurn T 0 (dualPolarMap (dualTurn q)) = T 0 (q.1 - q.2.im, Complex.exp q.2) := by
  rw [dualTurn_apply, dualPolarMap, backTurn, twist_apply, rev_apply, neg_sub, map_mul,
    ← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add]
  congr 3
  apply Complex.ext <;> simp

variable {X X' : BasedThreeManifold} {K : Link (𝓡 3) X.carrier 1} {K' : Link (𝓡 3) X'.carrier 1}
  {S : Tube K} {S' : Tube K'} {ι : X.carrier → X'.carrier} {β : ℂ → ℝ}

/-- **Solid tori glued with a twist along the core** are dual.  Nothing is changed off a closed tube
that contains the dual one. -/
theorem exists_dualTube_of_twist (hS : S.PreservesOrientation X.orientation)
    (hS' : S'.PreservesOrientation X'.orientation) (hι : Bijective ι)
    (hd : ∀ q ∉ S.closedTube, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι q)
    (ho : ∀ q ∉ S.closedTube, X.orientation.PreservesAt X'.orientation ι q)
    (hr : ∀ q, ι q ∈ range (S' 0) ↔ q ∈ range (S 0)) (hβ : ∀ w, 1 ≤ ‖w‖ → ContDiffAt ℝ ∞ β w)
    (hιS : ∀ (s : ℝ) (z : ℂ), 0 < z.re → ι (S 0 (s, Complex.exp z)) =
      S' 0 (s - z.im + β (Complex.exp z), Complex.exp z))
    (hb : ι X.basepoint = X'.basepoint) (hbS : X.basepoint ∉ range (S 0)) :
    ∃ (E : DualTube X' X (backTurn (S'.squeeze (fun _ => 1) fun _ => zero_le_one)))
      (V : Tube E.knot), (∀ p, V 0 p ∈ range (S 0)) ∧ (∀ p, E.tube 0 p ∈ V.closedTube) ∧
        ∀ q ∉ V.closedTube, E.toBase q = ι q := by
  classical
  -- the angle of the twist, which is linear near the core
  let γ : ℂ → ℝ := fun w => Real.smoothTransition (Complex.normSq w - 1) * β w
  have hγ : ContDiff ℝ ∞ γ := contDiff_iff_contDiffAt.2 fun w => by
    rcases lt_or_ge ‖w‖ 1 with hw | hw
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with v hv
      have hv : ‖v‖ < 1 := hv
      simp only [γ]
      rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg v]
    · have h1 : ContDiff ℝ ∞ fun w : ℂ => Complex.normSq w - 1 := by
        simp only [Complex.normSq_eq_norm_sq]
        exact (contDiff_norm_sq ℝ).sub contDiff_const
      exact (Real.smoothTransition.contDiff.comp h1).contDiffAt.mul (hβ w hw)
  let F : ℝ × ℂ → X'.carrier := fun p => S' 0 (p.1 + (γ p.2 - Complex.arg p.2), p.2)
  have hF : ∀ t w, F (t + 2 * Real.pi, w) = F (t, w) := fun t w => by
    simp only [F]
    rw [add_right_comm]
    exact S'.periodic 0 _ w
  let f : X.carrier → X'.carrier := fun q => if q ∈ range (S 0) then S.dualDescend F q else ι q
  have hfS : ∀ p, f (S 0 p) = F p := fun p =>
    (if_pos (mem_range_self p)).trans (S.dualDescend_apply hF p)
  have hfP : ∀ q, f (S 0 (dualPolarMap q)) = S' 0 (dualPolarMap (coreShear γ q)) := fun q => by
    obtain ⟨k, hk⟩ := exists_arg_exp_eq q.2
    rw [hfS]
    refine S'.apply_eq_iff.2 ⟨rfl, rfl, -k, ?_⟩
    simp only [dualPolarMap, coreShear, hk]
    push_cast
    ring
  have hP : ∀ q, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (S 0 ∘ dualPolarMap) q ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
        X.orientation (S 0 ∘ dualPolarMap) q := fun q => by
    have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt X.orientation (S 0 ∘ dualPolarMap) q :=
      (hS 0 _).comp (Manifold.Orientation.preservesAt_ofModel_of_det_pos _
        (det_fderiv_dualPolarMap_pos q)) ((S.contMDiff_self 0).mdifferentiableAt (by simp))
        (contDiff_dualPolarMap.contMDiff.mdifferentiableAt (by simp))
    exact ⟨h1.isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint (Eventually.of_forall
      fun _ => ((S.contMDiff_self 0).comp contDiff_dualPolarMap.contMDiff).contMDiffAt), h1⟩
  -- off the tori nothing is changed
  have hfι : ∀ q ∉ (S.scale 2 two_ne_zero).closedTube, f q = ι q := fun q hq => by
    by_cases hqS : q ∈ range (S 0)
    · obtain ⟨⟨s, w⟩, rfl⟩ := hqS
      have hw : 2 < ‖w‖ := by
        by_contra! hw
        exact hq (S.apply_mem_closedTube_scale two_ne_zero 0 s (by rwa [abs_two]))
      have hw0 : w ≠ 0 := norm_pos_iff.1 (two_pos.trans hw)
      have h1 := hιS s (Complex.log w) (by
        rw [Complex.log_re]
        exact Real.log_pos (one_lt_two.trans hw))
      rw [Complex.exp_log hw0] at h1
      rw [hfS, h1]
      simp only [F, γ]
      rw [Real.smoothTransition.one_of_one_le, one_mul, Complex.log_im]
      · congr 2
        ring
      · rw [Complex.normSq_eq_norm_sq]
        nlinarith
    · exact if_neg hqS
  have hev : ∀ q ∉ range (S 0), q ∉ (S.scale 2 two_ne_zero).closedTube := fun q hq hc => hq <| by
    obtain ⟨p, -, rfl⟩ := (S.scale 2 two_ne_zero).mem_closedTube_iff_one.1 hc
    rw [S.scale_apply]
    exact mem_range_self _
  have hbij : Bijective f := by
    have hmem : ∀ q, f q ∈ range (S' 0) ↔ q ∈ range (S 0) := fun q => by
      by_cases hq : q ∈ range (S 0)
      · refine iff_of_true ?_ hq
        obtain ⟨p, rfl⟩ := hq
        rw [hfS]
        exact mem_range_self _
      · rw [hfι q (hev q hq), hr]
    refine ⟨fun q q' he => ?_, fun y => ?_⟩
    · by_cases hq : q ∈ range (S 0)
      · obtain ⟨⟨s', w'⟩, rfl⟩ := (hmem q').1 (he ▸ (hmem q).2 hq)
        obtain ⟨⟨s, w⟩, rfl⟩ := hq
        rw [hfS, hfS] at he
        obtain ⟨-, hw, k, hk⟩ := S'.apply_eq_iff.1 he
        obtain rfl : w = w' := hw
        exact S.apply_eq_iff.2 ⟨rfl, rfl, k, by linarith⟩
      · have hq' : q' ∉ range (S 0) := fun h => hq ((hmem q).1 (he ▸ (hmem q').2 h))
        rw [hfι q (hev q hq), hfι q' (hev q' hq')] at he
        exact hι.1 he
    · by_cases hy : y ∈ range (S' 0)
      · obtain ⟨⟨s, w⟩, rfl⟩ := hy
        refine ⟨S 0 (s - (γ w - Complex.arg w), w), ?_⟩
        rw [hfS]
        simp only [F, sub_add_cancel]
      · obtain ⟨q, rfl⟩ := hι.2 y
        exact ⟨q, hfι q (hev q fun h => hy ((hr q).2 h))⟩
  -- off the core the map is smooth and keeps the orientation
  have hsm : ∀ y ∉ range (K 0), ContMDiffAt (𝓡 3) (𝓡 3) ∞ f y ∧
      X.orientation.PreservesAt X'.orientation f y := fun y hy => by
    by_cases hyS : y ∈ range (S 0)
    · obtain ⟨p, rfl⟩ := hyS
      obtain ⟨q, rfl⟩ : ∃ q, dualPolarMap q = p :=
        ⟨_, dualPolarMap_log fun h => hy (S.apply_mem_range_core_iff.2 h)⟩
      have h1 : f ∘ S 0 ∘ dualPolarMap = S' 0 ∘ dualPolarMap ∘ coreShear γ := funext hfP
      have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (f ∘ S 0 ∘ dualPolarMap) q := by
        rw [h1]
        exact ((S'.contMDiff_self 0).comp
          (contDiff_dualPolarMap.comp (contDiff_coreShear hγ)).contMDiff).contMDiffAt
      have h3 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f (S 0 (dualPolarMap q)) :=
        (hP q).1.contMDiffAt_comp_iff.1 h2
      refine ⟨h3, (hP q).2.of_comp_right ?_ (h3.mdifferentiableAt (by simp))
        ((hP q).1.contMDiffAt.mdifferentiableAt (by simp))⟩
      rw [h1]
      refine (hS' 0 _).comp (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
        ((S'.contMDiff_self 0).mdifferentiableAt (by simp))
        ((contDiff_dualPolarMap.comp (contDiff_coreShear hγ)).contMDiff.mdifferentiableAt (by simp))
      rw [fderiv_comp q (contDiff_dualPolarMap.differentiable (by simp) _)
        ((contDiff_coreShear hγ).differentiable (by simp) q), ContinuousLinearMap.det,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      exact mul_pos (det_fderiv_dualPolarMap_pos _)
        (one_pos.trans_eq (det_fderiv_coreShear hγ q).symm)
    · have h1 : f =ᶠ[𝓝 y] ι := by
        filter_upwards [(S.scale 2 two_ne_zero).isClosed_closedTube.isOpen_compl.mem_nhds
          (hev y hyS)] with q hq using hfι q hq
      have h2 : y ∉ S.closedTube := fun h =>
        hyS ((S.mem_closedTube_iff_one.1 h).imp fun _ hp => hp.2)
      exact ⟨(hd y h2).contMDiffAt.congr_of_eventuallyEq h1,
        (ho y h2).congr_of_eventuallyEq h1.symm⟩
  refine ⟨{
    knot := K
    tube := S.squeeze (fun _ => 1) fun _ => zero_le_one
    preservesOrientation := Export.SphereGluing.preservesOrientation_squeeze hS _ _
    toBase := Equiv.ofBijective f hbij
    toBase_dualPolarMap := fun q => ?_
    toBase_mem_core_iff := fun y => ?_
    contMDiffAt_toBase := fun y hy => (hsm y hy).1
    preservesAt_toBase := fun y hy => (hsm y hy).2
    toBase_basepoint := (hfι _ (hev _ hbS)).trans hb }, S.scale 2 two_ne_zero, fun p => ?_,
    fun p => ?_, hfι⟩
  · rw [backTurn_dualPolarMap, squeeze_apply, Equiv.ofBijective_apply, dualPolarMap, squeeze_apply,
      hfS]
    obtain ⟨k, hk⟩ := exists_arg_exp_eq q.2
    have h1 := mul_normSq_radialShrink_lt zero_le_one (Complex.exp q.2)
    have h2 : (radialShrink 1 (Complex.exp q.2)).arg = (Complex.exp q.2).arg := by
      rw [radialShrink, Complex.real_smul, Complex.arg_real_mul]
      exact inv_pos.2 (Real.sqrt_pos.2 (by linarith [Complex.normSq_nonneg (Complex.exp q.2)]))
    refine S'.apply_eq_iff.2 ⟨rfl, rfl, -k, ?_⟩
    simp only [γ]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), h2, hk]
    push_cast
    ring
  · rw [FurtherProofs.ContactClass.range_reverse, Equiv.ofBijective_apply]
    by_cases hy : y ∈ range (S 0)
    · obtain ⟨p, rfl⟩ := hy
      rw [hfS, S'.apply_mem_range_core_iff, S.apply_mem_range_core_iff]
    · have h1 : ∀ {N : BasedThreeManifold} {L : Link (𝓡 3) N.carrier 1} (T : Tube L),
          range (L 0) ⊆ range (T 0) := fun T => by
        rintro _ ⟨t, rfl⟩
        exact ⟨(t, 0), T.core 0 t⟩
      rw [hfι y (hev y hy)]
      exact iff_of_false (fun h => hy ((hr y).1 (h1 S' h))) fun h => hy (h1 S h)
  · rw [S.scale_apply]
    exact mem_range_self _
  · refine S.apply_mem_closedTube_scale two_ne_zero 0 p.1 ?_
    have h1 := mul_normSq_radialShrink_lt zero_le_one p.2
    rw [one_mul, Complex.normSq_eq_norm_sq] at h1
    rw [abs_two]
    nlinarith [norm_nonneg (radialShrink 1 p.2)]

end RefinedNotions.OpenBookClass

end
