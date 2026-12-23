import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Handle
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.LevelDisc
import Canon.Other.Proofs.Lemmas.Topology.SphereDegree
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The spanning disc of a vertical cylinder

An open embedding of `ℂ × ℝ` in space that is a local diffeomorphism outside a thinner vertical
cylinder carries the wall `‖z‖ = 1` onto a smooth surface, and the loop theorem gives a smooth disc
inside the cylinder whose rim winds around the wall.

## Main results

* `Canon.Smoothing.exists_wallDisc`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The profile of the height: the identity near zero, constant beyond one half. -/
private def heightProfile (s : ℝ) : ℝ :=
  s + Real.smoothTransition (4 * s - 1) * (1 - s)

private theorem contDiff_heightProfile : ContDiff ℝ ∞ heightProfile :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul (contDiff_const.sub contDiff_id))

private theorem heightProfile_of_le {s : ℝ} (hs : s ≤ 1 / 4) : heightProfile s = s := by
  rw [heightProfile, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

private theorem heightProfile_of_ge {s : ℝ} (hs : 1 / 2 ≤ s) : heightProfile s = 1 := by
  rw [heightProfile, Real.smoothTransition.one_of_one_le (by linarith), one_mul, add_sub_cancel]

private theorem heightProfile_nonneg_iff {s : ℝ} : 0 ≤ heightProfile s ↔ 0 ≤ s := by
  constructor
  · intro h
    by_contra hs
    rw [not_le] at hs
    rw [heightProfile_of_le (by linarith)] at h
    linarith
  · intro hs
    have h0 := Real.smoothTransition.nonneg (4 * s - 1)
    have h1 := Real.smoothTransition.le_one (4 * s - 1)
    unfold heightProfile
    nlinarith

private theorem heightProfile_eq_zero_iff {s : ℝ} : heightProfile s = 0 ↔ s = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [heightProfile_of_le (by linarith), h]⟩
  by_contra hs
  have h0 := heightProfile_nonneg_iff.1 h.ge
  rcases le_or_gt s (1 / 4) with h4 | h4
  · exact hs ((heightProfile_of_le h4).symm.trans h)
  · have h1 := Real.smoothTransition.le_one (4 * s - 1)
    have h2 := Real.smoothTransition.nonneg (4 * s - 1)
    unfold heightProfile at h
    nlinarith

/-- The height in a vertical cylinder, positive inside the wall `‖z‖ = 1`. -/
private def wallHeight (x : ℂ × ℝ) : ℝ :=
  heightProfile (1 - ‖x.1‖ ^ 2)

private lemma contDiff_wallHeight : ContDiff ℝ ∞ wallHeight :=
  contDiff_heightProfile.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst))

/-- At a point of the wall the differential of the height sees the horizontal radial part only. -/
private lemma fderiv_wallHeight {x : ℂ × ℝ} (hx : ‖x.1‖ = 1) (v : ℂ × ℝ) :
    fderiv ℝ wallHeight x v = -(2 * (conj x.1 * v.1).re) := by
  have h1 : wallHeight =ᶠ[𝓝 x] fun y => 1 - ‖y.1‖ ^ 2 := by
    have hc : ContinuousAt (fun y : ℂ × ℝ => 1 - ‖y.1‖ ^ 2) x := by fun_prop
    filter_upwards [hc.eventually (eventually_le_nhds (show (1 : ℝ) - ‖x.1‖ ^ 2 < 1 / 4 by
      rw [hx]; norm_num))] with y hy
    exact heightProfile_of_le hy
  have h2 : HasFDerivAt (fun y : ℂ × ℝ => 1 - ‖y.1‖ ^ 2) _ x :=
    ((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.norm_sq).const_sub 1
  rw [h1.fderiv_eq, h2.fderiv]
  simp [Complex.inner]
  ring

/-- An open embedding of `ℂ × ℝ` in space, regular outside the cylinder of radius one half, has a
smooth disc inside the wall of radius one, at heights less than one, with regular rim in the wall
which is not null-homotopic in the punctured plane. -/
theorem exists_wallDisc {h : ℂ × ℝ → E3} (hh : IsOpenEmbedding h)
    (hreg : ∀ x : ℂ × ℝ, 1 / 2 ≤ ‖x.1‖ → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ h x) :
    ∃ (O : Set E3) (G : E3 → ℝ) (φ : closedBall (0 : ℂ) 1 → E3),
      IsOpen O ∧ ContDiffOn ℝ ∞ G O ∧ Continuous φ ∧ Injective φ ∧
      range φ = {y | y ∈ O ∧ G y = 0 ∧ y ∈ h '' {x | ‖x.1‖ ≤ 1 ∧ |x.2| < 1}} ∧
      (∀ p, φ p ∈ h '' {x : ℂ × ℝ | ‖x.1‖ < 1} ↔ ‖(p : ℂ)‖ < 1) ∧
      (∀ y ∈ range φ, fderiv ℝ G y ≠ 0) ∧
      (∀ x : ℂ × ℝ, h x ∈ range φ → ‖x.1‖ = 1 →
        ∃ a b : ℝ, fderiv ℝ (G ∘ h) x (a • (Complex.I * x.1), b) ≠ 0) ∧
      ∃ δ : C(sphere (0 : ℂ) 1, {w : ℂ // w ≠ 0}), ¬ δ.Nullhomotopic ∧
        ∀ z : sphere (0 : ℂ) 1, ∃ x : ℂ × ℝ,
          h x = φ ⟨z, sphere_subset_closedBall z.2⟩ ∧
            (δ z : ℂ) = Real.exp x.2 • x.1 := by
  classical
  set e := hh.toOpenPartialHomeomorph h with he
  have hel : ∀ x, e.symm (h x) = x := fun x => by
    simp [he, hh.toOpenPartialHomeomorph_left_inv]
  set S : Set (ℂ × ℝ) := {x | ‖x.1‖ < 3 / 2 ∧ |x.2| < 1}
  set W := h '' S
  have hW : IsOpen W := hh.isOpenMap _ ((isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const))
  set H : E3 → ℝ := fun y => wallHeight (e.symm y)
  have hHh : ∀ x, H (h x) = wallHeight x := fun x => by simp only [H, hel]
  -- `h` has a smooth inverse where it is regular
  have hinv : ∀ x : ℂ × ℝ, 1 / 2 ≤ ‖x.1‖ → ContDiffAt ℝ ∞ e.symm (h x) := fun x hx => by
    refine ((hreg x hx).localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contDiffAt
    filter_upwards [(hreg x hx).localInverse_eventuallyEq_right] with y hy
    have hy' : h ((hreg x hx).localInverse y) = y := hy
    conv_lhs => rw [← hy', hel]
  have hH : ∀ y ∈ W, ContDiffAt ℝ ∞ H y := by
    rintro _ ⟨x, -, rfl⟩
    by_cases hx : 1 / 2 ≤ ‖x.1‖
    · exact contDiff_wallHeight.contDiffAt.comp _ (hinv x hx)
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      have ho : IsOpen (h '' {x : ℂ × ℝ | ‖x.1‖ < 1 / 2}) :=
        hh.isOpenMap _ (isOpen_lt continuous_fst.norm continuous_const)
      filter_upwards [ho.mem_nhds ⟨x, not_le.1 hx, rfl⟩] with y hy
      obtain ⟨x', hx', rfl⟩ := hy
      have hx'' : ‖x'.1‖ < 1 / 2 := hx'
      rw [hHh]
      exact heightProfile_of_ge (by nlinarith [norm_nonneg x'.1])
  have hsign : ∀ x : ℂ × ℝ, (0 ≤ H (h x) ↔ ‖x.1‖ ≤ 1) ∧ (H (h x) = 0 ↔ ‖x.1‖ = 1) := fun x => by
    rw [hHh, wallHeight, heightProfile_nonneg_iff, heightProfile_eq_zero_iff, sub_nonneg,
      sub_eq_zero, eq_comm (a := (1 : ℝ)), pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      sq_le_one_iff₀ (norm_nonneg _)]
    exact ⟨Iff.rfl, Iff.rfl⟩
  -- the differential of the height along the wall
  have hdH : ∀ x : ℂ × ℝ, ‖x.1‖ = 1 → |x.2| < 1 → ∀ v : ℂ × ℝ,
      fderiv ℝ H (h x) (fderiv ℝ h x v) = -(2 * (conj x.1 * v.1).re) := fun x hx hx2 v => by
    have hd : DifferentiableAt ℝ h x :=
      (hreg x (by linarith)).contMDiffAt.contDiffAt.differentiableAt (by simp)
    have hHd : DifferentiableAt ℝ H (h x) :=
      (hH _ ⟨x, ⟨by rw [hx]; norm_num, hx2⟩, rfl⟩).differentiableAt
      (by simp)
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp x hHd hd,
      show H ∘ h = wallHeight from funext hHh, fderiv_wallHeight hx]
  have hHreg : ∀ y ∈ W, H y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y ≠ 0 := by
    rintro _ ⟨x, hxS, rfl⟩ h0 hd
    have hx := (hsign x).2.1 h0
    rw [mfderiv_eq_fderiv] at hd
    have := hdH x hx hxS.2 (x.1, 0)
    rw [hd] at this
    have h1 : (conj x.1 * x.1).re = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hx, one_pow]
    have h2 : (0 : ℝ) = -(2 * (conj x.1 * x.1).re) := this
    rw [h1] at h2
    linarith
  -- the disc and the loop to which the loop theorem applies
  set L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  set F : EuclideanSpace ℝ (Fin 2) → E3 := fun p => h (L p, 0)
  have hFc : Continuous F := hh.continuous.comp (L.continuous.prodMk continuous_const)
  have hFW : MapsTo F (closedBall 0 1) {y | y ∈ W ∧ 0 ≤ H y} := fun p hp => by
    have hp1 : ‖L p‖ ≤ 1 := by rw [L.norm_map]; exact mem_closedBall_zero_iff.1 hp
    refine ⟨⟨_, ⟨?_, by simp⟩, rfl⟩, (hsign _).1.2 hp1⟩
    show ‖L p‖ < 3 / 2
    linarith
  let γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {y // y ∈ W ∧ H y = 0}) :=
    ⟨fun p => ⟨F p, (hFW (sphere_subset_closedBall p.2)).1, (hsign _).2.2 (by
      rw [L.norm_map]; exact mem_sphere_zero_iff_norm.1 p.2)⟩,
      (hFc.comp continuous_subtype_val).subtype_mk _⟩
  have hlev : ∀ y : {y // y ∈ W ∧ H y = 0}, h (e.symm y) = y ∧ ‖(e.symm y).1‖ = 1 ∧
      |(e.symm y).2| < 1 := fun ⟨y, ⟨x, hxS, hxy⟩, h0⟩ => by
    subst hxy
    rw [hel]
    exact ⟨rfl, (hsign x).2.1 h0, hxS.2⟩
  have hWt : W ⊆ e.target := by simp [he, W]
  let toC : C({y // y ∈ W ∧ H y = 0}, {w : ℂ // w ≠ 0}) :=
    ⟨fun y => ⟨Real.exp (e.symm y).2 • (e.symm y).1, smul_ne_zero (Real.exp_pos _).ne'
      (norm_ne_zero_iff.1 (by rw [(hlev y).2.1]; norm_num))⟩, by
      have hc : Continuous fun y : {y // y ∈ W ∧ H y = 0} => e.symm y :=
        e.continuousOn_symm.comp_continuous continuous_subtype_val fun y => hWt y.2.1
      exact ((Real.continuous_exp.comp (continuous_snd.comp hc)).smul
        (continuous_fst.comp hc)).subtype_mk _⟩
  have hnull : ¬ γ.Nullhomotopic := fun hn => by
    let back : C(sphere (0 : ℂ) 1, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ⟨fun z => ⟨L.symm z, mem_sphere_zero_iff_norm.2 (by
        rw [L.symm.norm_map]; exact mem_sphere_zero_iff_norm.1 z.2)⟩,
        (L.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
    obtain ⟨w, hw⟩ := (hn.comp_right toC).comp_left back
    refine not_homotopic_const_of_coe_eq _ (fun z => ?_) w hw
    show Real.exp (e.symm (F (L.symm z))).2 • (e.symm (F (L.symm z))).1 = (z : ℂ)
    simp [F, hel]
  obtain ⟨O, G, φ, δ, hO, hOW, hG, hφc, hφi, hφr, hφ0, hdG, hrim, hδ, hδnull⟩ :=
    exists_smooth_levelDisc hW (contMDiffOn_iff_contDiffOn.2 fun y hy =>
      (hH y hy).contDiffWithinAt) hHreg hFc.continuousOn hFW γ (fun p => rfl) hnull
  let j : closedBall (0 : ℂ) 1 → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun p =>
    ⟨L.symm p, mem_closedBall_zero_iff.2 (by
      rw [L.symm.norm_map]; exact mem_closedBall_zero_iff.1 p.2)⟩
  have hjs : Surjective j := fun p => ⟨⟨L p, mem_closedBall_zero_iff.2 (by
    rw [L.norm_map]; exact mem_closedBall_zero_iff.1 p.2)⟩, Subtype.ext (L.symm_apply_apply _)⟩
  have hrange : range (φ ∘ j) = range φ := hjs.range_comp φ
  have hzero : ∀ p, ∃ x ∈ S, h x = φ p ∧ ‖x.1‖ ≤ 1 ∧ 
      (‖x.1‖ = 1 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1) :=
    fun p => by
      obtain ⟨hpO, -, hp0⟩ := hφr.subset ⟨p, rfl⟩
      obtain ⟨x, hxS, hx⟩ := hOW hpO
      rw [← hx] at hp0
      exact ⟨x, hxS, hx, (hsign x).1.1 hp0, by rw [← hφ0, ← hx, (hsign x).2]⟩
  refine ⟨O, G, φ ∘ j, hO, contMDiffOn_iff_contDiffOn.1 hG,
    hφc.comp ((L.symm.continuous.comp continuous_subtype_val).subtype_mk _),
    hφi.comp (fun p q hpq => Subtype.ext (L.symm.injective (congrArg Subtype.val hpq))), ?_,
    fun p => ?_, ?_, ?_, ?_⟩
  · rw [hrange, hφr]
    ext y
    constructor
    · rintro ⟨hy, hy0, hyH⟩
      obtain ⟨x, hxS, rfl⟩ := hOW hy
      exact ⟨hy, hy0, x, ⟨(hsign x).1.1 hyH, hxS.2⟩, rfl⟩
    · rintro ⟨hy, hy0, x, hx, rfl⟩
      exact ⟨hy, hy0, (hsign x).1.2 hx.1⟩
  · obtain ⟨x, -, hx, hx1, hx0⟩ := hzero (j p)
    have hn : ‖(j p : EuclideanSpace ℝ (Fin 2))‖ = ‖(p : ℂ)‖ := L.symm.norm_map _
    rw [hn] at hx0
    show φ (j p) ∈ _ ↔ _
    rw [← hx, hh.injective.mem_set_image]
    have hp1 := mem_closedBall_zero_iff.1 p.2
    exact ⟨fun h' => lt_of_le_of_ne hp1 fun h1 => (show ‖x.1‖ < 1 from h').ne (hx0.2 h1),
      fun h' => lt_of_le_of_ne hx1 fun h1 => h'.ne (hx0.1 h1)⟩
  · rw [hrange]
    intro y hy hd
    obtain ⟨v, hv⟩ := hdG y hy
    rw [mfderiv_eq_fderiv, hd] at hv
    exact hv rfl
  · rw [hrange]
    intro x hx hx1
    obtain ⟨hxO, -, -⟩ := hφr.subset hx
    obtain ⟨x', hxS, hx'⟩ := hOW hxO
    obtain rfl := hh.injective hx'
    obtain ⟨v, hv0, hv⟩ := hrim _ hx ((hsign x').2.2 hx1)
    rw [mfderiv_eq_fderiv] at hv0 hv
    have hr := hreg x' (by linarith)
    obtain ⟨u, hu'⟩ : ∃ u : ℂ × ℝ, fderiv ℝ h x' u = v := by
      obtain ⟨u, hu⟩ := (hr.mfderivToContinuousLinearEquiv (by simp)).surjective v
      rw [← mfderiv_eq_fderiv]
      exact ⟨u, hu⟩
    have hd : (conj x'.1 * u.1).re = 0 := by
      have := hdH x' hx1 hxS.2 u
      have h0 : fderiv ℝ H (h x') v = 0 := hv0
      rw [hu', h0] at this
      linarith
    have hc : conj x'.1 * u.1 = ((conj x'.1 * u.1).im : ℂ) * Complex.I :=
      Complex.ext (by simp [hd]) (by simp)
    refine ⟨(conj x'.1 * u.1).im, u.2, ?_⟩
    have hu1 : u = ((conj x'.1 * u.1).im • (Complex.I * x'.1), u.2) := by
      refine Prod.ext ?_ rfl
      have hm : x'.1 * conj x'.1 = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx1, one_pow, Complex.ofReal_one]
      calc u.1 = x'.1 * (conj x'.1 * u.1) := by rw [← mul_assoc, hm, one_mul]
        _ = _ := by rw [hc, Complex.real_smul]; simp; ring
    rw [← hu1, fderiv_comp x' ((contMDiffOn_iff_contDiffOn.1 hG).contDiffAt
      (hO.mem_nhds hxO) |>.differentiableAt (by simp))
      (hr.contMDiffAt.contDiffAt.differentiableAt (by simp)), ContinuousLinearMap.comp_apply, hu']
    exact hv
  · let s : C(sphere (0 : ℂ) 1, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ⟨fun z => ⟨L.symm z, mem_sphere_zero_iff_norm.2 (by
        rw [L.symm.norm_map]; exact mem_sphere_zero_iff_norm.1 z.2)⟩,
        (L.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
    refine ⟨toC.comp (δ.comp s), fun hn => hδnull ?_, fun z => ⟨e.symm (δ (s z)),
      (hlev (δ (s z))).1.trans (hδ _), rfl⟩⟩
    -- the rim lies at heights at most `b < 1`, so the wall retracts onto them
    obtain ⟨b, hb1, hb⟩ : ∃ b < (1 : ℝ), ∀ z, |(e.symm (δ z : E3)).2| ≤ b := by
      have hc : Continuous fun z => |(e.symm (δ z : E3)).2| :=
        (continuous_snd.comp (e.continuousOn_symm.comp_continuous
          (continuous_subtype_val.comp δ.continuous) fun z => hWt (δ z).2.1)).abs
      obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn
        ⟨⟨L.symm 1, by simp⟩, trivial⟩ hc.continuousOn
      exact ⟨_, (hlev (δ z)).2.2, fun z' => hz (mem_univ z')⟩
    have hclamp : ∀ a : ℝ, |a| ≤ max b 0 → max (-max b 0) (min (max b 0) a) = a := fun a ha => by
      rw [min_eq_right (abs_le.1 ha).2, max_eq_right (abs_le.1 ha).1]
    let c : ℂ → ℂ × ℝ := fun w =>
      (‖w‖⁻¹ • w, max (-max b 0) (min (max b 0) (Real.log ‖w‖)))
    have hb0 : max b 0 < 1 := max_lt hb1 one_pos
    have hcW : ∀ w : {w : ℂ // w ≠ 0}, c w ∈ S ∧ ‖(c w).1‖ = 1 := fun w => by
      have hw : ‖(c w).1‖ = 1 := by
        show ‖‖(w : ℂ)‖⁻¹ • (w : ℂ)‖ = 1
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 w.2)]
      refine ⟨⟨?_, ?_⟩, hw⟩
      · show ‖(c w).1‖ < 3 / 2
        rw [hw]
        norm_num
      · show |max (-max b 0) (min (max b 0) _)| < 1
        rw [abs_lt]
        constructor
        · linarith [le_max_left (-max b 0) (min (max b 0) (Real.log ‖(w : ℂ)‖))]
        · exact max_lt (by linarith [le_max_right b 0]) ((min_le_left _ _).trans_lt hb0)
    let back : C({w : ℂ // w ≠ 0}, {y // y ∈ W ∧ H y = 0}) :=
      ⟨fun w => ⟨h (c w), ⟨_, (hcW w).1, rfl⟩, (hsign _).2.2 (hcW w).2⟩, by
        have hn : Continuous fun w : {w : ℂ // w ≠ 0} => ‖(w : ℂ)‖ :=
          continuous_norm.comp continuous_subtype_val
        refine (hh.continuous.comp ?_).subtype_mk _
        exact ((hn.inv₀ fun w => norm_ne_zero_iff.2 w.2).smul continuous_subtype_val).prodMk
          (continuous_const.max (continuous_const.min
            (hn.log fun w => norm_ne_zero_iff.2 w.2)))⟩
    have hfix : back.comp (toC.comp δ) = δ := by
      ext z : 1
      refine Subtype.ext ?_
      obtain ⟨h1, h2, -⟩ := hlev (δ z)
      show h (c (Real.exp (e.symm (δ z : E3)).2 • (e.symm (δ z : E3)).1)) = (δ z : E3)
      rw [show c (Real.exp (e.symm (δ z : E3)).2 • (e.symm (δ z : E3)).1) =
        e.symm (δ z : E3) from ?_, h1]
      have hn : ‖Real.exp (e.symm (δ z : E3)).2 • (e.symm (δ z : E3)).1‖ =
          Real.exp (e.symm (δ z : E3)).2 := by
        rw [norm_smul, h2, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Prod.ext ?_ ?_
      · show _⁻¹ • _ = (e.symm (δ z : E3)).1
        rw [hn, inv_smul_smul₀ (Real.exp_pos _).ne']
      · show max _ (min _ (Real.log _)) = (e.symm (δ z : E3)).2
        rw [hn, Real.log_exp, hclamp _ ((hb z).trans (le_max_left _ _))]
    let t : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, sphere (0 : ℂ) 1) :=
      ⟨fun z => ⟨L z, mem_sphere_zero_iff_norm.2 (by
        rw [L.norm_map]; exact mem_sphere_zero_iff_norm.1 z.2)⟩,
        (L.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hst : s.comp t = ContinuousMap.id _ := by
      ext z : 1
      exact Subtype.ext (L.symm_apply_apply _)
    rw [← hfix]
    have h2 := (hn.comp_left t).comp_right back
    rwa [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, hst, ContinuousMap.comp_id] at h2

end Canon.Smoothing

end
