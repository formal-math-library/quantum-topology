import Canon.Other.Proofs.Lemmas.Manifold.Casson.Surgeries
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Class
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Radial
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.MeridianMap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.SurfaceExterior

/-!
# The exterior of a Seifert surface's boundary exists

The tube adapted to a Seifert surface is Seifert framed, as the meridian map has degree zero on
its longitude, and the argument of that map is a sheet of the exterior of the tube.

## Main results

* `Canon.Sutured.exists_isSurfaceExterior`
-/

noncomputable section

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff Real

namespace Canon.Sutured

private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

private abbrev cylinder : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℂ)
    (ModelProd (EuclideanSpace ℝ (Fin 1)) ℂ) :=
  (𝓡 1).prod 𝓘(ℝ, ℂ)

/-- A tube on whose circle bundle some map to the circle of the complement of the knot is the
meridian angle is Seifert framed if it is oriented. -/
theorem isSeifertFramedTube_of_circleMap {K : Set SphereThree} {f : Circle × ℂ → SphereThree}
    (hf : IsOrientedTube (ManifoldOrientation.sphere 3) K f) (χ : C(↥Kᶜ, Circle))
    (hχ : ∀ (z u : Circle) (h : f (z, (u : ℂ)) ∈ Kᶜ), χ ⟨_, h⟩ = u) :
    IsSeifertFramedTube (ManifoldOrientation.sphere 3) K f := by
  obtain ⟨k, hk⟩ :=
    hf.exists_isSeifertFramedTube_comp_discTwist isIntegralHomologySphere_sphereThree
  obtain ⟨hfk, hnull⟩ := hk
  obtain ⟨l, hl⟩ := exists_lift_of_isNullHomologousCurve hnull χ
  have hlk : ∀ z, Circle.exp (l z) = z ^ k := fun z => by
    rw [hl]
    have h : (f ∘ discTwist k) (z, 1) = f (z, ((z ^ k : Circle) : ℂ)) := by
      simp [discTwist_apply]
    have hmem : f (z, ((z ^ k : Circle) : ℂ)) ∈ Kᶜ := hf.notMem (Circle.coe_ne_zero _)
    exact (congrArg χ (Subtype.ext h : hfk.longitude z = ⟨_, hmem⟩)).trans (hχ z _ hmem)
  have hexp : ∀ t : ℝ, Circle.exp t ^ k = Circle.exp (k * t) := fun t => by
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
  have heq : (fun t : ℝ => l (Circle.exp t)) = fun t : ℝ => k * t + l 1 := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq
      (l.continuous.comp Circle.exp.continuous) (by fun_prop) (funext fun t => ?_) 0 (by simp)
    rw [comp_apply, comp_apply, hlk, Circle.exp_add, hlk 1, one_zpow, mul_one, hexp]
  have h2π := congrFun heq (2 * π)
  rw [Circle.exp_two_pi] at h2π
  have hk0 : k = 0 := by
    have : (k : ℝ) * (2 * π) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 this).resolve_right (by positivity)
  subst hk0
  have he : f ∘ discTwist 0 = f := funext fun p => by simp [discTwist_apply]
  exact he ▸ (⟨hfk, hnull⟩ : IsSeifertFramedTube _ _ _)

/-- A Seifert surface of a knot gives the exterior of an adapted Seifert-framed tube with the
meridian sheet of the surface. -/
theorem exists_isSurfaceExterior {K : Knot} (F : SeifertSurface K.1) :
    ∃ τ E φ, IsSurfaceExterior F τ E φ := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  obtain ⟨τ, G, μ, hτ, hτs, hl, hor, hcar, hG, -, hGd, hGc, hμ, hμ0, hGτ⟩ :=
    F.exists_adaptedTube
  set f : Circle × ℂ → SphereThree := toSphereThree ∘ τ
  have hfe : IsOpenEmbedding f := hor.isOpenEmbedding
  have hfl : IsLocalDiffeomorph cylinder (𝓡 3) ∞ f := hor.isLocalDiffeomorph
  have hcore : range (fun z : Circle => τ (z, 0)) = K.1.image :=
    (toSphereThree_injective.image_injective) <| by
      rw [← range_comp]
      exact hor.range_core
  obtain ⟨Φ, hΦ, hΦτ, hΦ0, hΦF, hΦd⟩ :=
    F.exists_meridianMap hτ hl hcore hcar hG hGd hGc hμ hμ0 hGτ
  have hS : ∀ x, x ∉ f '' (univ ×ˢ ball 0 1) → x ∉ K.1.sphereImage := fun x hx h => hx <| by
    rw [← hor.range_core] at h
    obtain ⟨z, rfl⟩ := h
    exact ⟨(z, 0), ⟨trivial, mem_ball_self one_pos⟩, rfl⟩
  -- the height
  let ψ : ℂ → ℝ := fun w =>
    (‖w‖ ^ 2 - 2) * (1 - Real.smoothTransition (‖w‖ ^ 2 - 4))
  have hψ : ContDiff ℝ ∞ ψ := ((contDiff_norm_sq ℝ).sub contDiff_const).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_norm_sq ℝ).sub contDiff_const)))
  have hψ0 : ∀ p ∉ (univ ×ˢ closedBall 0 3 : Set (Circle × ℂ)), ψ p.2 = 0 := fun p hp => by
    have h3 : 3 < ‖p.2‖ := by simpa using hp
    simp [ψ, Real.smoothTransition.one_of_one_le (show 1 ≤ ‖p.2‖ ^ 2 - 4 by nlinarith)]
  let H : SphereThree → ℝ := fun x => 1 + extend f (fun p => ψ p.2) (fun _ => (0 : ℝ)) x
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H := contMDiff_const.add (contMDiff_extend_zero hfe hfl
    (hψ.contMDiff.comp contMDiff_snd) (isCompact_univ.prod (isCompact_closedBall _ _)) hψ0)
  have hHf : ∀ p, H (f p) = 1 + ψ p.2 := fun p =>
    congrArg (1 + ·) (hfe.injective.extend_apply _ _ p)
  have hHout : ∀ x ∉ range f, H x = 1 := fun x hx => by
    simp [H, extend_apply' _ _ _ hx]
  have hψ2 : ∀ w : ℂ, ‖w‖ < 2 → 1 + ψ w = ‖w‖ ^ 2 - 1 := fun w hw => by
    simp [ψ, Real.smoothTransition.zero_of_nonpos
      (show ‖w‖ ^ 2 - 4 ≤ 0 by nlinarith [norm_nonneg w])]
    ring
  have hψ1 : ∀ w : ℂ, 2 ≤ ‖w‖ → 1 ≤ 1 + ψ w := fun w hw => le_add_of_nonneg_right <|
    mul_nonneg (by nlinarith) (sub_nonneg.2 (Real.smoothTransition.le_one _))
  have hout : ∀ x ∉ f '' (univ ×ˢ ball 0 2), 1 ≤ H x := fun x hx => by
    by_cases h : x ∈ range f
    · obtain ⟨p, rfl⟩ := h
      rw [hHf]
      exact hψ1 _ (not_lt.1 fun h => hx ⟨p, ⟨trivial, mem_ball_zero_iff.2 h⟩, rfl⟩)
    · exact (hHout x h).ge
  have hside : {x | 0 ≤ H x} = (f '' (univ ×ˢ ball 0 1))ᶜ := by
    refine Set.ext fun x => ⟨fun (h : 0 ≤ H x) ⟨p, ⟨_, hp⟩, hpx⟩ => ?_, fun h => ?_⟩
    · rw [mem_ball_zero_iff] at hp
      rw [← hpx, hHf, hψ2 _ (by linarith)] at h
      nlinarith [norm_nonneg p.2]
    · by_cases hx : x ∈ f '' (univ ×ˢ ball 0 2)
      · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hx
        show 0 ≤ H (f p)
        rw [hHf, hψ2 _ (mem_ball_zero_iff.1 hp)]
        nlinarith [not_lt.1 fun h' => h ⟨p, ⟨trivial, mem_ball_zero_iff.2 h'⟩, rfl⟩]
      · exact zero_le_one.trans (hout x hx)
  have hedge : ∀ x, H x = 0 → ∃ z w, f (z, w) = x ∧ ‖w‖ = 1 := fun x hx => by
    obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ : x ∈ f '' (univ ×ˢ ball 0 2) :=
      not_not.1 fun h => by linarith [hout x h]
    rw [hHf, hψ2 _ (mem_ball_zero_iff.1 hw)] at hx
    exact ⟨z, w, rfl, by nlinarith [norm_nonneg w]⟩
  -- differentials read in the discs of the tube
  have hmd : ∀ z w, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (fun v : ℂ => f (z, v)) w := fun z w =>
    (hfl.contMDiff.mdifferentiableAt (by simp)).comp w
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hsurj : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : SphereThree → V}
      {z : Circle} {w : ℂ} {L : ℂ →L[ℝ] V}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) g (f (z, w)) →
      HasFDerivAt (fun v => g (f (z, v))) L w → Surjective L →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) g (f (z, w))) := by
    intro V _ _ g z w L hg hL hLs y
    obtain ⟨v, hv⟩ := hLs y
    have h := mfderiv_comp w hg (hmd z w)
    rw [show g ∘ (fun v : ℂ => f (z, v)) = fun v => g (f (z, v)) from rfl,
      hL.hasMFDerivAt.mfderiv] at h
    exact ⟨_, (congrArg (fun T => T v) h).symm.trans hv⟩
  have hreg : ∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0 := fun x hx h0 => by
    obtain ⟨z, w, rfl, hw⟩ := hedge x hx
    have hL : HasFDerivAt (fun v => H (f (z, v))) ((2 : ℝ) • innerSL ℝ w) w := by
      have h : HasFDerivAt (fun v : ℂ => ‖v‖ ^ 2 - 1) ((2 : ℝ) • innerSL ℝ w) w := by
        simpa [two_smul] using (hasStrictFDerivAt_norm_sq w).hasFDerivAt.sub_const 1
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖w‖ < 2 by linarith)] with v hv
      rw [hHf, hψ2 _ hv]
    have hs := hsurj (hH.mdifferentiableAt (by simp)) hL fun y => ⟨(y / 2) • w, by
      show (2 : ℝ) • (inner ℝ w ((y / 2) • w)) = y
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hw, smul_eq_mul]
      ring⟩
    obtain ⟨v, hv⟩ := hs (1 : ℝ)
    rw [h0] at hv
    exact (zero_ne_one' ℝ) hv
  have hcs : Chartwise.IsCompactSide H :=
    ⟨hH, hreg, (isClosed_le continuous_const hH.continuous).isCompact⟩
  -- the side is connected
  have hconn : IsConnected {x | 0 ≤ H x} := by
    rw [hside]
    have : ConnectedSpace SphereThree := Subtype.connectedSpace (isConnected_sphere
      (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
    exact isConnected_compl_image_tube hfe
  let E : Piece SphereThree :=
    { height := H
      sign := fun _ => 2
      filled := ∅
      isCompactSide := hcs
      contMDiff_sign := contMDiff_const
      transverse := fun _ _ h => absurd h (by norm_num)
      isConnected := hconn
      filled_subset := empty_subset _
      filled_components := fun _ h => absurd h (notMem_empty _) }
  -- the sheet map
  obtain ⟨c, hc, hcΦ⟩ : ∃ c : ℝ, (0 < c ∧ c ≤ 1 / 4) ∧
      ∀ x, 0 ≤ H x → c ≤ Complex.normSq (Φ x) := by
    have hne : ∀ x, 0 ≤ H x → 0 < Complex.normSq (Φ x) := fun x hx =>
      Complex.normSq_pos.2 (hΦ0 x (hS x (hside.le hx)))
    obtain ⟨x₀, hx₀, hmin⟩ := hcs.isCompact.exists_isMinOn hconn.nonempty
      (Complex.continuous_normSq.comp hΦ.continuous).continuousOn
    exact ⟨min (Complex.normSq (Φ x₀)) (1 / 4), ⟨lt_min (hne x₀ hx₀) (by norm_num),
      min_le_right _ _⟩, fun x hx => (min_le_left _ _).trans (hmin hx)⟩
  let η : ℝ → ℝ := fun s => Real.smoothTransition (2 * s / c - 1)
  have hη : ∀ s, c ≤ s → η s = 1 := fun s hs => Real.smoothTransition.one_of_one_le <| by
    rw [le_sub_iff_add_le, le_div_iff₀ hc.1]
    linarith
  have hden : ∀ s, 0 ≤ s → 0 < s + c * (1 - η s) := fun s hs => by
    rcases hs.eq_or_lt with rfl | hs'
    · simp [η, Real.smoothTransition.zero_of_nonpos, hc.1]
    · exact add_pos_of_pos_of_nonneg hs'
        (mul_nonneg hc.1.le (sub_nonneg.2 (Real.smoothTransition.le_one _)))
  let r : SphereThree → ℝ := fun x =>
    (√(Complex.normSq (Φ x) + c * (1 - η (Complex.normSq (Φ x)))))⁻¹
  have hr : ∀ x, 0 < r x := fun x =>
    inv_pos.2 (Real.sqrt_pos.2 (hden _ (Complex.normSq_nonneg _)))
  let φ : SphereThree → ℂ := fun x => r x • Φ x
  have hrs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r := by
    have h : ContDiff ℝ ∞ fun u : ℂ =>
        (√(Complex.normSq u + c * (1 - η (Complex.normSq u))))⁻¹ := by
      have hn : ContDiff ℝ ∞ fun u : ℂ => Complex.normSq u := by
        simp only [Complex.normSq_eq_norm_sq]
        exact contDiff_norm_sq ℝ
      exact ((hn.add (contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul hn).div_const c).sub contDiff_const))))).sqrt fun u =>
          (hden _ (Complex.normSq_nonneg u)).ne').inv fun u =>
            (Real.sqrt_pos.2 (hden _ (Complex.normSq_nonneg u))).ne'
    exact h.contMDiff.comp hΦ
  have hφs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ := hrs.smul hΦ
  have hφeq : ∀ x, c ≤ Complex.normSq (Φ x) → φ x = Φ x / (‖Φ x‖ : ℂ) := fun x hx => by
    simp only [φ, r]
    rw [hη _ hx, sub_self, mul_zero, add_zero, ← Complex.norm_def, Complex.real_smul,
      Complex.ofReal_inv, inv_mul_eq_div]
  have hφtube : ∀ z, ∀ w : ℂ, 1 / 2 < ‖w‖ → ‖w‖ < 2 → φ (f (z, w)) = w / (‖w‖ : ℂ) := by
    intro z w h1 h2
    have e : Φ (f (z, w)) = w := hΦτ z w h2.le
    rw [hφeq, e]
    rw [e, Complex.normSq_eq_norm_sq]
    nlinarith [hc.2]
  have hsheet : ∀ x, 0 ≤ H x → (φ x = 1 ↔ x ∈ toSphereThree '' F.carrier) := fun x hx => by
    have hne := hΦ0 x (hS x (hside.le hx))
    rw [← hΦF x (hS x (hside.le hx)), hφeq x (hcΦ x hx),
      div_eq_one_iff_eq (by simpa using hne), eq_comm]
    exact ⟨fun h => ⟨by rw [← h]; simp, by rw [← h]; simpa using hne⟩, fun h =>
      Complex.ext (by
        rw [Complex.ofReal_re, Complex.norm_def, Complex.normSq_apply, h.1, mul_zero, add_zero,
          Real.sqrt_mul_self h.2.le]) (by simp [h.1])⟩
  have himφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφs
  have hφreg : ∀ x, 0 ≤ H x → φ x = 1 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0 := fun x hx h1 h0 => by
    obtain ⟨p, hp, rfl⟩ := (hsheet x hx).1 h1
    have hpK : p ∉ K.1.image := fun h => hS _ (hside.le hx) ⟨p, h, rfl⟩
    have him : (Φ (toSphereThree p)).im = 0 :=
      ((hΦF _ (hS _ (hside.le hx))).2 ⟨p, hp, rfl⟩).1
    refine hΦd _ ⟨p, ⟨hp, hpK⟩, rfl⟩ ?_
    set x := toSphereThree p
    have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (Φ y).im) x :=
      ((Complex.imCLM.contDiff (n := ∞)).contMDiff.comp hΦ).mdifferentiableAt (by simp)
    have hrd := hrs.mdifferentiableAt (by simp) (x := x)
    have h := (hrd.hasMFDerivAt.mul hd.hasMFDerivAt).mfderiv
    rw [show r * (fun y => (Φ y).im) = fun y => (φ y).im from funext fun y => by simp [φ],
      h0, him] at h
    refine ContinuousLinearMap.ext fun v => ?_
    let D : Space →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (Φ y).im) x
    let D' : Space →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) r x
    have hv : r x * D v + 0 * D' v = 0 := (congrArg (fun T => T v) h).symm
    rw [zero_mul, add_zero, mul_eq_zero] at hv
    exact hv.resolve_left (hr x).ne'
  have htrans : ∀ x, H x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (H y, (φ y).im)) x) := fun x hx h1 => by
    obtain ⟨z, w, rfl, hw⟩ := hedge x hx
    have hw1 : w = 1 := by
      rw [hφtube z w (by linarith) (by linarith), hw, Complex.ofReal_one, div_one] at h1
      exact h1
    subst hw1
    have hev : (fun v : ℂ => (H (f (z, v)), (φ (f (z, v))).im)) =ᶠ[𝓝 (1 : ℂ)]
        fun v => (‖v‖ ^ 2 - 1, v.im / ‖v‖) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show (1 / 2 : ℝ) < ‖(1 : ℂ)‖ by norm_num),
        (isOpen_lt continuous_norm continuous_const).mem_nhds
          (show ‖(1 : ℂ)‖ < 2 by norm_num)] with v h1 h2
      rw [hHf, hψ2 _ h2, hφtube z v h1 h2, Complex.div_ofReal_im]
    have hd : HasFDerivAt (fun v : ℂ => (‖v‖ ^ 2 - 1, v.im / ‖v‖))
        (((2 : ℝ) • Complex.reCLM).prod Complex.imCLM) (1 : ℂ) := by
      have h1 : HasFDerivAt (fun v : ℂ => ‖v‖ ^ 2 - 1) ((2 : ℝ) • Complex.reCLM) (1 : ℂ) := by
        have := (hasStrictFDerivAt_norm_sq (1 : ℂ)).hasFDerivAt.sub_const 1
        refine this.congr_fderiv ?_
        ext v
        simp [Complex.inner, two_mul]
      have hn : HasFDerivAt (fun v : ℂ => ‖v‖⁻¹) (fderiv ℝ (fun v : ℂ => ‖v‖⁻¹) 1) (1 : ℂ) :=
        (((contDiffAt_norm ℝ one_ne_zero).differentiableAt one_ne_zero).inv
          (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (fun v : ℂ => v.im / ‖v‖) Complex.imCLM (1 : ℂ) := by
        refine (Complex.imCLM.hasFDerivAt.mul hn).congr_fderiv ?_
        ext v
        simp
      exact h1.prodMk h2
    refine hsurj ((hH.prodMk_space himφ).mdifferentiableAt (by simp))
      (hd.congr_of_eventuallyEq hev) fun y => ⟨⟨y.1 / 2, y.2⟩, ?_⟩
    simp
    ring_nf
  refine ⟨τ, E, φ, hτ, hτs, ?_, hcar, hside, fun z w hw => (hHf (z, w)).trans (hψ2 w hw), hout,
    fun _ => rfl, rfl, ⟨hφs, fun x hx => ?_, hφreg, htrans,
      fun x _ h => absurd h (by norm_num [E]), fun x h => absurd h (notMem_empty x)⟩, hφtube, ?_⟩
  · have hmem : ∀ x : ↥(K.1.sphereImageᶜ),
        Φ x / (‖Φ x‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun x => by
      simp [Submonoid.unitSphere, hΦ0 x x.2]
    let π' : C(↥(K.1.sphereImageᶜ), Circle) := ⟨fun x => ⟨Φ x / (‖Φ x‖ : ℂ), hmem x⟩,
      ((hΦ.continuous.comp continuous_subtype_val).div
        (Complex.continuous_ofReal.comp (hΦ.continuous.comp continuous_subtype_val).norm)
        fun x => by simpa using hΦ0 x x.2).subtype_mk hmem⟩
    refine isSeifertFramedTube_of_circleMap hor π' fun z u h => Subtype.ext ?_
    show Φ (toSphereThree (τ (z, u))) / (‖Φ (toSphereThree (τ (z, u)))‖ : ℂ) = u
    rw [hΦτ z u (by rw [Circle.norm_coe]; exact one_le_two), Circle.norm_coe, Complex.ofReal_one,
      div_one]
  · rw [hφeq x (hcΦ x hx), norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (hΦ0 x (hS x (hside.le hx))))]
  · refine Set.ext fun x => ⟨fun ⟨hx, h1⟩ => ?_, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := (hsheet x hx).1 h1
      exact ⟨p, ⟨hp, fun ⟨q, hq, hqp⟩ => hside.le hx ⟨q, hq, by rw [← hqp]; rfl⟩⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpB⟩, rfl⟩
      have hx : 0 ≤ H (toSphereThree p) := hside.ge fun ⟨q, hq, hqp⟩ =>
        hpB ⟨q, hq, toSphereThree_injective hqp⟩
      exact ⟨hx, (hsheet _ hx).2 ⟨p, hp, rfl⟩⟩

end Canon.Sutured

end
