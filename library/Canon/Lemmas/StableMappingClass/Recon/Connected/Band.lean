/-
A band of regular fibres of a harmonic map to the circle.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Dbar
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Genus
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Periods
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Harmonic maps to the circle

On a compact Riemann surface of positive genus some map to the circle without logarithm has a
holomorphic phase form, so locally it is `exp (i Re P)` for a holomorphic `P`.  It has finitely
many critical values, and near a regular fibre the functions `P` are coordinates: a band around
the fibre is covered by finitely many coordinate discs in which the phase is the real part.

## Main definitions

* `StableMappingClass.Recon.Band X`: such a map with the band and the coordinate discs.

## Main results

* `StableMappingClass.Recon.nonempty_band`: it exists when the genus is positive.
-/

open Bruschlinsky Set Function Metric Filter Topology RiemannSurface StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A map to the circle without logarithm and a band around its fibre over `1`, covered by
finitely many coordinate discs of one radius in which the phase is the real part. -/
structure Band where
  /-- The map. -/
  toMap : C(X, Circle)
  not_isNull : ¬ IsNull toMap
  /-- The number of discs. -/
  card : ℕ
  /-- The coordinates of the discs. -/
  coord : Fin card → OpenPartialHomeomorph X ℂ
  mdifferentiable_coord : ∀ i, (coord i).MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
  /-- The radius of the discs. -/
  radius : ℝ
  radius_lt : radius < 1
  target_eq : ∀ i, (coord i).target = ball 0 radius
  map_eq : ∀ i, ∀ x ∈ (coord i).source, toMap x = Circle.exp (coord i x).re
  /-- Half the width of the band. -/
  width : ℝ
  width_pos : 0 < width
  width_le : width ≤ radius / 4
  exists_mem_source : ∀ x, ∀ t ∈ Icc (-width) width, toMap x = Circle.exp t →
    ∃ i, x ∈ (coord i).source ∧ |(coord i x).im| ≤ radius / 4

variable {X}

/-- A real function whose `∂` is `θ` is, up to a constant, the real part of a primitive of
`2θ`. -/
theorem re_primitive_eq {f : ℂ → ℝ} {θ P : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : ∀ z ∈ ball c r, DifferentiableAt ℝ f z)
    (hθ : ∀ z ∈ ball c r, wirtinger (fun w => (f w : ℂ)) z = θ z)
    (hP : ∀ z ∈ ball c r, HasDerivAt P (2 * θ z) z) {z : ℂ} (hz : z ∈ ball c r) :
    f z = (P z).re + (f c - (P c).re) := by
  have hd : ∀ w ∈ ball c r,
      HasFDerivAt (fun u => f u - (P u).re) (0 : ℂ →L[ℝ] ℝ) w := fun w hw => by
    have hPw := Complex.reCLM.hasFDerivAt.comp w ((hP w hw).hasFDerivAt.restrictScalars ℝ)
    refine ((hf w hw).hasFDerivAt.sub hPw).congr_fderiv ?_
    have h := hθ w hw
    have hfd : fderiv ℝ (fun u => (f u : ℂ)) w = Complex.ofRealCLM.comp (fderiv ℝ f w) :=
      (Complex.ofRealCLM.hasFDerivAt.comp w (hf w hw).hasFDerivAt).fderiv
    rw [wirtinger, hfd] at h
    ext v
    rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by simp [Complex.real_smul]]
    simp only [map_add, map_smul]
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2 ⊢
    rw [← h1, ← h2]
    ring
  have := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball c r).isPreconnected
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw => (hd w hw).fderiv)
    hz (mem_ball_self (dist_nonneg.trans_lt hz))
  linarith

variable [RiemannSurface X]

/-- A phase form which is holomorphic gives holomorphic local phases. -/
theorem exists_phase {v : C(X, Circle)} {η : atlas ℂ X → ℂ → ℂ} (hη : η ∈ holomorphicOneForms X)
    (hv : IsPhaseForm v η) (x : X) :
    ∃ (r : ℝ) (P : ℂ → ℂ), 0 < r ∧ ball (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target ∧
      (∀ z ∈ ball (chartAt ℂ x x) r,
        HasDerivAt P (2 * η ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ z) z) ∧
      ∀ z ∈ ball (chartAt ℂ x x) r, v ((chartAt ℂ x).symm z) = Circle.exp (P z).re := by
  obtain ⟨W, F, hxW, hF, hFv⟩ := hv.2 x
  set e := chartAt ℂ x
  have he : e ∈ atlas ℂ X := chart_mem_atlas ℂ x
  obtain ⟨r, hr, hsub⟩ := isOpen_iff.1 (e.isOpen_inter_preimage_symm hF.isOpen) (e x)
    ⟨mem_chart_target ℂ x, by simpa [e] using hxW⟩
  have hd : DifferentiableOn ℂ (fun z => 2 * η ⟨e, he⟩ z) (ball (e x) r) :=
    (((hη ⟨e, he⟩ ⟨e, he⟩).1).mono fun z hz => (hsub hz).1).const_mul 2
  obtain ⟨Q, hQ⟩ := hd.isExactOn_ball
  set f : ℂ → ℝ := F ∘ e.symm
  have hf : ∀ z ∈ ball (e x) r, DifferentiableAt ℝ f z := fun z hz =>
    (contDiffAt_chartReading hF.isOpen hF.contMDiffOn he (hsub hz).1
      (hsub hz).2).1.differentiableAt (by simp)
  refine ⟨r, fun z => Q z + ((f (e x) - (Q (e x)).re : ℝ) : ℂ), hr, fun z hz => (hsub hz).1,
    fun z hz => (hQ z hz).add_const _, fun z hz => ?_⟩
  rw [hFv _ (hsub hz).2, Complex.add_re, Complex.ofReal_re]
  exact congrArg Circle.exp (re_primitive_eq hf
    (fun w hw => (hF.eq_wirtinger ⟨e, he⟩ w (hsub hw).1 (hsub hw).2).symm) hQ hz)

/-- The critical values of a map with a holomorphic phase form are finitely many. -/
theorem finite_image_zeros [CompactSpace X] {v : C(X, Circle)} {η : atlas ℂ X → ℂ → ℂ}
    (hη : η ∈ holomorphicOneForms X) (hv : IsPhaseForm v η) :
    (v '' {x | η ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ (chartAt ℂ x x) = 0}).Finite := by
  have hloc : ∀ x, ∀ᶠ y in 𝓝 x,
      η ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩ (chartAt ℂ y y) = 0 → v y = v x := fun x => by
    obtain ⟨r, P, hr, hsub, hP, hvP⟩ := exists_phase hη hv x
    set e := chartAt ℂ x
    set a := η ⟨e, chart_mem_atlas ℂ x⟩
    have hey : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ e y ∈ ball (e x) r :=
      (e.open_source.eventually_mem (mem_chart_source ℂ x)).and
        ((e.continuousAt (mem_chart_source ℂ x)).preimage_mem_nhds (ball_mem_nhds _ hr))
    have hchange : ∀ y ∈ e.source, η ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩ (chartAt ℂ y y) = 0 →
        a (e y) = 0 := fun y hy h0 => by
      have hz : e y ∈ (e.symm ≫ₕ chartAt ℂ y).source := by
        simp [e.map_source hy, e.left_inv hy]
      have := (hη ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩ ⟨e, chart_mem_atlas ℂ x⟩).2.2 (e y) hz
      simpa [a, e.left_inv hy, h0] using this
    rcases ((hη ⟨e, chart_mem_atlas ℂ x⟩ ⟨e, chart_mem_atlas ℂ x⟩).1.analyticAt
        (e.open_target.mem_nhds (mem_chart_target ℂ x))).eventually_eq_zero_or_eventually_ne_zero
      with h | h
    · obtain ⟨ρ, hρ, hρ0⟩ := Metric.eventually_nhds_iff_ball.1 h
      filter_upwards [hey, (e.continuousAt (mem_chart_source ℂ x)).preimage_mem_nhds
        (ball_mem_nhds _ (lt_min hr hρ))] with y hy hy' _
      have hc := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (e x) (min r ρ)).isPreconnected
        (fun z hz => (hP z (ball_subset_ball (min_le_left _ _) hz)).differentiableAt
          |>.differentiableWithinAt)
        (fun z hz => by
          rw [(hP z (ball_subset_ball (min_le_left _ _) hz)).deriv]
          simp [a, hρ0 z (ball_subset_ball (min_le_right _ _) hz)])
        hy' (mem_ball_self (lt_min hr hρ))
      rw [← e.left_inv hy.1, ← e.left_inv (mem_chart_source ℂ x), hvP _ hy.2,
        hvP _ (mem_ball_self hr), hc]
    · filter_upwards [hey, (e.continuousAt (mem_chart_source ℂ x)).eventually
        (eventually_nhdsWithin_iff.1 h)] with y hy hne h0
      by_contra hvy
      exact hne (fun he => hvy (congrArg v (e.injOn hy.1 (mem_chart_source ℂ x) he)))
        (hchange y hy.1 h0)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover _ hloc
  refine (t.finite_toSet.image v).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.1 (ht.ge (mem_univ y))
  exact ⟨x, hxt, (hx hy).symm⟩

/-- A map without logarithm with a holomorphic phase form, on a surface of positive genus. -/
theorem exists_isPhaseForm_holomorphic [CompactSpace X] [ConnectedSpace X]
    (hg : 0 < Surface.genus X) :
    ∃ (v : C(X, Circle)) (η : atlas ℂ X → ℂ → ℂ),
      ¬ IsNull v ∧ η ∈ holomorphicOneForms X ∧ IsPhaseForm v η := by
  have hr := (isOfType_genus X).finite_and_finrank_H1_of_closed.2
  have : Nontrivial (H1 X) :=
    Module.nontrivial_of_finrank_pos (R := ℤ) (hr.symm ▸ Nat.mul_pos two_pos hg)
  obtain ⟨α, hα⟩ := exists_ne (0 : H1 X)
  obtain ⟨u, b, hu, hb⟩ := exists_isPhaseForm_cls_eq α
  obtain ⟨η, hη, H, hH, hbη⟩ := exists_eq_holomorphic_add_del
    (fun _ hσ h => (exists_dbar_eq_iff hσ).2 h) hb.mem_realClosedForms
  let w : C(X, Circle) :=
    ⟨fun x => Circle.exp (-1 * H x), Circle.exp.continuous.comp (hH.continuous.const_mul _)⟩
  have hw : IsPhaseForm w ((-1 : ℝ) • del fun x => (H x : ℂ)) :=
    ⟨fun e z hz => by simp [(del_mem_realClosedForms hH).1 e hz],
      fun x => ⟨univ, _, mem_univ x, (isRealPrimitive_del hH).const_smul (-1), fun _ _ => rfl⟩⟩
  have hwn : IsNull w := ⟨⟨fun x => -1 * H x, hH.continuous.const_mul _⟩, fun _ => rfl⟩
  refine ⟨u * w, η, fun hn => hα ?_, hη, ?_⟩
  · rw [← hu, cls_eq_zero_iff]
    simpa using hn.mul hwn.inv
  · have h := hb.mul hw
    rwa [hbη, neg_one_smul, add_neg_cancel_right] at h

/-- **Bands exist.**  A compact connected Riemann surface of positive genus has a band. -/
theorem nonempty_band [CompactSpace X] [ConnectedSpace X] (hg : 0 < Surface.genus X) :
    Nonempty (Band X) := by
  classical
  have : Infinite Circle := Set.infinite_univ_iff.1 (((Ioo_infinite (zero_lt_one' ℝ)).image
    (Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three]) |>.mono Ioo_subset_Icc_self)).mono
      (subset_univ _))
  obtain ⟨v₀, η, hv₀, hη, hphase⟩ := exists_isPhaseForm_holomorphic hg
  obtain ⟨c, hc⟩ := (finite_image_zeros hη hphase).exists_notMem
  let v : C(X, Circle) := v₀ * ContinuousMap.const X c⁻¹
  have hv : ¬ IsNull v := fun h => hv₀ (by
    have := h.mul (isNull_const c)
    rwa [show v * ContinuousMap.const X c = v₀ by ext x; simp [v]] at this)
  have hcoord : ∀ x, v x = 1 → ∃ (G : OpenPartialHomeomorph X ℂ) (ρ : ℝ), 0 < ρ ∧
      G.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ∧ x ∈ G.source ∧ G x = 0 ∧ ball 0 ρ ⊆ G.target ∧
      ∀ y ∈ G.source, v y = Circle.exp (G y).re := fun x hx => by
    have hxc : v₀ x = c := by simpa [v, mul_inv_eq_one] using hx
    obtain ⟨r, P, hr, hsub, hP, hvP⟩ := exists_phase hη hphase x
    set e := chartAt ℂ x
    set P' : ℂ → ℂ := fun z => P z - P (e x)
    have hne : 2 * η ⟨e, chart_mem_atlas ℂ x⟩ (e x) ≠ 0 :=
      mul_ne_zero two_ne_zero fun h => hc ⟨x, h, hxc⟩
    have hP' : ∀ z ∈ ball (e x) r, HasDerivAt P' (2 * η ⟨e, chart_mem_atlas ℂ x⟩ z) z :=
      fun z hz => (hP z hz).sub_const _
    have hPd : DifferentiableOn ℂ P' (ball (e x) r) := fun z hz =>
      (hP' z hz).differentiableAt.differentiableWithinAt
    have hs : HasStrictDerivAt P' (2 * η ⟨e, chart_mem_atlas ℂ x⟩ (e x)) (e x) :=
      (hPd.analyticAt (ball_mem_nhds _ hr)).hasStrictDerivAt.congr_deriv
        (hP' _ (mem_ball_self hr)).deriv
    have hev : ∀ᶠ z in 𝓝 (e x), z ∈ ball (e x) r ∧ deriv P' z ≠ 0 :=
      (isOpen_ball.eventually_mem (mem_ball_self hr)).and
        (((hPd.analyticAt (ball_mem_nhds _ hr)).deriv.continuousAt).eventually_ne
          (by rw [(hP' _ (mem_ball_self hr)).deriv]; exact hne))
    obtain ⟨S, hS, hSo, hxS⟩ := _root_.eventually_nhds_iff.1 hev
    let Q := ((hs.hasStrictFDerivAt_equiv hne).toOpenPartialHomeomorph P').restrOpen S hSo
    have hxQ : e x ∈ Q.source :=
      ⟨HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _, hxS⟩
    have hQ : Q.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) := by
      refine ⟨fun z hz => ((hP' z (hS z hz.2).1).differentiableAt.mdifferentiableAt
        ).mdifferentiableWithinAt, fun u hu => ?_⟩
      have hz := (Q.map_target hu).2
      exact (Q.hasDerivAt_symm hu (hS _ hz).2 ((hP' _ (hS _ hz).1).differentiableAt.hasDerivAt)
        ).differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
    let G := e.trans Q
    have hGx : x ∈ G.source := ⟨mem_chart_source ℂ x, hxQ⟩
    have hG0 : G x = 0 := by simp [G, Q, P']
    obtain ⟨ρ, hρ, hρG⟩ := isOpen_iff.1 G.open_target 0 (hG0 ▸ G.map_source hGx)
    refine ⟨G, ρ, hρ, (mdifferentiable_of_mem_atlas (chart_mem_atlas ℂ x)).trans hQ, hGx, hG0,
      hρG, fun y ⟨hy, hyQ⟩ => ?_⟩
    have h1 := hvP _ (hS _ hyQ.2).1
    have h2 := hvP _ (mem_ball_self hr)
    rw [show e.symm (e.symm.symm y) = y from e.left_inv hy] at h1
    rw [e.left_inv (mem_chart_source ℂ x), hxc] at h2
    change v₀ y * c⁻¹ = Circle.exp (P (e y) - P (e x)).re
    rw [Complex.sub_re, Circle.exp_sub, h1, h2, div_eq_mul_inv]
    rfl
  have : Nonempty (OpenPartialHomeomorph X ℂ) := ⟨chartAt ℂ (Classical.arbitrary X)⟩
  choose! G ρ hρ hG hxG hG0 hball hGv using hcoord
  set L := {x : X | v x = 1}
  have hL : IsCompact L := (isClosed_singleton.preimage v.continuous).isCompact
  -- one radius
  obtain ⟨t, htL, htc⟩ := hL.elim_nhds_subcover
    (fun x => (G x).source ∩ G x ⁻¹' ball 0 (ρ x / 2)) fun x hx =>
      ((G x).isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hxG x hx, by
        rw [mem_preimage, hG0 x hx]; exact mem_ball_self (half_pos (hρ x hx))⟩
  obtain ⟨r, hr, hr1, hrle⟩ : ∃ r > (0 : ℝ), r < 1 ∧ ∀ x ∈ t, r ≤ ρ x / 2 := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
    · refine ⟨min (t.inf' hne fun x => ρ x / 2) (1 / 2), lt_min ?_ (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num), fun x hx => (min_le_left _ _).trans
          (Finset.inf'_le (fun x => ρ x / 2) hx)⟩
      exact (Finset.lt_inf'_iff hne).2 fun x hx => half_pos (hρ x (htL x hx))
  have hcentred : ∀ p ∈ L, ∃ H : OpenPartialHomeomorph X ℂ, H.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ∧
      p ∈ H.source ∧ H p = 0 ∧ H.target = ball 0 r ∧ ∀ y ∈ H.source, v y = Circle.exp (H y).re :=
    fun p hp => by
      obtain ⟨x, hxt, hpx, hpb⟩ := mem_iUnion₂.1 (htc hp)
      let T : OpenPartialHomeomorph ℂ ℂ :=
        (Homeomorph.addRight (-G x p)).toOpenPartialHomeomorph.restrOpen (ball (G x p) r)
          isOpen_ball
      have hT : T.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
        ⟨fun z _ => ((differentiableAt_id.add_const _).mdifferentiableAt).mdifferentiableWithinAt,
          fun z _ => ((differentiableAt_id.add_const _).mdifferentiableAt).mdifferentiableWithinAt⟩
      have hre : Circle.exp (G x p).re = 1 := (hGv x (htL x hxt) p hpx).symm.trans hp
      refine ⟨(G x).trans T, (hG x (htL x hxt)).trans hT, ⟨hpx, trivial, mem_ball_self hr⟩,
        by simp [T], ?_, fun y hy => ?_⟩
      · have hTz : ∀ z, T.symm z = z + G x p := fun z =>
          (Homeomorph.addRight (-G x p)).symm_apply_eq.2 (by simp)
        ext z
        change (z ∈ univ ∩ T.symm ⁻¹' ball (G x p) r ∧ T.symm z ∈ (G x).target) ↔ z ∈ ball 0 r
        simp only [mem_inter_iff, mem_univ, true_and, mem_preimage, hTz, mem_ball, dist_eq_norm,
          add_sub_cancel_right, sub_zero]
        refine ⟨fun h => h.1, fun h => ⟨h, hball x (htL x hxt) (mem_ball_zero_iff.2 ?_)⟩⟩
        linarith [norm_add_le z (G x p), hrle x hxt, mem_ball_zero_iff.1 hpb]
      · change v y = Circle.exp (G x y + -G x p).re
        rw [Complex.add_re, Complex.neg_re, Circle.exp_add, Circle.exp_neg, hre, inv_one, mul_one]
        exact hGv x (htL x hxt) y hy.1
  choose H hH hpH hH0 hHt hHv using hcentred
  -- the discs
  obtain ⟨s, hs⟩ := hL.elim_finite_subcover
    (fun p : L => (H p p.2).source ∩ H p p.2 ⁻¹' {z | |z.im| < r / 4})
    (fun p => (H p p.2).isOpen_inter_preimage
      (isOpen_lt Complex.continuous_im.abs continuous_const))
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hpH p hp, by simp [hH0 p hp, hr]⟩
  set U := ⋃ p ∈ s, (H (p : L) p.2).source ∩ H p p.2 ⁻¹' {z | |z.im| < r / 4}
  have hU : IsOpen U := isOpen_biUnion fun p _ =>
    (H p p.2).isOpen_inter_preimage (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hone : (v '' Uᶜ)ᶜ ∈ 𝓝 (Circle.exp 0) := by
    refine (hU.isClosed_compl.isCompact.image v.continuous).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨y, hy, hy1⟩
    exact hy (hs (hy1.trans Circle.exp_zero))
  obtain ⟨d, hd, hdU⟩ := Metric.mem_nhds_iff.1 (Circle.exp.continuous.tendsto 0 hone)
  set e := s.equivFin.symm
  refine ⟨⟨v, hv, s.card, fun i => H (e i : L) (e i : L).2, fun i => hH _ _, r, hr1,
    fun i => hHt _ _, fun i => hHv _ _, min (r / 4) (d / 2), lt_min (by linarith) (half_pos hd),
    min_le_left _ _, fun x t ht hxt => ?_⟩⟩
  have hmem : x ∈ U := by
    by_contra hx
    exact hdU (show t ∈ ball 0 d by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      have := min_le_right (r / 4) (d / 2)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩) ⟨x, hx, hxt⟩
  obtain ⟨p, hp, hxp, hxi⟩ := mem_iUnion₂.1 hmem
  exact ⟨s.equivFin ⟨p, hp⟩, by simpa [e] using hxp, by simpa [e] using le_of_lt hxi⟩

end StableMappingClass.Recon
