import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothableDisc
import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Basic
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A smooth parametrisation of an open disc

A topological disc in space whose interior is a regular zero set of a smooth function has its
interior smoothly parametrised by the open unit disc: the charts of the zero set, pulled back to
the disc, form a smooth family there, and the disc is smoothed for it.

## Main results

* `Canon.Smoothing.exists_smooth_parametrisation`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A nonzero form on space completes to linear coordinates by a projection to the plane. -/
private theorem exists_projection {ℓ : E3 →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) :
    ∃ L : E3 →L[ℝ] ℂ, Bijective (L.prod ℓ) := by
  obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra! h
    exact hℓ (ContinuousLinearMap.ext h)
  have hk : Module.finrank ℝ ℓ.toLinearMap.ker = Module.finrank ℝ ℂ := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero (f := ℓ.toLinearMap)
      (fun h => hℓ (ContinuousLinearMap.ext fun x => LinearMap.congr_fun h x))
    rw [finrank_euclideanSpace_fin] at h
    rw [Complex.finrank_real_complex]
    omega
  let e : ℓ.toLinearMap.ker ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq _ _ hk
  let P : E3 →ₗ[ℝ] ℓ.toLinearMap.ker :=
    (LinearMap.id - (ℓ.toLinearMap.smulRight ((ℓ v)⁻¹ • v))).codRestrict _ fun x => by
      simp [LinearMap.mem_ker, hv]
  refine ⟨(e.toLinearMap.comp P).toContinuousLinearMap, ?_⟩
  set T := (e.toLinearMap.comp P).toContinuousLinearMap.prod ℓ
  have hinj : Injective T := (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hx
    have h3 : P x = 0 := e.injective (h1.trans (map_zero e).symm)
    have h4 : x - ℓ x • ((ℓ v)⁻¹ • v) = 0 := congrArg Subtype.val h3
    rwa [show ℓ x = 0 from h2, zero_smul, sub_zero] at h4
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T.toLinearMap)
    (by simp [Complex.finrank_real_complex])).1 hinj⟩

/-- A topological disc whose part in an open set `U` is its interior and is there the regular zero
set of a smooth function has its interior smoothly parametrised by the open disc, with local smooth
left inverses. -/
theorem exists_smooth_parametrisation {O U : Set E3} {G : E3 → ℝ}
    {φ : closedBall (0 : ℂ) 1 → E3} (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O)
    (hφc : Continuous φ) (hφi : Injective φ) (hU : IsOpen U)
    (hball : ∀ p, φ p ∈ U ↔ ‖(p : ℂ)‖ < 1) (hzero : ∀ y ∈ U, y ∈ range φ ↔ y ∈ O ∧ G y = 0)
    (hdG : ∀ y ∈ range φ, fderiv ℝ G y ≠ 0) :
    ∃ q : ℂ → E3, ContDiffOn ℝ ∞ q (ball 0 1) ∧ InjOn q (ball 0 1) ∧
      q '' ball 0 1 = range φ ∩ U ∧ ∀ a ∈ ball (0 : ℂ) 1, ∃ R : E3 → ℂ,
        ContDiffAt ℝ ∞ R (q a) ∧ ∀ᶠ y in 𝓝 (q a), ∀ b ∈ ball (0 : ℂ) 1, q b = y → R y = b := by
  classical
  let proj : ℂ → closedBall (0 : ℂ) 1 := fun w => ⟨(max 1 ‖w‖)⁻¹ • w, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
      Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]
    exact inv_mul_le_one_of_le₀ (le_max_right _ _) (zero_le_one.trans (le_max_left _ _))⟩
  set f : ℂ → E3 := φ ∘ proj
  have hfc : Continuous f := hφc.comp (((continuous_const.max continuous_norm).inv₀ fun w =>
    (one_pos.trans_le (le_max_left _ _)).ne').smul continuous_id |>.subtype_mk _)
  have hfeq : ∀ p : closedBall (0 : ℂ) 1, f p = φ p := fun p => congrArg φ (Subtype.ext (by
    show (max 1 ‖(p : ℂ)‖)⁻¹ • (p : ℂ) = p
    rw [max_eq_left (mem_closedBall_zero_iff.1 p.2), inv_one, one_smul]))
  have hfi : InjOn f (closedBall 0 1) := fun a ha b hb h => by
    rw [hfeq ⟨a, ha⟩, hfeq ⟨b, hb⟩] at h
    exact congrArg Subtype.val (hφi h)
  have himg : f '' closedBall 0 1 = range φ :=
    Subset.antisymm (image_subset_iff.2 fun w _ => mem_range_self _)
      (range_subset_iff.2 fun p => ⟨p, p.2, hfeq p⟩)
  have hfball : ∀ w ∈ closedBall (0 : ℂ) 1, (f w ∈ U ↔ w ∈ ball (0 : ℂ) 1) := fun w hw => by
    rw [hfeq ⟨w, hw⟩, hball, mem_ball_zero_iff]
  set back : E3 → ℂ := invFunOn f (closedBall 0 1)
  have hbackc : ContinuousOn back (range φ) := himg ▸
    continuousOn_invFunOn (isCompact_closedBall 0 1) hfc.continuousOn hfi
  have hbmem : ∀ y ∈ range φ, back y ∈ closedBall (0 : ℂ) 1 ∧ f (back y) = y := fun y hy =>
    ⟨invFunOn_mem (himg.symm.subset hy), invFunOn_eq (himg.symm.subset hy)⟩
  have hbf : ∀ w ∈ closedBall (0 : ℂ) 1, back (f w) = w := fun w hw => hfi.leftInvOn_invFunOn hw
  -- coordinates of space in which the disc is horizontal
  have hchart : ∀ p : ball (0 : ℂ) 1, ∃ e : OpenPartialHomeomorph E3 (ℂ × ℝ),
      f p ∈ e.source ∧ e.source ⊆ O ∩ U ∧ (∀ y ∈ e.source, (e y).2 = G y) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := fun p => by
    have hp := ball_subset_closedBall p.2
    have hfp : f p ∈ range φ := himg.subset (mem_image_of_mem f hp)
    have hpU : f p ∈ U := (hfball _ hp).2 p.2
    have hpO : f p ∈ O := ((hzero _ hpU).1 hfp).1
    obtain ⟨L, hL⟩ := exists_projection (hdG _ hfp)
    have hd : fderiv ℝ (fun y => (L y, G y)) (f p) = L.prod (fderiv ℝ G (f p)) :=
      (L.hasFDerivAt.prodMk
        ((hG.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by simp)).hasFDerivAt).fderiv
    obtain ⟨e, he, hes, hef, hec, hei⟩ := exists_smoothChart (hO.inter hU)
      (L.contDiff.contDiffOn.prodMk (hG.mono inter_subset_left)) ⟨hpO, hpU⟩
      (by rw [hd]; exact hL)
    exact ⟨e, he, hes, fun y hy => congrArg Prod.snd (hef hy), hec, hei⟩
  choose e hep hesub he2 hec hei using hchart
  have hflat : ∀ p, ∀ a : ℂ, ((a, 0) : ℂ × ℝ) ∈ (e p).target →
      (e p).symm (a, 0) ∈ range φ ∧ (e p).symm (a, 0) ∈ U := fun p a ha => by
    have hs := (e p).map_target ha
    refine ⟨(hzero _ (hesub p hs).2).2 ⟨(hesub p hs).1, ?_⟩, (hesub p hs).2⟩
    rw [← he2 p _ hs, (e p).right_inv ha]
  have hcoord : ∀ p, ∀ w ∈ closedBall (0 : ℂ) 1, f w ∈ (e p).source →
      e p (f w) = ((e p (f w)).1, 0) := fun p w hw hs => Prod.ext rfl (by
    rw [he2 p _ hs]
    exact ((hzero _ (hesub p hs).2).1 (himg.subset (mem_image_of_mem f hw))).2)
  -- the charts of the disc
  let χ : ball (0 : ℂ) 1 → OpenPartialHomeomorph ℂ ℂ := fun p =>
    { toFun := fun w => (e p (f w)).1
      invFun := fun a => back ((e p).symm (a, 0))
      source := ball 0 1 ∩ f ⁻¹' (e p).source
      target := (fun a : ℂ => ((a, 0) : ℂ × ℝ)) ⁻¹' (e p).target
      map_source' := fun w hw => by
        show ((e p (f w)).1, (0 : ℝ)) ∈ (e p).target
        rw [← hcoord p w (ball_subset_closedBall hw.1) hw.2]
        exact (e p).map_source hw.2
      map_target' := fun a ha => by
        obtain ⟨h1, h2⟩ := hflat p a ha
        obtain ⟨h3, h4⟩ := hbmem _ h1
        exact ⟨(hfball _ h3).1 (by rwa [h4]), show f (back _) ∈ _ from
          h4.symm ▸ (e p).map_target ha⟩
      left_inv' := fun w hw => by
        show back ((e p).symm ((e p (f w)).1, 0)) = w
        rw [← hcoord p w (ball_subset_closedBall hw.1) hw.2, (e p).left_inv hw.2,
          hbf w (ball_subset_closedBall hw.1)]
      right_inv' := fun a ha => by
        show (e p (f (back ((e p).symm (a, 0))))).1 = a
        rw [(hbmem _ (hflat p a ha).1).2, (e p).right_inv ha]
      open_source := isOpen_ball.inter ((e p).open_source.preimage hfc)
      open_target := (e p).open_target.preimage (continuous_id.prodMk continuous_const)
      continuousOn_toFun := continuous_fst.comp_continuousOn
        ((e p).continuousOn.comp hfc.continuousOn fun w hw => hw.2)
      continuousOn_invFun := hbackc.comp ((e p).continuousOn_symm.comp
        (continuous_id.prodMk continuous_const).continuousOn fun a ha => ha)
          fun a ha => (hflat p a ha).1 }
  have hχs : ∀ p, ∀ a ∈ (χ p).target, f ((χ p).symm a) = (e p).symm (a, 0) := fun p a ha =>
    (hbmem _ (hflat p a ha).1).2
  -- the change of coordinates
  let c : ball (0 : ℂ) 1 → ball (0 : ℂ) 1 → ℂ → ℂ := fun p p' a => (e p ((e p').symm (a, 0))).1
  have hc : ∀ p p', ∀ x ∈ (χ p).source, x ∈ (χ p').source →
      ContDiffAt ℝ ∞ (c p p') (χ p' x) ∧ c p p' (χ p' x) = χ p x ∧
        (χ p ∘ (χ p').symm =ᶠ[𝓝 (χ p' x)] c p p') := fun p p' x hx hx' => by
    have hc' := hcoord p' x (ball_subset_closedBall hx'.1) hx'.2
    have h1 : (e p').symm (χ p' x, 0) = f x := by
      show (e p').symm ((e p' (f x)).1, 0) = f x
      rw [← hc', (e p').left_inv hx'.2]
    have ht : (χ p' x, (0 : ℝ)) ∈ (e p').target := (χ p').map_source hx'
    refine ⟨?_, congrArg (fun y => (e p y).1) h1, ?_⟩
    · refine contDiffAt_fst.comp (χ p' x) (ContDiffAt.comp (χ p' x) ?_
        (((hei p').contDiffAt ((e p').open_target.mem_nhds ht)).comp (χ p' x)
          (contDiffAt_id.prodMk contDiffAt_const)))
      show ContDiffAt ℝ ∞ (e p) ((e p').symm (χ p' x, 0))
      rw [h1]
      exact (hec p).contDiffAt ((e p).open_source.mem_nhds hx.2)
    · filter_upwards [(χ p').open_target.mem_nhds ((χ p').map_source hx')] with a ha
      exact congrArg (fun y => (e p y).1) (hχs p' a ha)
  have h𝒜 : IsSmoothFamily (range χ) := by
    rintro _ ⟨p, rfl⟩ x hx _ ⟨p', rfl⟩ hx'
    obtain ⟨h1, h2, h3⟩ := hc p p' x hx hx'
    obtain ⟨h1', h2', h3'⟩ := hc p' p x hx' hx
    refine (IsRegularAt.of_injective rfl h1 (injective_fderiv_of_leftInverse
      (G := c p' p) (h1.differentiableAt (by simp)) (h2.symm ▸ h1'.differentiableAt (by simp))
      ?_)).congr_of_eventuallyEq h3
    -- the two changes are inverse to each other
    have hs : ∀ᶠ a in 𝓝 (χ p' x), a ∈ (χ p').target ∧ (χ p').symm a ∈ (χ p).source :=
      ((χ p').open_target.eventually_mem ((χ p').map_source hx')).and
        (((χ p').continuousAt_symm ((χ p').map_source hx')).eventually_mem (by
          rw [(χ p').left_inv hx']; exact (χ p).open_source.mem_nhds hx))
    filter_upwards [hs] with a ha
    obtain ⟨hb1, hb2⟩ := ha
    set w := (χ p').symm a
    have hw : f w = (e p').symm (a, 0) := hχs p' a hb1
    show (e p' ((e p).symm ((e p ((e p').symm (a, 0))).1, 0))).1 = a
    rw [← hw, ← hcoord p w (ball_subset_closedBall hb2.1) hb2.2, (e p).left_inv hb2.2, hw,
      (e p').right_inv hb1]
  have hcov : ∀ z ∈ ball (0 : ℂ) 1, ∃ χ' ∈ range χ, z ∈ χ'.source := fun z hz =>
    ⟨χ ⟨z, hz⟩, mem_range_self _, hz, hep ⟨z, hz⟩⟩
  obtain ⟨σ, -, -, hσb, hσr⟩ := h𝒜.exists_regular_disc hcov
  set τ : ℂ → ℂ := invFunOn σ (ball 0 1)
  have hτ : ∀ a ∈ ball (0 : ℂ) 1, τ a ∈ ball (0 : ℂ) 1 ∧ σ (τ a) = a := fun a ha =>
    ⟨invFunOn_mem (hσb.surjOn ha), invFunOn_eq (hσb.surjOn ha)⟩
  have hτσ : ∀ w ∈ ball (0 : ℂ) 1, τ (σ w) = w := fun w hw => hσb.injOn.leftInvOn_invFunOn hw
  refine ⟨f ∘ τ, fun a ha => ?_, fun a ha b hb h => ?_, ?_, fun a ha => ?_⟩
  · obtain ⟨hw, hwa⟩ := hτ a ha
    set w := τ a
    set p : ball (0 : ℂ) 1 := ⟨w, hw⟩
    have hwp : w ∈ (χ p).source := ⟨hw, hep p⟩
    obtain ⟨ψ, hψr, hψx, -, hψright⟩ := (hσr w hw (χ p) (mem_range_self _) hwp).exists_inverse
    have hval : (σ ∘ (χ p).symm) (χ p w) = a := by rw [comp_apply, (χ p).left_inv hwp, hwa]
    rw [hval] at hψr hψx hψright
    have ht : ψ a ∈ (χ p).target := hψx.symm ▸ (χ p).map_source hwp
    have hev : f ∘ τ =ᶠ[𝓝 a] fun a' => (e p).symm (ψ a', 0) := by
      filter_upwards [hψright, hψr.continuousAt.eventually_mem
        ((χ p).open_target.mem_nhds ht)] with a' h1 h2
      show f (τ a') = _
      conv_lhs => rw [← h1]
      rw [comp_apply, hτσ _ ((χ p).map_target h2).1, hχs p _ h2]
    refine ((((hei p).contDiffAt ((e p).open_target.mem_nhds ?_)).comp a
      (hψr.contDiffAt.prodMk contDiffAt_const)).congr_of_eventuallyEq hev).contDiffWithinAt
    exact ht
  · rw [← (hτ a ha).2, ← (hτ b hb).2, hfi (ball_subset_closedBall (hτ a ha).1)
      (ball_subset_closedBall (hτ b hb).1) h]
  · ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨mem_range_self _, (hfball _ (ball_subset_closedBall (hτ a ha).1)).2 (hτ a ha).1⟩
    · rintro ⟨hy, hyU⟩
      obtain ⟨h1, h2⟩ := hbmem y hy
      have hb : back y ∈ ball (0 : ℂ) 1 := (hfball _ h1).1 (by rwa [h2])
      exact ⟨σ (back y), hσb.mapsTo hb, by rw [comp_apply, hτσ _ hb, h2]⟩
  · obtain ⟨hw, hwa⟩ := hτ a ha
    set w := τ a
    set p : ball (0 : ℂ) 1 := ⟨w, hw⟩
    have hwp : w ∈ (χ p).source := ⟨hw, hep p⟩
    refine ⟨fun y => (σ ∘ (χ p).symm) (e p y).1,
      ContDiffAt.comp (g := σ ∘ (χ p).symm) (f := fun y => (e p y).1) (f w)
        (hσr w hw (χ p) (mem_range_self _) hwp).contDiffAt
        (contDiffAt_fst.comp (f w) ((hec p).contDiffAt ((e p).open_source.mem_nhds hwp.2))), ?_⟩
    filter_upwards [(e p).open_source.mem_nhds hwp.2] with y hy b hb hby
    obtain ⟨hb1, hb2⟩ := hτ b hb
    subst hby
    have hs : τ b ∈ (χ p).source := ⟨hb1, hy⟩
    show σ ((χ p).symm (χ p (τ b))) = b
    rw [(χ p).left_inv hs, hb2]

end Canon.Smoothing

end
