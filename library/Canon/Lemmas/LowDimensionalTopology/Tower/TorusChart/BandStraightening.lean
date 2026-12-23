/-
Straightening a band about an essential circle of the torus.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.RayTube.Straightening
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Topology.AnnulusInTorus
import Canon.Lemmas.Topology.CircleIsotopy
import Canon.Lemmas.Topology.CircleMaps
import Canon.Lemmas.Topology.CylinderPlane

/-!
# Straightening bands of the torus

A band of the torus about an essential circle is the band about a meridian in coordinates of the
torus.  One side of the band becomes the meridian, the torus cut there is an annulus of the plane,
and by the Schoenflies theorem the rest of it beyond the other side is an annulus whose map to the
product is corrected by an isotopy of the circle.

## Main results

* `LowDimensionalTopology.Tower.exists_meridian_lift`: the coordinates with one side on the meridian.
* `LowDimensionalTopology.Tower.exists_annulus_rest`: the annulus beyond the other side.
* `LowDimensionalTopology.Tower.exists_band_straightening`: **straight bands**.
-/

open Set Metric Topology Real
open Homeomorph (toPlane toCylinder toPlane_ne_zero toCylinder_toPlane toPlane_toCylinder
  norm_toPlane continuous_toPlane continuousAt_toCylinder)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A cylinder over a connected set of heights is connected. -/
private theorem isPreconnected_band {s : Set ℝ} (hs : IsPreconnected s) :
    IsPreconnected ((univ : Set Circle) ×ˢ s) :=
  (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace.1.prod hs

/-- **One side on the meridian.**  In suitable coordinates of the torus the side `s = -2` of a band
about an essential circle is the meridian and the height of the band above it is positive and
stays below a full turn. -/
theorem exists_meridian_lift {η : Circle × ℝ → Circle × Circle}
    (hc : ContinuousOn η (univ ×ˢ Icc (-2) 3)) (hi : InjOn η (univ ×ˢ Icc (-2) 3))
    (hess : ∀ γ : C(Circle, Circle × Circle), (∀ z, γ z = η (z, -2)) → ¬ γ.Nullhomotopic) :
    ∃ (h : Circle × Circle ≃ₜ Circle × Circle) (A : Circle × ℝ → Circle) (L : Circle × ℝ → ℝ),
      ContinuousOn A (univ ×ˢ Icc (-2) 3) ∧ Continuous L ∧
      (∀ p ∈ univ ×ˢ Icc (-2) 3, h (A p, Circle.exp (L p)) = η p) ∧
      (∀ z, A (z, -2) = z ∧ L (z, -2) = 0) ∧
      ∀ p ∈ univ ×ˢ Ioc (-2) 3, L p ∈ Ioo 0 (2 * π) := by
  have h2 : (-2 : ℝ) ∈ Icc (-2 : ℝ) 3 := by norm_num
  have hγc : Continuous fun z => η (z, -2) :=
    hc.comp_continuous (Continuous.prodMk_left (-2)) fun z => ⟨trivial, h2⟩
  obtain ⟨h, hh⟩ := Jordan.exists_homeomorph_torus_meridian hγc
    (fun z w e => congrArg Prod.fst (hi ⟨trivial, h2⟩ ⟨trivial, h2⟩ e)) (hess _ fun z => rfl)
  set ξ : Circle × ℝ → Circle × Circle := fun p => h.symm (η p)
  have hξc : ContinuousOn ξ (univ ×ˢ Icc (-2) 3) := h.symm.continuous.comp_continuousOn hc
  have hξ2 : ∀ z, ξ (z, -2) = (z, 1) := fun z => h.symm_apply_eq.2 (hh z).symm
  -- the lift of the height
  let pt : unitInterval × Circle → Circle × ℝ := fun q => (q.2, 5 * (q.1 : ℝ) - 2)
  have hpt : ∀ q, pt q ∈ (univ : Set Circle) ×ˢ Icc (-2 : ℝ) 3 := fun q =>
    ⟨trivial, by simp only [pt]; linarith [q.1.2.1], by simp only [pt]; linarith [q.1.2.2]⟩
  obtain ⟨L₀, hL₀, hL₀0⟩ := Circle.exists_lift_homotopy_of_zero_eq_one
    ⟨fun q => (ξ (pt q)).2, continuous_snd.comp (hξc.comp_continuous (by fun_prop) hpt)⟩
    fun z => by
      show (ξ (pt (0, z))).2 = 1
      simp [pt, hξ2]
  let L : Circle × ℝ → ℝ := fun p => L₀ (projIcc 0 1 zero_le_one ((p.2 + 2) / 5), p.1)
  have hLc : Continuous L := L₀.continuous.comp
    ((continuous_projIcc.comp (by fun_prop)).prodMk continuous_fst)
  have hLe : ∀ p ∈ (univ : Set Circle) ×ˢ Icc (-2 : ℝ) 3, Circle.exp (L p) = (ξ p).2 := by
    rintro ⟨z, s⟩ ⟨-, hs⟩
    simp only [L]
    rw [hL₀]
    show (ξ (pt (_, z))).2 = _
    simp only [pt, projIcc_of_mem zero_le_one
      (show (s + 2) / 5 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
    rw [show 5 * ((s + 2) / 5) - 2 = s by ring]
  have hL2 : ∀ z, L (z, -2) = 0 := fun z => by
    simp only [L, show ((-2 : ℝ) + 2) / 5 = 0 by norm_num, projIcc_left]
    exact hL₀0 z
  -- above the side the height is no full number of turns
  have hno : ∀ p ∈ (univ : Set Circle) ×ˢ Ioc (-2 : ℝ) 3, ∀ m : ℤ, L p ≠ m * (2 * π) := by
    intro p hp m hm
    have hp' : p ∈ (univ : Set Circle) ×ˢ Icc (-2 : ℝ) 3 := ⟨trivial, Ioc_subset_Icc_self hp.2⟩
    have h1 : ξ p = ξ ((ξ p).1, -2) := by
      rw [hξ2]
      exact Prod.ext rfl (by rw [← hLe p hp', hm, Circle.exp_int_mul_two_pi])
    exact hp.2.1.ne' (congrArg Prod.snd (hi hp' ⟨trivial, h2⟩ (h.symm.injective h1)))
  have hS : IsPreconnected (L '' (univ ×ˢ Ioc (-2 : ℝ) 3)) :=
    (isPreconnected_band isPreconnected_Ioc).image _ hLc.continuousOn
  have hbound : ∀ p ∈ (univ : Set Circle) ×ˢ Ioc (-2 : ℝ) 3, |L p| < 2 * π := by
    rintro ⟨z, s⟩ ⟨-, hs⟩
    by_contra hle
    have hcs : Continuous fun r => L (z, r) := hLc.comp (Continuous.prodMk_right z)
    obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc hs.1.le (hcs.abs).continuousOn
      (show 2 * π ∈ Icc |L (z, -2)| |L (z, s)| from
        ⟨by rw [hL2, abs_zero]; positivity, not_lt.1 hle⟩)
    have hr2 : -2 < r := lt_of_le_of_ne hr.1 fun e => by
      simp only [← e, hL2, abs_zero] at hr'
      linarith [pi_pos]
    rcases (abs_eq (by positivity)).1 hr' with e | e
    · exact hno (z, r) ⟨trivial, hr2, hr.2.trans hs.2⟩ 1 (by simpa using e)
    · exact hno (z, r) ⟨trivial, hr2, hr.2.trans hs.2⟩ (-1) (by simpa using e)
  have hsign : (∀ p ∈ (univ : Set Circle) ×ˢ Ioc (-2 : ℝ) 3, 0 < L p) ∨
      ∀ p ∈ (univ : Set Circle) ×ˢ Ioc (-2 : ℝ) 3, L p < 0 := by
    by_contra hcon
    simp only [not_or, not_forall, not_lt] at hcon
    obtain ⟨⟨p, hp, hp0⟩, q, hq, hq0⟩ := hcon
    obtain ⟨r, hr, hr0⟩ := hS.Icc_subset (mem_image_of_mem L hp) (mem_image_of_mem L hq)
      (show (0 : ℝ) ∈ Icc (L p) (L q) from ⟨hp0, hq0⟩)
    exact hno r hr 0 (by simpa using hr0)
  rcases hsign with hpos | hneg
  · exact ⟨h, fun p => (ξ p).1, L, continuous_fst.comp_continuousOn hξc, hLc, fun p hp => by
      rw [hLe p hp]
      exact h.apply_symm_apply (η p), fun z => ⟨by simp only [hξ2], hL2 z⟩,
      fun p hp => ⟨hpos p hp, (abs_lt.1 (hbound p hp)).2⟩⟩
  · refine ⟨((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)).trans h,
      fun p => (ξ p).1, fun p => -L p, continuous_fst.comp_continuousOn hξc, hLc.neg,
      fun p hp => ?_, fun z => ⟨by simp only [hξ2], by simp [hL2]⟩,
      fun p hp => ⟨by linarith [hneg p hp], by linarith [(abs_lt.1 (hbound p hp)).1]⟩⟩
    show h ((ξ p).1, (Circle.exp (-L p))⁻¹) = η p
    rw [Circle.exp_neg, inv_inv, hLe p hp]
    exact h.apply_symm_apply (η p)

/-- **The annulus beyond the other side**: an injective map of the cylinder onto the region between
a Jordan curve about the unit disc and a round circle about it, equal to the given maps at both
ends. -/
theorem exists_annulus_rest {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Function.Injective γ)
    {b : ℝ} (hball : closedBall (0 : ℂ) 1 ⊆ Jordan.inside (range γ))
    (hb : range γ ⊆ ball (0 : ℂ) b)
    (hdeg : ∀ f : C(Circle, Circle), (∀ z, f z = (toCylinder (γ z)).1) → Circle.degree f = 1) :
    ∃ P : Circle × ℝ → ℂ, ContinuousOn P (univ ×ˢ Icc 0 1) ∧ InjOn P (univ ×ˢ Icc 0 1) ∧
      (∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, P p ∈ closedBall 0 b \ Jordan.inside (range γ)) ∧
      (∀ z, P (z, 0) = γ z) ∧ (∀ z, P (z, 1) = (b : ℂ) * z) ∧
      ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ‖P p‖ < b := by
  have hb0 : 0 < b := (norm_nonneg (γ 1)).trans_lt (mem_ball_zero_iff.1 (hb (mem_range_self 1)))
  obtain ⟨G, hGc, hGi, hGim, hGγ, hGb⟩ :=
    Jordan.exists_annulus_map_outer hγ hinj one_pos hball hb
  set R := closedBall (0 : ℂ) b \ Jordan.inside (range γ)
  have hRc : IsCompact R := (isCompact_closedBall _ _).diff
    (Jordan.IsJordanCurve.isOpen_inside ⟨γ, hγ, hinj, rfl⟩)
  have : CompactSpace R := isCompact_iff_compactSpace.1 hRc
  let e : R ≃ₜ ↥(G '' R) := Continuous.homeoOfEquivCompactToT2
    (f := (Equiv.Set.imageOfInjOn G R hGi)) (hGc.mapsToRestrict (mapsTo_image G R))
  have he : ∀ x : R, (e x : Circle × ℝ) = G x := fun x => rfl
  have hmem : ∀ p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1, p ∈ G '' R := fun p hp => hGim ▸ hp
  classical
  let Q : Circle × ℝ → ℂ := fun p =>
    if hp : p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 then (e.symm ⟨p, hmem p hp⟩ : ℂ) else 0
  have hQc : ContinuousOn Q (univ ×ˢ Icc 0 1) := continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_subtype_val.subtype_mk fun p => hmem p.1 p.2))).congr fun p => by
        simp only [domRestrict_apply, Q, dif_pos p.2]
        rfl)
  have hQ : ∀ p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1, Q p ∈ R ∧ G (Q p) = p := fun p hp => by
    simp only [Q, dif_pos hp]
    exact ⟨(e.symm _).2, by rw [← he, e.apply_symm_apply]⟩
  have h1 : ∀ z : Circle, ((z, (1 : ℝ)) : Circle × ℝ) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 :=
    fun z => ⟨trivial, right_mem_Icc.2 zero_le_one⟩
  have h0 : ∀ z : Circle, ((z, (0 : ℝ)) : Circle × ℝ) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 :=
    fun z => ⟨trivial, left_mem_Icc.2 zero_le_one⟩
  have hQ0 : ∀ z, Q (z, 0) = γ z := fun z => hGi (hQ _ (h0 z)).1
    ⟨ball_subset_closedBall (hb (mem_range_self z)), fun h => h.1 (mem_range_self z)⟩
    ((hQ _ (h0 z)).2.trans (hGγ z).symm)
  have hne : ∀ p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1, Q p ≠ 0 := fun p hp h =>
    (hQ p hp).1.2 (hball (by simp [h]))
  have hnorm : ∀ p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1, ‖Q p‖ = b ↔ p.2 = 1 := by
    intro p hp
    constructor
    · intro h
      have hs : G (Q p) ∈ (univ : Set Circle) ×ˢ {(1 : ℝ)} :=
        hGb ▸ mem_image_of_mem G (mem_sphere_zero_iff_norm.2 h)
      rw [(hQ p hp).2] at hs
      exact hs.2
    · intro h
      have hs : p ∈ G '' sphere (0 : ℂ) b := hGb.symm ▸ ⟨trivial, h⟩
      obtain ⟨x, hx, hxp⟩ := hs
      have hxR : x ∈ R := ⟨sphere_subset_closedBall hx, fun hin => by
        exact (Jordan.disjoint_inside_outside _).le_bot ⟨hin,
          Jordan.compl_ball_subset_outside (isCompact_range hγ) hb
            (by simp [mem_sphere_zero_iff_norm.1 hx])⟩⟩
      rw [hGi (hQ p hp).1 hxR ((hQ p hp).2.trans hxp.symm)]
      exact mem_sphere_zero_iff_norm.1 hx
  -- the parametrisation of the round circle has degree one
  let A : Circle × ℝ → Circle := fun p => (toCylinder (Q p)).1
  have hA : ContinuousOn A (univ ×ˢ Icc 0 1) := fun p hp =>
    (continuousAt_toCylinder (hne p hp)).fst.comp_continuousWithinAt (hQc p hp)
  let f₀ : C(Circle, Circle) :=
    ⟨fun z => A (z, 0), hA.comp_continuous (Continuous.prodMk_left 0) h0⟩
  let f₁ : C(Circle, Circle) :=
    ⟨fun z => A (z, 1), hA.comp_continuous (Continuous.prodMk_left 1) h1⟩
  have hd : Circle.degree f₁ = 1 := by
    rw [← hdeg f₀ fun z => by show (toCylinder (Q (z, 0))).1 = _; rw [hQ0]]
    refine Circle.degree_eq_of_homotopic ⟨⟨⟨fun q => A (q.2, 1 - (q.1 : ℝ)),
      hA.comp_continuous (by fun_prop) fun q => ⟨trivial, by linarith [q.1.2.2],
        by linarith [q.1.2.1]⟩⟩, fun z => ?_, fun z => ?_⟩⟩
    · show A (z, 1 - (0 : ℝ)) = _
      simp [f₁]
    · show A (z, 1 - (1 : ℝ)) = _
      simp [f₀]
  have hQ1 : ∀ z, Q (z, 1) = (b : ℂ) * f₁ z := fun z => by
    conv_lhs => rw [← toPlane_toCylinder (hne _ (h1 z))]
    show (Real.exp (Real.log ‖Q (z, 1)‖) : ℂ) * _ = _
    rw [Real.exp_log (norm_pos_iff.2 (hne _ (h1 z))), (hnorm _ (h1 z)).2 rfl]
    rfl
  have hf₁ : Function.Injective f₁ := fun z w h => congrArg Prod.fst
    (show ((z, (1 : ℝ)) : Circle × ℝ) = (w, 1) by
      rw [← (hQ _ (h1 z)).2, ← (hQ _ (h1 w)).2, hQ1, hQ1, h])
  let θ : Circle ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f₁
      ⟨hf₁, Circle.surjective_of_continuous_of_injective f₁.continuous hf₁⟩)
    f₁.continuous
  have hθ : Circle.degree (θ.symm : C(Circle, Circle)) = 1 := by
    have h := Circle.degree_comp f₁ (θ.symm : C(Circle, Circle))
    rw [hd, one_mul, show f₁.comp (θ.symm : C(Circle, Circle)) = ContinuousMap.id Circle from
      ContinuousMap.ext fun z => θ.apply_symm_apply z, Circle.degree_id] at h
    exact h.symm
  obtain ⟨I, hIc, hIb, hI0, hI1⟩ := Circle.exists_isotopy_id θ.symm hθ
  let u : ℝ → unitInterval := fun r => projIcc 0 1 zero_le_one (1 - r)
  let J : Circle × ℝ → Circle × ℝ := fun p => (I (u p.2) p.1, p.2)
  have hu : Continuous u := continuous_projIcc.comp (by fun_prop)
  have hJc : Continuous J :=
    (hIc.comp ((hu.comp continuous_snd).prodMk continuous_fst)).prodMk continuous_snd
  have hJm : MapsTo J (univ ×ˢ Icc (0 : ℝ) 1) (univ ×ˢ Icc (0 : ℝ) 1) := fun p hp => ⟨trivial, hp.2⟩
  refine ⟨fun p => Q (J p), hQc.comp hJc.continuousOn hJm, fun p hp q hq h => ?_,
    fun p hp => (hQ _ (hJm hp)).1, fun z => ?_, fun z => ?_, fun p hp => ?_⟩
  · have h' : J p = J q := (hQ _ (hJm hp)).2.symm.trans
      ((congrArg G h).trans (hQ _ (hJm hq)).2)
    obtain ⟨hz, hs⟩ := Prod.ext_iff.1 h'
    simp only [J] at hz hs
    rw [hs] at hz
    exact Prod.ext ((hIb _).1 hz) hs
  · show Q (I (u 0) z, 0) = γ z
    rw [show u 0 = 1 by simp [u], hI1, hQ0]
  · show Q (I (u 1) z, 1) = _
    rw [show u 1 = 0 by simp [u], hI0, hQ1]
    exact congrArg (fun w : Circle => (b : ℂ) * w) (θ.apply_symm_apply z)
  · have hp' : p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 := ⟨trivial, Ico_subset_Icc_self hp.2⟩
    exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hQ _ (hJm hp')).1.1)
      fun h => hp.2.2.ne ((hnorm _ (hJm hp')).1 h)

/-- **Straight bands.**  A band of the torus about an essential circle is straight in coordinates
of the torus. -/
theorem exists_band_straightening {η : Circle × ℝ → Circle × Circle}
    (hc : ContinuousOn η (univ ×ˢ Icc (-2) 3)) (hi : InjOn η (univ ×ˢ Icc (-2) 3))
    (hess : ∀ γ : C(Circle, Circle × Circle), (∀ z, γ z = η (z, -2)) → ¬ γ.Nullhomotopic) :
    ∃ τ : Circle × Circle ≃ₜ Circle × Circle,
      ∀ z, ∀ s ∈ Icc (-2 : ℝ) 2, τ (z, Circle.exp (s * (π / 3))) = η (z, s) := by
  obtain ⟨h, A, L, hAc, hLc, hη, hlow, hLpos⟩ := exists_meridian_lift hc hi hess
  let Λ : Circle × ℝ → ℂ := fun p => toPlane (A p, L p)
  have hΛc : ContinuousOn Λ (univ ×ˢ Icc (-2) 3) :=
    continuous_toPlane.comp_continuousOn (hAc.prodMk hLc.continuousOn)
  have hΛi : InjOn Λ (univ ×ˢ Icc (-2) 3) := fun p hp q hq e => by
    have e' : (A p, L p) = (A q, L q) := by
      rw [← toCylinder_toPlane (A p, L p), ← toCylinder_toPlane (A q, L q)]
      exact congrArg toCylinder e
    obtain ⟨e₁, e₂⟩ := Prod.mk.injEq _ _ _ _ ▸ e'
    refine hi hp hq ?_
    rw [← hη p hp, ← hη q hq, e₁, e₂]
  have hin : ∀ {s : ℝ}, s ∈ Icc (-2 : ℝ) 2 → ∀ z : Circle,
      ((z, s) : Circle × ℝ) ∈ (univ : Set Circle) ×ˢ Icc (-2 : ℝ) 3 := fun hs z =>
    ⟨trivial, hs.1, hs.2.trans (by norm_num)⟩
  let γ : Circle → ℂ := fun z => Λ (z, 2)
  have hγc : Continuous γ := hΛc.comp_continuous (Continuous.prodMk_left 2) fun z =>
    hin (right_mem_Icc.2 (by norm_num)) z
  have hγi : Function.Injective γ := fun z w e => congrArg Prod.fst
    (hΛi (hin (right_mem_Icc.2 (by norm_num)) z) (hin (right_mem_Icc.2 (by norm_num)) w) e)
  have hγL : ∀ z, L (z, 2) ∈ Ioo 0 (2 * π) := fun z => hLpos _ ⟨trivial, by norm_num, by norm_num⟩
  -- the unit disc is inside the other side
  have hdeg : ∀ f : C(Circle, Circle), (∀ z, f z = (toCylinder (γ z)).1) →
      Circle.degree f = 1 := by
    intro f hf
    rw [← Circle.degree_id]
    refine Circle.degree_eq_of_homotopic ⟨⟨⟨fun q => A (q.2, 2 - 4 * (q.1 : ℝ)),
      hAc.comp_continuous (by fun_prop) fun q => hin ⟨by linarith [q.1.2.2],
        by linarith [q.1.2.1]⟩ q.2⟩, fun z => ?_, fun z => ?_⟩⟩
    · show A (z, 2 - 4 * (0 : ℝ)) = f z
      rw [hf, show γ z = toPlane (A (z, 2), L (z, 2)) from rfl, toCylinder_toPlane]
      norm_num
    · show A (z, 2 - 4 * (1 : ℝ)) = z
      norm_num
      exact (hlow z).1
  have hball : closedBall (0 : ℂ) 1 ⊆ Jordan.inside (range γ) := by
    have hdisj : Disjoint (closedBall (0 : ℂ) 1) (range γ) := disjoint_left.2 fun x hx ⟨z, hz⟩ => by
      rw [← hz, mem_closedBall_zero_iff, show γ z = toPlane (A (z, 2), L (z, 2)) from rfl,
        norm_toPlane, Real.exp_le_one_iff] at hx
      exact absurd hx (not_le.2 (hγL z).1)
    have h0 : (0 : ℂ) ∉ range γ := fun h =>
      disjoint_left.1 hdisj (mem_closedBall_self zero_le_one) h
    refine Jordan.subset_inside_of_isPreconnected (convex_closedBall _ _).isPreconnected hdisj
      (mem_closedBall_self zero_le_one)
      ((Jordan.mem_inside_or_mem_outside h0).resolve_right fun hout => ?_)
    obtain ⟨ℓ, hℓc, hℓ⟩ := Jordan.hasLogOn_id_of_zero_mem_outside (isCompact_range hγc) hout
    let f : C(Circle, Circle) := ⟨fun z => Circle.exp (ℓ (γ z)).im, Circle.exp.continuous.comp
      (Complex.continuous_im.comp (hℓc.comp_continuous hγc mem_range_self))⟩
    have hf : ∀ z, f z = (toCylinder (γ z)).1 := fun z => by
      have h := hℓ (γ z) (mem_range_self z)
      show Circle.exp _ = Circle.exp (γ z).arg
      rw [Circle.exp_eq_exp]
      obtain ⟨n, hn⟩ : ∃ n : ℤ, (ℓ (γ z)).im = (Complex.exp (ℓ (γ z))).arg + n * (2 * π) := by
        rw [Complex.arg_exp]
        exact ⟨_, (toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-π) _).symm.trans (by
          rw [zsmul_eq_mul])⟩
      refine ⟨n, hn.trans ?_⟩
      rw [show Complex.exp (ℓ (γ z)) = γ z from h.symm]
    have := Circle.degree_exp_comp ⟨fun z => (ℓ (γ z)).im,
      Complex.continuous_im.comp (hℓc.comp_continuous hγc mem_range_self)⟩
    exact one_ne_zero ((hdeg f hf).symm.trans this)
  have hb : range γ ⊆ ball (0 : ℂ) (Real.exp (2 * π)) := by
    rintro _ ⟨z, rfl⟩
    rw [mem_ball_zero_iff, show γ z = toPlane (A (z, 2), L (z, 2)) from rfl, norm_toPlane]
    exact Real.exp_lt_exp.2 (hγL z).2
  obtain ⟨P, hPc, hPi, hPR, hP0, hP1, hPlt⟩ := exists_annulus_rest hγc hγi hball hb hdeg
  -- the band lies inside
  have hΛin : ∀ p ∈ (univ : Set Circle) ×ˢ Ico (-2 : ℝ) 2, Λ p ∈ Jordan.inside (range γ) := by
    intro p hp
    have hsub : (univ : Set Circle) ×ˢ Ico (-2 : ℝ) 2 ⊆ univ ×ˢ Icc (-2 : ℝ) 3 :=
      fun q hq => hin (Ico_subset_Icc_self hq.2) q.1
    refine Jordan.subset_inside_of_isPreconnected
      ((isPreconnected_band isPreconnected_Ico).image Λ (hΛc.mono hsub)) ?_
      (mem_image_of_mem Λ (show ((1 : Circle), (-2 : ℝ)) ∈ (univ : Set Circle) ×ˢ Ico (-2 : ℝ) 2
        from ⟨trivial, by norm_num⟩)) ?_ (mem_image_of_mem Λ hp)
    · refine disjoint_left.2 ?_
      rintro _ ⟨q, hq, rfl⟩ ⟨z, hz⟩
      exact hq.2.2.ne' (congrArg Prod.snd
        (hΛi (hin (right_mem_Icc.2 (by norm_num)) z) (hsub hq) hz))
    · exact hball (by rw [mem_closedBall_zero_iff, norm_toPlane, (hlow 1).2, Real.exp_zero])
  -- the torus cut at the meridian
  let τ₀ : Circle × ℝ → ℂ := fun p =>
    if p.2 ≤ 4 * π / 3 then Λ (p.1, p.2 * (3 / π) - 2)
    else P (p.1, (p.2 - 4 * π / 3) * (3 / (2 * π)))
  have hfirst : ∀ p : Circle × ℝ, p.2 ∈ Icc 0 (4 * π / 3) →
      p.2 * (3 / π) - 2 ∈ Icc (-2 : ℝ) 2 := fun p hp => by
    have : p.2 * (3 / π) ≤ 4 * π / 3 * (3 / π) :=
      mul_le_mul_of_nonneg_right hp.2 (by positivity)
    rw [show 4 * π / 3 * (3 / π) = 4 by field_simp] at this
    exact ⟨by linarith [mul_nonneg hp.1 (by positivity : (0 : ℝ) ≤ 3 / π)], by linarith⟩
  have hsecond : ∀ p : Circle × ℝ, p.2 ∈ Icc (4 * π / 3) (2 * π) →
      (p.2 - 4 * π / 3) * (3 / (2 * π)) ∈ Icc (0 : ℝ) 1 := fun p hp => by
    refine ⟨mul_nonneg (by linarith [hp.1]) (by positivity), ?_⟩
    rw [← show 2 * π / 3 * (3 / (2 * π)) = 1 by field_simp]
    exact mul_le_mul_of_nonneg_right (by linarith [hp.2]) (by positivity)
  have hτ₀c : ContinuousOn τ₀ (univ ×ˢ Icc 0 (2 * π)) := by
    have hS : (univ : Set Circle) ×ˢ Icc 0 (2 * π) = univ ×ˢ Icc 0 (4 * π / 3) ∪
        univ ×ˢ Icc (4 * π / 3) (2 * π) := by
      rw [← prod_union, Icc_union_Icc_eq_Icc (by positivity) (by linarith [pi_pos])]
    rw [hS]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod isClosed_Icc)
      (isClosed_univ.prod isClosed_Icc)
    · refine (hΛc.comp (by fun_prop : Continuous fun p : Circle × ℝ =>
        (p.1, p.2 * (3 / π) - 2)).continuousOn fun p hp => hin (hfirst p hp.2) p.1).congr
        fun p hp => ?_
      simp only [τ₀, if_pos hp.2.2]
      rfl
    · refine (hPc.comp (by fun_prop : Continuous fun p : Circle × ℝ =>
        (p.1, (p.2 - 4 * π / 3) * (3 / (2 * π)))).continuousOn fun p hp =>
          ⟨trivial, hsecond p hp.2⟩).congr fun p hp => ?_
      rcases hp.2.1.eq_or_lt with e | e
      · simp only [τ₀, ← e, le_refl, if_true, Function.comp_apply, sub_self, zero_mul, hP0, γ]
        rw [show 4 * π / 3 * (3 / π) - 2 = (2 : ℝ) by field_simp; ring]
      · simp only [τ₀, if_neg (not_le.2 e)]
        rfl
  have hτ₀lo : ∀ z, τ₀ (z, 0) = toPlane (z, 0) := fun z => by
    simp only [τ₀, if_pos (show (0 : ℝ) ≤ 4 * π / 3 by positivity), zero_mul, zero_sub, Λ,
      (hlow z).1, (hlow z).2]
  have hτ₀hi : ∀ z, τ₀ (z, 2 * π) = toPlane (z, 2 * π) := fun z => by
    simp only [τ₀, if_neg (not_le.2 (show 4 * π / 3 < 2 * π by linarith [pi_pos]))]
    rw [show (2 * π - 4 * π / 3) * (3 / (2 * π)) = 1 by field_simp; ring, hP1]
    rfl
  have hτ₀ne : ∀ p ∈ (univ : Set Circle) ×ˢ Icc 0 (2 * π), τ₀ p ≠ 0 := by
    intro p hp
    by_cases hle : p.2 ≤ 4 * π / 3
    · simp only [τ₀, if_pos hle]
      exact toPlane_ne_zero _
    · simp only [τ₀, if_neg hle]
      exact fun e => (hPR (p.1, _) ⟨trivial, hsecond p ⟨(not_le.1 hle).le, hp.2.2⟩⟩).2
        (hball (by simp [e]))
  -- on the torus
  let π' : ℂ → Circle × Circle := fun z => ((toCylinder z).1, Circle.exp (toCylinder z).2)
  let τ₁ : Circle × Circle → Circle × Circle := fun p =>
    h (π' (τ₀ (p.1, Circle.angle p.2)))
  have hquot : ∀ p ∈ (univ : Set Circle) ×ˢ Icc 0 (2 * π),
      τ₁ (p.1, Circle.exp p.2) = h (π' (τ₀ p)) := by
    rintro ⟨z, θ⟩ ⟨-, hθ⟩
    simp only [τ₁]
    by_cases hend : θ = 0 ∨ θ = 2 * π
    · have hang : Circle.angle (1 : Circle) = 2 * π := by
        unfold Circle.angle
        rw [one_mul, Circle.arg_exp (by linarith [pi_pos]) le_rfl]
        ring
      rcases hend with rfl | rfl
      · rw [Circle.exp_zero, hang, hτ₀hi, hτ₀lo]
        simp [π', toCylinder_toPlane, Circle.exp_two_pi]
      · rw [Circle.exp_two_pi, hang]
    · rw [Circle.angle_eq rfl (lt_of_le_of_ne hθ.1 fun e => hend (Or.inl e.symm))
        (lt_of_le_of_ne hθ.2 fun e => hend (Or.inr e))]
  have hτ₁c : Continuous τ₁ := by
    have : CompactSpace ↥((univ : Set Circle) ×ˢ Icc 0 (2 * π)) :=
      isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_Icc)
    let q : ↥((univ : Set Circle) ×ˢ Icc 0 (2 * π)) → Circle × Circle := fun p =>
      (p.1.1, Circle.exp p.1.2)
    have hq : Continuous q := by fun_prop
    have hang : ∀ w : Circle, Circle.angle w ∈ Icc 0 (2 * π) := fun w =>
      ⟨by
        have := Complex.neg_pi_lt_arg ((w * Circle.exp π : Circle) : ℂ)
        unfold Circle.angle
        linarith, Circle.angle_le w⟩
    rw [(hq.isClosedMap.isQuotientMap hq fun p => ⟨⟨(p.1, Circle.angle p.2), trivial, hang _⟩,
      Prod.ext rfl (Circle.exp_angle _)⟩).continuous_iff]
    refine (h.continuous.comp (((continuousOn_iff_continuous_domRestrict.1
      (fun p hp => ?_ : ContinuousOn (fun p => π' (τ₀ p))
        ((univ : Set Circle) ×ˢ Icc 0 (2 * π))))))).congr fun p => (hquot p.1 p.2).symm
    exact ((continuousAt_toCylinder (hτ₀ne p hp)).fst.prodMk
      (Circle.exp.continuous.continuousAt.comp
        (continuousAt_toCylinder (hτ₀ne p hp)).snd)).comp_continuousWithinAt (hτ₀c p hp)
  have hτ₁i : Function.Injective τ₁ := by
    -- every point has a parameter below a full turn
    have hrep : ∀ p : Circle × Circle, ∃ θ ∈ Ico 0 (2 * π), Circle.exp θ = p.2 := fun p => by
      by_cases h2 : Circle.angle p.2 = 2 * π
      · exact ⟨0, ⟨le_rfl, by positivity⟩, by
          rw [Circle.exp_zero, ← Circle.exp_angle p.2, h2, Circle.exp_two_pi]⟩
      · refine ⟨Circle.angle p.2, ⟨?_, lt_of_le_of_ne (Circle.angle_le _) h2⟩, Circle.exp_angle _⟩
        unfold Circle.angle
        linarith [Complex.neg_pi_lt_arg ((p.2 * Circle.exp π : Circle) : ℂ)]
    have hnorm : ∀ z : Circle, ∀ θ ∈ Ico 0 (2 * π),
        Real.log ‖τ₀ (z, θ)‖ ∈ Ico 0 (2 * π) := by
      intro z θ hθ
      by_cases hle : θ ≤ 4 * π / 3
      · simp only [τ₀, if_pos hle, Λ, norm_toPlane, Real.log_exp]
        rcases (hfirst (z, θ) ⟨hθ.1, hle⟩).1.eq_or_lt with e | e
        · simp only at e
          rw [← e, (hlow z).2]
          exact ⟨le_rfl, by positivity⟩
        · exact Ioo_subset_Ico_self (hLpos _ ⟨trivial, e,
            (hfirst (z, θ) ⟨hθ.1, hle⟩).2.trans (by norm_num)⟩)
      · have hu := hsecond (z, θ) ⟨(not_le.1 hle).le, hθ.2.le⟩
        have h1 : (θ - 4 * π / 3) * (3 / (2 * π)) < 1 := by
          rw [← show 2 * π / 3 * (3 / (2 * π)) = 1 by field_simp]
          exact mul_lt_mul_of_pos_right (by linarith [hθ.2]) (by positivity)
        simp only [τ₀, if_neg hle]
        simp only at hu
        have hR := hPR (z, _) ⟨trivial, hu⟩
        have hone : 1 < ‖P (z, (θ - 4 * π / 3) * (3 / (2 * π)))‖ := by
          by_contra hle'
          exact hR.2 (hball (mem_closedBall_zero_iff.2 (not_lt.1 hle')))
        exact ⟨Real.log_nonneg hone.le, (Real.log_lt_iff_lt_exp (by linarith)).2
          (hPlt (z, _) ⟨trivial, hu.1, h1⟩)⟩
    intro p q e
    obtain ⟨θ, hθ, hθp⟩ := hrep p
    obtain ⟨θ', hθ', hθq⟩ := hrep q
    rw [show p = (p.1, Circle.exp θ) from Prod.ext rfl hθp.symm,
      show q = (q.1, Circle.exp θ') from Prod.ext rfl hθq.symm,
      hquot (p.1, θ) ⟨trivial, Ico_subset_Icc_self hθ⟩,
      hquot (q.1, θ') ⟨trivial, Ico_subset_Icc_self hθ'⟩] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (h.injective e)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e₂
    have hm' : (toCylinder (τ₀ (p.1, θ))).2 = (toCylinder (τ₀ (q.1, θ'))).2 := by
      have h₁ := hnorm p.1 θ hθ
      have h₂ := hnorm q.1 θ' hθ'
      simp only [toCylinder] at hm ⊢
      rcases le_or_gt m (-1) with hm₁ | hm₁
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast hm₁
        nlinarith [h₁.1, h₂.2, pi_pos]
      rcases le_or_gt m 0 with hm₂ | hm₂
      · rw [show m = 0 by omega] at hm
        simpa using hm
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm₂
        nlinarith [h₁.2, h₂.1, pi_pos]
    have e₀ : τ₀ (p.1, θ) = τ₀ (q.1, θ') := by
      rw [← toPlane_toCylinder (hτ₀ne (p.1, θ) ⟨trivial, Ico_subset_Icc_self hθ⟩),
        ← toPlane_toCylinder (hτ₀ne (q.1, θ') ⟨trivial, Ico_subset_Icc_self hθ'⟩)]
      exact congrArg toPlane (Prod.ext e₁ hm')
    -- the two parts are apart
    have hapart : ∀ (z z' : Circle) (a a' : ℝ), a ∈ Icc 0 (4 * π / 3) →
        a' ∈ Ioc (4 * π / 3) (2 * π) → τ₀ (z, a) ≠ τ₀ (z', a') := by
      intro z z' a a' ha ha' e
      have hu := hsecond (z', a') ⟨ha'.1.le, ha'.2⟩
      have hR := hPR (z', _) ⟨trivial, hu⟩
      simp only [τ₀, if_pos ha.2, if_neg (not_le.2 ha'.1)] at e
      rcases (hfirst (z, a) ha).2.eq_or_lt with e2 | e2
      · simp only at e2
        rw [e2] at e
        have h0 := hPi ⟨trivial, left_mem_Icc.2 zero_le_one⟩ ⟨trivial, hu⟩ ((hP0 z).trans e)
        have := congrArg Prod.snd h0
        simp only at this
        exact absurd this (mul_pos (by linarith [ha'.1]) (by positivity)).ne
      · exact hR.2 (e ▸ hΛin _ ⟨trivial, (hfirst (z, a) ha).1, e2⟩)
    have hθθ : p.1 = q.1 ∧ θ = θ' := by
      by_cases hle : θ ≤ 4 * π / 3 <;> by_cases hle' : θ' ≤ 4 * π / 3
      · simp only [τ₀, if_pos hle, if_pos hle'] at e₀
        obtain ⟨e₃, e₄⟩ := Prod.ext_iff.1 (hΛi (hin (hfirst (p.1, θ) ⟨hθ.1, hle⟩) _)
          (hin (hfirst (q.1, θ') ⟨hθ'.1, hle'⟩) _) e₀)
        exact ⟨e₃, mul_right_cancel₀ (div_ne_zero three_ne_zero pi_ne_zero) (sub_left_inj.1 e₄)⟩
      · exact absurd e₀ (hapart _ _ _ _ ⟨hθ.1, hle⟩ ⟨not_le.1 hle', hθ'.2.le⟩)
      · exact absurd e₀.symm (hapart _ _ _ _ ⟨hθ'.1, hle'⟩ ⟨not_le.1 hle, hθ.2.le⟩)
      · simp only [τ₀, if_neg hle, if_neg hle'] at e₀
        obtain ⟨e₃, e₄⟩ := Prod.ext_iff.1 (hPi
          ⟨trivial, hsecond (p.1, θ) ⟨(not_le.1 hle).le, hθ.2.le⟩⟩
          ⟨trivial, hsecond (q.1, θ') ⟨(not_le.1 hle').le, hθ'.2.le⟩⟩ e₀)
        exact ⟨e₃, sub_left_inj.1 (mul_right_cancel₀ (by positivity) e₄)⟩
    exact Prod.ext hθθ.1 (by rw [← hθp, ← hθq, hθθ.2])
  let rot : Circle × Circle ≃ₜ Circle × Circle :=
    (Homeomorph.refl Circle).prodCongr (Homeomorph.mulRight (Circle.exp (2 * π / 3)))
  let τ : Circle × Circle ≃ₜ Circle × Circle := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective τ₁ ⟨hτ₁i, surjective_of_injective_torus hτ₁c hτ₁i⟩) hτ₁c
  refine ⟨rot.trans τ, fun z s hs => ?_⟩
  show τ₁ (z, Circle.exp (s * (π / 3)) * Circle.exp (2 * π / 3)) = η (z, s)
  have hθ : s * (π / 3) + 2 * π / 3 ∈ Icc 0 (4 * π / 3) :=
    ⟨by nlinarith [hs.1, pi_pos], by nlinarith [hs.2, pi_pos]⟩
  rw [← Circle.exp_add, hquot (z, _) ⟨trivial, hθ.1, hθ.2.trans (by linarith [pi_pos])⟩]
  simp only [τ₀, if_pos hθ.2, π', Λ, toCylinder_toPlane]
  rw [show (s * (π / 3) + 2 * π / 3) * (3 / π) - 2 = s by field_simp; ring]
  exact hη _ (hin hs z)

end LowDimensionalTopology.Tower
