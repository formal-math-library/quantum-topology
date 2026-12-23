import Canon.Other.Proofs.Lemmas.Manifold.Sphere.CrossingSign
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscClasses
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.FreeDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.Winding

/-!
# The crossings of a band

In the three-sphere the determinants of height, sign and the sheet of a band are opposite at its
two crossings. So along each suture the class of the band turns once one way about the one crossing
and once the other way about the other, up to one sign for the suture.

## Main results

* `Canon.Sutured.Frame.exists_band_crossings`
* `Canon.Sutured.Piece.exists_suture_winding`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff Real

namespace Canon.Sutured

open SphereThree

variable {O : Set SphereThree} {P : Piece SphereThree}

/-- A parameter of a circle does not repeat within an interval of length two. -/
private theorem injOn_param {C : Set SphereThree} (e : Circle → C) (he : Injective e) (u : ℝ) :
    InjOn (fun v => (e (Circle.exp v) : SphereThree)) (Icc (u - 1) (u + 1)) := by
  intro a ha b hb hab
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (he (Subtype.ext hab))
  have h1 : (-1 : ℝ) < m := by nlinarith [Real.pi_gt_three, ha.1, hb.2]
  have h2 : (m : ℝ) < 1 := by nlinarith [Real.pi_gt_three, ha.2, hb.1]
  have : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  obtain rfl : m = 0 := by omega
  simpa using hm

/-- A band crosses the sutures in two points, at which its determinants have opposite signs. -/
theorem Frame.exists_band_crossings (F : Frame O P) {D : Set SphereThree} (hD : D ∈ F.bands)
    {Q : Piece SphereThree} (hh : Q.height = P.height) (hs : Q.sign = P.sign)
    {φ : SphereThree → ℂ} (hφ : Q.IsSheet φ) (hsheet : Q.sheet φ = D) :
    ∃ a b, a ≠ b ∧ D ∩ P.sutures = {a, b} ∧
      0 < crossingDet P.height P.sign (fun y => (φ y).im) a ∧
      crossingDet P.height P.sign (fun y => (φ y).im) b < 0 := by
  have hfree : D ∈ F.freeDiscs := hD.1.1
  set t : SphereThree → ℝ := fun y => (φ y).im
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t := Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height := P.isCompactSide.contMDiff
  have hcard : (D ∩ P.sutures).ncard = 2 := by
    refine le_antisymm (not_lt.1 fun h => hD.1.2 ⟨hfree, h⟩) ?_
    obtain ⟨x, hx, rfl⟩ := hfree.1
    exact F.two_le_crossings x hx fun i => disjoint_left.2 fun y hy hy0 =>
      hfree.2 ⟨hfree.1, i, y, hy, hy0⟩
  obtain ⟨a, b, hab, hcross⟩ := ncard_eq_two.1 hcard
  obtain ⟨ha, hb⟩ : a ∈ D ∩ P.sutures ∧ b ∈ D ∩ P.sutures := by simp [hcross]
  have hne : ∀ x ∈ D ∩ P.sutures, crossingDet P.height P.sign t x ≠ 0 := fun x hx => by
    have h := hφ.transverse_sutures x (hh ▸ hx.2.1) (hs ▸ hx.2.2)
      (show x ∈ Q.sheet φ from hsheet ▸ hx.1).2
    rw [hh, hs] at h
    exact crossingDet_ne_zero hH P.contMDiff_sign ht h
  -- the rim as a closed curve
  obtain ⟨f, hfc, hfi, hfD, hfE⟩ := F.exists_param_freeDisc hfree
  let e : Circle → (D ∩ P.edge : Set SphereThree) := fun z =>
    ⟨f z, hfE ▸ mem_image_of_mem f (mem_sphere_zero_iff_norm.2 (Circle.norm_coe z))⟩
  have hmem : ∀ z : Circle, (z : ℂ) ∈ closedBall (0 : ℂ) 1 := fun z =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe z).le
  have he : Injective e := fun z z' h =>
    Circle.ext (hfi (hmem z) (hmem z') (congrArg Subtype.val h))
  set p : ℝ → SphereThree := fun u => (e (Circle.exp u) : SphereThree)
  have hp : Continuous p :=
    hfc.comp_continuous (continuous_subtype_val.comp Circle.exp.continuous) fun u => hmem _
  have hpD : ∀ u, p u ∈ D ∩ P.edge := fun u => (e (Circle.exp u)).2
  have hone : ∀ u, φ (p u) = 1 := fun u => (show p u ∈ Q.sheet φ from hsheet ▸ (hpD u).1).2
  have hsurj : ∀ x ∈ D ∩ P.edge, ∃ u, p u = x := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := hfE ▸ hx
    obtain ⟨u, hu⟩ := Circle.exp_surjective ⟨w, hw⟩
    exact ⟨u, by show f (Circle.exp u : ℂ) = f w; rw [hu]⟩
  obtain ⟨σ, hσ, hdir⟩ := exists_crossing_direction hH ht hp
    (fun u => ⟨(hpD u).2, by simp [t, hone u]⟩) (injOn_param e he) fun u => by
      refine exists_crossingDet_ne_zero hH ht ?_
      have h := hφ.transverse (p u) (hh ▸ (hpD u).2) (hone u)
      rwa [hh] at h
  -- the two crossings along it
  obtain ⟨u, hua⟩ := hsurj a ⟨ha.1, ha.2.1⟩
  obtain ⟨w, huw, hwu, hwb⟩ : ∃ w, u < w ∧ w < u + 2 * π ∧ p w = b := by
    obtain ⟨v, hv⟩ := hsurj b ⟨hb.1, hb.2.1⟩
    obtain ⟨w, hw, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos v u
    obtain ⟨h1, h2⟩ := hw
    have hpw : p (v + w • (2 * π)) = b := by
      rw [← hv]
      show (e _ : SphereThree) = e _
      rw [Circle.exp_eq_exp.2 ⟨w, by rw [zsmul_eq_mul]⟩]
    refine ⟨_, h1, h2.lt_of_ne fun h => hab ?_, hpw⟩
    rw [← hua, ← hpw, h]
    show (e _ : SphereThree) = e _
    rw [Circle.exp_eq_exp.2 (⟨1, by simp⟩ : ∃ m : ℤ, u + 2 * π = u + m * (2 * π))]
  have hnone : ∀ s ∈ Ioo u w, P.sign (p s) ≠ 0 := by
    intro s hs h0
    have hin : p s ∈ D ∩ P.sutures := ⟨(hpD s).1, (hpD s).2, h0⟩
    rw [hcross, ← hua, ← hwb] at hin
    obtain h | h := hin <;> obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (he (Subtype.ext h))
    · have h1 : (0 : ℝ) < m := by nlinarith [hs.1, Real.two_pi_pos]
      have h2 : (m : ℝ) < 1 := by nlinarith [hs.2, Real.two_pi_pos]
      have : 0 < m ∧ m < 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      omega
    · have h1 : (-1 : ℝ) < m := by nlinarith [hs.1, Real.two_pi_pos]
      have h2 : (m : ℝ) < 0 := by nlinarith [hs.2, Real.two_pi_pos]
      have : -1 < m ∧ m < 0 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      omega
  have hca := hdir P.sign P.contMDiff_sign u (by
    rw [crossingDet_swap, hua]
    exact neg_ne_zero.2 (hne a ha))
  have hcb := hdir P.sign P.contMDiff_sign w (by
    rw [crossingDet_swap, hwb]
    exact neg_ne_zero.2 (hne b hb))
  rw [hua, crossingDet_swap, ha.2.2] at hca
  rw [hwb, crossingDet_swap, hb.2.2] at hcb
  obtain ⟨s, hs, hsu⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsGT huw)).and
    (hca.filter_mono (nhdsWithin_mono u fun v (hv : u < v) => hv.ne'))).exists
  obtain ⟨s', hs', hsw⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsLT huw)).and
    (hcb.filter_mono (nhdsWithin_mono w fun v (hv : v < w) => hv.ne))).exists
  simp only [sub_zero] at hsu hsw
  have hsame : 0 < P.sign (p s) * P.sign (p s') := by
    by_contra hle
    have hc : ContinuousOn (fun v => P.sign (p v)) (Ioo u w) :=
      (P.contMDiff_sign.continuous.comp hp).continuousOn
    rcases mul_nonpos_iff.1 (not_lt.1 hle) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨v, hv, hv0⟩ := isPreconnected_Ioo.intermediate_value hs' hs hc ⟨h2, h1⟩
      exact hnone v hv hv0
    · obtain ⟨v, hv, hv0⟩ := isPreconnected_Ioo.intermediate_value hs hs' hc ⟨h1, h2⟩
      exact hnone v hv hv0
  have hsign : crossingDet P.height P.sign t a * crossingDet P.height P.sign t b < 0 := by
    have := mul_pos hsu hsw
    have h2 : (s - u) * (s' - w) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.2 hs.1) (sub_neg.2 hs'.2)
    have h3 : 0 < σ * σ * (P.sign (p s) * P.sign (p s')) := mul_pos (mul_self_pos.2 hσ) hsame
    have h4 := mul_neg_of_pos_of_neg h3 h2
    nlinarith
  rcases mul_neg_iff.1 hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨a, b, hab, hcross, h1, h2⟩
  · exact ⟨b, a, hab.symm, hcross.trans (pair_comm a b), h2, h1⟩

/-- Along a suture there is one sign by which the angle of the class of each band changes over a
full turn by one turn at the first of its crossings and back by one at the second. -/
theorem Piece.exists_suture_winding (P : Piece SphereThree) {x : SphereThree}
    (c : connectedComponentIn P.sutures x ≃ₜ Circle) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ (D : Set SphereThree) (Q : Piece SphereThree)
      (φ : SphereThree → ℂ) (a b : SphereThree) (θ : ℝ → ℝ),
      Q.height = P.height → Q.IsSheet φ → Q.sheet φ = D → a ≠ b → D ∩ P.sutures = {a, b} →
      0 < crossingDet P.height P.sign (fun y => (φ y).im) a →
      crossingDet P.height P.sign (fun y => (φ y).im) b < 0 → Continuous θ →
      (∀ u, Circle.exp (θ u) = sheetClass φ (c.symm (Circle.exp u))) →
      ∀ u, θ (u + 2 * π) - θ u = σ * (2 * π) *
        ((connectedComponentIn P.sutures x).indicator 1 a -
          (connectedComponentIn P.sutures x).indicator 1 b) := by
  set p : ℝ → SphereThree := fun u => (c.symm (Circle.exp u) : SphereThree)
  have hp : Continuous p :=
    continuous_subtype_val.comp (c.symm.continuous.comp Circle.exp.continuous)
  have hps : ∀ u, p u ∈ P.sutures := fun u =>
    connectedComponentIn_subset _ _ (c.symm (Circle.exp u)).2
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height := P.isCompactSide.contMDiff
  obtain ⟨σ₀, hσ₀, hdir⟩ := exists_crossing_direction hH P.contMDiff_sign hp (fun u => hps u)
    (injOn_param c.symm c.symm.injective) fun u =>
      exists_crossingDet_ne_zero hH P.contMDiff_sign
        (P.transverse _ (hps u).1 (by simp [(hps u).2]))
  obtain ⟨σ, hσ, hσσ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * σ₀ := by
    rcases hσ₀.lt_or_gt with h | h
    exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
  refine ⟨σ, hσ, fun D Q φ a b θ hh hφ hsheet hab hcross hpos hneg hθ hθe u₀ => ?_⟩
  set t : SphereThree → ℝ := fun y => (φ y).im
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t := Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hn : ∀ u, ‖φ (p u)‖ = 1 := fun u => hφ.norm_eq_one _ (hh ▸ (hps u).1.ge)
  have hper : ∀ u, p (u + 2 * π) = p u := fun u => by
    show (c.symm _ : SphereThree) = c.symm _
    rw [Circle.exp_eq_exp.2 (⟨1, by simp⟩ : ∃ m : ℤ, u + 2 * π = u + m * (2 * π))]
  have hshift : ∀ u, θ (u + 2 * π) - θ u = θ (u₀ + 2 * π) - θ u₀ := by
    intro u
    obtain ⟨d, hd⟩ := exists_sub_eq_const_of_circleLift
      (g := fun v => sheetClass φ (p v)) isPreconnected_univ
      (hθ.comp (continuous_add_const (2 * π))).continuousOn hθ.continuousOn
      (fun v _ => (hθe (v + 2 * π)).trans (congrArg (sheetClass φ) (hper v))) fun v _ => hθe v
    exact (hd u (mem_univ _)).trans (hd u₀ (mem_univ _)).symm
  have hpD : ∀ u, (∃ m : ℤ, θ u = m * (2 * π)) ↔ p u ∈ D ∩ P.sutures := fun u => by
    rw [← Circle.exp_eq_one, hθe, Circle.ext_iff, coe_sheetClass (hn u), ← hsheet]
    exact ⟨fun h => ⟨⟨hh ▸ (hps u).1.ge, by simpa using h⟩, hps u⟩,
      fun h => by simpa using h.1.2⟩
  -- the direction at a crossing
  have hcr : ∀ u, p u ∈ D ∩ P.sutures → ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      0 < ε * crossingDet P.height P.sign t (p u) →
      ∀ᶠ v in 𝓝[≠] u, 0 < σ * ε * ((θ v - θ u) * (v - u)) := by
    intro u hu ε hε hεd
    have h := hdir t ht u fun h => by simp [h] at hεd
    obtain ⟨m, hm⟩ := (hpD u).2 hu
    have hnear : ∀ᶠ v in 𝓝[≠] u, |θ v - θ u| < π :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt (continuous_abs.comp (hθ.sub continuous_const))
        continuous_const).mem_nhds (show |θ u - θ u| < π by simp [Real.pi_pos]))
    filter_upwards [h, hnear] with v hv hvπ
    have hts : ∀ w, t (p w) = Real.sin (θ w) := fun w => by
      show (φ (p w)).im = _
      rw [← coe_sheetClass (hn w), ← hθe w, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rw [hts, hts, hm, show Real.sin ((m : ℝ) * (2 * π)) = 0 by
      simpa using Real.sin_sub_int_mul_two_pi 0 (-m), sub_zero,
      ← Real.sin_sub_int_mul_two_pi (θ v) m, ← hm] at hv
    set d := θ v - θ u
    have hd0 : d ≠ 0 := fun h0 => by simp [h0] at hv
    have hsd : 0 < Real.sin d * d := by
      rw [abs_lt] at hvπ
      rcases hd0.lt_or_gt with h0 | h0
      · exact mul_pos_of_neg_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt h0 hvπ.1) h0
      · exact mul_pos (Real.sin_pos_of_pos_of_lt_pi h0 hvπ.2) h0
    set W := crossingDet P.height P.sign t (p u)
    have h1 := mul_pos (mul_pos hv hsd) (mul_pos hσσ hεd)
    have h2 : 0 < σ₀ * σ₀ * (W * W) * (Real.sin d * Real.sin d) := by
      have hW : W ≠ 0 := fun h0 => by simp [h0] at hεd
      have hsn : Real.sin d ≠ 0 := fun h0 => by simp [h0] at hsd
      exact mul_pos (mul_pos (mul_self_pos.2 hσ₀) (mul_self_pos.2 hW)) (mul_self_pos.2 hsn)
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos h2.le (not_lt.1 hcon)
    nlinarith
  have hsub : D ∩ P.sutures ⊆ {a, b} := hcross.subset
  have hmemC : ∀ u, p u ∈ connectedComponentIn P.sutures x := fun u => (c.symm (Circle.exp u)).2
  have hsurj : ∀ y ∈ connectedComponentIn P.sutures x, ∃ u, p u = y := fun y hy => by
    obtain ⟨u, hu⟩ := Circle.exp_surjective (c ⟨y, hy⟩)
    exact ⟨u, by simp [p, hu]⟩
  have hpeq : ∀ {v v'}, p v = p v' → ∃ m : ℤ, v = v' + m * (2 * π) := fun h =>
    Circle.exp_eq_exp.1 (c.symm.injective (Subtype.ext h))
  have hnot : ∀ {u v}, u < v → v < u + 2 * π → p v ≠ p u := by
    intro u v h1 h2 h
    obtain ⟨m, hm⟩ := hpeq h
    have h3 : (0 : ℝ) < m := by nlinarith [Real.two_pi_pos]
    have h4 : (m : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
    have : 0 < m ∧ m < 1 := ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
    omega
  have hstep : ∀ u w, u < w → p u ∈ D ∩ P.sutures → p w ∈ D ∩ P.sutures →
      (∀ s ∈ Ioo u w, p s ∉ D ∩ P.sutures) → ∀ ε ε' : ℝ, (ε = 1 ∨ ε = -1) → (ε' = 1 ∨ ε' = -1) →
      0 < ε * crossingDet P.height P.sign t (p u) →
      0 < ε' * crossingDet P.height P.sign t (p w) → θ w - θ u = σ * (ε + ε') * π := by
    intro u w huw hu hw hnone ε ε' hε hε' h h'
    obtain ⟨k, hk⟩ := (hpD u).2 hu
    obtain ⟨l, hl⟩ := (hpD w).2 hw
    have hpm : ∀ {ε : ℝ}, (ε = 1 ∨ ε = -1) → σ * ε = 1 ∨ σ * ε = -1 := fun hε => by
      rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num
    rw [mul_add]
    exact angle_sub_eq_of_crossings hθ huw hk hl
      (fun s hs m hm => hnone s hs ((hpD s).1 ⟨m, hm⟩)) (hpm hε) (hpm hε')
      (hcr u hu ε hε h) (hcr w hw ε' hε' h')
  have ha : a ∈ D ∩ P.sutures := hcross.symm.subset (mem_insert a _)
  have hb : b ∈ D ∩ P.sutures := hcross.symm.subset (mem_insert_of_mem a rfl)
  by_cases haC : a ∈ connectedComponentIn P.sutures x <;>
    by_cases hbC : b ∈ connectedComponentIn P.sutures x
  · rw [indicator_of_mem haC, indicator_of_mem hbC, Pi.one_apply, Pi.one_apply, sub_self, mul_zero]
    obtain ⟨u, rfl⟩ := hsurj a haC
    obtain ⟨v, hv⟩ := hsurj b hbC
    obtain ⟨k, ⟨h1, h2⟩, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos v u
    set w := v + k • (2 * π)
    have hw : p w = b := by
      rw [← hv]
      show (c.symm _ : SphereThree) = c.symm _
      rw [Circle.exp_eq_exp.2
        (⟨k, by simp [w, zsmul_eq_mul]⟩ : ∃ m : ℤ, w = v + m * (2 * π))]
    have h2' : w < u + 2 * π := h2.lt_of_ne fun h => hab (by rw [← hw, h, hper])
    have hfree : ∀ s, u < s → s < u + 2 * π → s ≠ w → p s ∉ D ∩ P.sutures := fun s h3 h4 h5 hs => by
      rcases hsub hs with h | h
      · exact hnot h3 h4 h
      · rcases h5.lt_or_gt with h' | h'
        · exact hnot h' (by linarith) (hw.trans (mem_singleton_iff.1 h).symm)
        · exact hnot h' (by linarith) ((mem_singleton_iff.1 h).trans hw.symm)
    have e1 := hstep u w h1 ha (hw ▸ hb)
      (fun s hs => hfree s hs.1 (hs.2.trans h2') hs.2.ne) 1 (-1) (.inl rfl) (.inr rfl)
      (by linarith) (by rw [hw]; linarith)
    have e2 := hstep w (u + 2 * π) h2' (hw ▸ hb) (by rw [hper]; exact ha)
      (fun s hs => hfree s (h1.trans hs.1) hs.2 hs.1.ne') (-1) 1 (.inr rfl) (.inl rfl)
      (by rw [hw]; linarith) (by rw [hper]; linarith)
    rw [← hshift u]
    linarith
  · rw [indicator_of_mem haC, indicator_of_notMem hbC, Pi.one_apply, sub_zero, mul_one]
    obtain ⟨u, rfl⟩ := hsurj a haC
    have e := hstep u (u + 2 * π) (by linarith [Real.two_pi_pos]) ha (by rw [hper]; exact ha)
      (fun s hs hsD => (hsub hsD).elim (hnot hs.1 hs.2) fun h => hbC ((mem_singleton_iff.1 h) ▸
        hmemC s)) 1 1 (.inl rfl) (.inl rfl) (by linarith) (by rw [hper]; linarith)
    rw [← hshift u, e]
    ring
  · rw [indicator_of_notMem haC, indicator_of_mem hbC, Pi.one_apply, zero_sub]
    obtain ⟨u, rfl⟩ := hsurj b hbC
    have e := hstep u (u + 2 * π) (by linarith [Real.two_pi_pos]) hb (by rw [hper]; exact hb)
      (fun s hs hsD => (hsub hsD).elim (fun h => haC (h ▸ hmemC s)) fun h =>
        hnot hs.1 hs.2 (mem_singleton_iff.1 h)) (-1) (-1) (.inr rfl) (.inr rfl) (by linarith)
      (by rw [hper]; linarith)
    rw [← hshift u, e]
    ring
  · rw [indicator_of_notMem haC, indicator_of_notMem hbC, sub_self, mul_zero, sub_eq_zero]
    refine (hasLiftOn_iff_periodic c hθ hθe).1 (hφ.hasLiftOn_sheetClass.mono fun y hy => ?_) u₀
    have hy' := connectedComponentIn_subset _ _ hy
    refine ⟨show 0 ≤ Q.height y from hh ▸ hy'.1.ge, fun h => ?_⟩
    rcases hsub ⟨hsheet ▸ h, hy'⟩ with h | h
    exacts [haC (h ▸ hy), hbC (mem_singleton_iff.1 h ▸ hy)]

end Canon.Sutured

end
