import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CircleBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CutSystems
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Equivalence
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Surgery

/-!
# A curve crossing a non-separating curve once

A small oval across a curve and a curve in the complement passing through the two halves of its
disc cross in points of both halves. An arc of the second curve from one half of the oval to the
other, with the arc of the oval back, is a curve crossing the first curve once.

## Main results

* `Canon.exists_dual`: a non-separating curve has a curve crossing it once.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

/-- A point on the circle of radius `ρ` about the origin has an angle. -/
lemma exists_circle_angle {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℝ × ℝ} (h : z.1 ^ 2 + z.2 ^ 2 = ρ ^ 2) :
    ∃ t, (ρ * cos (2 * π * t), ρ * sin (2 * π * t)) = z := by
  refine ⟨Complex.arg ⟨z.1, z.2⟩ / (2 * π), ?_⟩
  have hn : ‖(⟨z.1, z.2⟩ : ℂ)‖ = ρ := by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h, sqrt_sq hρ]
  rw [mul_div_cancel₀ _ two_pi_pos.ne', ← hn]
  exact Prod.ext (Complex.norm_mul_cos_arg _) (Complex.norm_mul_sin_arg _)

/-- An angle with positive sine is, up to whole turns, strictly between none and half a turn. -/
lemma fract_mem_Ioo_of_sin_pos {x : ℝ} (h : 0 < sin (2 * π * x)) :
    Int.fract x ∈ Ioo (0 : ℝ) (1 / 2) := by
  rw [← Int.fract_add_floor x, mul_add, mul_comm _ (⌊x⌋ : ℝ), sin_add_int_mul_two_pi] at h
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  refine ⟨lt_of_le_of_ne h0 fun e => by simp [← e] at h, not_le.1 fun hge => ?_⟩
  have hs : sin (2 * π * Int.fract x - 2 * π) ≤ 0 :=
    sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  rw [sin_sub_two_pi] at hs
  linarith

/-- A continuous function which is nonzero on a closed set, positive at one of its points and
negative at a later one, changes sign between two of them with none of the set in between. -/
lemma exists_adjacent_sign_change {K : Set ℝ} (hK : IsClosed K) {H : ℝ → ℝ}
    (hH : ContinuousOn H K) (hne : ∀ t ∈ K, H t ≠ 0) {u v : ℝ} (huv : u ≤ v) (hu : u ∈ K)
    (hv : v ∈ K) (hpos : 0 < H u) (hneg : H v < 0) :
    ∃ x y, u ≤ x ∧ x < y ∧ y ≤ v ∧ x ∈ K ∧ y ∈ K ∧ 0 < H x ∧ H y < 0 ∧
      ∀ t ∈ Ioo x y, t ∉ K := by
  set A := (K ∩ Icc u v) ∩ H ⁻¹' Iic 0
  have hA : IsClosed A := (hH.mono inter_subset_left).preimage_isClosed_of_isClosed
    (hK.inter isClosed_Icc) isClosed_Iic
  have hy : sInf A ∈ A := hA.csInf_mem ⟨v, ⟨hv, huv, le_rfl⟩, hneg.le⟩ ⟨u, fun t ht => ht.1.2.1⟩
  set y := sInf A
  have hyneg : H y < 0 := lt_of_le_of_ne hy.2 (hne y hy.1.1)
  set B := (K ∩ Icc u y) ∩ H ⁻¹' Ici 0
  have hB : IsClosed B := (hH.mono inter_subset_left).preimage_isClosed_of_isClosed
    (hK.inter isClosed_Icc) isClosed_Ici
  have hx : sSup B ∈ B := hB.csSup_mem ⟨u, ⟨hu, le_rfl, hy.1.2.1⟩, hpos.le⟩
    ⟨y, fun t ht => ht.1.2.2⟩
  set x := sSup B
  have hxpos : 0 < H x := lt_of_le_of_ne hx.2 (hne x hx.1.1).symm
  refine ⟨x, y, hx.1.2.1, lt_of_le_of_ne hx.1.2.2 fun e => ?_, hy.1.2.2, hx.1.1, hy.1.1, hxpos,
    hyneg, fun t ht htK => ?_⟩
  · rw [e] at hxpos
    linarith
  · rcases lt_or_gt_of_ne (hne t htK) with h | h
    · have := csInf_le ⟨u, fun s hs => hs.1.2.1⟩
        (show t ∈ A from ⟨⟨htK, hx.1.2.1.trans ht.1.le, ht.2.le.trans hy.1.2.2⟩, h.le⟩)
      exact (not_lt.2 this) ht.2
    · have := le_csSup ⟨y, fun s hs => hs.1.2.2⟩
        (show t ∈ B from ⟨⟨htK, hx.1.2.1.trans ht.1.le, ht.2.le⟩, h.le⟩)
      exact (not_lt.2 this) ht.1

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

namespace IsAnnularBand

variable {e : ℝ × ℝ → F}

/-- A small round band in the coordinates of a band is a band. -/
theorem comp_circleBand (he : IsAnnularBand (𝓡 2) e) (z₀ : ℝ × ℝ) {k : ℝ} (hk : k ≠ 0)
    (hk' : 6 * |k| < 1) :
    IsAnnularBand (𝓡 2) fun q => e (z₀ + k • CircleBand.band 2 q) := by
  have hc : ContDiff ℝ ∞ fun q => z₀ + k • CircleBand.band 2 q :=
    contDiff_const.add ((CircleBand.contDiff_band 2).const_smul k)
  have hb := CircleBand.isAnnularBand_band (c := 2) one_lt_two
  have hbd : ∀ q, |k * (CircleBand.band 2 q).1| ≤ 3 * |k| := fun q => by
    rw [abs_mul, mul_comm 3]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg k)
    change |CircleBand.radius 2 q.2 * cos _| ≤ 3
    rw [abs_mul, abs_of_pos (CircleBand.radius_pos one_lt_two _)]
    have := (CircleBand.radius_mem 2 q.2).2
    have := pi_le_four
    nlinarith [abs_cos_le_one (2 * π * q.1), CircleBand.radius_pos one_lt_two q.2]
  refine ⟨he.contMDiff.comp hc.contMDiff, fun x s => ?_, fun p q h => ?_, fun q => ?_⟩
  · show e (z₀ + k • CircleBand.band 2 (x + 1, s)) = e (z₀ + k • CircleBand.band 2 (x, s))
    rw [hb.periodic]
  · obtain ⟨h₂, m, h₁⟩ := he.injective_mod _ _ h
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h₁
    have hm : |(m : ℝ)| < 1 := by
      have h3 := abs_le.1 (hbd p)
      have h4 := abs_le.1 (hbd q)
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    rw [int_eq_zero_of_abs_lt hm, Int.cast_zero, add_zero, add_left_cancel_iff] at h₁
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, add_left_cancel_iff] at h₂
    exact hb.injective_mod p q (Prod.ext (mul_left_cancel₀ hk h₁).symm (mul_left_cancel₀ hk h₂))
  · have hd : HasFDerivAt (fun q => z₀ + k • CircleBand.band 2 q)
        (k • CircleBand.bandDeriv 2 q) q :=
      ((CircleBand.hasFDerivAt_band 2 q).const_smul k).const_add z₀
    change Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e ∘ fun q => z₀ + k • CircleBand.band 2 q) q)
    rw [mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) q (he.contMDiff.mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv]
    refine (he.bijective_mfderiv _).comp ?_
    have h := hb.bijective_mfderiv q
    rw [mfderiv_eq_fderiv, (CircleBand.hasFDerivAt_band 2 q).fderiv] at h
    exact (MulAction.bijective₀ hk).comp h

/-- A connected set off the core which leaves the half of a small disc on one side of the core
meets the half circle there. -/
theorem exists_mem_semicircle [T2Space F] (he : IsAnnularBand (𝓡 2) e) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {C : Set F} (hC : IsPreconnected C) (hCa : ∀ x, e (x, 0) ∉ C) (σ : ℝ) {z : ℝ × ℝ}
    (hz : z.1 ^ 2 + z.2 ^ 2 < ρ ^ 2) (hzσ : 0 < σ * z.2) (hzC : e z ∈ C) {w : F} (hw : w ∈ C)
    (hwD : w ∉ e '' {u | u.1 ^ 2 + u.2 ^ 2 ≤ ρ ^ 2}) :
    ∃ t, 0 < σ * sin (2 * π * t) ∧ e (ρ * cos (2 * π * t), ρ * sin (2 * π * t)) ∈ C := by
  set D := e '' {u | u.1 ^ 2 + u.2 ^ 2 < ρ ^ 2 ∧ 0 < σ * u.2}
  set D' := e '' ({u | u.1 ^ 2 + u.2 ^ 2 ≤ ρ ^ 2 ∧ 0 ≤ σ * u.2})
  have hD : IsOpen D := he.isLocalDiffeomorph.isOpenMap _
    ((isOpen_lt (show Continuous fun u : ℝ × ℝ => u.1 ^ 2 + u.2 ^ 2 by fun_prop)
      continuous_const).inter
      (isOpen_lt continuous_const (show Continuous fun u : ℝ × ℝ => σ * u.2 by fun_prop)))
  have hD' : IsClosed D' := by
    refine ((IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc
      : IsCompact (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ)) ?_ ?_).image he.contMDiff.continuous).isClosed
    · exact (isClosed_le (show Continuous fun u : ℝ × ℝ => u.1 ^ 2 + u.2 ^ 2 by fun_prop)
        continuous_const).inter
        (isClosed_le continuous_const (show Continuous fun u : ℝ × ℝ => σ * u.2 by fun_prop))
    · rintro u ⟨hu, -⟩
      exact ⟨abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg u.2]) hρ),
        abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg u.1]) hρ)⟩
  have hsub : D ⊆ D' := image_mono fun u hu => ⟨hu.1.le, hu.2.le⟩
  by_contra hno
  push Not at hno
  have hcov : C ⊆ D ∪ D'ᶜ := fun x hx => by
    by_cases hx' : x ∈ D'
    · obtain ⟨u, ⟨hu, huσ⟩, rfl⟩ := hx'
      rcases huσ.eq_or_lt with h0 | h0
      · rcases mul_eq_zero.1 h0.symm with e0 | e0
        · simp [e0] at hzσ
        · exact absurd (show e (u.1, 0) ∈ C by rw [← e0]; exact hx) (hCa _)
      rcases hu.eq_or_lt with h1 | h1
      · obtain ⟨t, rfl⟩ := exists_circle_angle hρ h1
        refine absurd hx (hno t ?_)
        by_contra hle
        have : σ * (ρ * sin (2 * π * t)) ≤ 0 := by
          rw [mul_left_comm]; exact mul_nonpos_of_nonneg_of_nonpos hρ (not_lt.1 hle)
        exact (not_lt.2 this) h0
      · exact .inl ⟨u, ⟨h1, h0⟩, rfl⟩
    · exact .inr hx'
  have hw' : w ∈ D'ᶜ := fun h => hwD (image_mono (fun u hu => hu.1) h)
  obtain ⟨x, -, hx, hx'⟩ := hC D D'ᶜ hD hD'.isOpen_compl hcov
    ⟨e z, hzC, z, ⟨hz, hzσ⟩, rfl⟩ ⟨w, hw, hw'⟩
  exact hx' (hsub hx)

end IsAnnularBand

variable [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- A curve not separating a connected open set is crossed once by a curve of that set. -/
theorem exists_dual (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hna : IsPreconnected (U \ a.range)) :
    ∃ d : SimpleClosedCurve (𝓡 2) F, d.range ⊆ U ∧ a.IsTransverse d ∧
      (a.range ∩ d.range).ncard = 1 := by
  obtain ⟨e, he, hcore, heU⟩ := a.exists_band_subset o hU ha
  have hmem : ∀ z : ℝ × ℝ, e z ∈ a.range ↔ z.2 = 0 := fun z => by
    refine ⟨fun ⟨t, h⟩ => ?_, fun h => ⟨z.1, (hcore z.1).symm.trans (by rw [← h])⟩⟩
    exact ((he.injective_mod (t, 0) z ((hcore t).trans h)).1).symm
  set V := U \ a.range
  have hV : IsOpen V := hU.sdiff a.isCompact_range.isClosed
  -- a curve in the complement through points above and below the core and a point further off
  have h0 := he.comp_circleBand (0, 5 / 32) (k := 3 / 64) (by norm_num) (by norm_num)
  set c₀ := h0.parallel 0
  have hc₀ : ∀ t, c₀ t = e (3 / 32 * cos (2 * π * t), 5 / 32 + 3 / 32 * sin (2 * π * t)) :=
    fun t => by
      change e ((0, 5 / 32) + (3 / 64 : ℝ) • CircleBand.band 2 (t, 0)) = _
      simp [CircleBand.band, CircleBand.radius]
      ring_nf
  have hc₀V : c₀.range ⊆ V := by
    rintro _ ⟨t, rfl⟩
    rw [show c₀.toFun t = _ from hc₀ t]
    refine ⟨heU (mem_range_self _), fun h => ?_⟩
    have := (hmem _).1 h
    have := neg_one_le_sin (2 * π * t)
    simp only at *
    linarith
  set S : Set F := {e (0, 1 / 16), e (0, 1 / 4)}
  have hne : ∀ z : ℝ × ℝ, |z.1| < 1 / 2 → z ≠ (0, 1 / 16) → z ≠ (0, 1 / 4) → e z ∉ S := by
    intro z hz h1 h2 h
    rcases h with h | h <;>
      obtain ⟨hs, m, hm⟩ := he.injective_mod _ _ (show e z = _ from h) <;>
      simp only at hs hm <;>
      rw [int_eq_zero_of_abs_lt (show |(m : ℝ)| < 1 by
        rw [show (m : ℝ) = -z.1 by linarith, abs_neg]; linarith), Int.cast_zero, add_zero] at hm
    exacts [h1 (Prod.ext hm.symm hs), h2 (Prod.ext hm.symm hs)]
  obtain ⟨g, hg, hgy⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2) (hV.sdiff
      (Set.toFinite S).isClosed) (isPreconnected_diff_finite (E := EuclideanSpace ℝ (Fin 2))
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) hV hna
        (Set.toFinite S))
    (x := e (3 / 32, 5 / 32)) (y := e (0, -(1 / 16)))
    ⟨⟨heU (mem_range_self _), fun h => by simpa using (hmem _).1 h⟩,
      hne _ (by norm_num [abs_lt]) (by norm_num) (by norm_num)⟩
    ⟨⟨heU (mem_range_self _), fun h => by simpa using (hmem _).1 h⟩,
      hne _ (by norm_num) (by norm_num) (by norm_num)⟩
  obtain ⟨c, hc, -⟩ := c₀.exists_map (IsTwistGenerated.of_isotopy hg.isCompactlyIsotopicToId)
  have hcV : c.range ⊆ V := by
    rintro _ ⟨t, rfl⟩
    rw [hc]
    exact (hg.mono sdiff_subset).mapsTo (hc₀V ⟨t, rfl⟩)
  have hfix : ∀ x ∈ S, g x = x := fun x hx => hg.apply_of_notMem fun h => h.2 hx
  have hpu : e (0, 1 / 16) ∈ c.range := ⟨-(1 / 4), by
    rw [hc, comp_apply, show c₀.toFun (-(1 / 4)) = _ from hc₀ _,
      show 2 * π * -(1 / 4) = -(π / 2) by ring]
    simp only [cos_neg, cos_pi_div_two, mul_zero, sin_neg, sin_pi_div_two]
    rw [show (5 / 32 + 3 / 32 * -1 : ℝ) = 1 / 16 by norm_num, hfix _ (by simp [S])]⟩
  have hq : e (0, 1 / 4) ∈ c.range := ⟨1 / 4, by
    rw [hc, comp_apply, show c₀.toFun (1 / 4) = _ from hc₀ _,
      show 2 * π * (1 / 4) = π / 2 by ring]
    simp only [cos_pi_div_two, mul_zero, sin_pi_div_two, mul_one]
    rw [show (5 / 32 + 3 / 32 : ℝ) = 1 / 4 by norm_num, hfix _ (by simp [S])]⟩
  have hpl : e (0, -(1 / 16)) ∈ c.range := ⟨0, by
    rw [hc, comp_apply, show c₀.toFun 0 = _ from hc₀ _]
    simpa using hgy⟩
  -- an oval across the core transverse to that curve
  have hb := he.comp_circleBand (0, 0) (k := 1 / 16) (by norm_num) (by norm_num)
  obtain ⟨s, -, -, hs⟩ := hb.exists_isTransverse_parallel (fun _ : Unit => c) zero_lt_one
    (finite_empty : (∅ : Set ℝ).Finite)
  set b := hb.parallel s
  have hbc : b.IsTransverse c := hs ()
  set ρ := CircleBand.radius 2 s / 16
  have hρ : 1 / 16 < ρ ∧ ρ < 3 / 16 := by
    obtain ⟨h₁, h₂⟩ := CircleBand.radius_mem 2 s
    have := pi_le_four
    simp only [ρ]
    constructor <;> linarith
  have hbf : ∀ t, b t = e (ρ * cos (2 * π * t), ρ * sin (2 * π * t)) := fun t => by
    change e ((0, 0) + (1 / 16 : ℝ) • CircleBand.band 2 (t, s)) = _
    simp [CircleBand.band, ρ]
    ring_nf
  have hbU : b.range ⊆ U := by
    rintro _ ⟨t, rfl⟩
    rw [show b.toFun t = _ from hbf t]
    exact heU (mem_range_self _)
  have hba : ∀ t, b t ∈ a.range ↔ sin (2 * π * t) = 0 := fun t => by
    rw [hbf, hmem]
    exact mul_eq_zero.trans (or_iff_right (by linarith [hρ.1]))
  have hab : a.IsTransverse b := by
    have h : (he.parallel 0).IsTransverse b := by
      rw [he.isTransverse_parallel_iff]
      intro t _ ht
      have hfun : (fun u => bandHeight e (b u)) = fun u => ρ * sin (2 * π * u) := funext fun u => by
        rw [hbf, he.bandHeight_apply]
      rw [hbf, he.bandHeight_apply] at ht
      rw [hfun, (((hasDerivAt_id' t).const_mul (2 * π)).sin.const_mul ρ).deriv]
      have hsin : sin (2 * π * t) = 0 := (mul_eq_zero.1 ht).resolve_left (by linarith [hρ.1])
      have hcos : cos (2 * π * t) ≠ 0 := fun h => by
        simpa [h, hsin] using sin_sq_add_cos_sq (2 * π * t)
      have : ρ ≠ 0 := by linarith [hρ.1]
      simp [pi_ne_zero, hcos, this]
    intro u t hut
    have e0 : a.toFun = (he.parallel 0).toFun := (funext hcore).symm
    have hv : a.velocity u = (he.parallel 0).velocity u := by
      rw [SimpleClosedCurve.velocity, e0]
      rfl
    rw [hv]
    exact h u t (by rw [← hut]; exact congrFun e0.symm u)
  -- the curve meets both halves of the oval
  have hCa : ∀ x, e (x, 0) ∉ c.range := fun x h => (hcV h).2 ((hmem _).2 rfl)
  have hCp : IsPreconnected c.range := isPreconnected_range c.contMDiff_toFun.continuous
  have hout : e (0, 1 / 4) ∉ e '' {u | u.1 ^ 2 + u.2 ^ 2 ≤ ρ ^ 2} := by
    rintro ⟨u, hu, h⟩
    obtain ⟨hs', -⟩ := he.injective_mod _ _ h
    simp only [mem_ofPred_eq] at hu
    rw [hs'] at hu
    nlinarith [sq_nonneg u.1]
  have hhit : ∀ σ : ℝ, ∀ z : ℝ × ℝ, z.1 = 0 → z.2 ^ 2 = (1 / 16) ^ 2 → 0 < σ * z.2 →
      e z ∈ c.range → ∃ θ t, 0 < σ * sin (2 * π * θ) ∧ c t = b θ := fun σ z hz0 hz hσ hzc => by
    obtain ⟨θ, hθ, t, ht⟩ := he.exists_mem_semicircle (z := z) (ρ := ρ) (by linarith [hρ.1]) hCp
      hCa σ (by rw [hz0, hz]; nlinarith [hρ.1]) hσ hzc hq hout
    exact ⟨θ, t, hθ, ht.trans (hbf θ).symm⟩
  obtain ⟨θu, tu, hθu, htu⟩ := hhit 1 (0, 1 / 16) rfl rfl (by norm_num) hpu
  obtain ⟨θl, tl, hθl, htl⟩ := hhit (-1) (0, -(1 / 16)) rfl (by norm_num) (by norm_num) hpl
  rw [one_mul] at hθu
  rw [neg_one_mul, neg_pos] at hθl
  -- two neighbouring crossings in different halves
  set H := fun t => bandHeight e (c t)
  have hH : ∀ {t θ}, c t = b θ → H t = ρ * sin (2 * π * θ) := fun h => by
    simp only [H]
    rw [h, hbf, he.bandHeight_apply]
  set K := c.toFun ⁻¹' b.range
  have hK : IsClosed K := b.isCompact_range.isClosed.preimage c.contMDiff_toFun.continuous
  have hKH : ∀ t ∈ K, H t ≠ 0 := fun t ⟨θ, hθ⟩ h0 => by
    rw [hH hθ.symm, mul_eq_zero, or_iff_right (by linarith [hρ.1])] at h0
    exact (hcV ⟨t, rfl⟩).2 (by rw [← hθ]; exact (hba θ).2 h0)
  have hHc : ContinuousOn H K := fun t ⟨θ, hθ⟩ => ((he.contDiffAt_height_comp c (t := t)
    ⟨(ρ * cos (2 * π * θ), ρ * sin (2 * π * θ)),
      (hbf θ).symm.trans hθ⟩).continuousAt).continuousWithinAt
  have hper : ∀ t (n : ℤ), c (t + n) = c t := fun t n => by simpa using c.periodic.int_mul n t
  set tl' := tu + Int.fract (tl - tu)
  have htl' : c tl' = b θl := by
    rw [← htl, ← hper tl' ⌊tl - tu⌋]
    congr 1
    simp only [tl', Int.fract]
    ring
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  obtain ⟨t₀, t₁, ht₀, h01, ht₁, ⟨φ₀, hφ₀⟩, ⟨φ₁, hφ₁⟩, hpos, hneg, hfree⟩ :=
    exists_adjacent_sign_change hK hHc hKH (le_add_of_nonneg_right (Int.fract_nonneg _))
      ⟨θu, htu.symm⟩ (show tl' ∈ K from ⟨θl, htl'.symm⟩) (by rw [hH htu]; positivity)
      (by rw [hH htl']; exact mul_neg_of_pos_of_neg hρ0 hθl)
  rw [hH hφ₀.symm, mul_pos_iff_of_pos_left hρ0] at hpos
  rw [hH hφ₁.symm, mul_neg_iff] at hneg
  replace hneg : sin (2 * π * φ₁) < 0 :=
    (hneg.resolve_right fun h => (not_lt.2 hρ0.le) h.1).2
  have hb0 : ∀ x (n : ℤ), b (x + n) = b x := fun x n => by simpa using b.periodic.int_mul n x
  obtain ⟨hx₁, hx₁'⟩ := fract_mem_Ioo_of_sin_pos hpos
  obtain ⟨hx₀, hx₀'⟩ := fract_mem_Ioo_of_sin_pos (x := -φ₁) (by
    rw [mul_neg, sin_neg]; linarith)
  have e₁ : b (Int.fract φ₀) = c t₀ := by
    rw [← hb0 (Int.fract φ₀) ⌊φ₀⌋, Int.fract_add_floor]; exact hφ₀
  have e₀ : b (-Int.fract (-φ₁)) = c t₁ := by
    rw [← hb0 (-Int.fract (-φ₁)) (-⌊-φ₁⌋)]
    convert hφ₁ using 2
    simp only [Int.fract]
    push_cast
    ring
  obtain ⟨d, hdU, hdN, hdt⟩ := exists_surgery o hU hbU (fun x hx => (hcV hx).1) hbc
    (x₀ := -Int.fract (-φ₁)) (x₁ := Int.fract φ₀) (φ₀ := t₁) (φ₁ := t₀) (by linarith)
    (by linarith) h01.ne'
    (by
      rw [abs_of_neg (sub_neg.2 h01)]
      linarith [Int.fract_lt_one (tl - tu)])
    e₀ e₁ (fun t ht => hfree t (by rwa [uIoo_of_gt h01] at ht))
      a.isCompact_range.isClosed.isOpen_compl
    (fun h => (hcV ⟨t₁, rfl⟩).2 (e₀ ▸ h)) (fun h => (hcV ⟨t₀, rfl⟩).2 (e₁ ▸ h))
  refine ⟨d, hdU, fun u t hut => ?_, ?_⟩
  · rw [pair_comm]
    refine hdt a disjoint_compl_right (fun v w hvw => ?_) (fun v w hvw => ?_) t u hut.symm
    · rw [pair_comm]
      exact hab w v hvw.symm
    · exact absurd ⟨w, hvw.symm⟩ (hcV ⟨v, rfl⟩).2
  · have hset : a.range ∩ d.range = {b 0} := by
      ext x
      constructor
      · rintro ⟨hxa, hxd⟩
        obtain ⟨⟨y, hy, rfl⟩ | ⟨y, -, rfl⟩, -⟩ :=
          (hdN.subset ⟨hxd, fun h => h hxa⟩)
        · have h0 := (sin_eq_zero_iff_of_lt_of_lt (x := 2 * π * y)
            (by nlinarith [hy.1, pi_pos]) (by nlinarith [hy.2, pi_pos])).1 ((hba y).1 hxa)
          rw [show y = 0 by simpa [pi_ne_zero] using h0]
          rfl
        · exact absurd hxa (hcV ⟨y, rfl⟩).2
      · rintro rfl
        have h0 : b 0 ∈ a.range := (hba 0).2 (by simp)
        exact ⟨h0, (hdN.ge ⟨.inl ⟨0, ⟨by linarith, by linarith⟩, rfl⟩, fun h => h h0⟩).1⟩
    rw [hset, ncard_singleton]

end Canon
