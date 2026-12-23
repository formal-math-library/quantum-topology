/-
The quarters of a middle level, read on its two sheets.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Sides
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.StandardQuarters

/-!
# The quarters of a middle level

The isotopy of a middle level onto the standard level of the bottom end keeps the signs of
`sin φ` and of `im z` and the intervals of the real axis, so it carries the quarters of the
standard level back to quarters of the middle level. On the sheets over the plane their signs are
those of `sin 2πψ` and `cos 2πx`, and their corners lie over whole and half numbers `ψ` at the
abscissae `1/4`, `3/4` and on the slits.

## Main definitions

* `Manifold3.SeifertBlocks.IsLevelQuarters`: quarters with these signs and corners.

## Main results

* `Manifold3.SeifertBlocks.exists_levelQuarters`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy SeifertIsotopy.Blowup

/-- The sheet of a corner. -/
def cornerSheet : Fin 6 → ℝ := ![1, -1, -1, -1, 1, 1]

/-- The place of a corner over the plane. -/
def cornerPlace : Fin 6 → ℝ × ℝ :=
  ![(1 / 4, 0), (3 / 4, 0), (3 / 4, 1 / 2), (1, 1 / 2), (0, 1 / 2), (1 / 4, 1 / 2)]

theorem cornerSheet_spec (c : Fin 6) : (cornerSheet c = 1 ∨ cornerSheet c = -1) ∧
    0 ≤ cornerSheet c * Real.sin (2 * π * (cornerPlace c).1) := by
  have h1 : Real.sin (2 * π * (1 / 4)) = 1 := by
    rw [show 2 * π * (1 / 4) = π / 2 by ring, Real.sin_pi_div_two]
  have h3 : Real.sin (2 * π * (3 / 4)) = -1 := by
    rw [show 2 * π * (3 / 4) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  fin_cases c <;> simp [cornerSheet, cornerPlace, h1, h3, -one_div]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ} (hg : IsSaddleProfile (Sweep.profile ε))

/-- Quarters with the signs and the corners of the sheets. -/
structure IsLevelQuarters {L : Set M} (Q : Quarters L) : Prop where
  /-- The corners. -/
  corner_eq : ∀ c, (Q.corner c : M) = B.sheetPoint hg (cornerSheet c) (cornerPlace c)
  /-- The signs. -/
  mem_quarter : ∀ (σ : ℝ) (q : ℝ × ℝ) (s t : Bool) (x : L), (σ = 1 ∨ σ = -1) →
    0 ≤ σ * Real.sin (2 * π * q.1) → (x : M) = B.sheetPoint hg σ q →
    0 ≤ boolSign s * Real.sin (2 * π * q.2) → 0 ≤ boolSign t * Real.cos (2 * π * q.1) →
    x ∈ Q.quarter s t

omit [T2Space M] in
/-- The point of a sheet over a corner is real, and it lies on the side of its circle. -/
theorem saddlePoint_cornerPlace (c : Fin 6) :
    let s := hg.sheet (cornerSheet c) (cornerPlace c)
    s.im = 0 ∧
      ![s.re < -1, 1 < s.re, 1 < s.re, 0 < s.re ∧ s.re < 1, -1 < s.re ∧ s.re < 0, s.re < -1] c := by
  intro s
  set q := cornerPlace c with hq
  obtain ⟨-, -, -, hneg⟩ := radius_zero_sign hg (1 / 2)
  set l := hg.radius (Circle.exp (2 * π * q.2)) (4 * π * q.1) with hl
  have hre : (hg.radicand q).re = 1 - Real.exp l * Real.cos (4 * π * q.1) := by
    simp [IsSaddleProfile.radicand, (hg.value_re_im _ _).1, ← hl]
  have him : (hg.radicand q).im = -(Real.exp l * Real.sin (4 * π * q.1)) := by
    simp [IsSaddleProfile.radicand, (hg.value_re_im _ _).2, ← hl]
  have hP := hg.rootRe_sq q
  have hQ := hg.rootIm_sq q
  have h0 : 0 ≤ hg.rootRe q := Real.sqrt_nonneg _
  have hsre : s.re = -cornerSheet c * hg.rootRe q := rfl
  have hsim : s.im = Real.sign (Real.cos (2 * π * q.1)) * hg.rootIm q := rfl
  have hs4 : Real.sin (4 * π * q.1) = 0 ∧
      (c = 3 ∨ c = 4 → Real.cos (4 * π * q.1) = 1 ∧ l < 0) ∧
      (c ≠ 3 ∧ c ≠ 4 → Real.cos (4 * π * q.1) = -1) := by
    have e1 : Real.sin (4 * π * (3 / 4)) = 0 ∧ Real.cos (4 * π * (3 / 4)) = -1 := by
      rw [show 4 * π * (3 / 4) = π + ((1 : ℤ) : ℝ) * (2 * π) by push_cast; ring]
      simp [-Int.cast_one]
    have e2 : Real.sin (4 * π * (1 / 4)) = 0 ∧ Real.cos (4 * π * (1 / 4)) = -1 := by
      rw [show 4 * π * (1 / 4) = π by ring]
      simp
    have e3 : Real.sin (4 * π * 1) = 0 ∧ Real.cos (4 * π * 1) = 1 := by
      rw [show 4 * π * 1 = ((4 : ℤ) : ℝ) * π by push_cast; ring]
      exact ⟨Real.sin_int_mul_pi _, by rw [Real.cos_int_mul_pi]; norm_num⟩
    have hM : Real.cos (2 * π * (1 / 2)) < 0 := by
      rw [show 2 * π * (1 / 2) = π by ring]
      simp
    have hl1 : hg.radius (Circle.exp (2 * π * (1 / 2))) (4 * π * 1) < 0 := by
      rw [hg.radius_congr _ (θ' := 0) (Circle.exp_eq_exp.2 ⟨2, by push_cast; ring⟩)]
      exact hneg hM
    fin_cases c <;> simp [q, hq, cornerPlace, l, e1, e2, e3, hneg hM, hl1, -one_div, -mul_one]
  obtain ⟨hs, hM, hO⟩ := hs4
  rw [hs, mul_zero, neg_zero] at him
  have hnorm : ‖hg.radicand q‖ = |(hg.radicand q).re| := (Complex.abs_re_eq_norm.2 him).symm
  by_cases hc : c = 3 ∨ c = 4
  · obtain ⟨hcos, hlneg⟩ := hM hc
    have he : Real.exp l < 1 := Real.exp_lt_one_iff.2 hlneg
    rw [hcos, mul_one] at hre
    rw [hnorm, hre, abs_of_pos (by linarith)] at hP hQ
    have hlt : hg.rootRe q < 1 := by nlinarith [Real.exp_pos l]
    have hpos : 0 < hg.rootRe q := by nlinarith
    have hI : hg.rootIm q = 0 := by nlinarith
    refine ⟨by rw [hsim, hI, mul_zero], ?_⟩
    rcases hc with rfl | rfl <;> simp [hsre, cornerSheet] <;> constructor <;> linarith
  · push Not at hc
    rw [hO hc] at hre
    rw [hnorm, hre, abs_of_pos (by nlinarith [Real.exp_pos l])] at hP hQ
    have hgt : 1 < hg.rootRe q := by nlinarith [Real.exp_pos l]
    have hI : hg.rootIm q = 0 := by nlinarith
    refine ⟨by rw [hsim, hI, mul_zero], ?_⟩
    fin_cases c <;> simp at hc <;> simp [hsre, cornerSheet] <;> linarith

/-- **The quarters of a middle level.** An isotopy that carries the sides to the standard sides
carries them to the quarters of the standard level, corner to corner. -/
theorem exists_levelQuarters (hε : 0 < ε) (hε' : ε ≤ 1 / 8) {u : ℝ} (hu : u ≤ -4) :
    ∃ (k : M ≃ₜ M) (e : B.height ε ⁻¹' {midValue} ≃ₜ B.stdLevel u {0})
      (Q : Quarters (B.stdLevel u {0})),
      Homeomorph.IsotopicThrough ⊤ k 1 ∧
      k '' (B.height ε ⁻¹' Iic midValue) = B.stdSide u {0} 1 ∧
      k '' (B.height ε ⁻¹' Ici midValue) = B.stdSide u {0}ᶜ (-1) ∧
      (∀ x, (e x : M) = k x) ∧
      (∀ s t, Q.quarter s t = B.signQuarter (B.stdLevel u {0}) s t) ∧
      (∀ c, (Q.corner c : M) = B.pants (cornerPoint u {0} c)) ∧
      B.IsLevelQuarters hg (Q.pullback e) := by
  have hu2 : u ≤ -2 := by linarith
  obtain ⟨k, hk, -, hlo, hhi, htrack, -⟩ := B.exists_stage_track hε hε' hg hu
  obtain ⟨Q, hQ, hQc⟩ := B.exists_stdQuarters hu2 ({0} : Set (Fin 3))
  have hcompl : ({1, 2} : Set (Fin 3)) = {0}ᶜ := by
    ext l
    fin_cases l <;> simp
  rw [hcompl] at hhi
  have himg : k '' (B.height ε ⁻¹' {midValue}) = B.stdLevel u {0} := by
    rw [show B.height ε ⁻¹' {midValue} =
      B.height ε ⁻¹' Iic midValue ∩ B.height ε ⁻¹' Ici midValue by
        rw [← preimage_inter, inter_comm, Ici_inter_Iic, Icc_self],
      image_inter k.injective, hlo, hhi]
    rfl
  let e := (k.image (B.height ε ⁻¹' {midValue})).trans (Homeomorph.setCongr himg)
  have he : ∀ x, (e x : M) = k x := fun _ => rfl
  -- the image of a point of a sheet, with its signs
  have hpt : ∀ (σ : ℝ) (q : ℝ × ℝ) (x : B.height ε ⁻¹' {midValue}), (σ = 1 ∨ σ = -1) →
      0 ≤ σ * Real.sin (2 * π * q.1) → (x : M) = B.sheetPoint hg σ q →
      ∃ φ', ∃ z' ∈ domain, (e x : M) = B.pants (φ', z') ∧ OnStdLevel u {0} (φ', z') ∧
        ((Sweep.saddlePoint (hg.sheet σ q)).im = 0 ↔ z'.im = 0) ∧
        ((Sweep.saddlePoint (hg.sheet σ q)).im = 0 →
          (((Sweep.saddlePoint (hg.sheet σ q)).re < 0 ↔ z'.re < 0) ∧
            (3 / 4 < (Sweep.saddlePoint (hg.sheet σ q)).re ↔ 3 / 4 < z'.re)) ∧
          ((Sweep.saddlePoint (hg.sheet σ q)).re ≤ 3 / 8 ↔ z'.re ≤ 3 / 8)) ∧
        (Real.cos φ' ≤ 0 ↔ √2 * Real.cos (2 * π * q.2) ≤ 1) ∧
        ((0 ≤ Real.sin (2 * π * q.2) ↔ 0 ≤ Real.sin φ') ∧
          (Real.sin (2 * π * q.2) ≤ 0 ↔ Real.sin φ' ≤ 0)) ∧
        ((0 ≤ (Sweep.saddlePoint (hg.sheet σ q)).im ↔ 0 ≤ z'.im) ∧
          ((Sweep.saddlePoint (hg.sheet σ q)).im ≤ 0 ↔ z'.im ≤ 0)) := by
    intro σ q x hσ hq hx
    obtain ⟨hd, hlev⟩ := B.sheetPoint_mem hε hε' hg hσ hq
    obtain ⟨φ', z', hz', hk', haxis, hint, hcos, hsin, him, hside⟩ :=
      htrack (2 * π * q.2) _ hd hlev
    have hex : (e x : M) = B.pants (φ', z') := by rw [he, hx, ← hk']; rfl
    refine ⟨φ', z', hz', hex, (B.pants_mem_stdLevel hu2 _ hz').1 (hex ▸ (e x).2),
      haxis, fun h => ⟨hint h, hside h⟩, hcos, hsin, him⟩
  refine ⟨k, e, Q, hk, hlo, hhi, he, hQ, hQc, fun c => ?_, fun σ q s t x hσ hq hx hs ht => ?_⟩
  · obtain ⟨hσ, hq⟩ := cornerSheet_spec c
    obtain ⟨hd, hlev⟩ := B.sheetPoint_mem hε hε' hg hσ hq
    let x : B.height ε ⁻¹' {midValue} := ⟨_, hlev⟩
    obtain ⟨φ', z', hz', hex, hon, haxis, hside, hcos, hsin, -⟩ := hpt _ _ x hσ hq rfl
    obtain ⟨him, hre⟩ := saddlePoint_cornerPlace hg c
    have hz0 : (Sweep.saddlePoint (hg.sheet (cornerSheet c) (cornerPlace c))).im = 0 := by
      simp [Sweep.saddlePoint, Sweep.saddle, him]
    obtain ⟨⟨i1, i2⟩, i3⟩ := hside hz0
    rw [saddlePoint_re] at i1 i2 i3
    have hz'0 := haxis.1 hz0
    have hzz : z' = ((z'.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hz'0])
    have hsq : Real.sin (2 * π * (cornerPlace c).2) = 0 := by
      fin_cases c <;> simp [cornerPlace, show 2 * π * (2⁻¹ : ℝ) = π by ring]
    have hs0 : Real.sin φ' = 0 := le_antisymm (hsin.2.1 hsq.le) (hsin.1.1 hsq.ge)
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs0
    have hcne : Real.cos φ' ≠ 0 := by
      rcases Real.sin_sq_add_cos_sq φ' with h
      rw [hs0] at h
      intro hc
      rw [hc] at h
      norm_num at h
    obtain ⟨hin, hout⟩ := radii_of_le hu2
    obtain ⟨m1, m2, m3⟩ := hon.1
    obtain ⟨j, hj, hphase⟩ : ∃ j, collarEnd u j z' ∧ ((j = 0 ∧ 0 < Real.cos φ') ∨
        (j ≠ 0 ∧ Real.cos φ' < 0)) := by
      rcases hon.2 with h | ⟨h, j, hj, hjc⟩ | ⟨h, j, hj, hjc⟩
      · exact absurd h hcne
      · exact ⟨j, hjc, Or.inr ⟨hj, lt_of_le_of_ne h hcne⟩⟩
      · exact ⟨j, hjc, Or.inl ⟨hj, lt_of_le_of_ne h hcne.symm⟩⟩
    -- the intervals and the end of the image
    have hside' : (z'.re < 0 ↔ c = 0 ∨ c = 5) ∧ (3 / 4 < z'.re ↔ c = 1 ∨ c = 2) ∧
        (z'.re ≤ 3 / 8 ↔ c = 0 ∨ c = 4 ∨ c = 5) := by
      rw [← i1, ← i2, ← i3]
      fin_cases c <;> simp at hre ⊢ <;> (try constructor) <;> (try constructor) <;> linarith
    obtain ⟨s1, s2, s3⟩ := hside'
    have hwall : j = 0 ↔ cornerWall c = 0 := by
      have hc : Real.cos φ' ≤ 0 ↔ cornerWall c ≠ 0 := by
        rw [hcos]
        fin_cases c <;> simp [cornerPlace, cornerWall, show 2 * π * (2⁻¹ : ℝ) = π by ring] <;>
          linarith [Real.one_lt_sqrt_two]
      rcases hphase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact iff_of_true h1 (not_not.1 fun h => (hc.2 h).not_gt h2)
      · exact iff_of_false h1 (hc.1 h2.le)
    have hr : z'.re = (cornerPoint u {0} c).2.re ∧
        ((cornerWall c = 0 ∧ 0 < Real.cos φ') ∨ (cornerWall c ≠ 0 ∧ Real.cos φ' < 0)) := by
      refine ⟨?_, hphase.imp (fun h => ⟨hwall.1 h.1, h.2⟩) fun h => ⟨mt hwall.2 h.1, h.2⟩⟩
      obtain ⟨e0, e1, e2, e3, e4, e5⟩ := cornerPoint_re u {0}
      have hR : ∀ w : ℝ, ‖((w : ℝ) : ℂ)‖ = |w| := fun w => by simp
      have hH : ‖((z'.re : ℝ) : ℂ) - Sweep.hole‖ = |z'.re - 3 / 4| := by
        rw [Sweep.hole, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hzz] at hj m1 m2 m3
      rw [hR] at m1 m2
      rw [hH] at m3
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      · rw [collarEnd_zero, hR] at hj
        have hn := abs_nonneg z'.re
        rcases abs_choice z'.re with ha | ha <;> rw [ha] at m1 hj hn <;>
          fin_cases c <;> simp [cornerWall] at hwall <;> simp at s1 s2 <;>
          simp [e0, e1] <;> linarith
      · rw [collarEnd_one, hR] at hj
        have hn := abs_nonneg z'.re
        rcases abs_choice z'.re with ha | ha <;> rw [ha] at m2 hj hn <;>
          fin_cases c <;> simp [cornerWall] at hwall <;> simp at s1 s2 s3 <;>
          simp [e4, e5] <;> linarith
      · rw [collarEnd_two, hH] at hj
        have hn := abs_nonneg (z'.re - 3 / 4)
        rcases abs_choice (z'.re - 3 / 4) with ha | ha <;> rw [ha] at m3 hj hn <;>
          fin_cases c <;> simp [cornerWall] at hwall <;> simp at s1 s2 s3 <;>
          simp [e2, e3] <;> linarith
    have hcp : B.pants (φ', z') = B.pants (cornerPoint u {0} c) := by
      have hd' := (onStdLevel_cornerPoint hu2 ({0} : Set (Fin 3)) c).1
      refine (B.pants_eq_iff _ _ _ _ hz' hd').2
        ⟨Complex.ext hr.1 (by rw [hz'0, cornerPoint_im]), ?_⟩
      have hc2 : Real.cos φ' = Real.cos (cornerPoint u {0} c).1 := by
        have h1 : Real.cos φ' = 1 ∨ Real.cos φ' = -1 := by
          have := Real.sin_sq_add_cos_sq φ'
          rw [hs0] at this
          exact sq_eq_one_iff.1 (by linarith)
        rcases hr.2 with ⟨hw, hp⟩ | ⟨hw, hp⟩ <;> rcases h1 with h1 | h1 <;>
          rw [h1] at hp ⊢ <;> norm_num at hp <;> simp [cornerPoint, wallPhase, hw]
      have hs2 : Real.sin φ' = Real.sin (cornerPoint u {0} c).1 := by
        rw [hs0, cornerPoint, sin_wallPhase]
      obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
        (Real.Angle.cos_sin_inj hc2 hs2)
      exact ⟨m, by simp only [cornerPoint] at hm ⊢; linarith⟩
    show (e.symm (Q.corner c) : M) = _
    have : e.symm (Q.corner c) = x :=
      e.symm_apply_eq.2 (Subtype.ext (by rw [hQc, hex, hcp]))
    rw [this]
  · obtain ⟨φ', z', hz', hex, -, -, -, -, hsin, him⟩ := hpt σ q x hσ hq hx
    show e x ∈ Q.quarter s t
    rw [hQ]
    refine ⟨(φ', z'), ⟨hz', ?_, ?_⟩, hex.symm⟩
    · cases s <;> simp [boolSign] at hs ⊢
      exacts [hsin.2.1 hs, hsin.1.1 hs]
    · have hz : (Sweep.saddlePoint (hg.sheet σ q)).im =
          3 / 8 * (Real.sign (Real.cos (2 * π * q.1)) * hg.rootIm q) := by
        simp [Sweep.saddlePoint, Sweep.saddle, IsSaddleProfile.sheet]
      have hI : 0 ≤ hg.rootIm q := Real.sqrt_nonneg _
      cases t <;> simp [boolSign] at ht ⊢
      · refine him.2.1 ?_
        rw [hz]
        rcases ht.lt_or_eq with h | h
        · rw [Real.sign_of_neg h]; linarith
        · simp [h]
      · refine him.1.1 ?_
        rw [hz]
        rcases ht.lt_or_eq with h | h
        · rw [Real.sign_of_pos h]; linarith
        · simp [← h]

end Manifold3.SeifertBlocks

end
