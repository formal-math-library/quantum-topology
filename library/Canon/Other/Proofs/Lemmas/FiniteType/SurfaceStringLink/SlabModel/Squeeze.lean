import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Extend
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.FeetSqueeze
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.HeightShift
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Image

/-!
# Squeezing a thickened half plane with bands into the image of a slab

When the bands of a band surface are disjoint, the cylinder over the open half plane with the bands
is squeezed by shifts into every region that follows the half plane and the bands, without leaving
the region on the way and without moving the cylinder over a neighbourhood of the points.

## Main definitions

* `Canon.BandSurface.Squeeze`

## Main results

* `Canon.BandSurface.exists_squeeze`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.BandSurface

open SlabModel
open SurfaceStringLink (cylinderPoint cylinderPoint_height cylinderPoint_fst cylinderPoint_coe
  IsShift heightShift)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ} {x : Fin n → S}
  {B : BandSurface I x}

/-- The cylinder over the half plane with the bands between the ends. -/
def openCylinder (B : BandSurface I x) : Set (S × unitInterval) :=
  {a | a.1 ∈ B.domain ∧ (a.2 : ℝ) ∈ Ioo (0 : ℝ) 1}

/-- A point of a foot at height one is the end of its band. -/
lemma exists_band_eq_disc (q : Fin B.numBands) (b : Bool) {w : ℂ} (hw : w.im = 1)
    (hre : |w.re - B.foot q b| < B.width) :
    ∃ z ∈ bandStrip, B.band q z = B.disc w ∧ z.re = cond b 1 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hre
  set v : ℝ := cond b ((w.re - B.foot q b) / B.width) ((B.foot q b - w.re) / B.width) with hv
  have hvm : v ∈ Ioo (-1 : ℝ) 1 := by
    cases b <;> simp only [hv, cond, mem_Ioo, lt_div_iff₀ B.width_pos,
      div_lt_iff₀ B.width_pos] <;> constructor <;> linarith
  refine ⟨⟨cond b 1 0, v⟩, ⟨by cases b <;> norm_num, hvm⟩, ?_, rfl⟩
  cases b
  · rw [B.band_start q _ ⟨by norm_num, hvm⟩ (by norm_num)]
    refine congrArg B.disc (Complex.ext ?_ (by simp [hw]))
    simp only [hv, cond]
    field_simp [B.width_pos.ne']
    ring
  · rw [B.band_end q _ ⟨by norm_num, hvm⟩ (by norm_num)]
    refine congrArg B.disc (Complex.ext ?_ (by simp [hw]; norm_num))
    simp only [hv, cond]
    field_simp [B.width_pos.ne']
    ring

/-- A region that follows the half plane and the bands lies in the cylinder over them. -/
theorem IsBandImage.subset_openCylinder {T : Set (S × unitInterval)} (hT : B.IsBandImage T) :
    T ⊆ B.openCylinder := by
  intro a ha
  rcases hT.cases a ha with ⟨w, u, hw, hu, rfl, hinfo⟩ | ⟨q, z, u, hz, hs, hu, rfl⟩
  · refine ⟨?_, by rwa [cylinderPoint_height _ (Ioo_subset_Icc_self hu)]⟩
    rw [cylinderPoint_fst]
    rcases hw.lt_or_eq with hlt | heq
    · exact B.disc_mem_domain hlt
    · obtain ⟨q, -, hf⟩ := hinfo (by linarith)
      obtain ⟨b, hb⟩ := hf (by linarith)
      obtain ⟨z, hz, he, -⟩ := exists_band_eq_disc q b heq hb
      exact he ▸ B.band_mem_domain q hz
  · have hu1 := bandHeights_subset q hu
    refine ⟨B.band_mem_domain q hz, ?_⟩
    rw [cylinderPoint_height _ ⟨by linarith [hu1.1], by linarith [hu1.2]⟩]
    exact ⟨by linarith [hu1.1], by linarith [hu1.2]⟩

variable (B) in
/-- A path of shifts over the half plane with the bands, from the identity into every region that
follows them, keeping to such a region and resting near the points. -/
structure Squeeze where
  /-- Where the path rests. -/
  fixed : Set S
  /-- The moves of the surface. -/
  map : ℝ → S → S
  /-- Where the heights start. -/
  start : ℝ → S → ℝ
  /-- The factor of the heights. -/
  factor : ℝ → S → ℝ
  isShift : ∀ u, IsShift I B.domain fixed (map u) (start u) (factor u)
  smooth : ContMDiffOn (𝓘(ℝ).prod I) I ∞ (fun a : ℝ × S => map a.1 a.2) (univ ×ˢ B.domain)
  smooth_start : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun a : ℝ × S => start a.1 a.2)
    (univ ×ˢ B.domain)
  smooth_factor : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun a : ℝ × S => factor a.1 a.2)
    (univ ×ˢ B.domain)
  zero : ∀ p ∈ B.domain, map 0 p = p ∧ start 0 p = 0 ∧ factor 0 p = 1
  mem_fixed : ∀ i, x i ∈ fixed
  invariant : ∀ {T : Set (S × unitInterval)}, B.IsBandImage T →
    ∀ u, MapsTo (heightShift (map u) (start u) (factor u)) T T
  finish : ∀ {T : Set (S × unitInterval)}, B.IsBandImage T →
    MapsTo (heightShift (map 1) (start 1) (factor 1)) B.openCylinder T

/-- At the levels of a band a height stays there. -/
private lemma mem_bandHeights_of_level {h : ℕ} (j : Fin h) {u t : ℝ}
    (ht : t ∈ bandHeights j) : levelStart j u + levelFactor h u * t ∈ bandHeights j := by
  obtain ⟨hk0, hk1⟩ := levelTime_mem u
  have hr := bandLevelRadius_pos h
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := by
    have := bandHeights_subset j ht
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  unfold levelStart levelFactor
  constructor
  · rcases hk1.lt_or_eq with hlt | heq
    · nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 ht.1), mul_nonneg hk0 (mul_pos hr ht01.1).le]
    · rw [heq]; nlinarith [mul_pos hr ht01.1]
  · rcases hk1.lt_or_eq with hlt | heq
    · nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 ht.2),
        mul_nonneg hk0 (mul_pos hr (sub_pos.2 ht01.2)).le]
    · rw [heq]; nlinarith [mul_pos hr (sub_pos.2 ht01.2)]

/-- At the end every height reaches the levels of a band. -/
private lemma mem_bandHeights_finish {h : ℕ} (j : Fin h) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    levelStart j 1 + levelFactor h 1 * t ∈ bandHeights j := by
  have hr := bandLevelRadius_pos h
  have h1 : levelTime 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  unfold levelStart levelFactor
  rw [h1]
  constructor <;> nlinarith [mul_pos hr ht.1, mul_pos hr (sub_pos.2 ht.2)]

/-- Two numbers near the middle of a foot are near the same foot. -/
private lemma foot_eq {a b : Fin B.numBands × Bool} {y y' c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (ha : |y - B.foot a.1 a.2| < B.width)
    (hy : y' = B.foot a.1 a.2 + c * (y - B.foot a.1 a.2))
    (hb : |y' - B.foot b.1 b.2| < B.width) : a = b := by
  refine B.eq_of_abs_sub_foot_lt ?_ hb
  rw [hy, add_sub_cancel_left, abs_mul, abs_of_nonneg hc.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hc.2) ha

variable [IsManifold I ∞ S]
  (hdisj : Pairwise fun q q' => Disjoint (B.band q '' bandStrip) (B.band q' '' bandStrip))

include hdisj in
/-- Band surfaces with disjoint bands have squeezes. -/
theorem exists_squeeze : Nonempty B.Squeeze := by
  obtain ⟨F⟩ := exists_feetSqueeze (P := fun a : Fin B.numBands × Bool => B.foot a.1 a.2)
    B.width_pos B.foot_separated
  have : Nonempty S := ⟨B.disc 0⟩
  -- the parts
  let Gd : ℝ → ℂ → S × ℝ × ℝ := fun u w => (B.disc (F.toFun u w), F.start u w, F.factor u w)
  let K : ℝ → ℂ → ℂ := fun u z => ⟨z.re, feetScale u * z.im⟩
  let Gb : ℝ → Fin B.numBands → ℂ → S × ℝ × ℝ := fun u q z =>
    (B.band q (K u z), levelStart q u, levelFactor B.numBands u)
  have hK : ∀ u {z}, z ∈ bandStrip → K u z ∈ bandStrip := fun u {z} hz => by
    obtain ⟨h1, h2⟩ := feetScale_mem u
    refine ⟨hz.1, ?_, ?_⟩ <;> simp only [K] <;> nlinarith [hz.2.1, hz.2.2]
  have hfootd : ∀ u q b (w : ℂ), |w.re - B.foot q b| < B.width → 3 / 4 < w.im →
      Gd u w = (B.disc ⟨B.foot q b + feetScale u * (w.re - B.foot q b), w.im⟩, levelStart q u,
        levelFactor B.numBands u) := fun u q b w h1 h2 => by
    obtain ⟨e1, e2, e3⟩ := F.near_foot u (q, b) w h1 h2
    simp only [Gd, e1, e2, e3]
  have hstart : ∀ u q, ∀ z ∈ bandStrip, z.re < 0 →
      Gb u q z = Gd u ⟨B.foot q false - B.width * z.im, 1 + z.re⟩ := fun u q z hz hr => by
    rw [hfootd u q false _ (by
      simp only [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos B.width_pos]
      exact mul_lt_of_lt_one_right B.width_pos (abs_lt.2 hz.2)) (by simp only; linarith [hz.1.1])]
    simp only [Gb]
    rw [B.band_start q _ (hK u hz) (by simp only [K]; linarith)]
    simp only [K]
    congr 3
    ring
  have hend : ∀ u q, ∀ z ∈ bandStrip, 1 < z.re →
      Gb u q z = Gd u ⟨B.foot q true + B.width * z.im, 2 - z.re⟩ := fun u q z hz hr => by
    rw [hfootd u q true _ (by
      simp only [add_sub_cancel_left, abs_mul, abs_of_pos B.width_pos]
      exact mul_lt_of_lt_one_right B.width_pos (abs_lt.2 hz.2)) (by simp only; linarith [hz.1.2])]
    simp only [Gb]
    rw [B.band_end q _ (hK u hz) (by simp only [K]; linarith)]
    simp only [K]
    congr 3
    ring
  choose G hGd hGb using fun u => exists_extend hdisj (Gd u) (Gb u) (hstart u) (hend u)
  let g : ℝ → S → S := fun u p => (G u p).1
  let c : ℝ → S → ℝ := fun u p => (G u p).2.1
  let d : ℝ → S → ℝ := fun u p => (G u p).2.2
  -- the formula in the half plane up to the feet at height one
  have hdisc : ∀ u (w : ℂ), w.im < 1 ∨ w.im = 1 ∧ (∃ q b, |w.re - B.foot q b| < B.width) →
      G u (B.disc w) = Gd u w := by
    rintro u w (hw | ⟨hw, q, b, hb⟩)
    · exact hGd u w hw
    · obtain ⟨z, hz, he, hzr⟩ := exists_band_eq_disc q b hw hb
      rw [← he, hGb u q z hz, hfootd u q b w hb (by linarith)]
      simp only [Gb]
      have hKz := hK u hz
      cases b <;> simp only [cond] at hzr
      · have h0 := B.disc_injective ((B.band_start q z hz (by linarith)).symm.trans he)
        rw [B.band_start q _ hKz (by simp only [K]; linarith)]
        subst h0
        simp only [K]
        congr 3
        ring
      · have h0 := B.disc_injective ((B.band_end q z hz (by linarith)).symm.trans he)
        rw [B.band_end q _ hKz (by simp only [K]; linarith)]
        subst h0
        simp only [K]
        congr 3
        ring
  have hDlt : ∀ u (w : ℂ), w.im < 1 → (F.toFun u w).im < 1 := fun u w hw =>
    lt_of_le_of_lt (F.im_le u w) (max_lt hw (by norm_num))
  -- smoothness
  have hTd : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞ (fun a : ℝ × ℂ => a)
      (univ ×ˢ {w | w.im < 1}) := (contMDiff_fst.prodMk_space contMDiff_snd).contMDiffOn
  have hTb : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞ (fun a : ℝ × ℂ => a)
      (univ ×ˢ bandStrip) := (contMDiff_fst.prodMk_space contMDiff_snd).contMDiffOn
  have hKs : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun a : ℝ × ℂ => K a.1 a.2 :=
    ((Complex.equivRealProdCLM.symm.contDiff.comp ((Complex.reCLM.contDiff.comp contDiff_snd).prodMk
      ((contDiff_feetScale.comp contDiff_fst).mul (Complex.imCLM.contDiff.comp contDiff_snd))) :
        ContDiff ℝ ∞ fun a : ℝ × ℂ => K a.1 a.2).contMDiff).comp
      (contMDiff_fst.prodMk_space contMDiff_snd)
  have hsg : ContMDiffOn (𝓘(ℝ).prod I) I ∞ (fun a : ℝ × S => g a.1 a.2) (univ ×ˢ B.domain) :=
    B.contMDiffOn_of_parts
      ((B.disc_smooth.comp_contMDiffOn (F.smooth.contMDiff.comp_contMDiffOn hTd)).congr
        fun a ha => by simp only [g, hGd a.1 a.2 ha.2, Gd]; rfl)
      fun q => ((B.band_smooth q).comp hKs.contMDiffOn fun a ha => hK a.1 ha.2).congr
        fun a ha => by simp only [g, hGb a.1 q a.2 ha.2, Gb]; rfl
  have hsc : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun a : ℝ × S => c a.1 a.2) (univ ×ˢ B.domain) :=
    B.contMDiffOn_of_parts
      ((F.smooth_start.contMDiff.comp_contMDiffOn hTd).congr
        fun a ha => by simp only [c, hGd a.1 a.2 ha.2, Gd]; rfl)
      fun q => (((contDiff_levelTime.mul contDiff_const).contMDiff).comp contMDiff_fst
        |>.contMDiffOn).congr fun a ha => by simp only [c, hGb a.1 q a.2 ha.2, Gb, levelStart]; rfl
  have hsd : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun a : ℝ × S => d a.1 a.2) (univ ×ˢ B.domain) :=
    B.contMDiffOn_of_parts
      ((F.smooth_factor.contMDiff.comp_contMDiffOn hTd).congr
        fun a ha => by simp only [d, hGd a.1 a.2 ha.2, Gd]; rfl)
      fun q => (((contDiff_const.sub (contDiff_levelTime.mul contDiff_const)).contMDiff).comp
        contMDiff_fst |>.contMDiffOn).congr
          fun a ha => by simp only [d, hGb a.1 q a.2 ha.2, Gb, levelFactor]; rfl
  have hat : ∀ u, ContMDiff I (𝓘(ℝ).prod I) ∞ fun p : S => ((u : ℝ), p) := fun u =>
    contMDiff_const.prodMk contMDiff_id
  -- each point is in the half plane or in a band between its ends
  have hcases : ∀ p ∈ B.domain, (∃ w : ℂ, w.im < 1 ∧ p = B.disc w) ∨
      ∃ q, ∃ z ∈ bandStrip, z.re ∈ Icc (0 : ℝ) 1 ∧ p = B.band q z := by
    rintro p (⟨w, hw, rfl⟩ | hp)
    · exact Or.inl ⟨w, hw, rfl⟩
    · obtain ⟨q, z, hz, rfl⟩ := mem_iUnion.1 hp
      rcases lt_or_ge z.re 0 with hneg | h0
      · exact Or.inl ⟨_, by simp only; linarith, B.band_start q z hz (by linarith)⟩
      rcases lt_or_ge 1 z.re with hgt | h1
      · exact Or.inl ⟨_, by simp only; linarith, B.band_end q z hz (by linarith)⟩
      exact Or.inr ⟨q, z, hz, ⟨h0, h1⟩, rfl⟩
  have hsplit : ∀ u q z, z ∈ bandStrip → z.re ∈ Icc (0 : ℝ) 1 → ∀ w : ℂ, w.im < 1 →
      g u (B.band q z) ≠ B.disc w := fun u q z hz hzr w hw he => by
    simp only [g, hGb u q z hz, Gb] at he
    rcases B.eq_of_band_eq_disc (hK u hz) hw he with ⟨hr, -⟩ | ⟨hr, -⟩ <;>
      simp only [K] at hr <;> linarith [hzr.1, hzr.2]
  have hnear : ∀ p ∈ B.disc '' {w : ℂ | w.im < 1 / 32}, ∀ u,
      g u p = p ∧ c u p = 0 ∧ d u p = 1 := by
    rintro _ ⟨w, hw, rfl⟩ u
    have hw' : w.im < 1 / 32 := hw
    obtain ⟨e1, e2, e3⟩ := F.rests u w hw'.le
    simp only [g, c, d, hGd u w (by linarith), Gd, e1, e2, e3, and_self]
  have hshift : ∀ u, IsShift I B.domain (B.disc '' {w : ℂ | w.im < 1 / 32}) (g u) (c u) (d u) := by
    intro u
    have hcd : ∀ p ∈ B.domain, 0 ≤ c u p ∧ 0 < d u p ∧ c u p + d u p ≤ 1 := by
      intro p hp
      rcases hcases p hp with ⟨w, hw, rfl⟩ | ⟨q, z, hz, -, rfl⟩
      · simp only [c, d, hGd u w hw, Gd]; exact F.bounds u w
      · simp only [c, d, hGb u q z hz, Gb, levelStart, levelFactor]
        exact level_coefficient_bounds q (levelTime_mem u)
    have hgu : ContMDiffOn I I ∞ (g u) B.domain :=
      hsg.comp (hat u).contMDiffOn fun p hp => ⟨trivial, hp⟩
    refine ⟨B.isOpen_domain, ?_, image_subset_iff.2 fun w hw => B.disc_mem_domain
      (lt_trans (show w.im < 1 / 32 from hw) (by norm_num)), fun p hp =>
      ⟨B.isInteriorPoint_of_mem_domain hp, ?_⟩, hgu,
      hsc.comp (hat u).contMDiffOn fun p hp => ⟨trivial, hp⟩,
      hsd.comp (hat u).contMDiffOn fun p hp => ⟨trivial, hp⟩, ?_, ?_,
      fun p hp => (hcd p hp).1, fun p hp => (hcd p hp).2.1, fun p hp => (hcd p hp).2.2,
      fun p hp => hnear p hp u⟩
    · refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨w, hw, rfl⟩
      exact (contMDiffAt_invFunOn_of_immersion
        (show Module.finrank ℝ ℂ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) by
          simp [Complex.finrank_real_complex])
        (isOpen_lt Complex.continuous_im continuous_const) B.disc_injective.injOn
        B.disc_smooth.contMDiffOn hw (B.disc_differential w)
        BoundarylessManifold.isInteriorPoint (B.disc_interior w)).2
    · rcases hcases p hp with ⟨w, hw, rfl⟩ | ⟨q, z, hz, -, rfl⟩
      · simp only [g, hGd u w hw, Gd]; exact B.disc_interior _
      · simp only [g, hGb u q z hz, Gb]; exact B.band_interior q _ (hK u hz)
    · intro p hp p' hp' he
      rcases hcases p hp with ⟨w, hw, rfl⟩ | ⟨q, z, hz, hzr, rfl⟩ <;>
        rcases hcases p' hp' with ⟨w', hw', rfl⟩ | ⟨q', z', hz', hzr', rfl⟩
      · simp only [g, hGd u _ hw, hGd u _ hw', Gd] at he
        rw [F.injective u (B.disc_injective he)]
      · exact absurd (he.symm.trans (by simp only [g, hGd u _ hw, Gd]))
          (hsplit u q' z' hz' hzr' _ (hDlt u w hw))
      · exact absurd (he.trans (by simp only [g, hGd u _ hw', Gd]))
          (hsplit u q z hz hzr _ (hDlt u w' hw'))
      · simp only [g, hGb u _ _ hz, hGb u _ _ hz', Gb] at he
        obtain ⟨rfl, hzz⟩ := (band_eq_iff hdisj (hK u hz) (hK u hz')).1 he
        have h8 := (feetScale_mem u).1
        rw [show z = z' from Complex.ext (congrArg Complex.re hzz :)
          (mul_left_cancel₀ (show feetScale u ≠ 0 by linarith) (congrArg Complex.im hzz :))]
    · refine B.injective_mfderiv_of_parts hgu (fun w hw => ?_) fun q z hz => ?_
      · have he : g u ∘ B.disc =ᶠ[𝓝 w] B.disc ∘ F.toFun u := by
          filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hw] with v hv
          simp only [comp_apply, g, hGd u v hv, Gd]
        have hD : ContDiff ℝ ∞ (F.toFun u) := F.smooth.comp (contDiff_const.prodMk contDiff_id)
        rw [he.mfderiv_eq, mfderiv_comp w ((B.disc_smooth _).mdifferentiableAt (by simp))
          (hD.differentiable (by simp) w).mdifferentiableAt, mfderiv_eq_fderiv]
        exact (B.disc_differential _).comp (F.differential u w)
      · have he : g u ∘ B.band q =ᶠ[𝓝 z] B.band q ∘ K u := by
          filter_upwards [(isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz] with v hv
          simp only [comp_apply, g, hGb u q v hv, Gb]
        have hKu : HasFDerivAt (K u) (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
            (Complex.reCLM.prod (feetScale u • Complex.imCLM))) z :=
          Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
            (Complex.reCLM.hasFDerivAt.prodMk (Complex.imCLM.hasFDerivAt.const_mul (feetScale u)))
        rw [he.mfderiv_eq, mfderiv_comp z (((B.band_smooth q).contMDiffAt
          ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds (hK u hz))).mdifferentiableAt (by simp))
          hKu.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hKu.fderiv]
        refine (B.band_differential q _ (hK u hz)).comp ((injective_iff_map_eq_zero _).2
          fun v hv => ?_)
        change Complex.equivRealProdCLM.symm (v.re, feetScale u • v.im) = 0 at hv
        rw [EmbeddingLike.map_eq_zero_iff] at hv
        have h8 := (feetScale_mem u).1
        simp only [Prod.mk_eq_zero, smul_eq_mul, mul_eq_zero, show feetScale u ≠ 0 by linarith,
          false_or] at hv
        exact Complex.ext hv.1 hv.2
  refine ⟨⟨B.disc '' {w : ℂ | w.im < 1 / 32}, g, c, d, hshift, hsg, hsc, hsd, fun p hp => ?_,
    fun i => ⟨(i : ℂ) + 1, by simp, B.disc_point i⟩, fun {T} hT u a ha => ?_,
    fun {T} hT a ha => ?_⟩⟩
  · rcases hcases p hp with ⟨w, hw, rfl⟩ | ⟨q, z, hz, -, rfl⟩
    · obtain ⟨e1, e2, e3⟩ := F.zero w
      simp only [g, c, d, hGd 0 w hw, Gd, e1, e2, e3, and_self]
    · have h0 : levelTime 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      simp [g, c, d, hGb 0 q z hz, Gb, K, levelStart, levelFactor, h0, feetScale,
        Real.smoothTransition.zero]
  · rcases hT.cases a ha with ⟨w, t, hw, ht, rfl, hinfo⟩ | ⟨q, z, t, hz, hs, ht, rfl⟩
    · have hval : G u (B.disc w) = Gd u w := by
        refine hdisc u w ?_
        rcases hw.lt_or_eq with hlt | heq
        · exact Or.inl hlt
        · obtain ⟨q, -, hf⟩ := hinfo (by linarith)
          exact Or.inr ⟨heq, q, hf (by linarith)⟩
      set w' := F.toFun u w with hw'
      have hout : heightShift (g u) (c u) (d u) (cylinderPoint (B.disc w) t) =
          cylinderPoint (B.disc w') (F.start u w + F.factor u w * t) := by
        simp only [heightShift, g, c, d, cylinderPoint_fst,
          cylinderPoint_height _ (Ioo_subset_Icc_self ht), hval, Gd, hw']
      rw [hout]
      obtain ⟨hb0, hb1, hb2⟩ := F.bounds u w
      have ht' : F.start u w + F.factor u w * t ∈ Ioo (0 : ℝ) 1 :=
        ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      rcases le_or_gt w'.im (1 / 16) with hlo | hhi
      · exact hT.lower w' hlo _ ht'
      have hle : w'.im ≤ w.im := by
        rcases le_max_iff.1 (F.im_le u w) with h' | h' <;> linarith
      rcases F.high u w hhi with ⟨e0, e1⟩ | ⟨hw73, b, hb, e0, e1⟩
      · rw [e0, e1, zero_add, one_mul]
        -- first squeezed towards the foot, then moved down
        have hlat : cylinderPoint (B.disc ⟨w'.re, w.im⟩) t ∈ T := by
          rcases le_or_gt w.im (2 / 3) with h23 | h23
          · rw [show (⟨w'.re, w.im⟩ : ℂ) = w from Complex.ext (F.re_eq u w h23) rfl]
            exact ha
          · obtain ⟨q, -, hf⟩ := hinfo (by linarith)
            obtain ⟨b, hb⟩ := hf h23
            obtain ⟨k, hk, hre⟩ := F.re_foot u (q, b) w hb
            rw [hre]
            exact hT.squeeze_foot q b w t ht ⟨h23, hw⟩ hb ha k hk
        rcases F.moved_down u w with heq | hmid
        · rwa [show w' = ⟨w'.re, w.im⟩ from Complex.ext rfl heq]
        · refine hT.descend ⟨w'.re, w.im⟩ t ht hw hlat ?_ w'.im hle
          rcases le_or_gt w.im (73 / 100) with h73 | h73
          · exact Or.inl h73
          refine Or.inr fun q b hb => ?_
          obtain ⟨q₀, -, hf⟩ := hinfo (by linarith)
          obtain ⟨b₀, hb₀⟩ := hf (by linarith)
          obtain ⟨k, hk, hre⟩ := F.re_foot u (q₀, b₀) w hb₀
          obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸
            foot_eq (B := B) (a := (q₀, b₀)) (b := (q, b)) hk hb₀ hre hb
          exact hmid (q₀, b₀) hb₀ h73
      · obtain ⟨q, hq, hf⟩ := hinfo (by linarith)
        obtain ⟨b₀, hb₀⟩ := hf (by linarith)
        obtain ⟨k, hk, hre⟩ := F.re_foot u (q, b₀) w hb₀
        obtain rfl : (q, b₀) = b := foot_eq (B := B) (a := (q, b₀)) hk hb₀ hre
          (lt_trans hb (by linarith [B.width_pos]))
        rw [e0, e1]
        exact hT.foot_mem q b₀ w' hb ⟨hhi, hle.trans hw⟩ _ (mem_bandHeights_of_level q hq)
    · have hu1 := bandHeights_subset q ht
      have hout : heightShift (g u) (c u) (d u) (cylinderPoint (B.band q z) t) =
          cylinderPoint (B.band q (K u z))
            (levelStart q u + levelFactor B.numBands u * t) := by
        simp only [heightShift, g, c, d, cylinderPoint_fst, hGb u q z hz, Gb, cylinderPoint_height
          (B.band q z) (show t ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hu1.1], by linarith [hu1.2]⟩)]
      rw [hout]
      by_cases h0 : levelTime u = 0
      · simp only [levelStart, levelFactor, h0, zero_mul, sub_zero, one_mul, zero_add]
        exact hT.squeeze_band q z t ht hz hs ha _
          ⟨by linarith [(feetScale_mem u).1], (feetScale_mem u).2⟩
      · refine hT.band_mem q (K u z) hs ?_ _ (mem_bandHeights_of_level q ht)
        simp only [K, feetScale_eq_of_levelTime_ne h0, abs_mul]
        have : |z.im| < 1 := abs_lt.2 hz.2
        norm_num
        linarith
  · obtain ⟨p, s⟩ := a
    obtain ⟨hp, hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1⟩ := ha
    rcases hcases p hp with ⟨w, hw, rfl⟩ | ⟨q, z, hz, hzr, rfl⟩
    · have hout : heightShift (g 1) (c 1) (d 1) (B.disc w, s) =
          cylinderPoint (B.disc (F.toFun 1 w)) (F.start 1 w + F.factor 1 w * (s : ℝ)) := by
        simp only [heightShift, g, c, d, hGd 1 w hw, Gd]
      rw [hout]
      obtain ⟨hb0, hb1, hb2⟩ := F.bounds 1 w
      have ht' : F.start 1 w + F.factor 1 w * (s : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      rcases le_or_gt (F.toFun 1 w).im (1 / 16) with hlo | hhi
      · exact hT.lower _ hlo _ ht'
      rcases F.finish w with hlo | ⟨b, hb, e0, e1⟩
      · linarith
      · rw [e0, e1]
        exact hT.foot_mem b.1 b.2 _ hb ⟨hhi, (hDlt 1 w hw).le⟩ _ (mem_bandHeights_finish b.1 hs)
    · have hout : heightShift (g 1) (c 1) (d 1) (B.band q z, s) =
          cylinderPoint (B.band q (K 1 z))
            (levelStart q 1 + levelFactor B.numBands 1 * (s : ℝ)) := by
        simp only [heightShift, g, c, d, hGb 1 q z hz, Gb]
      rw [hout]
      have hlev := mem_bandHeights_finish q hs
      have h8 : feetScale 1 = 1 / 8 := feetScale_eq_of_levelTime_ne (by
        rw [levelTime, Real.smoothTransition.one_of_one_le (by norm_num)]
        norm_num)
      have hv : |z.im| < 1 := abs_lt.2 hz.2
      have hKz := hK 1 hz
      rcases eq_or_lt_of_le hzr.1 with h0 | h0
      · rw [B.band_start q _ hKz (by simp only [K]; linarith)]
        refine hT.foot_mem q false _ ?_ ⟨by simp only [K]; linarith, by simp only [K]; linarith⟩ _
          hlev
        simp only [K, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos B.width_pos, h8]
        norm_num
        nlinarith [B.width_pos]
      rcases eq_or_lt_of_le hzr.2 with h1 | h1
      · rw [B.band_end q _ hKz (by simp only [K]; linarith)]
        refine hT.foot_mem q true _ ?_ ⟨by simp only [K]; linarith, by simp only [K]; linarith⟩ _
          hlev
        simp only [K, add_sub_cancel_left, abs_mul, abs_of_pos B.width_pos, h8]
        norm_num
        nlinarith [B.width_pos]
      refine hT.band_mem q (K 1 z) ⟨h0, h1⟩ ?_ _ hlev
      simp only [K, h8, abs_mul]
      norm_num
      linarith

end Canon.BandSurface
