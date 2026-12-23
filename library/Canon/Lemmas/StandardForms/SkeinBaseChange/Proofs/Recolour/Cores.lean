/-
The cores of the tubes along the ribbons of standard data.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.BoxPoints

/-!
# Cores of tubes

A ribbon of standard data that leaves a top base and enters a bottom base is parametrised by the
heights of a tube: at the lowest heights the parameter is read from the height in the box below,
moved down by `3 / 4`, at the highest heights from the box above, moved up by `3 / 4`, and in
between it increases from the one to the other.

## Main definitions

* `StandardForms.SkeinBaseChange.StandardBoxes.IsCore`: such changes of the parameter.

## Main results

* `StandardForms.SkeinBaseChange.StandardBoxes.exists_core`: they exist.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB
open LatticeConjectures.Skein
open scoped ContDiff Topology

universe v u

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Shape C} {N : Set (ℝ × ℝ × ℝ)}

namespace StandardBoxes

variable (B : StandardBoxes S N)

/-- The parameter `σ z` runs through the ribbon `r` from the leg of its end `e` at a top base to
that of the other end, when `z` runs through the heights of a tube. -/
structure IsCore (r : Fin S.graph.ribbons) (e : Bool) (σ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ σ
  mem : ∀ z, σ z ∈ Ioo (0 : ℝ) 1
  deriv_pos : ∀ z ∈ Icc (-(1 / 32) : ℝ) (33 / 32), 0 < -outward e * deriv σ z
  injOn : InjOn σ (Icc (-(1 / 32) : ℝ) (33 / 32))
  lower : ∀ z ∈ Icc (-(1 / 32) : ℝ) (3 / 8),
    σ z ∈ uIcc (level e) (B.last (r, e)) ∧ B.height (r, e) (σ z) = z + 3 / 4
  upper : ∀ z ∈ Icc (5 / 8 : ℝ) (33 / 32),
    σ z ∈ uIcc (level !e) (B.last (r, !e)) ∧ B.height (r, !e) (σ z) = z - 3 / 4
  middle : ∀ z ∈ Icc (9 / 32 : ℝ) (23 / 32), ∀ c, ∀ p ∈ collaredCube 1,
    S.strand r (σ z) = B.box c p → 33 / 32 ≤ p.2.2 ∨ p.2.2 ≤ -(1 / 32)
  covered : ∀ s ∈ Icc (0 : ℝ) 1, (∃ z ∈ Icc (-(1 / 32) : ℝ) (33 / 32), σ z = s) ∨
    (s ∈ uIcc (level e) (B.last (r, e)) ∧ B.height (r, e) s < 23 / 32) ∨
      (s ∈ uIcc (level !e) (B.last (r, !e)) ∧ 9 / 32 < B.height (r, !e) s)

/-- An affine change of the parameter of a ribbon that starts at the end `e`. -/
private theorem mem_uIcc_level (e : Bool) {s₀ u : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    level e - outward e * u ∈ uIcc (level e) s₀ ↔ u ∈ Icc 0 |s₀ - level e| := by
  cases e
  · simp only [level, outward, Bool.false_eq_true, if_false, sub_zero, abs_of_nonneg hs₀.1,
      uIcc_of_le hs₀.1, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · simp only [level, outward, if_true, abs_of_nonpos (sub_nonpos.2 hs₀.2), uIcc_of_ge hs₀.2,
      mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A smooth increasing function along a ribbon that is the height above the end `e`, moved down,
near that end and the height below the other end, moved up, near the other. -/
private theorem exists_tubeHeight (r : Fin S.graph.ribbons) (e : Bool)
    (he : (B.leg (r, e)).top = true) (he' : (B.leg (r, !e)).top = false) :
    ∃ (h : ℝ → ℝ) (a b : ℝ), ContDiff ℝ ∞ h ∧ 0 < a ∧ a < b ∧ b < 1 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, 0 < deriv h u) ∧ h 0 = -(1 / 3) ∧ h 1 = 13 / 12 ∧
      h a = 3 / 8 ∧ h b = 5 / 8 ∧
      (∀ u ≤ a, h u = B.height (r, e) (level e - outward e * u) - 3 / 4) ∧
      (∀ u, b ≤ u → h u = B.height (r, !e) (level e - outward e * u) + 3 / 4) ∧
      a < |B.last (r, e) - level e| ∧ 1 - |B.last (r, !e) - level (!e)| < b ∧
      StrictMonoOn (fun u => B.height (r, e) (level e - outward e * u) - 3 / 4)
        (Icc 0 |B.last (r, e) - level e|) ∧
      StrictMonoOn (fun u => B.height (r, !e) (level e - outward e * u) + 3 / 4)
        (Icc (1 - |B.last (r, !e) - level (!e)|) 1) := by
  set la := |B.last (r, e) - level e| with hla
  set lb := |B.last (r, !e) - level (!e)| with hlb
  have hla1 : la < 1 / 3 := B.abs_last_lt (r, e)
  have hlb1 : lb < 1 / 3 := B.abs_last_lt (r, !e)
  set F : ℝ → ℝ := fun u => B.height (r, e) (level e - outward e * u) - 3 / 4 with hF
  set G : ℝ → ℝ := fun u => B.height (r, !e) (level e - outward e * u) + 3 / 4 with hG
  have hA : ContDiff ℝ ∞ fun u : ℝ => level e - outward e * u :=
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  have hFs : ContDiff ℝ ∞ F := ((B.height_contDiff _).comp hA).sub contDiff_const
  have hGs : ContDiff ℝ ∞ G := ((B.height_contDiff _).comp hA).add contDiff_const
  have hAd : ∀ u, HasDerivAt (fun u : ℝ => level e - outward e * u) (-outward e) u := fun u => by
    simpa using ((hasDerivAt_id u).const_mul (outward e)).const_sub (level e)
  have hsw : ∀ u, level e - outward e * u = level (!e) - outward (!e) * (1 - u) := fun u => by
    cases e <;> simp [level, outward]
  have hFd : ∀ u ∈ Icc 0 la, 0 < deriv F u := fun u hu => by
    have hm := B.deriv_pos (r, e) _ ((mem_uIcc_level e (B.last_mem (r, e))).2 hu)
    rw [he] at hm
    have hd : HasDerivAt F _ u := (((B.height_contDiff (r, e)).differentiable (by simp)
      _).hasDerivAt.comp u (hAd u)).sub_const (3 / 4)
    rw [hd.deriv]
    simp only [outward, if_true, mul_one] at hm ⊢
    linarith
  have hGd : ∀ u ∈ Icc (1 - lb) 1, 0 < deriv G u := fun u hu => by
    have hm := B.deriv_pos (r, !e) _ ((mem_uIcc_level (!e) (B.last_mem (r, !e))).2
      (show 1 - u ∈ Icc 0 lb from ⟨by linarith [hu.2], by linarith [hu.1]⟩))
    rw [he', ← hsw] at hm
    have hd : HasDerivAt G _ u := (((B.height_contDiff (r, !e)).differentiable (by simp)
      _).hasDerivAt.comp u (hAd u)).add_const (3 / 4)
    rw [hd.deriv]
    cases e <;> simp [outward] at hm ⊢ <;> linarith
  have hFm : StrictMonoOn F (Icc 0 la) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hFs.continuous.continuousOn fun u hu => hFd u (interior_subset hu)
  have hGm : StrictMonoOn G (Icc (1 - lb) 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hGs.continuous.continuousOn fun u hu => hGd u (interior_subset hu)
  have hF0 : F 0 = -(1 / 3) := by
    simp only [hF, mul_zero, sub_zero, B.height_end (r, e), he, legStart, if_true]
    norm_num
  have hFa : F la = 5 / 4 := by
    have : level e - outward e * la = B.last (r, e) := by
      have := B.last_mem (r, e)
      cases e <;> simp [hla, level, outward, abs_of_nonneg this.1,
        abs_of_nonpos (sub_nonpos.2 this.2)]
    show B.height (r, e) (level e - outward e * la) - 3 / 4 = _
    rw [this, B.height_last (r, e), he]
    norm_num [outward]
  have hG1 : G 1 = 13 / 12 := by
    simp only [hG, hsw 1, sub_self, mul_zero, sub_zero, B.height_end (r, !e), he', legStart,
      Bool.false_eq_true, if_false]
    norm_num
  have hGb : G (1 - lb) = -(1 / 4) := by
    have : level (!e) - outward (!e) * lb = B.last (r, !e) := by
      have := B.last_mem (r, !e)
      cases e
      · simp only [hlb, level, outward, Bool.not_false, if_true] at this ⊢
        rw [abs_of_nonpos (by linarith [this.2])]
        ring
      · simp only [hlb, level, outward, Bool.not_true, Bool.false_eq_true, if_false] at this ⊢
        rw [abs_of_nonneg (by linarith [this.1])]
        ring
    show B.height (r, !e) (level e - outward e * (1 - lb)) + 3 / 4 = _
    rw [hsw, sub_sub_cancel, this, B.height_last (r, !e), he']
    norm_num [outward]
  obtain ⟨a, ha, haF⟩ : ∃ a ∈ Ioo 0 la, F a = 3 / 8 :=
    intermediate_value_Ioo (abs_nonneg _) hFs.continuous.continuousOn
      (by rw [hF0, hFa]; norm_num)
  obtain ⟨b, hb, hbG⟩ : ∃ b ∈ Ioo (1 - lb) 1, G b = 5 / 8 :=
    intermediate_value_Ioo (by linarith [abs_nonneg (B.last (r, !e) - level (!e))])
      hGs.continuous.continuousOn (by rw [hG1, hGb]; norm_num)
  obtain ⟨h, hs, hd, hf, hg⟩ := exists_smooth_glue_of_deriv_pos hFs hGs (a := a) (a₀ := la)
    (b₀ := 1 - lb) (b := b) ha.2 hb.1 (by linarith [ha.2, hb.1])
    (fun u hu => hFd u ⟨ha.1.le.trans hu.1, hu.2⟩) (fun u hu => hGd u ⟨hu.1, hu.2.trans hb.2.le⟩)
    (by rw [haF, hbG]; norm_num)
  refine ⟨h, a, b, hs, ha.1, by linarith [ha.2, hb.1], hb.2, fun u hu => ?_,
    by rw [hf 0 ha.1.le, hF0], by rw [hg 1 hb.2.le, hG1], by rw [hf a le_rfl, haF],
    by rw [hg b le_rfl, hbG], hf, hg, ha.2, hb.1, hFm, hGm⟩
  rcases lt_or_ge u a with h1 | h1
  · rw [(show h =ᶠ[𝓝 u] F by
      filter_upwards [Iio_mem_nhds h1] with w hw using hf w (le_of_lt hw)).deriv_eq]
    exact hFd u ⟨hu.1, h1.le.trans ha.2.le⟩
  · rcases lt_or_ge b u with h2 | h2
    · rw [(show h =ᶠ[𝓝 u] G by
        filter_upwards [Ioi_mem_nhds h2] with w hw using hg w (le_of_lt hw)).deriv_eq]
      exact hGd u ⟨hb.1.le.trans h2.le, hu.2⟩
    · exact hd u ⟨h1, h2⟩

/-- **Cores exist.** -/
theorem exists_core (r : Fin S.graph.ribbons) (e : Bool)
    (he : (B.leg (r, e)).top = true) (he' : (B.leg (r, !e)).top = false) :
    ∃ σ, B.IsCore r e σ := by
  obtain ⟨h, a, b, hs, ha, hab, hb, hd, h0, h1, hha, hhb, hlow, hhigh, hala, hblb, hFm, hGm⟩ :=
    B.exists_tubeHeight r e he he'
  set A : ℝ → ℝ := fun u => level e - outward e * u with hA
  have hAA : ∀ u, A (A u) = u := fun u => by cases e <;> simp [hA, level, outward]
  have hsw : ∀ u, A u = level (!e) - outward (!e) * (1 - u) := fun u => by
    cases e <;> simp [hA, level, outward]
  have hm : StrictMonoOn h (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hs.continuous.continuousOn fun u hu => hd u (interior_subset hu)
  -- the inverse on the open interval, precomposed with a profile
  have hIm : Ioo (-(1 / 3) : ℝ) (13 / 12) ⊆ h '' Ioo 0 1 := by
    rw [← h0, ← h1]
    exact intermediate_value_Ioo zero_le_one hs.continuous.continuousOn
  obtain ⟨-, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_Ioo hs.contDiffOn
    (hm.injOn.mono Ioo_subset_Icc_self) fun u hu => by
      have hne : deriv h u ≠ 0 := (hd u (Ioo_subset_Icc_self hu)).ne'
      refine ⟨fun v w hvw => ?_, fun w => ⟨w / deriv h u, ?_⟩⟩
      · rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv, smul_eq_mul, smul_eq_mul] at hvw
        exact mul_right_cancel₀ hne hvw
      · rw [fderiv_eq_smul_deriv, smul_eq_mul, div_mul_cancel₀ _ hne]
  obtain ⟨f, hf, -, hfeq, hfm⟩ := exists_boundedProfile (m := (1 : ℝ)) (k := 0)
    (a := -(1 / 16)) (b := 17 / 16) (δ := 1 / 64) one_pos (by norm_num) (by norm_num)
  have hfI : ∀ z, f z ∈ h '' Ioo 0 1 := fun z =>
    hIm ⟨by linarith [(hfm z).1], by linarith [(hfm z).2]⟩
  set u : ℝ → ℝ := fun z => invFunOn h (Ioo 0 1) (f z) with hu
  have hum : ∀ z, u z ∈ Ioo (0 : ℝ) 1 := fun z => invFunOn_mem (hfI z)
  have hhu : ∀ z, h (u z) = f z := fun z => invFunOn_eq (hfI z)
  have hus : ContDiff ℝ ∞ u := contDiff_iff_contDiffAt.2 fun z =>
    (hinv.comp_contDiff hf hfI).contDiffAt
  have hfz : ∀ z ∈ Icc (-(1 / 16) : ℝ) (17 / 16), h (u z) = z := fun z hz => by
    rw [hhu, hfeq z hz]; ring
  have hsub : Icc (-(1 / 32) : ℝ) (33 / 32) ⊆ Icc (-(1 / 16)) (17 / 16) :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have hsegA : ∀ v ∈ Icc 0 |B.last (r, e) - level e|, A v ∈ uIcc (level e) (B.last (r, e)) :=
    fun v hv => (mem_uIcc_level e (B.last_mem (r, e))).2 hv
  have hsegB : ∀ v ∈ Icc (1 - |B.last (r, !e) - level (!e)|) 1,
      A v ∈ uIcc (level !e) (B.last (r, !e)) := fun v hv => by
    rw [hsw]
    exact (mem_uIcc_level (!e) (B.last_mem (r, !e))).2 ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hle : ∀ z ∈ Icc (-(1 / 16) : ℝ) (17 / 16), ∀ v ∈ Icc (0 : ℝ) 1, z ≤ h v → u z ≤ v :=
    fun z hz v hv hle => (hm.le_iff_le (Ioo_subset_Icc_self (hum z)) hv).1 (by rwa [hfz z hz])
  have hge : ∀ z ∈ Icc (-(1 / 16) : ℝ) (17 / 16), ∀ v ∈ Icc (0 : ℝ) 1, h v ≤ z → v ≤ u z :=
    fun z hz v hv hle => (hm.le_iff_le hv (Ioo_subset_Icc_self (hum z))).1 (by rwa [hfz z hz])
  have hlz : ∀ z ∈ Icc (-(1 / 32) : ℝ) (3 / 8),
      u z ≤ a ∧ B.height (r, e) (A (u z)) = z + 3 / 4 := fun z hz => by
    have hz' : z ∈ Icc (-(1 / 16) : ℝ) (17 / 16) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hua : u z ≤ a := hle z hz' a ⟨ha.le, by linarith⟩ (by rw [hha]; exact hz.2)
    have he₁ := hfz z hz'
    rw [hlow _ hua] at he₁
    exact ⟨hua, by linarith⟩
  have hhz : ∀ z ∈ Icc (5 / 8 : ℝ) (33 / 32),
      b ≤ u z ∧ B.height (r, !e) (A (u z)) = z - 3 / 4 := fun z hz => by
    have hz' : z ∈ Icc (-(1 / 16) : ℝ) (17 / 16) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hub : b ≤ u z := hge z hz' b ⟨by linarith, hb.le⟩ (by rw [hhb]; exact hz.1)
    have he₁ := hfz z hz'
    rw [hhigh _ hub] at he₁
    exact ⟨hub, by linarith⟩
  refine ⟨fun z => A (u z), ?_, fun z => ?_, fun z hz => ?_, fun z hz z' hz' hzz => ?_,
    fun z hz => ?_, fun z hz => ?_, fun z hz c p hp hbox => ?_, fun s hs' => ?_⟩
  · exact contDiff_const.sub (contDiff_const.mul hus)
  · obtain ⟨hu0, hu1⟩ := hum z
    cases e <;> simp [hA, level, outward, hu0, hu1]
  · have hdu := (hus.differentiable (by simp) z).hasDerivAt
    have hev : (fun w => h (u w)) =ᶠ[𝓝 z] id := by
      filter_upwards [Ioo_mem_nhds (show -(1 / 16) < z by linarith [hz.1])
        (show z < 17 / 16 by linarith [hz.2])] with w hw using hfz w (Ioo_subset_Icc_self hw)
    have hprod : deriv h (u z) * deriv u z = 1 := by
      have := ((hs.differentiable (by simp) (u z)).hasDerivAt.comp z hdu).deriv
      rw [show (h ∘ u) = fun w => h (u w) from rfl, hev.deriv_eq, deriv_id] at this
      exact this.symm
    have hpos : 0 < deriv u z := by
      have := hd (u z) (Ioo_subset_Icc_self (hum z))
      nlinarith
    rw [((hdu.const_mul (outward e)).const_sub (level e)).deriv]
    cases e <;> simpa [outward] using hpos
  · have := congrArg A hzz
    simp only [hAA] at this
    rw [← hfz z (hsub hz), ← hfz z' (hsub hz'), this]
  · obtain ⟨hua, hh⟩ := hlz z hz
    exact ⟨hsegA _ ⟨(hum z).1.le, hua.trans hala.le⟩, hh⟩
  · obtain ⟨hub, hh⟩ := hhz z hz
    exact ⟨hsegB _ ⟨by linarith, (hum z).2.le⟩, hh⟩
  · have hI : A (u z) ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨hu0, hu1⟩ := hum z
      cases e <;> simp [hA, level, outward, hu0.le, hu1.le]
    have hz' : z ∈ Icc (-(1 / 16) : ℝ) (17 / 16) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    obtain ⟨e₁, -, hse, rfl⟩ := B.exists_height_of_mem hI hp hbox
    rcases Bool.eq_or_eq_not e₁ e with rfl | rfl
    · obtain ⟨hua, hh⟩ := hlz (9 / 32) ⟨by norm_num, by norm_num⟩
      have huz := (mem_uIcc_level e₁ (B.last_mem (r, e₁))).1 hse
      have hmono : u (9 / 32) ≤ u z := hge z hz' _ (Ioo_subset_Icc_self (hum _))
        (by rw [hfz _ ⟨by norm_num, by norm_num⟩]; exact hz.1)
      have := hFm.monotoneOn ⟨(hum _).1.le, hua.trans hala.le⟩ huz hmono
      simp only [hA] at hh
      simp only [legPoint, hA]
      left
      linarith
    · obtain ⟨hub, hh⟩ := hhz (23 / 32) ⟨by norm_num, by norm_num⟩
      rw [hsw] at hse
      have huz := (mem_uIcc_level (!e) (B.last_mem (r, !e))).1 hse
      have hmono : u z ≤ u (23 / 32) := hle z hz' _ (Ioo_subset_Icc_self (hum _))
        (by rw [hfz _ ⟨by norm_num, by norm_num⟩]; exact hz.2)
      have := hGm.monotoneOn ⟨by linarith [huz.2], by linarith [huz.1]⟩
        ⟨by linarith, (hum (23 / 32)).2.le⟩ hmono
      simp only [hA] at hh
      simp only [legPoint, hA]
      right
      linarith
  · set v := A s with hv
    have hsv : A v = s := hAA s
    have hvI : v ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨hs0, hs1⟩ := hs'
      cases e <;> simp [hv, hA, level, outward, hs0, hs1]
    rcases lt_or_ge (h v) (-(1 / 32)) with hlt | hge'
    · have hva : v ≤ a := (hm.le_iff_le hvI ⟨ha.le, by linarith⟩).1 (by linarith)
      rw [hlow v hva] at hlt
      refine .inr (.inl ⟨hsv ▸ hsegA v ⟨hvI.1, hva.trans hala.le⟩, ?_⟩)
      rw [← hsv]
      simp only [hA]
      linarith
    rcases lt_or_ge (33 / 32) (h v) with hlt | hle'
    · have hvb : b ≤ v := (hm.le_iff_le ⟨by linarith, hb.le⟩ hvI).1 (by linarith)
      rw [hhigh v hvb] at hlt
      refine .inr (.inr ⟨hsv ▸ hsegB v ⟨by linarith, hvI.2⟩, ?_⟩)
      rw [← hsv]
      simp only [hA]
      linarith
    · refine .inl ⟨h v, ⟨hge', hle'⟩, ?_⟩
      have hv' : u (h v) = v := hm.injOn (Ioo_subset_Icc_self (hum _)) hvI
        (hfz _ (hsub ⟨hge', hle'⟩))
      show A (u (h v)) = s
      rw [hv', hsv]

end StandardBoxes

end StandardForms.SkeinBaseChange

end
