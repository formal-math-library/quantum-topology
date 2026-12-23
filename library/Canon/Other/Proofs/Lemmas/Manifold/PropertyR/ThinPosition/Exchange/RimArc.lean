import Canon.Other.Proofs.Lemmas.Knot.KnotCurve
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue

/-!
# The arc of a knot on the rim of a level disc

An injective path in a knot is the image of an interval of parameters of length less than one, as
no circle lies in an interval. So the half circle of a level disc is such an image.

## Main results

* `Canon.ThinPosition.exists_curve_Icc_of_path`, `Canon.ThinPosition.LevelDisc.exists_rim`
-/

noncomputable section

open Set Function Topology

namespace Canon.ThinPosition

variable (K : Knot)

/-- A knot in the three-sphere as a curve. -/
def sphereCurve : ℝ → SphereThree := fun t => toSphereThree (K.curve t)

theorem continuous_sphereCurve : Continuous (sphereCurve K) :=
  continuous_toSphereThree.comp K.contDiff_curve.continuous

theorem periodic_sphereCurve : Periodic (sphereCurve K) 1 := K.periodic_curve.comp toSphereThree

theorem range_sphereCurve : range (sphereCurve K) = K.1.sphereImage := by
  rw [Link.sphereImage, K.image_eq_range, ← range_comp]
  rfl

variable {K}

theorem coe_eq_of_sphereCurve_eq {s t : ℝ} (h : sphereCurve K s = sphereCurve K t) :
    (s : UnitAddCircle) = t :=
  K.coe_eq_of_curve_eq (toSphereThree_injective h)

/-- Two parameters at less than a turn from each other with one point are equal. -/
theorem eq_of_sphereCurve_eq {s t : ℝ} (h : sphereCurve K s = sphereCurve K t)
    (h' : |s - t| < 1) : s = t := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
    ((QuotientAddGroup.eq).1 (coe_eq_of_sphereCurve_eq h))
  simp only [zsmul_eq_mul, mul_one] at hk
  have h1 : |(k : ℝ)| < 1 := by rwa [hk, ← abs_neg, neg_add, neg_neg, ← sub_eq_add_neg]
  rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h1
  subst h1
  simp at hk
  linarith

variable (K) in
/-- The knot as an embedded circle of parameters modulo one. -/
theorem isEmbedding_sphereCurve_lift : IsEmbedding (periodic_sphereCurve K).lift := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set hper := periodic_sphereCurve K
  set c := sphereCurve K
  have hcl : Continuous hper.lift := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 (by
    convert continuous_sphereCurve K using 1
    exact funext hper.lift_coe)
  have hci : Injective hper.lift := by
    intro x y
    induction x using QuotientAddGroup.induction_on with | _ s => ?_
    induction y using QuotientAddGroup.induction_on with | _ t => ?_
    exact fun h => coe_eq_of_sphereCurve_eq (by rwa [hper.lift_coe, hper.lift_coe] at h)
  exact (hcl.isClosedEmbedding hci).isEmbedding

/-- An injective path in a knot runs through an interval of parameters shorter than a turn. -/
theorem exists_curve_Icc_of_path {g : ℝ → SphereThree} (hg : ContinuousOn g (Icc 0 1))
    (hgi : InjOn g (Icc 0 1)) (hgK : MapsTo g (Icc 0 1) K.1.sphereImage) :
    ∃ a b, a < b ∧ b < a + 1 ∧ g '' Icc 0 1 = sphereCurve K '' Icc a b ∧
      g '' Ioo 0 1 = sphereCurve K '' Ioo a b ∧
      ({g 0, g 1} : Set SphereThree) = {sphereCurve K a, sphereCurve K b} := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set c := sphereCurve K
  have hper : Periodic c 1 := periodic_sphereCurve K
  have hemb := isEmbedding_sphereCurve_lift K
  have hex : ∀ x ∈ Icc (0 : ℝ) 1, ∃ u : UnitAddCircle, hper.lift u = g x := fun x hx => by
    obtain ⟨t, ht⟩ := (range_sphereCurve K).symm ▸ hgK hx
    exact ⟨t, (hper.lift_coe t).trans ht⟩
  choose! u hu using hex
  have huc : ContinuousOn u (Icc 0 1) := hemb.continuousOn_iff.2 (hg.congr fun x hx => hu x hx)
  have hui : InjOn u (Icc 0 1) := fun x hx y hy h => hgi hx hy (by rw [← hu x hx, ← hu y hy, h])
  -- the path misses some point: no circle lies in an interval
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, u x ≠ t₀ := by
    by_contra! hall
    choose f hf hfe using hall
    have hfi : ∀ s t, f s = f t → (s : UnitAddCircle) = t := fun s t h => by
      rw [← hfe s, ← hfe t, h]
    have hfc : Continuous f := by
      have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
      have hr : Continuous fun x : Icc (0 : ℝ) 1 => u x := huc.domRestrict
      have he : IsEmbedding fun x : Icc (0 : ℝ) 1 => u x :=
        (hr.isClosedEmbedding fun x y h => Subtype.ext (hui x.2 y.2 h)).isEmbedding
      have hc' : Continuous fun s => (⟨f s, hf s⟩ : Icc (0 : ℝ) 1) :=
        he.continuous_iff.2 ((AddCircle.continuous_mk' 1).congr fun s => (hfe s).symm)
      exact continuous_subtype_val.comp hc'
    have hne : f 0 ≠ f (1 / 2) := fun h => by
      have := AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (p := 1) (by norm_num)
        (by norm_num) |>.1 (hfi _ _ h)
      norm_num at this
    have h01 : f 1 = f 0 := hui (hf 1) (hf 0) (by
      rw [hfe, hfe, AddCircle.coe_period]; rfl)
    set m := (f 0 + f (1 / 2)) / 2
    obtain ⟨s, hs, hsm⟩ := intermediate_value_uIcc hfc.continuousOn
      (show m ∈ uIcc (f 0) (f (1 / 2)) from by
        rcases le_total (f 0) (f (1 / 2)) with h | h <;>
          simp only [uIcc_of_le h, uIcc_of_ge h, mem_Icc, m] <;> constructor <;> linarith)
    obtain ⟨t, ht, htm⟩ := intermediate_value_uIcc hfc.continuousOn
      (show m ∈ uIcc (f (1 / 2)) (f 1) from by
        rw [h01]
        rcases le_total (f 0) (f (1 / 2)) with h | h <;>
          simp only [uIcc_of_le h, uIcc_of_ge h, mem_Icc, m] <;> constructor <;> linarith)
    rw [uIcc_of_le (by norm_num)] at hs ht
    have hm : m ≠ f (1 / 2) := fun h => hne (by simp only [m] at h; linarith)
    have h1 : s ≠ 1 / 2 := fun h => hm (h ▸ hsm.symm)
    have h2 : t ≠ 1 := fun h => hne (by rw [h, h01] at htm; simp only [m] at htm; linarith)
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (p := 1)
      ⟨hs.1, by linarith [hs.2]⟩ ⟨by linarith [ht.1], by
        rw [zero_add]; exact lt_of_le_of_ne ht.2 h2⟩).1 (hfi s t (hsm.trans htm.symm))
    exact h1 (le_antisymm hs.2 (this ▸ ht.1))
  set e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) t₀
  have hmem : MapsTo u (Icc 0 1) e.target := fun x hx => ht₀ x hx
  set q : ℝ → ℝ := fun x => e.symm (u x)
  have hqc : ContinuousOn q (Icc 0 1) := e.continuousOn_symm.comp huc hmem
  have hqi : InjOn q (Icc 0 1) := fun x hx y hy h =>
    hui hx hy (e.symm.injOn (hmem hx) (hmem hy) h)
  have hq : ∀ x ∈ Icc (0 : ℝ) 1, q x ∈ Ioo t₀ (t₀ + 1) ∧ c (q x) = g x := fun x hx =>
    ⟨e.map_target (hmem hx), by
      rw [← hu x hx, ← hper.lift_coe]
      exact congrArg _ (e.right_inv (hmem hx))⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have himg : ∀ S ⊆ Icc (0 : ℝ) 1, g '' S = c '' (q '' S) := fun S hS => by
    rw [image_image]
    exact image_congr fun x hx => (hq x (hS hx)).2.symm
  rcases hqc.strictMonoOn_of_injOn_Icc' zero_le_one hqi with hm | hm
  · refine ⟨q 0, q 1, hm h0 h1 one_pos, by linarith [(hq 0 h0).1.1, (hq 1 h1).1.2], ?_, ?_, ?_⟩
    · rw [himg _ Subset.rfl, hqc.image_Icc_of_monotoneOn zero_le_one hm.monotoneOn]
    · rw [himg _ Ioo_subset_Icc_self]
      congr 1
      refine subset_antisymm ?_ fun y hy => ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨hm h0 (Ioo_subset_Icc_self hx) hx.1, hm (Ioo_subset_Icc_self hx) h1 hx.2⟩
      · exact intermediate_value_Ioo zero_le_one hqc hy
    · rw [(hq 0 h0).2, (hq 1 h1).2]
  · refine ⟨q 1, q 0, hm h0 h1 one_pos, by linarith [(hq 1 h1).1.1, (hq 0 h0).1.2], ?_, ?_, ?_⟩
    · rw [himg _ Subset.rfl, hqc.image_Icc_of_antitoneOn zero_le_one hm.antitoneOn]
    · rw [himg _ Ioo_subset_Icc_self]
      congr 1
      refine subset_antisymm ?_ fun y hy => ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨hm (Ioo_subset_Icc_self hx) h1 hx.2, hm h0 (Ioo_subset_Icc_self hx) hx.1⟩
      · exact intermediate_value_Ioo' zero_le_one hqc hy
    · rw [(hq 0 h0).2, (hq 1 h1).2, Set.pair_comm]

namespace LevelDisc

variable {r : ℝ} (D : LevelDisc K r)

/-- The arc of the knot on the rim. -/
def beta : Set SphereThree := (fun z => D.thick (z, 0)) '' halfCircle

/-- The arc of the level on the rim. -/
def alpha : Set SphereThree := (fun x : ℝ => D.thick ((x : ℂ), 0)) '' Icc (-1) 1

theorem height_ends {x : SphereThree} (hx : x ∈ D.ends) : x.1 3 = r := by
  rcases hx with rfl | rfl
  · simpa using D.height_diameter (-1) (by simp)
  · simpa using D.height_diameter 1 (by simp)

/-- The arc of the knot on the rim is an interval of parameters shorter than a turn. -/
theorem exists_rim : ∃ a b, a < b ∧ b < a + 1 ∧ height K a = r ∧ height K b = r ∧
    D.beta = sphereCurve K '' Icc a b ∧ D.ends = {sphereCurve K a, sphereCurve K b} ∧
    D.beta \ D.ends = sphereCurve K '' Ioo a b ∧
    (D.IsHigh → ∀ t ∈ Ioo a b, r < height K t) ∧ (D.IsLow → ∀ t ∈ Ioo a b, height K t < r) := by
  set w : ℝ → ℂ := fun x => Complex.exp ((Real.pi * x : ℝ) * Complex.I)
  have hwr : ∀ x, (w x).re = Real.cos (Real.pi * x) := fun x => Complex.exp_ofReal_mul_I_re _
  have hwi : ∀ x, (w x).im = Real.sin (Real.pi * x) := fun x => Complex.exp_ofReal_mul_I_im _
  have hwmem : ∀ x ∈ Icc (0 : ℝ) 1, w x ∈ halfCircle := fun x hx => by
    refine ⟨Complex.norm_exp_ofReal_mul_I _, ?_⟩
    rw [hwi]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
      (mul_le_of_le_one_right Real.pi_pos.le hx.2)
  have hwinj : InjOn w (Icc 0 1) := fun x hx y hy h => by
    have := congrArg Complex.re h
    rw [hwr, hwr] at this
    exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos
      ⟨mul_nonneg Real.pi_pos.le hx.1, mul_le_of_le_one_right Real.pi_pos.le hx.2⟩
      ⟨mul_nonneg Real.pi_pos.le hy.1, mul_le_of_le_one_right Real.pi_pos.le hy.2⟩ this)
  have hw0 : w 0 = 1 := by simp [w]
  have hw1 : w 1 = -1 := by simp [w]
  have hwimg : w '' Icc 0 1 = halfCircle := by
    refine subset_antisymm (image_subset_iff.2 hwmem) fun z hz => ?_
    refine ⟨z.arg / Real.pi, ⟨div_nonneg (Complex.arg_nonneg_iff.2 hz.2) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (Complex.arg_le_pi z)⟩, ?_⟩
    simp only [w]
    rw [mul_div_cancel₀ _ Real.pi_ne_zero]
    simpa [hz.1] using Complex.norm_mul_exp_arg_mul_I z
  set g : ℝ → SphereThree := fun x => D.thick (w x, 0)
  have hgc : Continuous g := D.isOpenEmbedding.continuous.comp
    ((by fun_prop : Continuous w).prodMk continuous_const)
  have hgi : InjOn g (Icc 0 1) := fun x hx y hy h =>
    hwinj hx hy (congrArg Prod.fst (D.isOpenEmbedding.injective h))
  have hgK : MapsTo g (Icc 0 1) K.1.sphereImage := fun x hx =>
    (D.inter_knot.symm.subset ⟨w x, hwmem x hx, rfl⟩).2
  obtain ⟨a, b, hab, hb, hI, hO, hE⟩ := exists_curve_Icc_of_path hgc.continuousOn hgi hgK
  have hbeta : D.beta = g '' Icc 0 1 := by rw [beta, ← hwimg, image_image]
  have hends : D.ends = {g 0, g 1} := by
    simp [ends, g, hw0, hw1, Set.pair_comm]
  have hopen : D.beta \ D.ends = g '' Ioo 0 1 := by
    rw [hbeta, hends, ← image_pair g, ← Icc_sdiff_both,
      ← hgi.image_sdiff_subset (by simp [insert_subset_iff])]
  have hht : ∀ x ∈ D.ends, x.1 3 = r := fun x hx => D.height_ends hx
  have hmid : ∀ P : ℝ → Prop, (∀ z ∈ halfCircle, 0 < z.im → P ((D.thick (z, 0)).1 3)) →
      ∀ t ∈ Ioo a b, P (height K t) := fun P hP t ht => by
    obtain ⟨x, hx, hxe⟩ := hO.symm.subset (mem_image_of_mem _ ht)
    show P ((sphereCurve K t).1 3)
    rw [← hxe]
    refine hP _ (hwmem x (Ioo_subset_Icc_self hx)) ?_
    rw [hwi]
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
      (mul_lt_of_lt_one_right Real.pi_pos hx.2)
  rw [hE] at hends
  refine ⟨a, b, hab, hb, hht _ (hends ▸ Or.inl rfl), hht _ (hends ▸ Or.inr rfl),
    hbeta.trans hI, hends, hopen.trans hO, hmid (r < ·), hmid (· < r)⟩

end LevelDisc

end Canon.ThinPosition
