/-
The curves of Humphries on the standard surface of genus two.
-/
import Canon.Lemmas.Surface.GenusTwoPants
import Canon.Lemmas.Surface.CrossOnce

/-!
# The curves of Humphries on the standard surface of genus two

On `Surface.standard 2`, the surface `z² = Φ (x, y)`, the plane `y = 0` cuts out three circles,
over the intervals `[-1, -2/3]`, `[-1/3, 1/3]` and `[2/3, 1]`.  With the boundary circles of the
two holes they are Humphries' five curves.  This file shows that they are simple closed curves
with connected complement and that they cross as they should.

## Main definitions

* `Surface.GenusTwo.axisSection a b`: the part of the section `y = 0` with `a ≤ x ≤ b`.
* `Surface.GenusTwo.yflip`: the reflection in the plane `y = 0`.

## Main results

* `Surface.GenusTwo.isConnected_compl_of_subset_axis_or_holes`: a closed set that lies in the
  plane `y = 0` or on the boundary circles of the holes, and misses a point of that plane, does
  not separate.
* `Surface.GenusTwo.crossOnce_hole_axisSection`: a section crosses the left hole once.
-/

noncomputable section

open Topology Set

namespace Surface.GenusTwo

/-! ### Inequalities on the surface -/

/-- A point of the surface lies over the closed disc and outside the open holes. -/
theorem sheet_bounds (q : standard 2) :
    0 ≤ 1 - (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 - (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 ∧
    1 / 36 ≤ ((q : EuclideanSpace ℝ (Fin 3)) 0 + 1 / 2) ^ 2 +
      (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 ∧
    1 / 36 ≤ ((q : EuclideanSpace ℝ (Fin 3)) 0 - 1 / 2) ^ 2 +
      (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 := by
  by_cases hz : (q : EuclideanSpace ℝ (Fin 3)) 2 = 0
  · have hx := abs_nonneg ((q : EuclideanSpace ℝ (Fin 3)) 0)
    rcases seam_cases ((mem_iff _).1 q.2) hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases abs_cases ((q : EuclideanSpace ℝ (Fin 3)) 0) with ⟨ha, -⟩ | ⟨ha, -⟩ <;>
      simp only [ha] at h1 h2 hx <;>
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have hp : 0 < prof (proj q) := by
      rw [← sq_height]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hz).symm
    obtain ⟨h1, h2, h3⟩ := (prof_pos_iff _).1 hp
    simp only [proj] at h1 h2 h3
    exact ⟨by linarith, h2.le, h3.le⟩

/-- The profile is non-negative over the closed disc outside the open holes. -/
theorem prof_nonneg_of {x y : ℝ} (h1 : 0 ≤ 1 - x ^ 2 - y ^ 2)
    (h2 : 1 / 36 ≤ (x + 1 / 2) ^ 2 + y ^ 2) (h3 : 1 / 36 ≤ (x - 1 / 2) ^ 2 + y ^ 2) :
    0 ≤ prof ⟨x, y⟩ :=
  mul_nonneg h1 (mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3))

/-! ### The vertical paths -/

/-- A sign with which a number is the square root of its square. -/
theorem exists_sign_mul_sqrt (z : ℝ) : ∃ s : ℝ, s ^ 2 = 1 ∧ s * Real.sqrt (z ^ 2) = z := by
  rcases le_total 0 z with h | h
  · exact ⟨1, one_pow 2, by rw [Real.sqrt_sq h, one_mul]⟩
  · exact ⟨-1, by norm_num, by rw [Real.sqrt_sq_eq_abs, abs_of_nonpos h]; ring⟩

/-- From a point with `y ≥ 0` a continuous path on the surface keeps `x` and raises `y` up to the
outer seam. -/
theorem exists_vertical_path (q : standard 2) (hy : 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ F : ℝ → standard 2,
      ContinuousOn F (Icc ((q : EuclideanSpace ℝ (Fin 3)) 1)
        (Real.sqrt (1 - (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2))) ∧
      F ((q : EuclideanSpace ℝ (Fin 3)) 1) = q ∧
      (q : EuclideanSpace ℝ (Fin 3)) 1 ≤
        Real.sqrt (1 - (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2) ∧
      ∀ t ∈ Icc ((q : EuclideanSpace ℝ (Fin 3)) 1)
          (Real.sqrt (1 - (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2)),
        (F t : EuclideanSpace ℝ (Fin 3)) 0 = (q : EuclideanSpace ℝ (Fin 3)) 0 ∧
          (F t : EuclideanSpace ℝ (Fin 3)) 1 = t := by
  obtain ⟨h1, h2, h3⟩ := sheet_bounds q
  obtain ⟨s, hs, hsz⟩ := exists_sign_mul_sqrt ((q : EuclideanSpace ℝ (Fin 3)) 2)
  set x := (q : EuclideanSpace ℝ (Fin 3)) 0 with hx
  set y := (q : EuclideanSpace ℝ (Fin 3)) 1 with hy'
  have hyT : y ≤ Real.sqrt (1 - x ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hmem : ∀ t ∈ Icc y (Real.sqrt (1 - x ^ 2)), 0 ≤ prof (⟨x, t⟩ : ℂ) := by
    intro t ht
    have h4 : y ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hy ht.1 2
    have h5 : t ^ 2 ≤ 1 - x ^ 2 :=
      (pow_le_pow_left₀ (hy.trans ht.1) ht.2 2).trans
        (Real.sq_sqrt (by nlinarith [sq_nonneg y])).le
    exact prof_nonneg_of (by linarith) (by linarith) (by linarith)
  have hc : Continuous fun t : ℝ => (⟨x, t⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨fun t => toSurface (sheetPt s) ⟨x, t⟩, ?_, ?_, hyT, fun t ht => ?_⟩
  · exact (continuousOn_toSurface (E := {w | 0 ≤ prof w}) (continuous_sheetPt s).continuousOn
      fun _ hw => sheetPt_mem hs hw).comp hc.continuousOn hmem
  · refine Subtype.ext ?_
    rw [coe_toSurface (sheetPt_mem hs (hmem y ⟨le_rfl, hyT⟩))]
    refine vec3_ext rfl rfl ?_
    show s * Real.sqrt (prof (proj q)) = _
    rw [← sq_height, hsz]
  · rw [coe_toSurface (sheetPt_mem hs (hmem t ht))]
    exact ⟨rfl, rfl⟩

/-- The point of the outer seam with a given angle. -/
def seamPt (θ : ℝ) : standard 2 := outerLoop (Circle.exp θ)

/-- The point of the outer seam depends continuously on the angle. -/
theorem continuous_seamPt : Continuous seamPt :=
  outerLoop.continuous.comp Circle.exp.continuous

/-- The coordinates of a point of the outer seam. -/
theorem seamPt_apply (θ : ℝ) :
    (seamPt θ : EuclideanSpace ℝ (Fin 3)) 0 = Real.cos θ ∧
      (seamPt θ : EuclideanSpace ℝ (Fin 3)) 1 = Real.sin θ ∧
      (seamPt θ : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
  refine ⟨?_, ?_, rfl⟩
  · show (Circle.exp θ : ℂ).re = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  · show (Circle.exp θ : ℂ).im = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- A point over the unit circle is on the outer seam. -/
theorem height_eq_zero_of_sq_add_sq (q : standard 2)
    (h : (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 1) :
    (q : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
  have hm := (mem_iff _).1 q.2
  have h0 : 1 - (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 - (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 0 := by
    linarith
  rw [h0, zero_mul] at hm
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hm

/-! ### Sets that do not separate -/

/-- The part `y > 0` of the surface, without a set that meets it only on the boundary circles of
the holes, is preconnected. -/
theorem isPreconnected_upperHalf_diff {C : Set (standard 2)}
    (hC : ∀ p ∈ C, (p : EuclideanSpace ℝ (Fin 3)) 1 ≠ 0 →
      ((p : EuclideanSpace ℝ (Fin 3)) 0 + 1 / 2) ^ 2 +
          (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 1 / 36 ∨
        ((p : EuclideanSpace ℝ (Fin 3)) 0 - 1 / 2) ^ 2 +
          (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 1 / 36) :
    IsPreconnected {q : standard 2 | 0 < (q : EuclideanSpace ℝ (Fin 3)) 1 ∧ q ∉ C} := by
  have harc : seamPt '' Ioo 0 Real.pi ⊆
      {q : standard 2 | 0 < (q : EuclideanSpace ℝ (Fin 3)) 1 ∧ q ∉ C} := by
    rintro _ ⟨θ, hθ, rfl⟩
    obtain ⟨e0, e1, -⟩ := seamPt_apply θ
    have hpos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    refine ⟨by rw [e1]; exact hpos, fun hp => ?_⟩
    have hsc := Real.sin_sq_add_cos_sq θ
    have h := hC _ hp (by rw [e1]; exact hpos.ne')
    rw [e0, e1] at h
    rcases h with h | h <;> nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ]
  have hpi := Real.pi_pos
  refine isPreconnected_of_forall (seamPt (Real.pi / 2)) fun q hq => ?_
  obtain ⟨hy, hqC⟩ := hq
  obtain ⟨F, hF, hF0, hyT, hFc⟩ := exists_vertical_path q hy.le
  set x := (q : EuclideanSpace ℝ (Fin 3)) 0 with hx
  set y := (q : EuclideanSpace ℝ (Fin 3)) 1 with hy'
  set T := Real.sqrt (1 - x ^ 2) with hT
  have hpath : F '' Icc y T ⊆
      {q : standard 2 | 0 < (q : EuclideanSpace ℝ (Fin 3)) 1 ∧ q ∉ C} := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨e0, e1⟩ := hFc t ht
    refine ⟨by rw [e1]; linarith [ht.1], fun hp => ?_⟩
    have h := hC _ hp (by rw [e1]; linarith [ht.1])
    rw [e0, e1] at h
    obtain ⟨-, b1, b2⟩ := sheet_bounds q
    have hty : t = y := by
      refine le_antisymm ?_ ht.1
      rcases h with h | h <;> nlinarith [ht.1]
    subst hty
    exact hqC (hF0 ▸ hp)
  have hxx : x ^ 2 < 1 := by nlinarith [(sheet_bounds q).1]
  obtain ⟨hx1, hx2⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one x).1 hxx)
  have htop : F T ∈ seamPt '' Ioo 0 Real.pi := by
    refine ⟨Real.arccos x, ⟨Real.arccos_pos.2 hx2, Real.arccos_lt_pi.2 hx1⟩, ?_⟩
    obtain ⟨e0, e1, e2⟩ := seamPt_apply (Real.arccos x)
    obtain ⟨f0, f1⟩ := hFc T ⟨hyT, le_rfl⟩
    rw [Real.cos_arccos hx1.le hx2.le] at e0
    rw [Real.sin_arccos] at e1
    have f2 : (F T : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
      refine height_eq_zero_of_sq_add_sq _ ?_
      rw [f0, f1, hT, Real.sq_sqrt (by linarith)]
      ring
    exact Subtype.ext (vec3_ext (e0.trans f0.symm) (e1.trans f1.symm) (e2.trans f2.symm))
  refine ⟨seamPt '' Ioo 0 Real.pi ∪ F '' Icc y T, union_subset harc hpath,
    Or.inl ⟨_, ⟨by positivity, by linarith⟩, rfl⟩, Or.inr ⟨y, ⟨le_rfl, hyT⟩, hF0⟩,
    (isPreconnected_Ioo.image _ continuous_seamPt.continuousOn).union' ?_
      (isPreconnected_Icc.image _ hF)⟩
  exact ⟨F T, htop, T, ⟨hyT, le_rfl⟩, rfl⟩

/-- The mirror image of a point of the surface in the plane `y = 0` lies on the surface. -/
theorem yflip_mem (q : standard 2) :
    (!₂[(q : EuclideanSpace ℝ (Fin 3)) 0, -(q : EuclideanSpace ℝ (Fin 3)) 1,
      (q : EuclideanSpace ℝ (Fin 3)) 2] : EuclideanSpace ℝ (Fin 3)) ∈ standard 2 := by
  have hm := (mem_iff _).1 q.2
  rw [mem_iff]
  show (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = (1 - (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 -
    (-(q : EuclideanSpace ℝ (Fin 3)) 1) ^ 2) * ((((q : EuclideanSpace ℝ (Fin 3)) 0 + 1 / 2) ^ 2 +
      (-(q : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 - 1 / 36) *
      (((q : EuclideanSpace ℝ (Fin 3)) 0 - 1 / 2) ^ 2 + (-(q : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 -
        1 / 36))
  rw [neg_sq]
  exact hm

/-- The reflection `(x, y, z) ↦ (x, -y, z)` of the standard surface of genus two. -/
def yflip : standard 2 ≃ₜ standard 2 where
  toFun q := ⟨_, yflip_mem q⟩
  invFun q := ⟨_, yflip_mem q⟩
  left_inv q := Subtype.ext (vec3_ext rfl (neg_neg _) rfl)
  right_inv q := Subtype.ext (vec3_ext rfl (neg_neg _) rfl)
  continuous_toFun := (continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).subtype_mk _
  continuous_invFun := (continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).subtype_mk _

/-- A point of the plane `y = 0` is a limit of points of the surface with `y > 0`. -/
theorem mem_closure_upperHalf (q : standard 2) (hy : (q : EuclideanSpace ℝ (Fin 3)) 1 = 0) :
    q ∈ closure {p : standard 2 | 0 < (p : EuclideanSpace ℝ (Fin 3)) 1} := by
  have hb := (sheet_bounds q).1
  rw [hy] at hb
  rcases eq_or_lt_of_le hb with hb | hb
  · have hz : (q : EuclideanSpace ℝ (Fin 3)) 2 = 0 :=
      height_eq_zero_of_sq_add_sq q (by rw [hy]; linarith)
    have hq : ∃ θ ∈ Icc 0 Real.pi, seamPt θ = q := by
      have h1 : (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.1 h1 with h1 | h1
      · refine ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, Subtype.ext (vec3_ext ?_ ?_ ?_)⟩
        · rw [(seamPt_apply 0).1, Real.cos_zero, h1]
        · rw [(seamPt_apply 0).2.1, Real.sin_zero, hy]
        · rw [(seamPt_apply 0).2.2, hz]
      · refine ⟨Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, Subtype.ext (vec3_ext ?_ ?_ ?_)⟩
        · rw [(seamPt_apply _).1, Real.cos_pi, h1]
        · rw [(seamPt_apply _).2.1, Real.sin_pi, hy]
        · rw [(seamPt_apply _).2.2, hz]
    obtain ⟨θ, hθ, rfl⟩ := hq
    refine closure_mono ?_ (image_closure_subset_closure_image continuous_seamPt
      ⟨θ, by rwa [closure_Ioo Real.pi_pos.ne], rfl⟩)
    rintro _ ⟨t, ht, rfl⟩
    show 0 < (seamPt t : EuclideanSpace ℝ (Fin 3)) 1
    rw [(seamPt_apply t).2.1]
    exact Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  · obtain ⟨F, hF, hF0, -, hFc⟩ := exists_vertical_path q hy.ge
    rw [hy] at hF hF0 hFc
    set T := Real.sqrt (1 - (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2)
    have hT : 0 < T := Real.sqrt_pos.2 (by linarith)
    have hcl : closure (Ioc (0 : ℝ) T) = Icc 0 T := closure_Ioc hT.ne
    have h := (hcl.symm ▸ hF : ContinuousOn F (closure (Ioc (0 : ℝ) T))).image_closure
      ⟨0, hcl.symm ▸ left_mem_Icc.2 hT.le, hF0⟩
    refine closure_mono ?_ h
    rintro _ ⟨t, ht, rfl⟩
    show 0 < (F t : EuclideanSpace ℝ (Fin 3)) 1
    rw [(hFc t (Ioc_subset_Icc_self ht)).2]
    exact ht.1

/-- A closed set of the surface that lies in the plane `y = 0` or on the boundary circles of the
holes, and misses some point of that plane, has connected complement. -/
theorem isConnected_compl_of_subset_axis_or_holes {C : Set (standard 2)} (hcl : IsClosed C)
    (hC : ∀ p ∈ C, (p : EuclideanSpace ℝ (Fin 3)) 1 ≠ 0 →
      ((p : EuclideanSpace ℝ (Fin 3)) 0 + 1 / 2) ^ 2 +
          (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 1 / 36 ∨
        ((p : EuclideanSpace ℝ (Fin 3)) 0 - 1 / 2) ^ 2 +
          (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 1 / 36)
    {q₀ : standard 2} (h₀ : (q₀ : EuclideanSpace ℝ (Fin 3)) 1 = 0) (h₀C : q₀ ∉ C) :
    IsConnected Cᶜ := by
  refine ⟨⟨q₀, h₀C⟩, ?_⟩
  set U : Set (standard 2) :=
    {q | 0 < (q : EuclideanSpace ℝ (Fin 3)) 1 ∧ q ∉ C} with hU
  set V : Set (standard 2) :=
    {q | (q : EuclideanSpace ℝ (Fin 3)) 1 < 0 ∧ q ∉ C} with hV
  have pU : IsPreconnected U := isPreconnected_upperHalf_diff hC
  have pV : IsPreconnected V := by
    have h' : ∀ p ∈ yflip ⁻¹' C, (p : EuclideanSpace ℝ (Fin 3)) 1 ≠ 0 →
        ((p : EuclideanSpace ℝ (Fin 3)) 0 + 1 / 2) ^ 2 +
            (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 1 / 36 ∨
          ((p : EuclideanSpace ℝ (Fin 3)) 0 - 1 / 2) ^ 2 +
            (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 1 / 36 := by
      intro p hp hy
      have := hC _ hp (show -(p : EuclideanSpace ℝ (Fin 3)) 1 ≠ 0 by simpa using hy)
      change (((p : EuclideanSpace ℝ (Fin 3)) 0 + 1 / 2) ^ 2 +
          (-(p : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 = 1 / 36 ∨
        ((p : EuclideanSpace ℝ (Fin 3)) 0 - 1 / 2) ^ 2 +
          (-(p : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 = 1 / 36) at this
      rwa [neg_sq] at this
    convert (isPreconnected_upperHalf_diff h').image yflip yflip.continuous.continuousOn using 1
    ext q
    constructor
    · rintro ⟨hy, hq⟩
      refine ⟨yflip.symm q, ⟨?_, ?_⟩, yflip.apply_symm_apply q⟩
      · show 0 < -(q : EuclideanSpace ℝ (Fin 3)) 1
        linarith
      · rwa [mem_preimage, yflip.apply_symm_apply]
    · rintro ⟨p, ⟨hy, hp⟩, rfl⟩
      refine ⟨?_, hp⟩
      show -(p : EuclideanSpace ℝ (Fin 3)) 1 < 0
      linarith
  have key : ∀ q : standard 2, (q : EuclideanSpace ℝ (Fin 3)) 1 = 0 → q ∉ C → q ∈ closure U := by
    intro q hy hq
    have h := hcl.isOpen_compl.inter_closure ⟨hq, mem_closure_upperHalf q hy⟩
    exact closure_mono (fun p hp => (⟨hp.2, hp.1⟩ : p ∈ U)) h
  have key' : q₀ ∈ closure V := by
    have hy : (yflip q₀ : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
      show -(q₀ : EuclideanSpace ℝ (Fin 3)) 1 = 0
      rw [h₀, neg_zero]
    have heq : yflip q₀ = q₀ := Subtype.ext (vec3_ext rfl (hy.trans h₀.symm) rfl)
    have h := image_closure_subset_closure_image yflip.continuous
      ⟨q₀, mem_closure_upperHalf q₀ h₀, heq⟩
    refine closure_mono ?_ (hcl.isOpen_compl.inter_closure ⟨h₀C, h⟩)
    rintro p ⟨hp, r, hr, rfl⟩
    refine ⟨?_, hp⟩
    show -(r : EuclideanSpace ℝ (Fin 3)) 1 < 0
    have hr' : 0 < (r : EuclideanSpace ℝ (Fin 3)) 1 := hr
    linarith
  have hS : IsPreconnected ((U ∪ {q₀}) ∪ (V ∪ {q₀})) :=
    (pU.subset_closure subset_union_left
        (union_subset subset_closure (singleton_subset_iff.2 (key q₀ h₀ h₀C)))).union q₀
      (Or.inr rfl) (Or.inr rfl)
      (pV.subset_closure subset_union_left
        (union_subset subset_closure (singleton_subset_iff.2 key')))
  refine hS.subset_closure ?_ fun q hq => ?_
  · rintro q ((h | rfl) | (h | rfl))
    exacts [h.2, h₀C, h.2, h₀C]
  · rcases lt_trichotomy ((q : EuclideanSpace ℝ (Fin 3)) 1) 0 with h | h | h
    · exact subset_closure (Or.inr (Or.inl ⟨h, hq⟩))
    · exact closure_mono (fun p hp => Or.inl (Or.inl hp)) (key q h hq)
    · exact subset_closure (Or.inl (Or.inl ⟨h, hq⟩))

/-! ### The sections -/

/-- The part of the section `y = 0` of the surface with `a ≤ x ≤ b`. -/
def axisSection (a b : ℝ) : Set (standard 2) :=
  {q | (q : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧ a ≤ (q : EuclideanSpace ℝ (Fin 3)) 0 ∧
    (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ b}

/-- The sections are closed. -/
theorem isClosed_axisSection (a b : ℝ) : IsClosed (axisSection a b) := by
  have h0 : Continuous fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 0 := by fun_prop
  have h1 : Continuous fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 1 := by fun_prop
  exact (isClosed_eq h1 continuous_const).inter
    ((isClosed_le continuous_const h0).inter (isClosed_le h0 continuous_const))

/-- A section over an interval at whose ends the profile has simple zeros is a simple closed
curve. -/
theorem isSimpleClosedCurve_axisSection {m h : ℝ} (hh : 0 < h) {R : ℝ → ℝ} (hR : Continuous R)
    (hpos : ∀ x, m - h ≤ x → x ≤ m + h → 0 < R x)
    (heq : ∀ x, prof ⟨x, 0⟩ = (h ^ 2 - (x - m) ^ 2) * R x) :
    IsSimpleClosedCurve (axisSection (m - h) (m + h)) := by
  have hb : ∀ z : Circle, m - h ≤ m + h * (z : ℂ).re ∧ m + h * (z : ℂ).re ≤ m + h := fun z => by
    have := re_sq_add_im_sq z
    have h1 : (z : ℂ).re ≤ 1 := by nlinarith [sq_nonneg (z : ℂ).im]
    have h2 : -1 ≤ (z : ℂ).re := by nlinarith [sq_nonneg (z : ℂ).im]
    constructor <;> nlinarith
  have hmem : ∀ z : Circle, (!₂[m + h * (z : ℂ).re, 0,
      h * (z : ℂ).im * Real.sqrt (R (m + h * (z : ℂ).re))] : EuclideanSpace ℝ (Fin 3)) ∈
        standard 2 := by
    intro z
    rw [mem_iff]
    show (h * (z : ℂ).im * Real.sqrt (R (m + h * (z : ℂ).re))) ^ 2 =
      prof ⟨m + h * (z : ℂ).re, 0⟩
    rw [heq, mul_pow, Real.sq_sqrt (hpos _ (hb z).1 (hb z).2).le]
    have := re_sq_add_im_sq z
    linear_combination h ^ 2 * R (m + h * (z : ℂ).re) * this
  let γ : Circle → standard 2 := fun z => ⟨_, hmem z⟩
  have hγ : Continuous γ :=
    (continuous_vec3 (by fun_prop) continuous_const
      ((by fun_prop : Continuous fun z : Circle => h * (z : ℂ).im).mul
        (Real.continuous_sqrt.comp (hR.comp (by fun_prop))))).subtype_mk _
  have hinj : Function.Injective γ := by
    intro z w he
    have e0 : m + h * (z : ℂ).re = m + h * (w : ℂ).re :=
      congrArg (fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 0) he
    have e2 : h * (z : ℂ).im * Real.sqrt (R (m + h * (z : ℂ).re)) =
        h * (w : ℂ).im * Real.sqrt (R (m + h * (w : ℂ).re)) :=
      congrArg (fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 2) he
    rw [← e0] at e2
    have hs := (Real.sqrt_pos.2 (hpos _ (hb z).1 (hb z).2)).ne'
    exact Circle.ext (Complex.ext (mul_left_cancel₀ hh.ne' (add_left_cancel e0))
      (mul_left_cancel₀ hh.ne' (mul_right_cancel₀ hs e2)))
  refine ⟨γ, (hγ.isClosedEmbedding hinj).toIsEmbedding, ?_⟩
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨rfl, (hb z).1, (hb z).2⟩
  · rintro ⟨hy, ha, hb'⟩
    set x := (q : EuclideanSpace ℝ (Fin 3)) 0 with hx
    set z := (q : EuclideanSpace ℝ (Fin 3)) 2 with hz
    have hs := Real.sqrt_pos.2 (hpos x ha hb')
    have hm : z ^ 2 = (h ^ 2 - (x - m) ^ 2) * R x := by
      rw [hz, sq_height, ← heq]
      congr 1
      exact Complex.ext rfl hy
    have hunit : ((x - m) / h) ^ 2 + (z / (h * Real.sqrt (R x))) ^ 2 = 1 := by
      rw [div_pow, div_pow, hm, mul_pow, Real.sq_sqrt (hpos x ha hb').le]
      have := (hpos x ha hb').ne'
      field_simp
      ring
    have e0 : m + h * ((x - m) / h) = x := by field_simp; ring
    refine ⟨circleMk ((x - m) / h) (z / (h * Real.sqrt (R x))) hunit,
      Subtype.ext (vec3_ext e0 hy.symm ?_)⟩
    show h * (z / (h * Real.sqrt (R x))) * Real.sqrt (R (m + h * ((x - m) / h))) = z
    rw [e0]
    field_simp

/-- The boundary circle of a hole is where the height vanishes over the circle of radius `1/6`
about the centre of the hole. -/
theorem mem_range_holeLoop_iff (i : Fin 2) (q : standard 2) :
    q ∈ range (holeLoop 2 i) ↔ (q : EuclideanSpace ℝ (Fin 3)) 2 = 0 ∧
      ((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre 2 i) ^ 2 +
        (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 1 / 36 := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨rfl, ?_⟩
    rw [holeLoop_coord_zero, holeLoop_coord_one]
    have := re_sq_add_im_sq z
    nlinarith
  · rintro ⟨hz, h⟩
    refine ⟨circleMk (6 * ((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre 2 i))
      (6 * (q : EuclideanSpace ℝ (Fin 3)) 1) (by linear_combination 36 * h),
      Subtype.ext (vec3_ext ?_ ?_ hz.symm)⟩
    · rw [holeLoop_coord_zero]
      show holeCentre 2 i + 1 / 6 * (6 * _) = _
      ring
    · rw [holeLoop_coord_one]
      show 1 / 6 * (6 * _) = _
      ring

/-! ### The crossings with the left hole -/

/-- The square of half-side `1/12` about the origin of the plane. -/
def seamSquare : Set (ℝ × ℝ) := Ioo (-1 / 12) (1 / 12) ×ˢ Ioo (-1 / 12) (1 / 12)

/-- The factor of the profile besides the left hole. -/
def otherFactor (x y : ℝ) : ℝ := (1 - x ^ 2 - y ^ 2) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36)

/-- Near the left hole the two coordinates `y` and `z / √(otherFactor x y)` are a chart: an open
embedding of the square that takes `(u, v)` to a point with `y = u`, with height a positive
multiple of `v` and with `x` at the distance `√(1/36 + v² - u²)` from the centre on the side
`σ`. -/
theorem exists_seam_chart {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ∃ ι : seamSquare → standard 2, IsOpenEmbedding ι ∧ ∀ p : seamSquare,
      (ι p : EuclideanSpace ℝ (Fin 3)) 0 =
          -1 / 2 + σ * Real.sqrt (1 / 36 + (p : ℝ × ℝ).2 ^ 2 - (p : ℝ × ℝ).1 ^ 2) ∧
        (ι p : EuclideanSpace ℝ (Fin 3)) 1 = (p : ℝ × ℝ).1 ∧
        ∃ k : ℝ, 0 < k ∧ (ι p : EuclideanSpace ℝ (Fin 3)) 2 = (p : ℝ × ℝ).2 * k := by
  let r : ℝ × ℝ → ℝ := fun p => Real.sqrt (1 / 36 + p.2 ^ 2 - p.1 ^ 2)
  let X : ℝ × ℝ → ℝ := fun p => -1 / 2 + σ * r p
  have hXc : Continuous X := by fun_prop
  have hp : ∀ p ∈ seamSquare, 0 < r p ∧ r p ^ 2 = 1 / 36 + p.2 ^ 2 - p.1 ^ 2 ∧
      0 < otherFactor (X p) p.1 := by
    rintro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, hv1, hv2⟩
    have hu : u ^ 2 < 1 / 144 := by nlinarith
    have hv : v ^ 2 < 1 / 144 := by nlinarith
    have hin : 0 < 1 / 36 + v ^ 2 - u ^ 2 := by nlinarith [sq_nonneg v]
    have h2 : r (u, v) ^ 2 = 1 / 36 + v ^ 2 - u ^ 2 := Real.sq_sqrt hin.le
    have h0 : 0 < r (u, v) := Real.sqrt_pos.2 hin
    refine ⟨h0, h2, ?_⟩
    have h5 : r (u, v) < 1 / 5 := by nlinarith [sq_nonneg u]
    have h6 : (X (u, v) + 1 / 2) ^ 2 = r (u, v) ^ 2 := by
      show (-1 / 2 + σ * r (u, v) + 1 / 2) ^ 2 = _
      linear_combination r (u, v) ^ 2 * hσ
    obtain ⟨h7, h8⟩ := abs_le_of_sq_le_sq' h6.le h0.le
    exact mul_pos (by nlinarith) (by nlinarith)
  have hmem : ∀ p : seamSquare, (!₂[X p, (p : ℝ × ℝ).1,
      (p : ℝ × ℝ).2 * Real.sqrt (otherFactor (X p) (p : ℝ × ℝ).1)] :
        EuclideanSpace ℝ (Fin 3)) ∈ standard 2 := by
    intro p
    obtain ⟨-, h2, hG⟩ := hp p p.2
    rw [mem_iff]
    show ((p : ℝ × ℝ).2 * Real.sqrt (otherFactor (X p) (p : ℝ × ℝ).1)) ^ 2 =
      (1 - X p ^ 2 - (p : ℝ × ℝ).1 ^ 2) * (((X p + 1 / 2) ^ 2 + (p : ℝ × ℝ).1 ^ 2 - 1 / 36) *
        ((X p - 1 / 2) ^ 2 + (p : ℝ × ℝ).1 ^ 2 - 1 / 36))
    rw [mul_pow, Real.sq_sqrt hG.le]
    have h6 : (X p + 1 / 2) ^ 2 = r p ^ 2 := by
      show (-1 / 2 + σ * r p + 1 / 2) ^ 2 = _
      linear_combination r p ^ 2 * hσ
    rw [h6, h2, otherFactor]
    ring
  let W : Set (standard 2) := {q |
    (q : EuclideanSpace ℝ (Fin 3)) 1 ∈ Ioo (-1 / 12 : ℝ) (1 / 12) ∧
    0 < σ * ((q : EuclideanSpace ℝ (Fin 3)) 0 + 1 / 2) ∧
    0 < otherFactor ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1) ∧
    |(q : EuclideanSpace ℝ (Fin 3)) 2| < Real.sqrt (otherFactor
      ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1)) / 12}
  have hGc : Continuous fun q : standard 2 => otherFactor
      ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1) := by
    unfold otherFactor
    fun_prop
  have c1 : Continuous fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 1 := by fun_prop
  have c0 : Continuous fun q : standard 2 =>
      σ * ((q : EuclideanSpace ℝ (Fin 3)) 0 + 1 / 2) := by fun_prop
  have c2 : Continuous fun q : standard 2 => |(q : EuclideanSpace ℝ (Fin 3)) 2| := by fun_prop
  have hW : IsOpen W :=
    (isOpen_Ioo.preimage c1).inter ((isOpen_lt continuous_const c0).inter
      ((isOpen_lt continuous_const hGc).inter
        (isOpen_lt c2 ((Real.continuous_sqrt.comp hGc).div_const 12))))
  let f : seamSquare → standard 2 := fun p => ⟨_, hmem p⟩
  have hfW : ∀ p, f p ∈ W := by
    intro p
    obtain ⟨hr, -, hG⟩ := hp p p.2
    obtain ⟨hu, hv⟩ := p.2
    refine ⟨hu, ?_, hG, ?_⟩
    · show 0 < σ * (X p + 1 / 2)
      have : σ * (X p + 1 / 2) = r p := by
        show σ * (-1 / 2 + σ * r p + 1 / 2) = _
        linear_combination r p * hσ
      rw [this]
      exact hr
    · show |(p : ℝ × ℝ).2 * Real.sqrt (otherFactor (X p) (p : ℝ × ℝ).1)| <
        Real.sqrt (otherFactor (X p) (p : ℝ × ℝ).1) / 12
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : |(p : ℝ × ℝ).2| < 1 / 12 := abs_lt.2 ⟨by linarith [hv.1], hv.2⟩
      nlinarith [Real.sqrt_pos.2 hG]
  have hgQ : ∀ q : W, ((q.1 : EuclideanSpace ℝ (Fin 3)) 1,
      (q.1 : EuclideanSpace ℝ (Fin 3)) 2 / Real.sqrt (otherFactor
        ((q.1 : EuclideanSpace ℝ (Fin 3)) 0) ((q.1 : EuclideanSpace ℝ (Fin 3)) 1))) ∈
        seamSquare := by
    intro q
    obtain ⟨hy, -, hG, hz⟩ := q.2
    obtain ⟨hz1, hz2⟩ := abs_lt.1 hz
    refine ⟨hy, ?_, ?_⟩
    · rw [lt_div_iff₀ (Real.sqrt_pos.2 hG)]
      linarith
    · rw [div_lt_iff₀ (Real.sqrt_pos.2 hG)]
      linarith
  let e : seamSquare ≃ₜ W :=
    { toFun := fun p => ⟨f p, hfW p⟩
      invFun := fun q => ⟨_, hgQ q⟩
      left_inv := fun p => by
        refine Subtype.ext (Prod.ext rfl ?_)
        show (p : ℝ × ℝ).2 * Real.sqrt (otherFactor (X p) (p : ℝ × ℝ).1) /
          Real.sqrt (otherFactor (X p) (p : ℝ × ℝ).1) = (p : ℝ × ℝ).2
        rw [mul_div_assoc, div_self (Real.sqrt_pos.2 (hp p p.2).2.2).ne', mul_one]
      right_inv := fun q => by
        obtain ⟨-, hσx, hG, -⟩ := q.2
        set x := (q.1 : EuclideanSpace ℝ (Fin 3)) 0 with hx
        set y := (q.1 : EuclideanSpace ℝ (Fin 3)) 1 with hy
        set z := (q.1 : EuclideanSpace ℝ (Fin 3)) 2 with hz
        have hm : z ^ 2 = ((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) * otherFactor x y := by
          rw [hz, (mem_iff _).1 q.1.2, otherFactor]
          ring
        have hrad : 1 / 36 + (z / Real.sqrt (otherFactor x y)) ^ 2 - y ^ 2 =
            (σ * (x + 1 / 2)) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hG.le, hm, mul_div_assoc, div_self hG.ne', mul_one, mul_pow,
            hσ]
          ring
        have e0 : X (y, z / Real.sqrt (otherFactor x y)) = x := by
          show -1 / 2 + σ * Real.sqrt (1 / 36 + (z / Real.sqrt (otherFactor x y)) ^ 2 - y ^ 2) = x
          rw [hrad, Real.sqrt_sq hσx.le]
          linear_combination (x + 1 / 2) * hσ
        refine Subtype.ext (Subtype.ext (vec3_ext e0 rfl ?_))
        show z / Real.sqrt (otherFactor x y) *
          Real.sqrt (otherFactor (X (y, z / Real.sqrt (otherFactor x y))) y) = z
        rw [e0, div_mul_cancel₀ _ (Real.sqrt_pos.2 hG).ne']
      continuous_toFun := by
        refine ((continuous_vec3 (hXc.comp continuous_subtype_val) (by fun_prop)
          ((by fun_prop : Continuous fun p : seamSquare => (p : ℝ × ℝ).2).mul
            (Real.continuous_sqrt.comp ?_))).subtype_mk _).subtype_mk _
        unfold otherFactor
        fun_prop
      continuous_invFun := by
        refine Continuous.subtype_mk ((by fun_prop : Continuous fun q : W =>
          (q.1 : EuclideanSpace ℝ (Fin 3)) 1).prodMk (Continuous.div (by fun_prop)
            (Real.continuous_sqrt.comp (hGc.comp continuous_subtype_val)) ?_)) _
        exact fun q => (Real.sqrt_pos.2 q.2.2.2.1).ne' }
  exact ⟨Subtype.val ∘ e, hW.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, fun p =>
    ⟨rfl, rfl, _, Real.sqrt_pos.2 (hp p p.2).2.2, rfl⟩⟩

/-- A section that begins or ends on the left hole, on the side `σ`, and reaches at least `1/30`
beyond it, crosses the boundary circle of that hole once. -/
theorem crossOnce_hole_axisSection {σ a b : ℝ} (hσ : σ ^ 2 = 1)
    (hin : ∀ r : ℝ, 1 / 6 ≤ r → r ≤ 1 / 5 → a ≤ -1 / 2 + σ * r ∧ -1 / 2 + σ * r ≤ b)
    (hout : ¬ (a ≤ -1 / 2 - σ * (1 / 6) ∧ -1 / 2 - σ * (1 / 6) ≤ b)) :
    CrossOnce (range (holeLoop 2 0)) (axisSection a b) := by
  obtain ⟨ι, hι, hc⟩ := exists_seam_chart hσ
  have hsq : IsOpen seamSquare := isOpen_Ioo.prod isOpen_Ioo
  have hax : CrossOnce {p : ℝ × ℝ | p.2 = 0} {p : ℝ × ℝ | p.1 = 0} :=
    ⟨id, IsOpenEmbedding.id, by ext ⟨u, v⟩; simp [and_comm], rfl, rfl⟩
  have h0 : ((0, 0) : ℝ × ℝ) ∈ seamSquare := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num
  have hQ := (crossOnce_preimage_iff hsq.isOpenEmbedding_subtypeVal (a := {p : ℝ × ℝ | p.2 = 0})
    (b := {p : ℝ × ℝ | p.1 = 0}) (by
      rintro ⟨u, v⟩ ⟨hv, hu⟩
      exact ⟨⟨(0, 0), h0⟩, Prod.ext (Eq.symm hu) (Eq.symm hv)⟩)).2 hax
  have h1 : ι ⁻¹' range (holeLoop 2 0) = Subtype.val ⁻¹' {p : ℝ × ℝ | p.2 = 0} := by
    ext p
    obtain ⟨e0, e1, k, hk, e2⟩ := hc p
    rw [mem_preimage, mem_range_holeLoop_iff, e0, e1, e2, holeCentre_zero]
    constructor
    · rintro ⟨h, -⟩
      exact (mul_eq_zero.1 h).resolve_right hk.ne'
    · intro h
      have h' : (p : ℝ × ℝ).2 = 0 := h
      refine ⟨by rw [h', zero_mul], ?_⟩
      obtain ⟨⟨hu1, hu2⟩, -⟩ := p.2
      have hu : 0 ≤ 1 / 36 + (p : ℝ × ℝ).2 ^ 2 - (p : ℝ × ℝ).1 ^ 2 := by rw [h']; nlinarith
      have hs := Real.sq_sqrt hu
      rw [h'] at hs ⊢
      linear_combination (Real.sqrt (1 / 36 + (0 : ℝ) ^ 2 - (p : ℝ × ℝ).1 ^ 2)) ^ 2 * hσ + hs
  have h2 : ι ⁻¹' axisSection a b = Subtype.val ⁻¹' {p : ℝ × ℝ | p.1 = 0} := by
    ext p
    obtain ⟨e0, e1, -⟩ := hc p
    show (ι p : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧ _ ↔ (p : ℝ × ℝ).1 = 0
    rw [e0, e1]
    refine ⟨And.left, fun h => ⟨h, hin _ ?_ ?_⟩⟩
    · refine Real.le_sqrt_of_sq_le ?_
      rw [h]
      nlinarith
    · rw [Real.sqrt_le_iff]
      obtain ⟨-, hv1, hv2⟩ := p.2
      exact ⟨by norm_num, by rw [h]; nlinarith⟩
  rw [← h1, ← h2] at hQ
  refine (crossOnce_preimage_iff hι ?_).1 hQ
  rintro q ⟨hq, hy, ha, hb⟩
  obtain ⟨hz, hh⟩ := (mem_range_holeLoop_iff 0 q).1 hq
  rw [hy, holeCentre_zero] at hh
  have hh' : (σ * ((q : EuclideanSpace ℝ (Fin 3)) 0 + 1 / 2)) ^ 2 = (1 / 6) ^ 2 := by
    linear_combination ((q : EuclideanSpace ℝ (Fin 3)) 0 + 1 / 2) ^ 2 * hσ + hh
  have hx : (q : EuclideanSpace ℝ (Fin 3)) 0 = -1 / 2 + σ * (1 / 6) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hh' with h | h
    · linear_combination σ * h - ((q : EuclideanSpace ℝ (Fin 3)) 0 + 1 / 2) * hσ
    · exfalso
      have hx' : (q : EuclideanSpace ℝ (Fin 3)) 0 = -1 / 2 - σ * (1 / 6) := by
        linear_combination σ * h - ((q : EuclideanSpace ℝ (Fin 3)) 0 + 1 / 2) * hσ
      exact hout ⟨hx' ▸ ha, hx' ▸ hb⟩
  refine ⟨⟨(0, 0), h0⟩, Subtype.ext (vec3_ext ?_ ?_ ?_)⟩
  · rw [(hc _).1, hx, show (1 / 36 + (0 : ℝ) ^ 2 - (0 : ℝ) ^ 2) = (1 / 6) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · rw [(hc _).2.1, hy]
  · obtain ⟨k, -, e2⟩ := (hc ⟨(0, 0), h0⟩).2.2
    rw [e2, hz, zero_mul]

/-- The reflection in the plane `x = 0` reverses a section. -/
theorem reflect_image_axisSection (a b : ℝ) :
    reflect '' axisSection a b = axisSection (-b) (-a) := by
  ext q
  constructor
  · rintro ⟨p, ⟨hy, ha, hb⟩, rfl⟩
    exact ⟨hy, neg_le_neg hb, neg_le_neg ha⟩
  · rintro ⟨hy, ha, hb⟩
    exact ⟨reflect.symm q, ⟨hy, le_neg.1 hb, neg_le.1 ha⟩, reflect.apply_symm_apply q⟩

/-- Sections over disjoint intervals are disjoint. -/
theorem disjoint_axisSection {a b c d : ℝ} (h : b < c) :
    Disjoint (axisSection a b) (axisSection c d) := by
  rw [Set.disjoint_left]
  rintro q ⟨-, -, hb⟩ ⟨-, hc, -⟩
  linarith

/-- A section whose interval misses the ends of the diameter of a hole is disjoint from the
boundary circle of that hole. -/
theorem disjoint_holeLoop_axisSection (i : Fin 2) {a b : ℝ}
    (h : b < holeCentre 2 i - 1 / 6 ∨ holeCentre 2 i + 1 / 6 < a) :
    Disjoint (range (holeLoop 2 i)) (axisSection a b) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨-, ha, hb⟩
  rw [holeLoop_coord_zero] at ha hb
  have := re_sq_add_im_sq z
  have hz1 : (z : ℂ).re ≤ 1 := by nlinarith [sq_nonneg (z : ℂ).im]
  have hz2 : -1 ≤ (z : ℂ).re := by nlinarith [sq_nonneg (z : ℂ).im]
  rcases h with h | h <;> linarith

end Surface.GenusTwo
