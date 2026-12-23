/-
The squeeze of a drawing in the cube, for the locality of skein categories in Cooke, Excision of
skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.StackLaws
import Canon.Lemmas.RibbonGraph.Surface.DiagramMargin
import Canon.Lemmas.RibbonGraph.Surface.SquareMotion

/-!
# Squeezed drawings

The squeeze of the cube towards a point `x₀`, by the fraction `sf` on the middle box of margin
`δ`, is the homothety of centre `x₀` and ratio `1 - sf` there, and moves the heights near the
faces along vertical segments. A drawing whose margins are wider than `δ` is thus carried by it,
inside the homothetic image of the cube, to the homothetic drawing.

## Main definitions

* `RibbonGraphB.homothetyMap`: the homothety.

## Main statements

* `RibbonGraphB.mem_map_mainSqueeze_iff`: the squeezed drawing inside the small cube.
-/

open CategoryTheory Set Filter TopologicalSpace
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The homothety of space of centre `x₀` and ratio `1 - sf`. -/
def homothetyMap (x₀ : ℝ × ℝ × ℝ) (sf : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  x₀ + (1 - sf) • (x - x₀)

/-- The homothety is smooth. -/
theorem contDiff_homothetyMap (x₀ : ℝ × ℝ × ℝ) (sf : ℝ) : ContDiff ℝ ∞ (homothetyMap x₀ sf) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul (1 - sf))

/-- The differential of the homothety. -/
theorem fderiv_homothetyMap (x₀ : ℝ × ℝ × ℝ) (sf : ℝ) (x v : ℝ × ℝ × ℝ) :
    fderiv ℝ (homothetyMap x₀ sf) x v = (1 - sf) • v := by
  have h : HasFDerivAt (homothetyMap x₀ sf)
      ((1 - sf) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) x :=
    (((hasFDerivAt_id x).sub_const x₀).const_smul (1 - sf)).const_add x₀
  rw [h.fderiv]
  rfl

variable {δ sf : ℝ} {x₀ : ℝ × ℝ × ℝ} (hδ : 0 < δ) (hsf : sf ∈ Ico (0 : ℝ) 1)
  (hx₀ : x₀ ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ))
include hδ hsf hx₀

omit hδ hsf hx₀ in
/-- At the end of the time the squeeze is the squeeze by the whole fraction. -/
theorem mainSqueeze_one : mainSqueeze δ x₀ sf 1 =
    boxSqueeze (δ / 2) (δ, δ, δ) (1 - δ, 1 - δ, 1 - δ) x₀ sf := by
  have h : moveTime 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  rw [mainSqueeze, h, turnTime_one, Real.smoothTransition.one_of_one_le (by norm_num), mul_one]

/-- On the middle box the squeeze is the homothety. -/
theorem mainSqueeze_one_eq {x : ℝ × ℝ × ℝ}
    (hx : x ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ)) :
    mainSqueeze δ x₀ sf 1 x = homothetyMap x₀ sf x := by
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := hx₀
  obtain ⟨⟨c1, c2, c3⟩, d1, d2, d3⟩ := hx
  rw [mainSqueeze_one, boxSqueeze_eq (half_pos hδ) (a := (δ, δ, δ)) (b := (1 - δ, 1 - δ, 1 - δ))
    ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ hsf ⟨c1, d1⟩ ⟨c2, d2⟩ ⟨c3, d3⟩]
  rfl

/-- Over the middle square the squeeze is the homothety in the first two coordinates, and the
squeeze of the line in the height, as long as the squeezed height stays in the middle. -/
theorem mainSqueeze_one_eq_line {x : ℝ × ℝ × ℝ} (h1 : x.1 ∈ Icc δ (1 - δ))
    (h2 : x.2.1 ∈ Icc δ (1 - δ))
    (h3 : squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf x.2.2 ∈ Icc δ (1 - δ)) :
    mainSqueeze δ x₀ sf 1 x = ((homothetyMap x₀ sf x).1, (homothetyMap x₀ sf x).2.1,
      squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf x.2.2) := by
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := hx₀
  rw [mainSqueeze_one, boxSqueeze_eq_of_height_mem (half_pos hδ) (a := (δ, δ, δ))
    (b := (1 - δ, 1 - δ, 1 - δ)) ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ hsf h1 h2 h3]
  simp [homothetyMap]

/-- The differential of the squeeze over the middle square, where the squeezed height is in the
middle. -/
theorem fderiv_mainSqueeze_one {x : ℝ × ℝ × ℝ} (h1 : x.1 ∈ Ioo δ (1 - δ))
    (h2 : x.2.1 ∈ Ioo δ (1 - δ))
    (h3 : squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf x.2.2 ∈ Ioo δ (1 - δ)) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (mainSqueeze δ x₀ sf 1) x v = ((1 - sf) * v.1, (1 - sf) * v.2.1,
      deriv (squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf) x.2.2 * v.2.2) := by
  set φ := squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf with hφ
  have hφd : Differentiable ℝ φ :=
    ((contDiff_squeezeLine (δ / 2) δ (1 - δ) x₀.2.2).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hev : mainSqueeze δ x₀ sf 1 =ᶠ[𝓝 x]
      fun y => (x₀.1 + (1 - sf) * (y.1 - x₀.1), x₀.2.1 + (1 - sf) * (y.2.1 - x₀.2.1), φ y.2.2) := by
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds h1,
      (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).mem_nhds h2,
      (isOpen_Ioo.preimage (hφd.continuous.comp (continuous_snd.comp continuous_snd))).mem_nhds h3]
      with y e1 e2 e3
    rw [mainSqueeze_one_eq_line hδ hsf hx₀ (Ioo_subset_Icc_self e1) (Ioo_subset_Icc_self e2)
      (Ioo_subset_Icc_self e3)]
    simp [homothetyMap, hφ]
  have hd := ((((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := x)).sub_const x₀.1).const_mul
      (1 - sf)).const_add x₀.1).prodMk
    ((((((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x.2)).comp x hasFDerivAt_snd).sub_const
      x₀.2.1).const_mul (1 - sf)).const_add x₀.2.1).prodMk
    (((hφd x.2.2).hasFDerivAt.comp x ((hasFDerivAt_snd (p := x.2)).comp x hasFDerivAt_snd))))
  rw [(hev.hasFDerivAt_iff.2 hd).fderiv]
  simp [mul_comm]

omit hsf hx₀ in
/-- The squeeze of the line on the middle segment has the ratio of the homothety as slope. -/
theorem deriv_squeezeLine_middle {t : ℝ} (ht : t ∈ Ioo δ (1 - δ)) :
    deriv (squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf) t = 1 - sf := by
  have hev : squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf =ᶠ[𝓝 t]
      fun u => x₀.2.2 + (1 - sf) * (u - x₀.2.2) :=
    (isOpen_Ioo.eventually_mem ht).mono fun u hu =>
      squeezeLine_eq (half_pos hδ) hu.1.le hu.2.le
  rw [hev.deriv_eq]
  simp

/-- A height is squeezed into the height of a point of the small cube only by a height of a point
of the closed cube, and the two heights then agree in the middle or are both near one face. -/
theorem height_of_squeezeLine_eq {t s : ℝ} (hδ4 : δ < 1 / 4) (hs : s ∈ Icc (0 : ℝ) 1)
    (h : squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf t = x₀.2.2 + (1 - sf) * (s - x₀.2.2)) :
    t ∈ Icc (0 : ℝ) 1 ∧ ((t = s ∧ t ∈ Ioo δ (1 - δ)) ∨
      ∃ top, |t - level top| ≤ 2 * δ ∧ |s - level top| ≤ 2 * δ) := by
  obtain ⟨⟨-, -, a3⟩, -, -, b3⟩ := hx₀
  simp only at a3 b3
  have hm := strictMono_squeezeLine (half_pos hδ) (a := δ) (b := 1 - δ) (c := x₀.2.2) (w := sf)
    a3 b3 hsf.1 hsf.2
  have h0 : squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf 0 = 0 :=
    squeezeLine_eq_self (half_pos hδ) (Or.inl (by linarith))
  have h1 : squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf 1 = 1 :=
    squeezeLine_eq_self (half_pos hδ) (Or.inr (by linarith))
  have hpos : 0 < 1 - sf := sub_pos.2 hsf.2
  have hc0 : 0 ≤ sf * x₀.2.2 := mul_nonneg hsf.1 (hδ.le.trans a3)
  have hc1 : 0 ≤ sf * (1 - x₀.2.2) := mul_nonneg hsf.1 (by linarith)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨hm.le_iff_le.1 (by rw [h0, h]; nlinarith [mul_nonneg hpos.le hs.1]),
      hm.le_iff_le.1 (by rw [h1, h]; nlinarith [mul_nonneg hpos.le (sub_nonneg.2 hs.2)])⟩
  refine ⟨ht, ?_⟩
  have hline : ∀ u, u ∈ Icc δ (1 - δ) → squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf u =
      x₀.2.2 + (1 - sf) * (u - x₀.2.2) := fun u hu => squeezeLine_eq (half_pos hδ) hu.1 hu.2
  rcases lt_trichotomy t (2 * δ) with hlo | hlo | hlo
  · refine Or.inr ⟨false, ?_, ?_⟩
    · simpa [level, abs_of_nonneg ht.1] using hlo.le
    · have := hm hlo
      rw [h, hline (2 * δ) ⟨by linarith, by linarith⟩] at this
      simp only [level, Bool.false_eq_true, if_false, sub_zero, abs_of_nonneg hs.1]
      nlinarith
  · have hts : t = s := by
      rw [hline t ⟨by linarith, by linarith⟩] at h
      exact mul_left_cancel₀ hpos.ne' (by linarith : (1 - sf) * t = (1 - sf) * s)
    exact Or.inl ⟨hts, by linarith, by linarith⟩
  · rcases le_or_gt t (1 - 2 * δ) with hhi | hhi
    · have hts : t = s := by
        rw [hline t ⟨by linarith, by linarith⟩] at h
        exact mul_left_cancel₀ hpos.ne' (by linarith : (1 - sf) * t = (1 - sf) * s)
      exact Or.inl ⟨hts, by linarith, by linarith⟩
    · refine Or.inr ⟨true, ?_, ?_⟩
      · simp only [level, if_true]
        rw [abs_of_nonpos (by linarith [ht.2])]
        linarith
      · have := hm hhi
        rw [h, hline (1 - 2 * δ) ⟨by linarith, by linarith⟩] at this
        simp only [level, if_true]
        rw [abs_of_nonpos (by linarith [hs.2])]
        nlinarith

/-- Every height of a point of the small cube is a squeezed height. -/
theorem exists_squeezeLine_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf t = x₀.2.2 + (1 - sf) * (s - x₀.2.2) := by
  obtain ⟨⟨-, -, a3⟩, -, -, b3⟩ := hx₀
  simp only at a3 b3
  have hc : Continuous fun t => squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf t :=
    ((contDiff_squeezeLine (δ / 2) δ (1 - δ) x₀.2.2).comp
      (contDiff_const.prodMk contDiff_id)).continuous
  refine intermediate_value_Icc zero_le_one hc.continuousOn ⟨?_, ?_⟩
  · rw [squeezeLine_eq_self (half_pos hδ) (Or.inl (by linarith))]
    nlinarith [mul_nonneg hsf.1 (hδ.le.trans a3), mul_nonneg (sub_pos.2 hsf.2).le hs.1]
  · rw [squeezeLine_eq_self (half_pos hδ) (Or.inr (by linarith))]
    nlinarith [mul_nonneg hsf.1 (by linarith : (0 : ℝ) ≤ 1 - x₀.2.2),
      mul_nonneg (sub_pos.2 hsf.2).le (sub_nonneg.2 hs.2)]

variable {C : Type u} [Category.{v} C] {T : Figure C} {A B : Boundary C}

omit [Category.{v} C] in
/-- A point of a figure with margins is moved by the squeeze as the point at the corresponding
height is moved by the homothety. -/
theorem mainSqueeze_map_point {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} {s : ℝ}
    (h1 : z.1.1 ∈ Ioo δ (1 - δ)) (h2 : z.1.2.1 ∈ Ioo δ (1 - δ))
    (hL : x₀.2.2 + (1 - sf) * (s - x₀.2.2) ∈ Ioo δ (1 - δ))
    (h : squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf z.1.2.2 = x₀.2.2 + (1 - sf) * (s - x₀.2.2)) :
    let g := mainSqueeze δ x₀ sf 1
    let d := relevel s (deriv (squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf) z.1.2.2 / (1 - sf)) z
    ((g z.1, fderiv ℝ g z.1 z.2.1, fderiv ℝ g z.1 z.2.2.1, z.2.2.2) :
        (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) =
      (homothetyMap x₀ sf d.1, fderiv ℝ (homothetyMap x₀ sf) d.1 d.2.1,
        fderiv ℝ (homothetyMap x₀ sf) d.1 d.2.2.1, d.2.2.2) := by
  intro g d
  have hne : (1 - sf) ≠ 0 := (sub_pos.2 hsf.2).ne'
  simp only [g, d, fderiv_mainSqueeze_one hδ hsf hx₀ h1 h2 (h ▸ hL), fderiv_homothetyMap,
    mainSqueeze_one_eq_line hδ hsf hx₀ (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self h2)
      (h ▸ Ioo_subset_Icc_self hL), h]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
  · ext <;> simp [homothetyMap, relevel]
  · simp only [relevel, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, true_and]
    field_simp
  · simp only [relevel, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, true_and]
    field_simp

variable (hmar : ∀ top, ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
    |z.1.2.2 - level top| ≤ 2 * δ → z.1.2.2 ∈ Icc (0 : ℝ) 1 →
      (z ∈ T.1 ↔ z ∈ (if top then B else A).column))
  (hin : ∀ z ∈ T.1, z.1.1 ∈ Ioo δ (1 - δ) ∧ z.1.2.1 ∈ Ioo δ (1 - δ) ∧
    z.1.2.2 ∈ Icc (0 : ℝ) 1)
  (hδ4 : δ < 1 / 4) (hL0 : δ < sf * x₀.2.2) (hL1 : δ < sf * (1 - x₀.2.2))
include hmar hin hδ4 hL0 hL1

/-- **The squeezed drawing inside the small cube.** The points of the squeezed figure in the
homothetic image of the cube come from inside the open cube and are the points of the homothetic
figure, and all of these occur. -/
theorem mem_map_mainSqueeze_iff (y : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    (∃ z ∈ T.1, z.1 ∈ openCube ∧
        mainSqueeze δ x₀ sf 1 z.1 ∈ homothetyMap x₀ sf '' Icc 0 1 ∧
        (mainSqueeze δ x₀ sf 1 z.1, fderiv ℝ (mainSqueeze δ x₀ sf 1) z.1 z.2.1,
          fderiv ℝ (mainSqueeze δ x₀ sf 1) z.1 z.2.2.1, z.2.2.2) = y) ↔
      y ∈ (T.map (homothetyMap x₀ sf)).1 := by
  have hpos : 0 < 1 - sf := sub_pos.2 hsf.2
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := id hx₀
  simp only at a3 b3
  set φ := squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf with hφ
  have hd : ∀ t, 0 < deriv φ t := fun t =>
    deriv_squeezeLine_pos (half_pos hδ) a3 b3 hsf.1 hsf.2
  have hL : ∀ s ∈ Icc (0 : ℝ) 1, x₀.2.2 + (1 - sf) * (s - x₀.2.2) ∈ Ioo δ (1 - δ) := fun s hs =>
    ⟨by nlinarith [mul_nonneg hpos.le hs.1],
      by nlinarith [mul_nonneg hpos.le (sub_nonneg.2 hs.2)]⟩
  -- moving along the column keeps the points of the figure
  have hmove : ∀ (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) (t s : ℝ),
      z.1.2.2 = t → t ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 → φ t = x₀.2.2 + (1 - sf) * (s - x₀.2.2) →
      (relevel s (deriv φ t / (1 - sf)) z ∈ T.1 ↔ z ∈ T.1) := fun z t s hz ht hs h => by
    rcases (height_of_squeezeLine_eq hδ hsf hx₀ hδ4 hs h).2 with ⟨hts, hmid⟩ | ⟨top, e1, e2⟩
    · rw [relevel_eq_self z (hts.symm.trans hz.symm)]
      rw [hφ, deriv_squeezeLine_middle hδ hmid, div_self hpos.ne']
    · rw [hmar top z (hz ▸ e1) (hz ▸ ht), hmar top (relevel s _ z) e2 hs,
        Boundary.relevel_mem_column _ (div_pos (hd t) hpos)]
  constructor
  · rintro ⟨z, hz, -, ⟨x', hx', hzx⟩, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hin z hz
    set s := x'.2.2 with hs'
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨hx'.1.2.2, hx'.2.2.2⟩
    have h : φ z.1.2.2 = x₀.2.2 + (1 - sf) * (s - x₀.2.2) := by
      have e : (mainSqueeze δ x₀ sf 1 z.1).2.2 = φ z.1.2.2 := by
        rw [mainSqueeze_one, boxSqueeze_height, plateau_eq_one (half_pos hδ) h1.1.le h1.2.le,
          plateau_eq_one (half_pos hδ) h2.1.le h2.2.le, mul_one, mul_one]
      rw [← e, ← hzx]
      simp [homothetyMap, hs']
    rw [mainSqueeze_map_point hδ hsf hx₀ h1 h2 (hL s hs) h]
    exact ⟨_, (hmove z _ s rfl h3 hs h).2 hz, rfl⟩
  · rintro ⟨d, hd', rfl⟩
    obtain ⟨h1, h2, h3⟩ := hin d hd'
    obtain ⟨t, ht, h⟩ := exists_squeezeLine_eq hδ hsf hx₀ h3
    set z := relevel t ((1 - sf) / deriv φ t) d with hz
    have hzd : relevel d.1.2.2 (deriv φ t / (1 - sf)) z = d := by
      rw [hz, relevel_relevel, relevel_eq_self d rfl]
      field_simp [(hd t).ne', hpos.ne']
    have hzT : z ∈ T.1 := (hmove z t d.1.2.2 rfl ht h3 h).1 (hzd.symm ▸ hd')
    have e := mainSqueeze_map_point hδ hsf hx₀ (z := z) (s := d.1.2.2) h1 h2 (hL _ h3) h
    rw [show deriv (squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf) z.1.2.2 = deriv φ t from rfl, hzd] at e
    have hne : ∀ top, t ≠ level top := fun top htop => by
      have hl := hL _ h3
      rw [← h] at hl
      have hid : squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf (level top) = level top :=
        squeezeLine_eq_self (half_pos hδ) (by
          cases top
          · exact Or.inl (by simp [level]; linarith)
          · exact Or.inr (by simp [level]; linarith))
      rw [htop, hid] at hl
      cases top <;> simp [level] at hl <;> linarith
    refine ⟨z, hzT, ⟨⟨⟨hδ.trans h1.1, lt_trans h1.2 (by linarith)⟩, hδ.trans h2.1,
        lt_trans h2.2 (by linarith)⟩,
      lt_of_le_of_ne ht.1 fun h0 => hne false (h0.symm.trans (by simp [level])),
      lt_of_le_of_ne ht.2 fun h0 => hne true (h0.trans (by simp [level]))⟩, ⟨d.1, ?_, ?_⟩, e⟩
    · exact ⟨⟨(hδ.trans h1.1).le, (hδ.trans h2.1).le, h3.1⟩, by simp; linarith [h1.2],
        by simp; linarith [h2.2], h3.2⟩
    · exact (congrArg Prod.fst e).symm

end RibbonGraphB

end
