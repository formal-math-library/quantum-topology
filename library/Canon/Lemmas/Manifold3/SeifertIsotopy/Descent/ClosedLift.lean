/-
A circle of the level off the bottom circle that lifts to a closed curve.
-/
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Jordan.SchoenfliesTheorem
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.NullBigon
import Canon.Lemmas.Surface.LoopHomotopic
import Canon.Lemmas.Surface.SimpleLoopDegree

/-!
# Closed lifts

Let a simple circle `E` of the level off the bottom circle lift to a closed curve of the plane of
a frame. The lift is a Jordan curve apart from its translates, so its cell holds each class of
the plane at most once. Without a spot inside, `E` is null homotopic in the level. With spots of
both classes inside, the chart image of the inside with the bottom circle is one side of `E`.
With one spot inside, `E` is homotopic to the bottom circle run at most once.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.eq_zero_of_mem_cell`
* `Manifold3.SeifertIsotopy.LevelFrame.exists_loopHomotopic_const_of_no_spot`
* `Manifold3.SeifertIsotopy.LevelFrame.exists_loopHomotopic_bank`
* `Manifold3.SeifertIsotopy.LevelFrame.not_isPreconnected_of_two_spots`
-/

open Set Function Filter Topology Metric

noncomputable section

namespace Manifold3.SeifertIsotopy

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (Φ : LevelFrame L A A' D D' α β) {c : ℝ → ℂ}

/-- A simple closed lift is a Jordan curve, parametrised by the circle. -/
private theorem exists_param (hc : Continuous c) (hper : Periodic c 1)
    (hsimple : ∀ s t (m n : ℤ), c t = c s + (m + n * Complex.I) → ∃ j : ℤ, t = s + j) :
    ∃ γ : C(Circle, ℂ), Injective γ ∧ range γ = range c ∧
      ∀ t, γ (Circle.exp (2 * Real.pi * t)) = c t := by
  have hq : IsQuotientMap (Circle.exp : ℝ → Circle) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
      Circle.exp.continuous Circle.exp_surjective
  let f : C(ℝ, ℂ) := ⟨fun a => c (a / (2 * Real.pi)), hc.comp (by fun_prop)⟩
  have hfac : FactorsThrough f Circle.exp := fun a b h => by
    obtain ⟨j, rfl⟩ := Circle.exp_eq_exp.1 h
    show c _ = c _
    rw [show (b + j * (2 * Real.pi)) / (2 * Real.pi) = b / (2 * Real.pi) + j * 1 by field_simp]
    exact hper.int_mul j _
  have hγ : ∀ t, hq.lift f hfac (Circle.exp (2 * Real.pi * t)) = c t := fun t =>
    (DFunLike.congr_fun (hq.lift_comp f hfac) _).trans (congrArg c (by field_simp))
  have hexp : ∀ z : Circle, ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = z := fun z => by
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    exact ⟨a / (2 * Real.pi), congrArg Circle.exp (by field_simp)⟩
  refine ⟨hq.lift f hfac, fun z w h => ?_, ?_, hγ⟩
  · obtain ⟨s, rfl⟩ := hexp z
    obtain ⟨t, rfl⟩ := hexp w
    rw [hγ, hγ] at h
    obtain ⟨j, rfl⟩ := hsimple s t 0 0 (by simp [h])
    refine (Circle.exp_eq_exp.2 ⟨j, ?_⟩).symm
    ring
  · refine Subset.antisymm ?_ (range_subset_iff.2 fun t => ⟨_, hγ t⟩)
    rintro _ ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := hexp z
    exact ⟨t, (hγ t).symm⟩

/-- A simple closed lift is a Jordan curve. -/
theorem isJordanCurve_range (hc : Continuous c) (hper : Periodic c 1)
    (hsimple : ∀ s t (m n : ℤ), c t = c s + (m + n * Complex.I) → ∃ j : ℤ, t = s + j) :
    Jordan.IsJordanCurve (range c) := by
  obtain ⟨γ, hγi, hγr, -⟩ := exists_param hc hper hsimple
  exact ⟨γ, γ.continuous, hγi, hγr⟩

/-- The cell of a simple closed lift holds each class once. -/
theorem eq_zero_of_mem_cell (hc : Continuous c) (hper : Periodic c 1)
    (hsimple : ∀ s t (m n : ℤ), c t = c s + (m + n * Complex.I) → ∃ j : ℤ, t = s + j) {z w : ℂ}
    (hz : z ∈ Jordan.cell (range c)) (hw : w ∈ Jordan.cell (range c))
    (h : latticeClass z = latticeClass w) : z = w := by
  obtain ⟨m, n, rfl⟩ := latticeClass_eq_iff.1 h
  by_contra hne
  have hv : ((m : ℂ) + n * Complex.I) ≠ 0 := fun e => hne (by rw [e, add_zero])
  refine ((isJordanCurve_range hc hper hsimple).disjoint_cell_translate hv ?_).le_bot
    ⟨hw, z, hz, rfl⟩
  rw [disjoint_left]
  rintro _ ⟨t, rfl⟩ ⟨_, ⟨s, rfl⟩, e⟩
  obtain ⟨j, rfl⟩ := hsimple s t m n e.symm
  have hj := hper.int_mul j s
  rw [mul_one] at hj
  rw [hj] at e
  exact hv (by simpa using e)

/-- The disc of a simple closed lift, with a given point of the inside at the centre. -/
private theorem exists_disc_map (hc : Continuous c) (hper : Periodic c 1)
    (hsimple : ∀ s t (m n : ℤ), c t = c s + (m + n * Complex.I) → ∃ j : ℤ, t = s + j) :
    ∃ H : ℂ → ℂ, ContinuousOn H (closedBall 0 1) ∧ InjOn H (closedBall 0 1) ∧
      H '' closedBall 0 1 = Jordan.cell (range c) ∧
      ∀ t : ℝ, H (Circle.exp (2 * Real.pi * t)) = c t := by
  obtain ⟨γ, hγi, hγr, hγ⟩ := exists_param hc hper hsimple
  obtain ⟨H, hHc, hHi, hHimg, hHγ⟩ := Jordan.schoenflies (γ := fun ζ : Circle => (ζ : ℂ))
    continuous_subtype_val Circle.coe_injective γ.continuous hγi
  have hball : Jordan.cell (range fun ζ : Circle => (ζ : ℂ)) = closedBall 0 1 := by
    rw [Jordan.range_coe_circle, Jordan.cell, Jordan.inside_sphere one_pos, ball_union_sphere]
  rw [hball] at hHc hHi hHimg
  exact ⟨H, hHc, hHi, hHimg.trans (by rw [hγr]), fun t => (hHγ _).trans (hγ t)⟩

/-- Points of the level read off the spots form a continuous curve. -/
private theorem continuous_of_chart {Y : Type*} [TopologicalSpace Y] {f : Y → ℂ} {γ : Y → L}
    (hf : Continuous f) (hfs : ∀ y, f y ∉ spots) (h : ∀ y, (γ y : M) = Φ.chart (f y)) :
    Continuous γ :=
  IsInducing.subtypeVal.continuous_iff.2 ((continuous_iff_continuousAt.2 fun y =>
    (Φ.continuousAt_chart (hfs y)).comp hf.continuousAt).congr fun y => (h y).symm)

/-- **Without a spot inside** the circle is null homotopic in the level. -/
theorem exists_loopHomotopic_const_of_no_spot (hc : Continuous c) (hper : Periodic c 1)
    (hoff : ∀ t, c t ∉ spots)
    (hsimple : ∀ s t (m n : ℤ), c t = c s + (m + n * Complex.I) → ∃ j : ℤ, t = s + j)
    (hno : ∀ z ∈ Jordan.inside (range c), z ∉ spots) {γ : ℝ → L}
    (hγ : ∀ t, (γ t : M) = Φ.chart (c t)) :
    ∃ x, Surface.LoopHomotopic γ fun _ => x := by
  obtain ⟨H, hHc, -, hHimg, hH⟩ := exists_disc_map hc hper hsimple
  have hcell : ∀ z ∈ Jordan.cell (range c), z ∉ spots := by
    rintro z (hz | ⟨t, rfl⟩)
    exacts [hno z hz, hoff t]
  let cl : ℝ → ℝ := fun x => max 0 (min 1 x)
  let q : ℝ × ℝ → ℂ := fun x => ((1 - cl x.1 : ℝ) : ℂ) * Circle.exp (2 * Real.pi * x.2)
  have hq : ∀ x, q x ∈ closedBall (0 : ℂ) 1 := fun x => by
    have h1 : 0 ≤ cl x.1 := le_max_left _ _
    have h2 : cl x.1 ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [mem_closedBall_zero_iff]
    simp only [q, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hqs : ∀ x, H (q x) ∉ spots := fun x => hcell _ (hHimg.le (mem_image_of_mem H (hq x)))
  let K : ℝ × ℝ → L := fun x => ⟨Φ.chart (H (q x)), (Φ.chart_mem (hqs x)).1⟩
  have hKc : Continuous K := Φ.continuous_of_chart
    (hHc.comp_continuous (by fun_prop) hq) hqs fun x => rfl
  refine ⟨K (1, 0), K, hKc, fun t => Subtype.ext ?_, fun t => Subtype.ext ?_,
    fun u t => Subtype.ext ?_⟩
  · simp [K, q, cl, hγ, hH, -Circle.coe_exp]
  · simp [K, q, cl]
  · simp only [K, q]
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- **With one spot inside** the circle is homotopic to the bottom circle run at most once. -/
theorem exists_loopHomotopic_bank (hc : Continuous c) (hper : Periodic c 1)
    (hoff : ∀ t, c t ∉ spots)
    (hsimple : ∀ s t (m n : ℤ), c t = c s + (m + n * Complex.I) → ∃ j : ℤ, t = s + j) {p : ℂ}
    (hp : p ∈ spots) (hpin : p ∈ Jordan.inside (range c))
    (honly : ∀ z ∈ Jordan.inside (range c), z ∈ spots → z = p) {γ : ℝ → L}
    (hγ : ∀ t, (γ t : M) = Φ.chart (c t)) :
    ∃ (d : ℤ) (δ : ℝ → L), d.natAbs ≤ 1 ∧
      (∀ t, (δ t : M) = Φ.bank p (Circle.exp (2 * Real.pi * (d * t)))) ∧
      Surface.LoopHomotopic γ δ := by
  classical
  obtain ⟨H₀, hH₀c, hH₀i, hH₀img, hH₀⟩ := exists_disc_map hc hper hsimple
  -- the spot at the centre
  obtain ⟨z₀, hz₀, hz₀p⟩ := hH₀img.ge (Or.inl hpin : p ∈ Jordan.cell (range c))
  have hz₀1 : ‖z₀‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz₀) fun h1 => ?_
    obtain ⟨t, ht⟩ : ∃ t : ℝ, (Circle.exp (2 * Real.pi * t) : ℂ) = z₀ := by
      obtain ⟨a, ha⟩ := Circle.exp_surjective ⟨z₀, mem_sphere_zero_iff_norm.2 h1⟩
      refine ⟨a / (2 * Real.pi), ?_⟩
      rw [show 2 * Real.pi * (a / (2 * Real.pi)) = a by field_simp, ha]
    rw [← ht, hH₀] at hz₀p
    exact hoff t (hz₀p ▸ hp)
  obtain ⟨T, hTfix, hT⟩ := Jordan.exists_homeomorph_center hz₀1
  have hTball : ∀ z ∈ closedBall (0 : ℂ) 1, T.symm z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    by_contra h
    rw [mem_closedBall_zero_iff, not_le] at h
    have := hTfix _ h.le
    rw [T.apply_symm_apply] at this
    rw [← this] at h
    exact h.not_ge (mem_closedBall_zero_iff.1 hz)
  set H : ℂ → ℂ := H₀ ∘ T.symm
  have hHc : ContinuousOn H (closedBall 0 1) :=
    hH₀c.comp T.symm.continuous.continuousOn hTball
  have hHi : InjOn H (closedBall 0 1) := fun z hz w hw e =>
    T.symm.injective (hH₀i (hTball z hz) (hTball w hw) e)
  have hH : ∀ t : ℝ, H (Circle.exp (2 * Real.pi * t)) = c t := fun t => by
    rw [show H _ = H₀ (T.symm _) from rfl, T.symm_apply_eq.2 (hTfix _ (Circle.norm_coe _).ge).symm,
      hH₀]
  have hH0 : H 0 = p := by
    show H₀ (T.symm 0) = p
    rw [T.symm_apply_eq.2 hT.symm, hz₀p]
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → H z ∉ spots := fun z hz h0 hs => by
    rcases hH₀img.le (mem_image_of_mem H₀ (hTball z hz)) with hi | ⟨t, ht⟩
    · exact h0 (hHi hz (mem_closedBall_self zero_le_one) ((honly _ hi hs).trans hH0.symm))
    · exact hoff t (ht.symm ▸ hs)
  -- a small circle about the centre
  obtain ⟨ε, hε, hεH⟩ := Metric.continuousWithinAt_iff.1
    (hHc 0 (mem_closedBall_self zero_le_one)) (1 / 8) (by norm_num)
  set r := min (ε / 2) 1
  have hr : 0 < r := lt_min (half_pos hε) one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hcirc : ∀ (ρ : ℝ) (ζ : Circle), 0 < ρ → ρ ≤ 1 →
      ((ρ : ℂ) * ζ) ∈ closedBall (0 : ℂ) 1 ∧ (ρ : ℂ) * ζ ≠ 0 := fun ρ ζ h0 h1 =>
    ⟨by rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h0.le]; exact h1,
      mul_ne_zero (Complex.ofReal_ne_zero.2 h0.ne') ζ.coe_ne_zero⟩
  let g : C(Circle, ℂ) := ⟨fun ζ => H (r * ζ),
    hHc.comp_continuous (by fun_prop) fun ζ => (hcirc r ζ hr hr1).1⟩
  have hgp : ∀ ζ, g ζ ≠ p := fun ζ e => (hcirc r ζ hr hr1).2
    (hHi (hcirc r ζ hr hr1).1 (mem_closedBall_self zero_le_one) (e.trans hH0.symm))
  have hgsmall : ∀ ζ, ‖g ζ - p‖ < 1 / 8 := fun ζ => by
    have := hεH (hcirc r ζ hr hr1).1 (by
      rw [dist_zero_right, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      linarith [min_le_left (ε / 2) 1])
    rwa [hH0, dist_eq_norm] at this
  have hgi : Injective g := fun ζ ξ e => Circle.ext (mul_left_cancel₀
    (Complex.ofReal_ne_zero.2 hr.ne') (hHi (hcirc r ζ hr hr1).1 (hcirc r ξ hr hr1).1 e))
  set f := Surface.Disc.directionFrom p g hgp
  obtain ⟨F, hF⟩ := Circle.exists_lift f
  let cl : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hcl : ∀ x, cl x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hexp : ∀ t : ℝ, Circle.exp (2 * Real.pi * (t + 1)) = Circle.exp (2 * Real.pi * t) :=
    fun t => by rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  -- in towards the spot
  let ρ : ℝ → ℝ := fun x => 1 + cl x * (r - 1)
  have hρ : ∀ x, 0 < ρ x ∧ ρ x ≤ 1 := fun x => by
    obtain ⟨h1, h2⟩ := hcl x
    constructor <;> simp only [ρ] <;> nlinarith
  let q : ℝ × ℝ → ℂ := fun x => (ρ x.1 : ℂ) * Circle.exp (2 * Real.pi * x.2)
  have hq : ∀ x, q x ∈ closedBall (0 : ℂ) 1 ∧ q x ≠ 0 := fun x =>
    hcirc _ _ (hρ x.1).1 (hρ x.1).2
  let γ₁ : ℝ → L := fun t => ⟨Φ.chart (g (Circle.exp (2 * Real.pi * t))),
    (Φ.chart_mem (hmem _ (hcirc r _ hr hr1).1 (hcirc r _ hr hr1).2)).1⟩
  have h₁ : Surface.LoopHomotopic γ γ₁ := by
    refine ⟨fun x => ⟨Φ.chart (H (q x)), (Φ.chart_mem (hmem _ (hq x).1 (hq x).2)).1⟩,
      Φ.continuous_of_chart (hHc.comp_continuous (by fun_prop) fun x => (hq x).1)
        (fun x => hmem _ (hq x).1 (hq x).2) fun x => rfl,
      fun t => Subtype.ext ?_, fun t => Subtype.ext ?_, fun u t => Subtype.ext ?_⟩
    · simp [q, ρ, cl, hγ, hH, -Circle.coe_exp]
    · simp [q, ρ, cl, γ₁, g]
    · simp only [q, hexp]
  -- out to the bank
  let s : ℝ × ℝ → ℝ := fun x =>
    (1 + (1 - cl x.1) * ‖g (Circle.exp (2 * Real.pi * x.2)) - p‖)⁻¹
  have hs : ∀ x, 0 < s x ∧ s x ≤ 1 ∧ (8 / 9 : ℝ) < s x := fun x => by
    obtain ⟨h1, h2⟩ := hcl x.1
    have h3 := hgsmall (Circle.exp (2 * Real.pi * x.2))
    have h4 := norm_nonneg (g (Circle.exp (2 * Real.pi * x.2)) - p)
    have h5 : 0 ≤ (1 - cl x.1) * ‖g (Circle.exp (2 * Real.pi * x.2)) - p‖ :=
      mul_nonneg (by linarith) h4
    refine ⟨inv_pos.2 (by linarith), inv_le_one_of_one_le₀ (by linarith), ?_⟩
    rw [lt_inv_comm₀ (by norm_num) (by linarith)]
    have : (1 - cl x.1) * ‖g (Circle.exp (2 * Real.pi * x.2)) - p‖ ≤
        1 * ‖g (Circle.exp (2 * Real.pi * x.2)) - p‖ :=
      mul_le_mul_of_nonneg_right (by linarith) h4
    norm_num
    linarith
  let w : ℝ × ℝ → ℂ := fun x => (s x : ℂ) * f (Circle.exp (2 * Real.pi * x.2))
  have hw : ∀ x, w x ∈ bankBand ∧ ‖w x‖ = s x := fun x => by
    have h : ‖w x‖ = s x := by
      simp only [w, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
      exact Real.norm_of_nonneg (hs x).1.le
    exact ⟨show ‖w x‖ ∈ Ioo (4 / 5 : ℝ) (6 / 5) by
      rw [h]; constructor <;> linarith [(hs x).2.1, (hs x).2.2], h⟩
  have hwc : Continuous w := by
    have hsc : Continuous s := (Continuous.inv₀ (by fun_prop) fun x => by
      have := (hs x).1
      exact (inv_pos.1 this).ne')
    exact (Complex.continuous_ofReal.comp hsc).mul
      (continuous_subtype_val.comp (f.continuous.comp (by fun_prop)))
  let K : ℝ × ℝ → L := fun x => ⟨Φ.bankMap p (w x), (Φ.bankMap_mem hp (hw x).1).1⟩
  let γ₂ : ℝ → L := fun t => ⟨Φ.bank p (f (Circle.exp (2 * Real.pi * t))),
    ((Φ.range_bank p hp).le (mem_range_self _)).2⟩
  have h₂ : Surface.LoopHomotopic γ₁ γ₂ := by
    refine ⟨K, IsInducing.subtypeVal.continuous_iff.2
      ((Φ.continuousOn_bankMap hp).comp_continuous hwc fun x => (hw x).1),
      fun t => Subtype.ext ?_, fun t => Subtype.ext ?_, fun u t => Subtype.ext ?_⟩
    · set ζ := Circle.exp (2 * Real.pi * t)
      have hne : ‖g ζ - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hgp ζ))
      have hlt : ‖w (0, t)‖ < 1 := by
        rw [(hw _).2]
        simp only [s, cl, min_eq_right zero_le_one, max_self, sub_zero, one_mul]
        exact inv_lt_one_of_one_lt₀
          (lt_add_of_pos_right 1 (norm_pos_iff.2 (sub_ne_zero.2 (hgp ζ))))
      show Φ.bankMap p (w (0, t)) = Φ.chart (g ζ)
      rw [Φ.bankMap_inside hlt, (hw _).2]
      congr 1
      have hs0 : s (0, t) = (1 + ‖g ζ - p‖)⁻¹ := by simp [s, cl, ζ]
      have hd : (s (0, t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs _).1.ne'
      rw [show w (0, t) / (s (0, t) : ℂ) = (f ζ : ℂ) from mul_div_cancel_left₀ _ hd,
        Surface.Disc.coe_directionFrom, hs0, inv_inv, add_sub_cancel_left]
      field_simp [Complex.ofReal_ne_zero.2 hne]
      ring
    · simp [K, w, s, cl, γ₂, ← Φ.bankMap_circle]
    · simp only [K, w, s, hexp]
  -- straightening the direction
  set d := Circle.degree f
  let δ : ℝ → L := fun t => ⟨Φ.bank p (Circle.exp (2 * Real.pi * (d * t))),
    ((Φ.range_bank p hp).le (mem_range_self _)).2⟩
  let θ : ℝ × ℝ → ℝ := fun x =>
    (1 - cl x.1) * F (2 * Real.pi * x.2) + cl x.1 * (2 * Real.pi * (d * x.2))
  have h₃ : Surface.LoopHomotopic γ₂ δ := by
    refine ⟨fun x => ⟨Φ.bank p (Circle.exp (θ x)),
      ((Φ.range_bank p hp).le (mem_range_self _)).2⟩,
      IsInducing.subtypeVal.continuous_iff.2 ((Φ.bank p).continuous.comp (by fun_prop)),
      fun t => Subtype.ext ?_, fun t => Subtype.ext ?_, fun u t => Subtype.ext ?_⟩
    · simp [θ, cl, γ₂, hF]
    · simp [θ, cl, δ]
    · show Φ.bank p _ = Φ.bank p _
      congr 1
      refine Circle.exp_eq_exp.2 ⟨d, ?_⟩
      simp only [θ]
      rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
        Circle.lift_add_two_pi F.continuous hF]
      ring
  exact ⟨d, δ, Surface.SimpleLoop.natAbs_degree_directionFrom_le_one g hgi p hgp, fun t => rfl,
    (h₁.trans h₂).trans h₃⟩

/-- The chart image of an open set off the spots is open in the level. -/
private theorem isOpen_image_chart {O : Set ℂ} (hO : IsOpen O) (hOs : ∀ z ∈ O, z ∉ spots) :
    IsOpen (Subtype.val ⁻¹' (Φ.chart '' O) : Set L) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨z, hz, hzx⟩
  rw [preimage_coe_mem_nhds_subtype, ← hzx, ← Φ.map_nhds z (hOs z hz)]
  exact image_mem_map (hO.mem_nhds hz)

/-- **With spots of both classes inside** the circle separates the level. -/
theorem not_isPreconnected_of_two_spots (hS : Port.HasPlaneCharts L) (hc : Continuous c)
    (hper : Periodic c 1) (hoff : ∀ t, c t ∉ spots)
    (hsimple : ∀ s t (m n : ℤ), c t = c s + (m + n * Complex.I) → ∃ j : ℤ, t = s + j) {E : Set M}
    (hrange : range (Φ.chart ∘ c) = E ∩ L) {p q : ℂ} (hp : p ∈ spots) (hq : q ∈ spots)
    (hpin : p ∈ Jordan.inside (range c)) (hqin : q ∈ Jordan.inside (range c))
    (hpq : latticeClass q ≠ latticeClass p) : ¬IsPreconnected (L \ E) := by
  intro hconn
  set J := range c
  have hJ : Jordan.IsJordanCurve J := isJordanCurve_range hc hper hsimple
  set T : Set ℂ := latticeClass ⁻¹' (latticeClass '' Jordan.cell J)
  have hT : IsClosed T :=
    (hJ.isCompact_cell.image continuous_latticeClass).isClosed.preimage continuous_latticeClass
  have hq' : latticeClass q = latticeClass (p + (1 / 2 : ℝ)) :=
    (latticeClass_spot_cases hp hq).resolve_left hpq
  have hTspot : ∀ z ∈ Tᶜ, z ∉ spots := fun z hz hs => hz <| by
    rcases latticeClass_spot_cases hp hs with h | h
    · exact ⟨p, Or.inl hpin, h.symm⟩
    · exact ⟨q, Or.inl hqin, hq'.trans h.symm⟩
  set U : Set L := Subtype.val ⁻¹' (Φ.chart '' (Jordan.inside J \ spots)) ∪ Subtype.val ⁻¹' D
  set V : Set L := Subtype.val ⁻¹' (Φ.chart '' Tᶜ)
  have hUo : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro x (hx | hx)
    · exact mem_of_superset
        ((Φ.isOpen_image_chart (hJ.isOpen_inside.sdiff isClosed_spots) fun z hz => hz.2).mem_nhds
          hx)
        subset_union_left
    obtain ⟨u, hu⟩ := (Φ.range_bank p hp).ge ⟨hx, x.2⟩
    obtain ⟨e, het, hesymm, -⟩ := Φ.exists_bankChart hS hp
    obtain ⟨m, n, hmn⟩ := latticeClass_eq_iff.1 hq'.symm
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 hJ.isOpen_inside p hpin
    obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.1 hJ.isOpen_inside q hqin
    set W : Set ℂ := bankBand ∩ {w | |‖w‖ - 1| < min (1 / 4) (min ε₁ ε₂ / 2)}
    have hW : IsOpen W := isOpen_bankBand.inter (isOpen_lt (by fun_prop) continuous_const)
    have hmin : 0 < min (1 / 4 : ℝ) (min ε₁ ε₂ / 2) :=
      lt_min (by norm_num) (half_pos (lt_min hε₁ hε₂))
    have huW : (u : ℂ) ∈ W := by
      refine ⟨show ‖(u : ℂ)‖ ∈ Ioo (4 / 5 : ℝ) (6 / 5) by
        rw [Circle.norm_coe]; constructor <;> norm_num, ?_⟩
      simpa [Circle.norm_coe] using hmin
    have hxe : e.symm u = x :=
      Subtype.ext ((hesymm _ huW.1).trans ((Φ.bankMap_circle p u).trans hu))
    refine mem_of_superset ((e.isOpen_image_symm_of_subset_target hW
      (het ▸ inter_subset_left)).mem_nhds ⟨u, huW, hxe⟩) ?_
    rintro _ ⟨w, ⟨hwb, hwε⟩, rfl⟩
    have hwε' : |‖w‖ - 1| < 1 / 4 ∧ 2 * |‖w‖ - 1| < ε₁ ∧ 2 * |‖w‖ - 1| < ε₂ := by
      have h0 : |‖w‖ - 1| < min (1 / 4) (min ε₁ ε₂ / 2) := hwε
      have h1 := lt_min_iff.1 h0
      exact ⟨h1.1, by linarith [h1.2, min_le_left ε₁ ε₂], by linarith [h1.2, min_le_right ε₁ ε₂]⟩
    have hw0 : w ≠ 0 := fun e0 => by norm_num [bankBand, e0] at hwb
    have hdir : ‖w / (‖w‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw0)]
    rcases lt_trichotomy ‖w‖ 1 with h1 | h1 | h1
    · refine Or.inl ⟨p + ((‖w‖⁻¹ - 1 : ℝ) : ℂ) * (w / (‖w‖ : ℂ)),
        ⟨hb₁ ?_, notMem_inside hp hwb h1⟩, ((hesymm w hwb).trans (Φ.bankMap_inside h1)).symm⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hdir, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      have h2 : (4 / 5 : ℝ) < ‖w‖ := hwb.1
      have h3 : ‖w‖⁻¹ - 1 = (1 - ‖w‖) / ‖w‖ := by field_simp
      rw [h3, abs_div, abs_norm, abs_sub_comm, div_lt_iff₀ (by linarith)]
      nlinarith [hwε'.2.1, abs_nonneg (‖w‖ - 1)]
    · exact Or.inr (show (e.symm w : M) ∈ D by
        rw [hesymm w hwb]; exact (Φ.bankMap_mem hp hwb).2.2 h1)
    · set y := p + (1 / 2 : ℝ) + ((‖w‖ - 1 : ℝ) : ℂ) * -(starRingEnd ℂ) (w / (‖w‖ : ℂ))
      have hy : y ∉ spots := notMem_outside hp hwb h1
      have hy' : y + (m + n * Complex.I) ∉ spots := fun h => hy (mem_spots_of_class h
        (latticeClass_eq_iff.2 ⟨-m, -n, by push_cast; ring⟩))
      refine Or.inl ⟨y + (m + n * Complex.I), ⟨hb₂ ?_, hy'⟩, ?_⟩
      · rw [mem_ball, dist_eq_norm, hmn]
        rw [show y + (m + n * Complex.I) - (p + (1 / 2 : ℝ) + (m + n * Complex.I)) =
          ((‖w‖ - 1 : ℝ) : ℂ) * -(starRingEnd ℂ) (w / (‖w‖ : ℂ)) by simp only [y]; ring, norm_mul,
          norm_neg, Complex.norm_conj, hdir, mul_one, Complex.norm_real, Real.norm_eq_abs]
        linarith [hwε'.2.2, abs_nonneg (‖w‖ - 1)]
      · rw [hesymm w hwb, Φ.bankMap_outside h1]
        exact ((Φ.chart_eq_iff y hy _ hy').2 ⟨m, n, rfl⟩).symm
  have hVo : IsOpen V := Φ.isOpen_image_chart hT.isOpen_compl hTspot
  have hdisj : ∀ x, x ∈ U → x ∈ V → False := by
    rintro x (⟨z, hz, hzx⟩ | hxD) ⟨y, hy, hyx⟩
    · exact hy ⟨z, Or.inl hz.1, Φ.class_eq_of_chart hz.2 (hTspot y hy) (hzx.trans hyx.symm)⟩
    · exact (Φ.chart_mem (hTspot y hy)).2 (hyx ▸ hxD)
  have hEoff : ∀ x : L, (x : M) ∈ E → ∃ t, Φ.chart (c t) = x := fun x hx =>
    hrange.ge ⟨hx, x.2⟩
  have hcover : (Subtype.val ⁻¹' E : Set L)ᶜ ⊆ U ∪ V := by
    intro x hx
    by_cases hxD : (x : M) ∈ D
    · exact Or.inl (Or.inr hxD)
    obtain ⟨z, hz, hzx⟩ := Φ.image_chart.ge ⟨x.2, hxD⟩
    by_cases hzT : z ∈ T
    · obtain ⟨i, hi, hiz⟩ := hzT
      have his : i ∉ spots := fun h => hz (mem_spots_of_class h hiz)
      rcases hi with hi | ⟨t, rfl⟩
      · exact Or.inl (Or.inl ⟨i, ⟨hi, his⟩, (Φ.chart_eq_of_class his hz hiz).trans hzx⟩)
      · refine absurd ?_ hx
        show (x : M) ∈ E
        rw [← hzx, ← Φ.chart_eq_of_class his hz hiz]
        exact (hrange.le ⟨t, rfl⟩).1
    · exact Or.inr ⟨z, hzT, hzx⟩
  -- a point outside the translated cells
  obtain ⟨a, ha⟩ : Tᶜ.Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty, compl_empty_iff, eq_univ_iff_forall] at hcon
    set K := latticeClass '' (Jordan.cell J \ ball (c 0) (1 / 4))
    have hK : IsClosed K :=
      ((hJ.isCompact_cell.diff isOpen_ball).image continuous_latticeClass).isClosed
    have hc0 : latticeClass (c 0) ∉ K := by
      rintro ⟨i, hi, hic⟩
      refine hi.2 ?_
      rw [eq_zero_of_mem_cell hc hper hsimple hi.1 (Or.inr (mem_range_self 0)) hic]
      exact mem_ball_self (by norm_num)
    have hnb : Jordan.cell J ∈ 𝓝 (c 0) := by
      filter_upwards [continuous_latticeClass.continuousAt.preimage_mem_nhds
        (hK.isOpen_compl.mem_nhds hc0), ball_mem_nhds (c 0) (by norm_num : (0 : ℝ) < 1 / 4)]
        with z hz hzb
      obtain ⟨i, hi, hiz⟩ := hcon z
      have hib : i ∈ ball (c 0) (1 / 4) := by_contra fun h => hz ⟨i, ⟨hi, h⟩, hiz⟩
      obtain ⟨m, n, rfl⟩ := latticeClass_eq_iff.1 hiz
      have h0 : ‖(m : ℂ) + n * Complex.I‖ < 1 := by
        have h3 := dist_triangle (i + (m + n * Complex.I)) (c 0) i
        rw [dist_eq_norm, add_sub_cancel_left, dist_comm (c 0) i] at h3
        linarith [mem_ball.1 hzb, mem_ball.1 hib]
      have h1 := (Complex.abs_re_le_norm _).trans_lt h0
      have h2 := (Complex.abs_im_le_norm _).trans_lt h0
      simp at h1 h2
      obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
      simpa using hi
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1
      (show c 0 ∈ closure (Jordan.outside J) by
        rw [hJ.closure_outside]; exact Or.inr (mem_range_self 0)) _ hnb
    exact (Jordan.disjoint_cell_outside J).le_bot ⟨hy, hy'⟩
  obtain ⟨u, hu⟩ : ∃ u : L, (u : M) ∈ D :=
    ⟨⟨Φ.bank p 1, ((Φ.range_bank p hp).le (mem_range_self 1)).2⟩,
      ((Φ.range_bank p hp).le (mem_range_self 1)).1⟩
  have hpre : IsPreconnected ((Subtype.val ⁻¹' E : Set L)ᶜ) := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rwa [← preimage_compl, Subtype.image_preimage_coe, ← Set.sdiff_eq]
  obtain ⟨x, -, hxU, hxV⟩ := hpre U V hUo hVo hcover
    ⟨u, fun h => by
      obtain ⟨t, ht⟩ := hEoff u h
      exact (Φ.chart_mem (hoff t)).2 (ht ▸ hu), Or.inr hu⟩
    ⟨⟨Φ.chart a, (Φ.chart_mem (hTspot a ha)).1⟩, fun h => by
      obtain ⟨t, ht⟩ := hEoff _ h
      exact ha ⟨c t, Or.inr (mem_range_self t),
        Φ.class_eq_of_chart (hoff t) (hTspot a ha) ht⟩, a, ha, rfl⟩
  exact hdisj x hxU hxV

end LevelFrame

end Manifold3.SeifertIsotopy
