/-
A deformation of the sphere that moves a strand over the point at infinity.
-/
import Canon.Lemmas.PlaneMaps.Deform.Context

/-!
# A strand passes over infinity

A strand that closes a drawing on the right is deformed to one that closes it on the left, over the
point that makes the plane a sphere.

## Main results

* `GraphMarks.exists_over_infinity`: the deformation of the sphere.
* `GraphMarks.deforms_close`: the drawings closed on the right and on the left.
-/

open CategoryTheory MonoidalCategory StringDiagram Filter Set Topology

universe t v u

namespace CategoryTheory.PivotalCategoryB.GraphMarks

/-! ### The inversion -/

/-- The size `|x| + |y|` of the point `x + iy`. -/
noncomputable def taxicab (z : ℂ) : ℝ :=
  |z.re| + |z.im|

theorem continuous_taxicab : Continuous taxicab := by
  unfold taxicab
  fun_prop

theorem taxicab_smul (r : ℝ) (z : ℂ) : taxicab (r • z) = |r| * taxicab z := by
  simp [taxicab, abs_mul, mul_add]

theorem norm_le_taxicab (z : ℂ) : ‖z‖ ≤ taxicab z :=
  Complex.norm_le_abs_re_add_abs_im z

theorem taxicab_pos {z : ℂ} (hz : z ≠ 0) : 0 < taxicab z :=
  (norm_pos_iff.2 hz).trans_le (norm_le_taxicab z)

open Classical in
/-- The inversion of the sphere in the square of the points of size one. -/
noncomputable def invertPoint : OnePoint ℂ → OnePoint ℂ
  | OnePoint.infty => ((0 : ℂ) : OnePoint ℂ)
  | OnePoint.some z => if z = 0 then OnePoint.infty else (((taxicab z ^ 2)⁻¹ • z : ℂ) : OnePoint ℂ)

theorem invertPoint_coe {z : ℂ} (hz : z ≠ 0) :
    invertPoint z = (((taxicab z ^ 2)⁻¹ • z : ℂ) : OnePoint ℂ) :=
  if_neg hz

theorem invertPoint_zero : invertPoint ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty :=
  if_pos rfl

theorem invertPoint_infty : invertPoint OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) :=
  rfl

theorem invertPoint_invertPoint (x : OnePoint ℂ) : invertPoint (invertPoint x) = x := by
  induction x with
  | infty => rw [invertPoint_infty, invertPoint_zero]
  | coe z =>
    by_cases hz : z = 0
    · rw [hz, invertPoint_zero, invertPoint_infty]
    · have h := taxicab_pos hz
      have h' : (taxicab z ^ 2)⁻¹ • z ≠ 0 := smul_ne_zero (by positivity) hz
      rw [invertPoint_coe hz, invertPoint_coe h', taxicab_smul, smul_smul]
      congr 1
      rw [abs_of_pos (by positivity), show ((((taxicab z ^ 2)⁻¹ * taxicab z) ^ 2)⁻¹ *
        (taxicab z ^ 2)⁻¹ : ℝ) = 1 by field_simp, one_smul]

theorem taxicab_inv_smul (z : ℂ) : taxicab ((taxicab z ^ 2)⁻¹ • z) = (taxicab z)⁻¹ := by
  rcases eq_or_ne (taxicab z) 0 with h | h
  · rw [taxicab_smul, h, mul_zero, inv_zero]
  · rw [taxicab_smul, abs_of_nonneg (by positivity)]
    field_simp

theorem continuous_invertPoint : Continuous invertPoint := by
  rw [continuous_iff_continuousAt]
  intro x
  induction x with
  | infty =>
    rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have h1 : Tendsto (fun z : ℂ => (taxicab z ^ 2)⁻¹ • z) (Bornology.cobounded ℂ) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun z => ‖z‖⁻¹) ?_
        tendsto_norm_cobounded_atTop.inv_tendsto_atTop
      filter_upwards [Bornology.eventually_ne_cobounded 0] with z hz
      refine (norm_le_taxicab _).trans ?_
      rw [taxicab_inv_smul]
      exact inv_anti₀ (norm_pos_iff.2 hz) (norm_le_taxicab z)
    refine (OnePoint.continuous_coe.continuousAt.tendsto.comp h1).congr' ?_
    filter_upwards [Bornology.eventually_ne_cobounded 0] with z hz
    exact (invertPoint_coe hz).symm
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    by_cases hz : z = 0
    · subst hz
      rw [continuousAt_iff_punctured_nhds, Function.comp_apply, invertPoint_zero]
      have h1 : Tendsto taxicab (𝓝[≠] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact (continuous_taxicab.tendsto' 0 0 (by simp [taxicab])).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz using taxicab_pos hz
      have h2 : Tendsto (fun z : ℂ => (taxicab z ^ 2)⁻¹ • z) (𝓝[≠] 0) (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
          ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono (fun z => ?_) (h1.inv_tendsto_nhdsGT_zero.atTop_div_const two_pos)
        rw [Pi.inv_apply, ← taxicab_inv_smul, div_le_iff₀ two_pos, mul_two]
        exact add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
      refine (OnePoint.tendsto_coe_infty.comp h2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (invertPoint_coe hz).symm
    · have h1 : ContinuousAt (fun z : ℂ => (taxicab z ^ 2)⁻¹ • z) z :=
        ((continuous_taxicab.continuousAt.pow 2).inv₀ (pow_ne_zero 2 (taxicab_pos hz).ne')).smul
          continuousAt_id
      refine (OnePoint.continuous_coe.continuousAt.comp h1).congr ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact (invertPoint_coe hw).symm

/-- A deformation of the sphere that keeps the points near the segment from `-i` to `i` carries the
half of the square with the corners `±1` and `±i` on the right of this segment to the half on its
left. -/
theorem exists_over_infinity_unit : ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ,
    (Homeomorph.refl _).IsotopicB φ ∧
      (∀ x y : ℝ, 5 * |x| + |y| ≤ 1 → φ (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ)) ∧
        ∀ x y : ℝ, 0 ≤ x → x + |y| = 1 → φ (⟨x, y⟩ : ℂ) = (⟨-x, y⟩ : ℂ) := by
  obtain ⟨ψ, hψ, h⟩ := Homeomorph.exists_horizontal (C := 5 / 2)
    (f := fun y x => x - 1 / 2 * max (5 * (1 - |y|) - |x|) 0) (by fun_prop) (fun y s t hst => by
      have h₁ := abs_max_sub_max_le_abs (5 * (1 - |y|) - |t|) (5 * (1 - |y|) - |s|) 0
      rw [sub_sub_sub_cancel_left] at h₁
      have h₂ := (le_abs_self _).trans (h₁.trans ((abs_abs_sub_abs_le s t).trans_eq
        ((abs_sub_comm s t).trans (abs_of_pos (sub_pos.2 hst)))))
      dsimp only
      linarith) fun y x => by
      have h₁ := le_max_right (5 * (1 - |y|) - |x|) 0
      have h₂ : max (5 * (1 - |y|) - |x|) 0 ≤ 5 :=
        max_le (by linarith [abs_nonneg x, abs_nonneg y]) (by norm_num)
      rw [abs_le]
      constructor <;> linarith
  let e : OnePoint ℂ ≃ₜ OnePoint ℂ := ⟨⟨invertPoint, invertPoint, invertPoint_invertPoint,
    invertPoint_invertPoint⟩, continuous_invertPoint, continuous_invertPoint⟩
  refine ⟨_, hψ.refl_conj e, fun x y hxy => ?_, fun x y hx hxy => ?_⟩
  · change invertPoint (ψ (invertPoint (⟨x, y⟩ : ℂ))) = (⟨x, y⟩ : ℂ)
    suffices ψ (invertPoint (⟨x, y⟩ : ℂ)) = invertPoint (⟨x, y⟩ : ℂ) by
      rw [this, invertPoint_invertPoint]
    by_cases h₀ : (⟨x, y⟩ : ℂ) = 0
    · rw [h₀, invertPoint_zero]
      obtain ⟨w, hw⟩ := ψ.surjective OnePoint.infty
      induction w using OnePoint.rec with
      | infty => exact hw
      | coe w => exact absurd ((h w.re w.im).symm.trans hw) (OnePoint.coe_ne_infty _)
    · have h₁ := taxicab_pos h₀
      have hr : 0 < (taxicab ⟨x, y⟩ ^ 2)⁻¹ := inv_pos.2 (pow_pos h₁ 2)
      have h₂ : 5 * taxicab ⟨x, y⟩ ^ 2 ≤ |x| + 5 * |y| := by
        have h₃ : 0 ≤ 1 - |y| - 5 * |x| := by linarith
        have h₄ := mul_nonneg (abs_nonneg x) h₃
        have h₅ := mul_nonneg (abs_nonneg y) h₃
        have h₆ := mul_nonneg (abs_nonneg y) (by linarith [abs_nonneg x] : 0 ≤ 1 - |y|)
        simp only [taxicab]
        nlinarith
      have h₃ := mul_le_mul_of_nonneg_left h₂ hr.le
      rw [mul_left_comm, inv_mul_cancel₀ (inv_pos.1 hr).ne'] at h₃
      rw [invertPoint_coe h₀]
      generalize (taxicab ⟨x, y⟩ ^ 2)⁻¹ = r at hr h₃ ⊢
      have h₄ : (r • ⟨x, y⟩ : ℂ) = ⟨r * x, r * y⟩ := Complex.ext (by simp) (by simp)
      rw [h₄, h, abs_mul, abs_mul, abs_of_pos hr, max_eq_right (by linarith), mul_zero, sub_zero]
  · change invertPoint (ψ (invertPoint (⟨x, y⟩ : ℂ))) = (⟨-x, y⟩ : ℂ)
    have h₁ : ∀ x : ℝ, |x| + |y| = 1 → invertPoint (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ) := fun x hx => by
      have h₂ : taxicab ⟨x, y⟩ = 1 := hx
      have h₃ : (⟨x, y⟩ : ℂ) ≠ 0 := by
        rintro h
        rw [h] at h₂
        simp [taxicab] at h₂
      rw [invertPoint_coe h₃, h₂]
      simp
    have h₂ : x - 1 / 2 * max (5 * (1 - |y|) - |x|) 0 = -x := by
      rw [abs_of_nonneg hx, max_eq_left (by linarith)]
      linarith
    rw [h₁ x (by rwa [abs_of_nonneg hx]), h, h₂, h₁ _ (by rwa [abs_neg, abs_of_nonneg hx])]

/-- **A strand passes over infinity**: a deformation of the sphere carries the broken line from
`ci - Hi` to `ci + Hi` with a corner at `ci + M` to the one with a corner at `ci - M`, and keeps the
points near the segment between its ends. -/
theorem exists_over_infinity {M H : ℝ} (c : ℝ) (hM : 0 < M) (hH : 0 < H) :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧
      (∀ x y : ℝ, 5 * (|x| / M) + |y - c| / H ≤ 1 → φ (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ)) ∧
        ∀ x y : ℝ, 0 ≤ x → x / M + |y - c| / H = 1 → φ (⟨x, y⟩ : ℂ) = (⟨-x, y⟩ : ℂ) := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := exists_over_infinity_unit
  let s : ℂ ≃ₜ ℂ := ⟨⟨fun z => ⟨M * z.re, H * z.im + c⟩, fun z => ⟨z.re / M, (z.im - c) / H⟩,
    fun z => Complex.ext (by simp [hM.ne']) (by simp [hH.ne']),
    fun z => Complex.ext (by simp [mul_div_cancel₀, hM.ne']) (by simp [mul_div_cancel₀, hH.ne'])⟩,
    by
      simp only [Complex.mk_eq_add_mul_I]
      fun_prop, by
      simp only [Complex.mk_eq_add_mul_I]
      fun_prop⟩
  refine ⟨_, hφ.refl_conj s.onePointCongr, fun x y h => ?_, fun x y hx h => ?_⟩
  · change s.onePointCongr (φ (⟨x / M, (y - c) / H⟩ : ℂ)) = (⟨x, y⟩ : ℂ)
    rw [h₁ _ _ (by rwa [abs_div, abs_div, abs_of_pos hM, abs_of_pos hH])]
    exact congrArg ((↑) : ℂ → OnePoint ℂ) (s.apply_symm_apply ⟨x, y⟩)
  · change s.onePointCongr (φ (⟨x / M, (y - c) / H⟩ : ℂ)) = (⟨-x, y⟩ : ℂ)
    rw [h₂ _ _ (div_nonneg hx hM.le) (by rwa [abs_div, abs_of_pos hH]), ← neg_div]
    exact congrArg ((↑) : ℂ → OnePoint ℂ) (s.apply_symm_apply ⟨-x, y⟩)

/-! ### Drawings that are closed on one side -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C}

theorem rowMarks_pair (e e' : L × Bool) (γ : ℕ → ℝ → OnePoint ℂ) (y y' : ℝ) :
    rowMarks (obj := obj) [e, e'] γ y y' =
      rowMarks [e] (fun _ => γ 0) y y' ∪ rowMarks [e'] (fun _ => γ 1) y y' := by
  have h := rowMarks_append (obj := obj) [e] [e'] γ y y'
  rw [rowMarks_singleton, rowMarks_singleton] at h ⊢
  exact h

variable (K : Empty → SignedCoupon obj) [PivotalCategoryB C]

/-- The marks of a drawing with one layer. -/
theorem marks_drawingLayer (p : List (L × Bool)) (x : DrawingPiece obj Empty)
    (q a b : List (L × Bool)) (ha hb) :
    marks K (drawingLayer K p x q a b ha hb) = layerMarks K ⟨(p, x, q), ha, hb⟩ := by
  have h₁ : marks K (drawingLayer K p x q a b ha hb) =
    ∅ ∪ shift ⟨0, (0 : ℕ)⟩ (layerMarks K ⟨(p, x, q), ha, hb⟩) := rfl
  have h₂ : OnePoint.map (· + (⟨0, (0 : ℕ)⟩ : ℂ)) = id := by
    have : (⟨0, (0 : ℕ)⟩ : ℂ) = 0 := Complex.ext rfl Nat.cast_zero
    simp only [this, add_zero]
    exact OnePoint.map_id
  rw [h₁, empty_union, shift, h₂, funext Mark.map_id, image_id']

/-- The marks of a lowest point. -/
theorem marks_cup (x : L) (i : Bool) (e e' : L × Bool) (ha hb) :
    marks K (drawingLayer K [] (.inr (.inl (x, i, false))) [] [] [e, e'] ha hb) =
      rowMarks [e] (fun _ => graph fun _ => 0) (1 / 2) 1 ∪
        rowMarks [e'] (fun _ => graph fun y => 2 * y - 1) (1 / 2) 1 := by
  have h₁ : layerMarks K ⟨([], .inr (.inl (x, i, false)), []), ha, hb⟩ =
    rowMarks [] _ _ _ ∪
      rowMarks [e, e'] (fun i => graph fun y => layerLine 0 2 i (1 - y)) (1 / 2) 1 ∪ ∅ := rfl
  rw [marks_drawingLayer, h₁, rowMarks_nil, empty_union, union_empty, rowMarks_pair]
  refine congrArg₂ (· ∪ ·) ?_ ?_ <;> refine rowMarks_congr fun _ _ y _ => ?_ <;>
    refine congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext ?_ rfl)
  · simp [layerLine, midPlace]
  · simp [layerLine, midPlace]
    ring

/-- The marks of a highest point. -/
theorem marks_cap (x : L) (i : Bool) (e e' : L × Bool) (ha hb) :
    marks K (drawingLayer K [] (.inr (.inl (x, i, true))) [] [e, e'] [] ha hb) =
      rowMarks [e] (fun _ => graph fun _ => 0) 0 (1 / 2) ∪
        rowMarks [e'] (fun _ => graph fun y => 1 - 2 * y) 0 (1 / 2) := by
  have h₁ : layerMarks K ⟨([], .inr (.inl (x, i, true)), []), ha, hb⟩ =
    rowMarks [e, e'] (fun i => graph (layerLine 0 2 i)) 0 (1 / 2) ∪ rowMarks [] _ _ _ ∪ ∅ := rfl
  rw [marks_drawingLayer, h₁, rowMarks_nil, union_empty, union_empty, rowMarks_pair]
  refine congrArg₂ (· ∪ ·) ?_ ?_ <;> refine rowMarks_congr fun _ _ y _ => ?_ <;>
    refine congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext ?_ rfl)
  · simp [layerLine, midPlace]
  · simp [layerLine, midPlace]
    ring

/-- The distance between the two sides of a closed strand of `n + 1` layers. -/
noncomputable def opening (n y : ℝ) : ℝ :=
  ramp (2 * y - 1) * ramp (2 * n + 3 - 2 * y)

theorem opening_lower {n y : ℝ} (hn : 0 ≤ n) (hy : y ∈ Icc (1 / 2) 1) :
    opening n y = 2 * y - 1 := by
  rw [opening, ramp_of_mem ⟨by linarith [hy.1], by linarith [hy.2]⟩,
    ramp_of_one_le (by linarith [hy.2]), mul_one]

theorem opening_mid {n y : ℝ} (hy : y ∈ Icc 1 (n + 1)) : opening n y = 1 := by
  rw [opening, ramp_of_one_le (by linarith [hy.1]), ramp_of_one_le (by linarith [hy.2]), mul_one]

theorem opening_upper {n y : ℝ} (hn : 0 ≤ n) (hy : y ∈ Icc (n + 1) (n + 3 / 2)) :
    opening n y = 2 * n + 3 - 2 * y := by
  rw [opening, ramp_of_one_le (by linarith [hy.1]),
    ramp_of_mem ⟨by linarith [hy.2], by linarith [hy.1]⟩, one_mul]

/-- The marks of a drawing between a lowest and a highest point. -/
theorem marks_between {a b : Drawings K} (u : drawingRow K [] ⟶ a) (hu : u.length = 1) (d : a ⟶ b)
    (w : b ⟶ drawingRow K []) {n : ℕ} (hd : d.length = n) : marks K (u ≫ d ≫ w) =
      marks K u ∪ shift ⟨0, 1⟩ (marks K d) ∪ shift ⟨0, n + 1⟩ (marks K w) := by
  have h₁ : (⟨0, u.length⟩ : ℂ) = ⟨0, 1⟩ := Complex.ext rfl (by simp [hu])
  have h₂ : (⟨0, d.length⟩ + ⟨0, 1⟩ : ℂ) = ⟨0, n + 1⟩ := Complex.ext (by simp) (by simp [hd])
  rw [marks_comp, marks_comp, h₁, shift_union, shift_shift, h₂, union_assoc]

omit [PivotalCategoryB C] in
/-- The marks of a strand at a highest point over a drawing with `n` layers. -/
theorem shift_cap (e : L × Bool) (u : ℝ → ℝ) (n : ℝ) : shift ⟨0, n + 1⟩
    (rowMarks (obj := obj) [e] (fun _ => graph u) 0 (1 / 2)) =
      rowMarks [e] (fun _ => graph fun y => u (y - (n + 1))) (n + 1) (n + 3 / 2) := by
  rw [shift_graph]
  simp only [add_zero, zero_add]
  rw [show (1 / 2 + (n + 1) : ℝ) = n + 3 / 2 by ring]

theorem opening_mem (n y : ℝ) : opening n y ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (ramp_mem _).1 (ramp_mem _).1,
    mul_le_one₀ (ramp_mem _).2 (ramp_mem _).1 (ramp_mem _).2⟩

theorem continuous_opening (n : ℝ) : Continuous (opening n) := by
  have := continuous_ramp
  unfold opening
  fun_prop

/-- How far a strand that closes `n` layers of width at most `N` goes. -/
noncomputable def reach (N n y : ℝ) : ℝ :=
  5 * (N + 1) * (n + 1 - 2 * |max 1 (min y (n + 1)) - (n / 2 + 1)|)

theorem reach_mem {N n : ℝ} (hN : 0 ≤ N) (hn : 0 ≤ n) (y : ℝ) :
    reach N n y ∈ Icc (N + 1) (5 * (N + 1) * (n + 1)) := by
  have h₁ : |max 1 (min y (n + 1)) - (n / 2 + 1)| ≤ n / 2 := by
    have h₂ := le_max_left 1 (min y (n + 1))
    have h₃ : max 1 (min y (n + 1)) ≤ n + 1 := max_le (by linarith) (min_le_right _ _)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h₂ := abs_nonneg (max 1 (min y (n + 1)) - (n / 2 + 1))
  have h₃ : 0 ≤ 5 * (N + 1) := by linarith
  constructor
  · have := mul_le_mul_of_nonneg_left
      (by linarith : 1 ≤ n + 1 - 2 * |max 1 (min y (n + 1)) - (n / 2 + 1)|) h₃
    rw [reach]
    linarith
  · exact mul_le_mul_of_nonneg_left (by linarith) h₃

/-- The strand is a broken line with one corner. -/
theorem reach_mul_opening {N n y : ℝ} (hN : 0 ≤ N) (hn : 0 ≤ n) (hy : y ∈ Icc (1 / 2) (n + 3 / 2)) :
    reach N n y * opening n y / (5 * (N + 1) * (n + 1)) +
      |y - (n / 2 + 1)| / ((n + 1) / 2) = 1 := by
  have h₁ : N + 1 ≠ 0 := by linarith
  have h₂ : n + 1 ≠ 0 := by linarith
  have h₃ : ∀ s, |max 1 (min y (n + 1)) - (n / 2 + 1)| = s → (n + 1 - 2 * s) * opening n y +
      2 * |y - (n / 2 + 1)| = n + 1 → reach N n y * opening n y / (5 * (N + 1) * (n + 1)) +
        |y - (n / 2 + 1)| / ((n + 1) / 2) = 1 := fun s hs h => by
    rw [reach, hs]
    generalize |y - (n / 2 + 1)| = r at h ⊢
    field_simp
    linarith
  rcases le_total y 1 with h | h
  · refine h₃ (n / 2) ?_ ?_
    · rw [min_eq_left (by linarith), max_eq_left h, abs_of_nonpos (by linarith)]
      ring
    · rw [opening_lower hn ⟨hy.1, h⟩, abs_of_nonpos (by linarith)]
      ring
  rcases le_total y (n + 1) with h' | h'
  · refine h₃ _ (by rw [min_eq_left h', max_eq_right h]) ?_
    rw [opening_mid ⟨h, h'⟩]
    ring
  · refine h₃ (n / 2) ?_ ?_
    · rw [min_eq_right h', max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      ring
    · rw [opening_upper hn ⟨h', hy.2⟩, abs_of_nonneg (by linarith)]
      ring

/-- The marks of a drawing that is closed on the right. -/
theorem marks_closeRight (x : L) (b : Bool) (d : drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)]) :
    marks K (closeRight K x b d) =
      rowMarks [(x, b)] (fun _ => graph fun _ => 0) (1 / 2) 1 ∪ shift ⟨0, 1⟩ (marks K d) ∪
        rowMarks [(x, b)] (fun _ => graph fun _ => 0) (d.length + 1) (d.length + 3 / 2) ∪
          rowMarks [(x, !b)] (fun _ => graph fun y => width K d (y - 1) - 1 + opening d.length y)
            (1 / 2) (d.length + 3 / 2) := by
  have hn : (0 : ℝ) ≤ d.length := Nat.cast_nonneg _
  have e₁ : rowMarks (obj := obj) [(x, !b)] (fun _ => graph fun y => 2 * y - 1) (1 / 2) 1 =
      rowMarks [(x, !b)] (fun _ => graph fun y => width K d (y - 1) - 1 + opening d.length y)
        (1 / 2) 1 := rowMarks_congr fun i _ y hy => by
    have : width K d (y - 1) = 1 := (width_of_nonpos K d (sub_nonpos.2 hy.2)).trans Nat.cast_one
    simp only [graph, this, opening_lower hn hy, sub_self, zero_add]
  have e₂ : shift ⟨0, 1⟩ (rowMarks (obj := obj) [(x, !b)]
      (fun j => graph fun y => width K d y + j) 0 d.length) =
        rowMarks [(x, !b)] (fun _ => graph fun y => width K d (y - 1) - 1 + opening d.length y)
          1 (d.length + 1) := by
    rw [shift_graph]
    simp only [zero_add]
    refine rowMarks_congr fun i hi y hy => ?_
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    simp [graph, opening_mid hy]
  have e₃ : rowMarks (obj := obj) [(x, !b)] (fun _ => graph fun y => 1 - 2 * (y - (d.length + 1)))
      (d.length + 1) (d.length + 3 / 2) =
        rowMarks [(x, !b)] (fun _ => graph fun y => width K d (y - 1) - 1 + opening d.length y)
          (d.length + 1) (d.length + 3 / 2) := rowMarks_congr fun i _ y hy => by
    have : width K d (y - 1) = 1 :=
      (width_of_ge K d (le_sub_iff_add_le.2 hy.1)).trans Nat.cast_one
    simp only [graph, this, opening_upper hn hy, sub_self, zero_add]
    ring_nf
  refine (marks_between K (cupRight K x b) rfl ((rightStrands [(x, !b)]).map d) (capRight K x b)
    (length_right K _ d)).trans ((congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·)
      (marks_cup K x b (x, b) (x, !b) rfl rfl) (congrArg (shift _) (marks_right K [(x, !b)] d)))
        (congrArg (shift _) (marks_cap K x b (x, b) (x, !b) rfl rfl))).trans ?_)
  rw [shift_union, shift_union, shift_cap, shift_cap, e₁, e₂, e₃,
    ← rowMarks_union (y := 1 / 2) (y' := 1) (y'' := d.length + 3 / 2) [(x, !b)] _ (by norm_num)
      (by linarith), ← rowMarks_union (y := 1) (y' := d.length + 1) (y'' := d.length + 3 / 2)
        [(x, !b)] _ (by linarith) (by linarith)]
  ac_rfl

/-- The marks of a drawing that is closed on the left. -/
theorem marks_closeLeft (x : L) (b : Bool) (d : drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)]) :
    marks K (closeLeft K x b d) =
      rowMarks [(x, b)] (fun _ => graph fun y => opening d.length y) (1 / 2) 1 ∪
        shift ⟨1, 1⟩ (marks K d) ∪ rowMarks [(x, b)] (fun _ => graph fun y => opening d.length y)
          (d.length + 1) (d.length + 3 / 2) ∪
            rowMarks [(x, !b)] (fun _ => graph fun _ => 0) (1 / 2) (d.length + 3 / 2) := by
  have hn : (0 : ℝ) ≤ d.length := Nat.cast_nonneg _
  have e₁ : rowMarks (obj := obj) [(x, b)] (fun _ => graph fun y => 2 * y - 1) (1 / 2) 1 =
      rowMarks [(x, b)] (fun _ => graph fun y => opening d.length y) (1 / 2) 1 :=
    rowMarks_congr fun i _ y hy => by simp only [graph, opening_lower hn hy]
  have e₂ : shift ⟨0, 1⟩ (upright (obj := obj) [(x, !b)] 0 d.length) =
      rowMarks [(x, !b)] (fun _ => graph fun _ => 0) 1 (d.length + 1) := by
    rw [shift_upright, zero_add]
    refine rowMarks_congr fun i hi y hy => ?_
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    simp [graph]
  have e₃ : rowMarks (obj := obj) [(x, b)] (fun _ => graph fun y => 1 - 2 * (y - (d.length + 1)))
      (d.length + 1) (d.length + 3 / 2) = rowMarks [(x, b)] (fun _ => graph fun y =>
        opening d.length y) (d.length + 1) (d.length + 3 / 2) := rowMarks_congr fun i _ y hy => by
    simp only [graph, opening_upper hn hy]
    ring_nf
  have e₄ : (⟨([(x, !b)] : List (L × Bool)).length, 0⟩ + ⟨0, 1⟩ : ℂ) = ⟨1, 1⟩ :=
    Complex.ext (by simp) (by simp)
  refine (marks_between K (cupLeft K x b) rfl ((leftStrands [(x, !b)]).map d) (capLeft K x b)
    (length_left K _ d)).trans ((congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·)
      (marks_cup K x (!b) (x, !b) (x, b) rfl (by cases b <;> rfl))
        (congrArg (shift _) (marks_left K [(x, !b)] d))) (congrArg (shift _)
          (marks_cap K x (!b) (x, !b) (x, b) (by cases b <;> rfl) rfl))).trans ?_)
  rw [shift_union, shift_union, shift_cap, shift_cap, shift_shift, e₁, e₂, e₃, e₄,
    ← rowMarks_union (y := 1 / 2) (y' := 1) (y'' := d.length + 3 / 2) [(x, !b)] _ (by norm_num)
      (by linarith), ← rowMarks_union (y := 1) (y' := d.length + 1) (y'' := d.length + 3 / 2)
        [(x, !b)] _ (by linarith) (by linarith)]
  ac_rfl

/-- The marks of a drawing with one strand below and above it that is closed by a strand through the
points `u y + iy`. -/
noncomputable def closedMarks {x : L} {b : Bool} (d : drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)])
    (u : ℝ → ℝ) : Set (Mark obj) :=
  rowMarks [(x, b)] (fun _ => graph fun _ => 0) (1 / 2) 1 ∪ shift ⟨0, 1⟩ (marks K d) ∪
    rowMarks [(x, b)] (fun _ => graph fun _ => 0) (d.length + 1) (d.length + 3 / 2) ∪
      rowMarks [(x, !b)] (fun _ => graph u) (1 / 2) (d.length + 3 / 2)

/-- Where a drawing between two points lies. -/
theorem in_of_mem_shift {a b : Drawings K} (d : a ⟶ b) (w : ℝ) {m : Mark obj}
    (hm : m ∈ shift ⟨w, 1⟩ (marks K d)) :
    m.In ((↑) '' {z : ℂ | w ≤ z.re ∧ z.re ≤ width K d (z.im - 1) - 1 + w ∧
      z.im ∈ Icc (1 : ℝ) (d.length + 1)}) := by
  obtain ⟨m, hm, rfl⟩ := hm
  refine Mark.in_map.2 ((in_of_mem_marks K d hm).mono ?_)
  rintro _ ⟨z, ⟨h₁, h₂, h₃, h₄⟩, rfl⟩
  exact ⟨z + ⟨w, 1⟩, ⟨by simpa using h₁, by simpa using h₂, by simpa using h₃, by simpa using h₄⟩,
    rfl⟩

/-- The strand that closes a drawing is moved. -/
theorem image_closedMarks {x : L} {b : Bool} (d : drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)])
    {u u' : ℝ → ℝ} {φ : OnePoint ℂ → OnePoint ℂ}
    (h₁ : ∀ y, y ∈ Icc (1 / 2) 1 ∨ y ∈ Icc (d.length + 1 : ℝ) (d.length + 3 / 2) →
      φ (⟨0, y⟩ : ℂ) = (⟨0, y⟩ : ℂ))
    (h₂ : ∀ x y, 0 ≤ x → x ≤ width K d (y - 1) - 1 → y ∈ Icc (1 : ℝ) (d.length + 1) →
      φ (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ))
    (h₃ : ∀ y ∈ Icc (1 / 2 : ℝ) (d.length + 3 / 2), φ (⟨u y, y⟩ : ℂ) = (⟨u' y, y⟩ : ℂ)) :
    Mark.map φ '' closedMarks K d u = closedMarks K d u' := by
  rw [closedMarks, image_union, image_union, image_union]
  refine congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) ?_ ?_) ?_) ?_
  · exact image_rowMarks (OrderIso.refl ℝ) fun i _ y hy => h₁ y (.inl hy)
  · refine image_eq_self (fun m hm => in_of_mem_shift K d 0 hm) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact h₂ z.re z.im hz.1 (by simpa using hz.2.1) hz.2.2
  · exact image_rowMarks (OrderIso.refl ℝ) fun i _ y hy => h₁ y (.inr hy)
  · exact image_rowMarks (OrderIso.refl ℝ) fun i _ y hy => h₃ y hy

/-- **A drawing closed on the right is deformed to the drawing closed on the left**, over
infinity. -/
theorem deforms_close (x : L) (b : Bool) (d : drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)]) :
    Deforms (marks K (closeRight K x b d)) (marks K (closeLeft K x b d)) := by
  obtain ⟨N, hN⟩ := exists_width_le K d
  have hw := continuous_width K d
  have hw₀ := width_nonneg K d
  have hN₀ : 0 ≤ N := (hw₀ 0).trans (hN 0)
  have hc : ∀ y, y ≤ 1 ∨ (d.length : ℝ) + 1 ≤ y → width K d (y - 1) = 1 := fun y hy => hy.elim
    (fun hy => (width_of_nonpos K d (sub_nonpos.2 hy)).trans Nat.cast_one)
    fun hy => (width_of_ge K d (le_sub_iff_add_le.2 hy)).trans Nat.cast_one
  have hn : (0 : ℝ) ≤ d.length := Nat.cast_nonneg _
  have ho := opening_mem d.length
  have ho' := continuous_opening d.length
  have ht := reach_mem hN₀ hn
  have ht' : Continuous (reach N d.length) := by
    unfold reach
    fun_prop
  -- the strand on the right moves away from the drawing
  obtain ⟨φ₁, hφ₁, h₁⟩ : ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧
      Mark.map φ '' marks K (closeRight K x b d) =
        closedMarks K d fun y => reach N d.length y * opening d.length y := by
    have h₀ : ∀ y, 0 ≤ reach N d.length y - width K d (y - 1) := fun y => by
      linarith [(ht y).1, hN (y - 1)]
    obtain ⟨φ, hφ, h⟩ := Homeomorph.exists_horizontal (C := 5 * (N + 1) * (d.length + 1))
      (f := fun y x => x + (reach N d.length y - width K d (y - 1)) *
        max 0 (min (x - (width K d (y - 1) - 1)) (opening d.length y))) (by fun_prop)
      (fun y s t hst => add_lt_add_of_lt_of_le hst (mul_le_mul_of_nonneg_left
        (max_le_max le_rfl (min_le_min (by linarith) le_rfl)) (h₀ y))) fun y x => by
        rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg (h₀ y) (le_max_left _ _))]
        refine (mul_le_of_le_one_right (h₀ y) (max_le zero_le_one
          ((min_le_right _ _).trans (ho y).2))).trans ?_
        linarith [(ht y).2, hw₀ (y - 1)]
    refine ⟨φ, hφ, (congrArg _ (marks_closeRight K x b d)).trans (image_closedMarks K d
      (fun y hy => (h 0 y).trans ?_) (fun s y _ hs _ => (h s y).trans ?_)
        fun y hy => (h _ y).trans ?_)⟩
    · rw [hc y (hy.imp (fun h => h.2) fun h => h.1), sub_self, sub_zero, min_eq_left (ho y).1,
        max_self, mul_zero, add_zero]
    · rw [max_eq_left ((min_le_left _ _).trans (sub_nonpos.2 hs)), mul_zero, add_zero]
    · rw [add_sub_cancel_left, min_self, max_eq_right (ho y).1]
      refine congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext ?_ rfl)
      dsimp only
      by_cases h₁ : y ≤ 1 ∨ (d.length : ℝ) + 1 ≤ y
      · rw [hc y h₁]
        ring
      · rw [not_or, not_le, not_le] at h₁
        rw [opening_mid ⟨h₁.1.le, h₁.2.le⟩]
        ring
  -- it passes over infinity
  obtain ⟨φ₂, hφ₂, h₂⟩ : ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧
      Mark.map φ '' closedMarks K d (fun y => reach N d.length y * opening d.length y) =
        closedMarks K d fun y => -(reach N d.length y * opening d.length y) := by
    obtain ⟨φ, hφ, h, h'⟩ := exists_over_infinity (M := 5 * (N + 1) * (d.length + 1))
      (H := (d.length + 1) / 2) (d.length / 2 + 1) (by positivity) (by positivity)
    refine ⟨φ, hφ, image_closedMarks K d (fun y hy => h 0 y ?_) (fun s y hs hs' hy => h s y ?_)
      fun y hy => h' _ y (mul_nonneg (by linarith [(ht y).1]) (ho y).1)
        (reach_mul_opening hN₀ hn hy)⟩
    · rw [abs_zero, zero_div, mul_zero, zero_add, div_le_one (by positivity), abs_le]
      rcases hy with hy | hy <;> constructor <;> linarith [hy.1, hy.2]
    · have h₁ : 5 * (|s| / (5 * (N + 1) * (d.length + 1))) ≤ 1 / (d.length + 1) := by
        rw [abs_of_nonneg hs, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity),
          one_mul]
        exact mul_le_mul_of_nonneg_right (by linarith [hN (y - 1)]) (by positivity)
      have h₂ : |y - (d.length / 2 + 1)| / ((d.length + 1) / 2) ≤ d.length / (d.length + 1) := by
        have h₃ : |y - (d.length / 2 + 1)| ≤ d.length / 2 :=
          abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
        refine (div_le_div_of_nonneg_right h₃ (by positivity)).trans_eq ?_
        field_simp
      refine (add_le_add h₁ h₂).trans_eq ?_
      field_simp
      ring
  -- it comes back on the left
  obtain ⟨φ₃, hφ₃, h₃⟩ : ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧
      Mark.map φ '' marks K (closeLeft K x b d) =
        closedMarks K d fun y => -(reach N d.length y * opening d.length y) := by
    have h₀ : ∀ y, 0 ≤ reach N d.length y - 1 := fun y => by linarith [(ht y).1]
    obtain ⟨φ, hφ, h⟩ := Homeomorph.exists_horizontal (C := 5 * (N + 1) * (d.length + 1))
      (f := fun y x => x - opening d.length y - (reach N d.length y - 1) *
        max 0 (min (opening d.length y - x) (opening d.length y))) (by fun_prop)
      (fun y s t hst => by
        have := mul_le_mul_of_nonneg_left (max_le_max (le_refl (0 : ℝ)) (min_le_min
          (sub_le_sub_left hst.le (opening d.length y)) (le_refl (opening d.length y)))) (h₀ y)
        dsimp only
        linarith) fun y x => by
        have h₁ := mul_nonneg (h₀ y) (le_max_left 0 (min (opening d.length y - x)
          (opening d.length y)))
        have h₂ := mul_le_of_le_one_right (h₀ y) (max_le zero_le_one
          ((min_le_right (opening d.length y - x) _).trans (ho y).2))
        exact abs_le.2 ⟨by linarith [(ht y).2, (ho y).2], by linarith [(ht y).2, (ho y).1, h₀ y]⟩
    have h₁ : ∀ y y', Mark.map φ '' rowMarks (obj := obj) [(x, b)]
        (fun _ => graph fun y => opening d.length y) y y' =
          rowMarks [(x, b)] (fun _ => graph fun _ => 0) y y' := fun _ _ =>
      image_rowMarks (OrderIso.refl ℝ) fun i _ y hy => (h _ y).trans (by
        rw [sub_self, min_eq_left (ho y).1, max_self, mul_zero, sub_zero]
        rfl)
    refine ⟨φ, hφ, (congrArg _ (marks_closeLeft K x b d)).trans ?_⟩
    rw [image_union, image_union, image_union]
    refine congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) ?_ ?_) ?_) ?_
    · exact h₁ _ _
    · refine (image_eq_shift (z := ⟨-1, 0⟩) (fun m hm => in_of_mem_shift K d 1 hm) ?_).trans ?_
      · rintro _ ⟨z, ⟨hz, -, hz'⟩, rfl⟩
        refine (h z.re z.im).trans ?_
        rw [opening_mid hz', max_eq_left ((min_le_left _ _).trans (sub_nonpos.2 hz)), mul_zero,
          sub_zero]
        exact congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext rfl (by simp))
      · rw [shift_shift]
        exact congrArg (shift · _) (Complex.ext (by simp) (by simp))
    · exact h₁ _ _
    · refine image_rowMarks (OrderIso.refl ℝ) fun i _ y hy => (h _ y).trans ?_
      refine congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext ?_ rfl)
      dsimp only
      rw [sub_zero, min_self, max_eq_right (ho y).1]
      simp only [OrderIso.refl_apply]
      ring
  exact Deforms.trans ⟨φ₁, hφ₁, h₁⟩ (Deforms.trans ⟨φ₂, hφ₂, h₂⟩ (Deforms.symm ⟨φ₃, hφ₃, h₃⟩))

end CategoryTheory.PivotalCategoryB.GraphMarks
