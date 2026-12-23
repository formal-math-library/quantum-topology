import Canon.Topology.Knot.Khovanov.ResolutionConfiguration
import Canon.Models.StereographicNorth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (1 : ℝ)

open StereographicNorth

namespace LadybugEquator

/-- The circle `Z`: the equator `x₂ = 0`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
def Z : Set S2 := {x | x.1 2 = 0}

/-- The arc `A1`: the southern half `x₂ ≤ 0` of the great circle `x₁ = 0`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
def A1 : Set S2 := {x | x.1 1 = 0 ∧ x.1 2 ≤ 0}

/-- The arc `A2`: the northern half `x₂ ≥ 0` of the small circle `x₀ = 3/5`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
def A2 : Set S2 := {x | x.1 0 = 3 / 5 ∧ 0 ≤ x.1 2}

/-- The coordinates of `mkPt a b c`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
theorem mkPt_coords' (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (mkPt a b c h).1 0 = a ∧ (mkPt a b c h).1 1 = b ∧ (mkPt a b c h).1 2 = c := by
  simp [mkPt]

/-- Two points of `S²` with the same coordinates are equal.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
theorem ext_coords {x y : S2} (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1) (h2 : x.1 2 = y.1 2) :
    x = y := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The coordinate functions of `S²` are continuous.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
theorem continuous_coord (i : Fin 3) : Continuous fun x : S2 => x.1 i := by
  fun_prop

/-- The parametrisation `t ↦ (cos πt, 0, -sin πt)` of `A1` on `[0, 1]`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
noncomputable def g1 (t : ℝ) : S2 :=
  mkPt (Real.cos (Real.pi * t)) 0 (-Real.sin (Real.pi * t)) (by
    linear_combination Real.cos_sq_add_sin_sq (Real.pi * t))

/-- The parametrisation `t ↦ (3/5, (4/5) cos πt, (4/5) sin πt)` of `A2` on `[0, 1]`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
noncomputable def g2 (t : ℝ) : S2 :=
  mkPt (3 / 5) (4 / 5 * Real.cos (Real.pi * t)) (4 / 5 * Real.sin (Real.pi * t)) (by
    linear_combination (16 / 25 : ℝ) * Real.cos_sq_add_sin_sq (Real.pi * t))

/-- The coordinates of `g1 t`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
theorem g1_coords (t : ℝ) : (g1 t).1 0 = Real.cos (Real.pi * t) ∧ (g1 t).1 1 = 0 ∧
    (g1 t).1 2 = -Real.sin (Real.pi * t) := by
  simp [g1, mkPt]

/-- The coordinates of `g2 t`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
theorem g2_coords (t : ℝ) : (g2 t).1 0 = 3 / 5 ∧ (g2 t).1 1 = 4 / 5 * Real.cos (Real.pi * t) ∧
    (g2 t).1 2 = 4 / 5 * Real.sin (Real.pi * t) := by
  simp [g2, mkPt]

/-- `g1` is continuous.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
theorem continuous_g1 : Continuous g1 := by
  unfold g1 mkPt
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  · exact continuous_const
  · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg

/-- `g2` is continuous.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
theorem continuous_g2 : Continuous g2 := by
  unfold g2 mkPt
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact continuous_const
  · exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  · exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))

/-- `t ↦ πt` maps `[0, 1]` into `[0, π]`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
theorem pi_mul_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : Real.pi * t ∈ Set.Icc 0 Real.pi :=
  ⟨mul_nonneg Real.pi_pos.le ht.1, by nlinarith [Real.pi_pos, ht.2]⟩

/-- `g1` is injective on `[0, 1]`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
theorem injOn_g1 : Set.InjOn g1 (Set.Icc 0 1) := by
  intro s hs t ht hst
  have h := congrArg (fun x : S2 => x.1 0) hst
  simp only [(g1_coords s).1, (g1_coords t).1] at h
  have := Real.injOn_cos (pi_mul_mem hs) (pi_mul_mem ht) h
  exact mul_left_cancel₀ Real.pi_pos.ne' this

/-- `g2` is injective on `[0, 1]`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
theorem injOn_g2 : Set.InjOn g2 (Set.Icc 0 1) := by
  intro s hs t ht hst
  have h := congrArg (fun x : S2 => x.1 1) hst
  simp only [(g2_coords s).2.1, (g2_coords t).2.1] at h
  have h' : Real.cos (Real.pi * s) = Real.cos (Real.pi * t) := by linarith
  have := Real.injOn_cos (pi_mul_mem hs) (pi_mul_mem ht) h'
  exact mul_left_cancel₀ Real.pi_pos.ne' this

/-- `A1` is the image of `[0, 1]` under `g1`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
theorem image_g1 : g1 '' Set.Icc 0 1 = A1 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨-, c1, c2⟩ := g1_coords t
    refine ⟨c1, ?_⟩
    rw [c2, neg_nonpos]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (pi_mul_mem ht).1 (pi_mul_mem ht).2
  · rintro ⟨h1, h2⟩
    have hs := sq_add_sq_add_sq x
    rw [h1] at hs
    have hb : -1 ≤ x.1 0 ∧ x.1 0 ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (x.1 2), sq_nonneg (x.1 0 + 1), sq_nonneg (x.1 0 - 1)]
    refine ⟨Real.arccos (x.1 0) / Real.pi, ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
    · rw [div_le_one Real.pi_pos]
      exact Real.arccos_le_pi _
    · have hpi : Real.pi * (Real.arccos (x.1 0) / Real.pi) = Real.arccos (x.1 0) := by
        field_simp
      obtain ⟨c0, c1, c2⟩ := g1_coords (Real.arccos (x.1 0) / Real.pi)
      refine ext_coords ?_ ?_ ?_
      · rw [c0, hpi, Real.cos_arccos hb.1 hb.2]
      · rw [c1, h1]
      · rw [c2, hpi, Real.sin_arccos, show 1 - x.1 0 ^ 2 = x.1 2 ^ 2 by linarith,
          Real.sqrt_sq_eq_abs, abs_of_nonpos h2, neg_neg]

/-- `A2` is the image of `[0, 1]` under `g2`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
theorem image_g2 : g2 '' Set.Icc 0 1 = A2 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨c0, -, c2⟩ := g2_coords t
    refine ⟨c0, ?_⟩
    rw [c2]
    exact mul_nonneg (by norm_num)
      (Real.sin_nonneg_of_nonneg_of_le_pi (pi_mul_mem ht).1 (pi_mul_mem ht).2)
  · rintro ⟨h0, h2⟩
    have hs := sq_add_sq_add_sq x
    rw [h0] at hs
    have hb : -1 ≤ 5 / 4 * x.1 1 ∧ 5 / 4 * x.1 1 ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (x.1 2), sq_nonneg (5 / 4 * x.1 1 + 1),
        sq_nonneg (5 / 4 * x.1 1 - 1)]
    refine ⟨Real.arccos (5 / 4 * x.1 1) / Real.pi, ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
    · rw [div_le_one Real.pi_pos]
      exact Real.arccos_le_pi _
    · have hpi : Real.pi * (Real.arccos (5 / 4 * x.1 1) / Real.pi) =
          Real.arccos (5 / 4 * x.1 1) := by
        field_simp
      obtain ⟨c0, c1, c2⟩ := g2_coords (Real.arccos (5 / 4 * x.1 1) / Real.pi)
      refine ext_coords ?_ ?_ ?_
      · rw [c0, h0]
      · rw [c1, hpi, Real.cos_arccos hb.1 hb.2]
        ring
      · rw [c2, hpi, Real.sin_arccos,
          show 1 - (5 / 4 * x.1 1) ^ 2 = (5 / 4 * x.1 2) ^ 2 by linear_combination (-25 / 16) * hs,
          Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
        ring

/-- The points of `A1` on the equator are its ends `(1, 0, 0)` and `(-1, 0, 0)`; the other points
have `x₂ < 0` and `-1 < x₀ < 1`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
theorem A1_off_Z {x : S2} (hx : x ∈ A1) (hZ : x ∉ Z) :
    x.1 2 < 0 ∧ -1 < x.1 0 ∧ x.1 0 < 1 := by
  have hs := sq_add_sq_add_sq x
  rw [hx.1] at hs
  have h2 : x.1 2 < 0 := lt_of_le_of_ne hx.2 hZ
  refine ⟨h2, ?_, ?_⟩ <;> nlinarith [sq_nonneg (x.1 0 + 1), sq_nonneg (x.1 0 - 1)]

/-- `(x ∈ A1 ∧ A1 \ {x} preconnected) ↔ x ∈ A1 ∩ Z`: the endpoints of `A1` are its points on the
equator.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.1 (pdf p. 5).
-/
theorem mem_endpoints_A1 (x : S2) : (x ∈ A1 ∧ IsPreconnected (A1 \ {x})) ↔ (x ∈ A1 ∧ x ∈ Z) := by
  have e0 := g1_coords 0
  have e1 := g1_coords 1
  simp only [mul_zero, mul_one, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi,
    neg_zero] at e0 e1
  have m0 : g1 0 ∈ A1 := image_g1 ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have m1 : g1 1 ∈ A1 := image_g1 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  constructor
  · rintro ⟨hA, hc⟩
    refine ⟨hA, ?_⟩
    by_contra hZ
    obtain ⟨h2, hl, hr⟩ := A1_off_Z hA hZ
    have hU := hc.subset_left_of_subset_union (u := {y : S2 | x.1 0 < y.1 0})
      (v := {y : S2 | y.1 0 < x.1 0}) (isOpen_lt continuous_const (continuous_coord 0))
      (isOpen_lt (continuous_coord 0) continuous_const) ?_ ?_ ?_
    · have := hU ⟨m1, fun h => by
        have h' : (g1 1).1 0 = x.1 0 := congrArg (fun y : S2 => y.1 0) (Set.mem_singleton_iff.1 h)
        rw [e1.1] at h'
        linarith⟩
      have h' : x.1 0 < (g1 1).1 0 := this
      rw [e1.1] at h'
      linarith
    · rw [Set.disjoint_left]
      intro y h h'
      exact lt_asymm (show x.1 0 < y.1 0 from h) (show y.1 0 < x.1 0 from h')
    · rintro y ⟨hyA, hyx⟩
      rcases lt_trichotomy (y.1 0) (x.1 0) with h | h | h
      · exact Or.inr h
      · exfalso
        apply hyx
        have hy := sq_add_sq_add_sq y
        have hx := sq_add_sq_add_sq x
        rw [hyA.1] at hy
        rw [hA.1] at hx
        have hy2 : y.1 2 = x.1 2 := by nlinarith [hyA.2, hA.2]
        exact ext_coords h (by rw [hyA.1, hA.1]) hy2
      · exact Or.inl h
    · exact ⟨g1 0, ⟨m0, fun h => by
        have h' : (g1 0).1 2 = x.1 2 := congrArg (fun y : S2 => y.1 2) (Set.mem_singleton_iff.1 h)
        rw [e0.2.2] at h'
        linarith⟩, by
        show x.1 0 < (g1 0).1 0
        rw [e0.1]
        exact hr⟩
  · rintro ⟨hA, hZ⟩
    refine ⟨hA, ?_⟩
    have hs := sq_add_sq_add_sq x
    rw [hA.1, hZ] at hs
    have hx0 : x.1 0 = 1 ∨ x.1 0 = -1 := by
      have : (x.1 0 - 1) * (x.1 0 + 1) = 0 := by linear_combination hs
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hx0 with hx0 | hx0
    · have hx : x = g1 0 := ext_coords (by rw [hx0, e0.1]) (by rw [hA.1, e0.2.1])
        (by rw [hZ, e0.2.2])
      have : A1 \ {x} = g1 '' Set.Ioc 0 1 := by
        rw [← image_g1, hx]
        ext y
        constructor
        · rintro ⟨⟨t, ht, rfl⟩, hne⟩
          exact ⟨t, ⟨lt_of_le_of_ne ht.1 (fun h => hne (by rw [← h]; exact Set.mem_singleton _)),
            ht.2⟩, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          refine ⟨⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩, fun h => ht.1.ne' ?_⟩
          exact injOn_g1 ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ h
      rw [this]
      exact isPreconnected_Ioc.image _ continuous_g1.continuousOn
    · have hx : x = g1 1 := ext_coords (by rw [hx0, e1.1]) (by rw [hA.1, e1.2.1])
        (by rw [hZ, e1.2.2])
      have : A1 \ {x} = g1 '' Set.Ico 0 1 := by
        rw [← image_g1, hx]
        ext y
        constructor
        · rintro ⟨⟨t, ht, rfl⟩, hne⟩
          exact ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2
            (fun h => hne (by rw [h]; exact Set.mem_singleton _))⟩, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          refine ⟨⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩, fun h => ht.2.ne ?_⟩
          exact injOn_g1 ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ h
      rw [this]
      exact isPreconnected_Ico.image _ continuous_g1.continuousOn

/-- The points of `A2` off the equator have `x₂ > 0` and `-4/5 < x₁ < 4/5`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
theorem A2_off_Z {x : S2} (hx : x ∈ A2) (hZ : x ∉ Z) :
    0 < x.1 2 ∧ -4 / 5 < x.1 1 ∧ x.1 1 < 4 / 5 := by
  have hs := sq_add_sq_add_sq x
  rw [hx.1] at hs
  have h2 : 0 < x.1 2 := lt_of_le_of_ne hx.2 (Ne.symm hZ)
  refine ⟨h2, ?_, ?_⟩ <;> nlinarith [sq_nonneg (x.1 1 + 4 / 5), sq_nonneg (x.1 1 - 4 / 5)]

/-- `(x ∈ A2 ∧ A2 \ {x} preconnected) ↔ x ∈ A2 ∩ Z`: the endpoints of `A2` are its points on the
equator.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.1 (pdf p. 5).
-/
theorem mem_endpoints_A2 (x : S2) : (x ∈ A2 ∧ IsPreconnected (A2 \ {x})) ↔ (x ∈ A2 ∧ x ∈ Z) := by
  have e0 := g2_coords 0
  have e1 := g2_coords 1
  simp only [mul_zero, mul_one, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi] at e0 e1
  have m0 : g2 0 ∈ A2 := image_g2 ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have m1 : g2 1 ∈ A2 := image_g2 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  constructor
  · rintro ⟨hA, hc⟩
    refine ⟨hA, ?_⟩
    by_contra hZ
    obtain ⟨h2, hl, hr⟩ := A2_off_Z hA hZ
    have hU := hc.subset_left_of_subset_union (u := {y : S2 | x.1 1 < y.1 1})
      (v := {y : S2 | y.1 1 < x.1 1}) (isOpen_lt continuous_const (continuous_coord 1))
      (isOpen_lt (continuous_coord 1) continuous_const) ?_ ?_ ?_
    · have := hU ⟨m1, fun h => by
        have h' : (g2 1).1 1 = x.1 1 := congrArg (fun y : S2 => y.1 1) (Set.mem_singleton_iff.1 h)
        rw [e1.2.1] at h'
        linarith⟩
      have h' : x.1 1 < (g2 1).1 1 := this
      rw [e1.2.1] at h'
      linarith
    · rw [Set.disjoint_left]
      intro y h h'
      exact lt_asymm (show x.1 1 < y.1 1 from h) (show y.1 1 < x.1 1 from h')
    · rintro y ⟨hyA, hyx⟩
      rcases lt_trichotomy (y.1 1) (x.1 1) with h | h | h
      · exact Or.inr h
      · exfalso
        apply hyx
        have hy := sq_add_sq_add_sq y
        have hx := sq_add_sq_add_sq x
        rw [hyA.1] at hy
        rw [hA.1] at hx
        have hy2 : y.1 2 = x.1 2 := by nlinarith [hyA.2, hA.2]
        exact ext_coords (by rw [hyA.1, hA.1]) h hy2
      · exact Or.inl h
    · exact ⟨g2 0, ⟨m0, fun h => by
        have h' : (g2 0).1 2 = x.1 2 := congrArg (fun y : S2 => y.1 2) (Set.mem_singleton_iff.1 h)
        rw [e0.2.2] at h'
        linarith⟩, by
        show x.1 1 < (g2 0).1 1
        rw [e0.2.1]
        linarith⟩
  · rintro ⟨hA, hZ⟩
    refine ⟨hA, ?_⟩
    have hs := sq_add_sq_add_sq x
    rw [hA.1, hZ] at hs
    have hx1 : x.1 1 = 4 / 5 ∨ x.1 1 = -4 / 5 := by
      have : (x.1 1 - 4 / 5) * (x.1 1 + 4 / 5) = 0 := by linear_combination hs
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hx1 with hx1 | hx1
    · have hx : x = g2 0 := ext_coords (by rw [hA.1, e0.1]) (by rw [hx1, e0.2.1])
        (by rw [hZ, e0.2.2])
      have : A2 \ {x} = g2 '' Set.Ioc 0 1 := by
        rw [← image_g2, hx]
        ext y
        constructor
        · rintro ⟨⟨t, ht, rfl⟩, hne⟩
          exact ⟨t, ⟨lt_of_le_of_ne ht.1 (fun h => hne (by rw [← h]; exact Set.mem_singleton _)),
            ht.2⟩, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          refine ⟨⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩, fun h => ht.1.ne' ?_⟩
          exact injOn_g2 ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ h
      rw [this]
      exact isPreconnected_Ioc.image _ continuous_g2.continuousOn
    · have hx : x = g2 1 := ext_coords (by rw [hA.1, e1.1]) (by rw [hx1, e1.2.1]; norm_num)
        (by rw [hZ, e1.2.2])
      have : A2 \ {x} = g2 '' Set.Ico 0 1 := by
        rw [← image_g2, hx]
        ext y
        constructor
        · rintro ⟨⟨t, ht, rfl⟩, hne⟩
          exact ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2
            (fun h => hne (by rw [h]; exact Set.mem_singleton _))⟩, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          refine ⟨⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩, fun h => ht.2.ne ?_⟩
          exact injOn_g2 ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ h
      rw [this]
      exact isPreconnected_Ico.image _ continuous_g2.continuousOn

/-- The parametrisation `z ↦ (Re z, Im z, 0)` of the equator.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
noncomputable def fZ (z : Circle) : S2 :=
  mkPt (z : ℂ).re (z : ℂ).im 0 (by
    have h := Complex.sq_norm (z : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h
    linear_combination -h)

/-- `fZ` is a topological embedding onto the equator.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
theorem fZ_isEmbedding : Topology.IsEmbedding fZ ∧ Set.range fZ = Z := by
  have hc : ∀ z, (fZ z).1 0 = (z : ℂ).re ∧ (fZ z).1 1 = (z : ℂ).im ∧ (fZ z).1 2 = 0 := fun z =>
    mkPt_coords' _ _ _ _
  refine ⟨?_, ?_⟩
  · refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · unfold fZ mkPt
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i => ?_)) _
      fin_cases i
      · exact Complex.continuous_re.comp continuous_subtype_val
      · exact Complex.continuous_im.comp continuous_subtype_val
      · exact continuous_const
    · intro z w h
      have h0 := congrArg (fun x : S2 => x.1 0) h
      have h1 := congrArg (fun x : S2 => x.1 1) h
      simp only [(hc z).1, (hc w).1, (hc z).2.1, (hc w).2.1] at h0 h1
      exact Subtype.ext (Complex.ext h0 h1)
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (hc z).2.2
    · intro hx
      have hs := sq_add_sq_add_sq x
      rw [show x.1 2 = 0 from hx] at hs
      have hw : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ = 1 := by
        have h := Complex.sq_norm (⟨x.1 0, x.1 1⟩ : ℂ)
        rw [Complex.normSq_apply] at h
        simp only at h
        have hn := norm_nonneg (⟨x.1 0, x.1 1⟩ : ℂ)
        nlinarith
      refine ⟨⟨⟨x.1 0, x.1 1⟩, mem_sphere_zero_iff_norm.2 hw⟩, ?_⟩
      refine ext_coords ?_ ?_ ?_
      · exact (hc _).1
      · exact (hc _).2.1
      · exact ((hc _).2.2).trans (show x.1 2 = 0 from hx).symm

/-- The ladybug configuration on the equator: the circle `Z`, the arcs `A1` (first) and `A2`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
noncomputable def D : Khovanov.ResolutionConfiguration where
  circles := {Z}
  finite_circles := Set.finite_singleton Z
  isEmbedding_circles C hC := by
    rw [Set.mem_singleton_iff.1 hC]
    exact ⟨fZ, fZ_isEmbedding⟩
  pairwiseDisjoint_circles := Set.pairwiseDisjoint_singleton _ _
  index := 2
  arcs := ![A1, A2]
  isEmbedding_arcs i := by
    fin_cases i
    · refine ⟨g1 ∘ (↑), (Continuous.isClosedEmbedding (continuous_g1.comp continuous_subtype_val)
        fun s t h => Subtype.ext (injOn_g1 s.2 t.2 h)).isEmbedding, ?_⟩
      rw [Set.range_comp, Subtype.range_coe]
      exact image_g1
    · refine ⟨g2 ∘ (↑), (Continuous.isClosedEmbedding (continuous_g2.comp continuous_subtype_val)
        fun s t h => Subtype.ext (injOn_g2 s.2 t.2 h)).isEmbedding, ?_⟩
      rw [Set.range_comp, Subtype.range_coe]
      exact image_g2
  pairwise_disjoint_arcs i j hij := by
    have hd : Disjoint A1 A2 := by
      rw [Set.disjoint_left]
      rintro x ⟨h1, h2⟩ ⟨h0, h2'⟩
      have hs := sq_add_sq_add_sq x
      rw [h0, h1, le_antisymm h2 h2'] at hs
      norm_num at hs
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij
  inter_eq_endpoints := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Fin.exists_fin_two, Set.sUnion_singleton,
      Set.mem_sep_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mem_endpoints_A1, mem_endpoints_A2]
    tauto

/-- The circles of `D` are the single circle `Z`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
theorem circles_D : D.circles = {Z} := rfl

/-- On the equator less the endpoints of `A1`, the component of a point with `x₁ > 0` stays in
`x₁ > 0`, and that of a point with `x₁ < 0` in `x₁ < 0`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
theorem component_sign (S : Set S2) (hS : ∀ w ∈ S, w.1 1 ≠ 0) {x : S2} (hx : x ∈ S) :
    (0 < x.1 1 → connectedComponentIn S x ⊆ {w | 0 < w.1 1}) ∧
      (x.1 1 < 0 → connectedComponentIn S x ⊆ {w | w.1 1 < 0}) := by
  have hcov : connectedComponentIn S x ⊆ {w : S2 | 0 < w.1 1} ∪ {w : S2 | w.1 1 < 0} := by
    intro w hw
    rcases lt_or_gt_of_ne (hS w (connectedComponentIn_subset _ _ hw)) with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hd : Disjoint {w : S2 | 0 < w.1 1} {w : S2 | w.1 1 < 0} := by
    rw [Set.disjoint_left]
    intro w h h'
    exact lt_asymm (show 0 < w.1 1 from h) (show w.1 1 < 0 from h')
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_lt continuous_const (continuous_coord 1))
      (isOpen_lt (continuous_coord 1) continuous_const) hd hcov
      ⟨x, mem_connectedComponentIn hx, h⟩
  · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_lt (continuous_coord 1) continuous_const)
      (isOpen_lt continuous_const (continuous_coord 1)) hd.symm (Set.union_comm _ _ ▸ hcov)
      ⟨x, mem_connectedComponentIn hx, h⟩

/-- `D` is a ladybug configuration: index 2, basic, the single circle `Z`, and the two endpoints
`(3/5, ±4/5, 0)` of `A2` lie on different components of `Z` less the endpoints `(±1, 0, 0)` of
`A1` (the open upper and lower halves of the equator).
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
-/
theorem isLadybug_D : D.IsLadybug := by
  have e0 := g1_coords 0
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, neg_zero] at e0
  have m0 : g1 0 ∈ A1 := image_g1 ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  refine ⟨rfl, ?_, Z, rfl, ?_⟩
  · intro C hC
    rw [Set.mem_singleton_iff.1 hC]
    exact ⟨⟨0, show 0 < 2 by norm_num⟩, g1 0, e0.2.2, by
      show g1 0 ∈ A1
      exact m0⟩
  · intro x hx y hy hxy hcomp
    have hx' : x ∈ A2 ∧ x ∈ Z := (mem_endpoints_A2 x).1 hx
    have hy' : y ∈ A2 ∧ y ∈ Z := (mem_endpoints_A2 y).1 hy
    have hS : ∀ w ∈ Z \ {p ∈ D.arcs ⟨0, show 0 < 2 by norm_num⟩ |
        IsPreconnected (D.arcs ⟨0, show 0 < 2 by norm_num⟩ \ {p})}, w.1 1 ≠ 0 := by
      rintro w ⟨hwZ, hw⟩ h1
      exact hw ((mem_endpoints_A1 w).2 ⟨⟨h1, le_of_eq hwZ⟩, hwZ⟩)
    have hmem : ∀ w, w ∈ A2 ∧ w ∈ Z → w ∈ Z \ {p ∈ D.arcs ⟨0, show 0 < 2 by norm_num⟩ |
        IsPreconnected (D.arcs ⟨0, show 0 < 2 by norm_num⟩ \ {p})} := by
      rintro w ⟨hwA, hwZ⟩
      refine ⟨hwZ, fun h => ?_⟩
      have hs := sq_add_sq_add_sq w
      have h1 : w.1 1 = 0 := h.1.1
      rw [hwA.1, h1, show w.1 2 = 0 from hwZ] at hs
      norm_num at hs
    have hsq : ∀ w, w ∈ A2 ∧ w ∈ Z → w.1 1 = 4 / 5 ∨ w.1 1 = -4 / 5 := by
      rintro w ⟨hwA, hwZ⟩
      have hs := sq_add_sq_add_sq w
      rw [hwA.1, show w.1 2 = 0 from hwZ] at hs
      have : (w.1 1 - 4 / 5) * (w.1 1 + 4 / 5) = 0 := by linear_combination hs
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hyc : y ∈ connectedComponentIn _ x := hcomp ▸ mem_connectedComponentIn (hmem y hy')
    have hne : x.1 1 ≠ y.1 1 := by
      intro h
      apply hxy
      exact ext_coords (by rw [hx'.1.1, hy'.1.1]) h (by rw [show x.1 2 = 0 from hx'.2,
        show y.1 2 = 0 from hy'.2])
    rcases hsq x hx' with h | h
    · have := (component_sign _ hS (hmem x hx')).1 (by rw [h]; norm_num) hyc
      have hy1 : 0 < y.1 1 := this
      rcases hsq y hy' with h' | h'
      · exact hne (h.trans h'.symm)
      · rw [h'] at hy1
        norm_num at hy1
    · have := (component_sign _ hS (hmem x hx')).2 (by rw [h]; norm_num) hyc
      have hy1 : y.1 1 < 0 := this
      rcases hsq y hy' with h' | h'
      · rw [h'] at hy1
        norm_num at hy1
      · exact hne (h.trans h'.symm)

end LadybugEquator
