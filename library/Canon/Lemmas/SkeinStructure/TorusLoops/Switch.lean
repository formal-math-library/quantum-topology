/-
The crossing relation for toroidal closures of braids.
-/
import Canon.Lemmas.Skein.LensSpace.Shell
import Canon.Lemmas.SkeinStructure.CrossingWindow.Triple
import Canon.Lemmas.SkeinStructure.TorusLoops.AxisGroup
import Canon.Lemmas.SkeinStructure.TorusLoops.Switch.Loop

/-!
# The crossing relation of a letter in toroidal closures

A word followed by a letter, by its inverse, or by nothing is moved to three loops which in the
last unit of depth show the two crossings and the smoothing in the windows of one chart of the
thickened torus; the crossing relation of the window gives that of the closures.

## Main results

* `SkeinStructure.TorusLoops.closure_switch`: the relation for a generator inside a braid.
* `SkeinStructure.TorusLoops.value_switch`: the relation for the braids round an axis.
-/

open Braid Set Filter Topology Skein
open Homfly.LoopBands (angle)
open SkeinStructure.CrossingWindow (radius six_le_radius point strandSign IsWindowed windowSet)
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.TorusLoops.Switch

variable {n : ℕ} {o : Fin n} {i : Fin (n - 1)} {v : List (Fin (n - 1) × Bool)}

/-- The chart of the window: the first angle scaled by the width, the second by the window, the
height by a third of the gap of the slots. -/
def chart (v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (a : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : (Circle × Circle) × ℝ :=
  Lens.torusCover (point (a * p 0) (windowAngle v (p 1)) (midLog i + halfGap i / 3 * p 2))

/-- The chart in coordinates. -/
theorem chart_apply (v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (a : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    chart v i a p = ((Circle.exp (a * p 0), Circle.exp (windowAngle v (p 1))),
      midLog i + halfGap i / 3 * p 2) := by
  rw [chart, Lens.torusCover_apply]
  rfl

/-- The linear part of the chart. -/
def chartLinear (v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (a : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => point (a * p 0) (angleScale v * p 1) (halfGap i / 3 * p 2)
      map_add' := fun p q => by
        ext k
        fin_cases k <;> simp [point] <;> ring
      map_smul' := fun c p => by
        ext k
        fin_cases k <;> simp [point] <;> ring }

/-- The affine part of the chart. -/
theorem point_eq_linear_add (v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (a : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    point (a * p 0) (windowAngle v (p 1)) (midLog i + halfGap i / 3 * p 2) =
      chartLinear v i a p + point 0 (centreAngle v) (midLog i) := by
  ext k
  fin_cases k <;> simp [chartLinear, point, windowAngle] <;> ring

/-- The linear part has positive determinant. -/
theorem det_chartLinear_pos (v : List (Fin (n - 1) × Bool)) (hi : 0 < i.val) {a : ℝ}
    (ha : 0 < a) : 0 < LinearMap.det
      (chartLinear v i a : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe, chartLinear]
  simp [point]
  have := angleScale_pos v
  have := halfGap_pos hi
  positivity

/-- The chart is smooth. -/
theorem contMDiff_chart (v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (a : ℝ) :
    ContMDiff (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ (chart v i a) := by
  refine Lens.contMDiff_torusCover.comp ?_
  simp only [point_eq_linear_add]
  exact ((chartLinear v i a).contDiff.add contDiff_const).contMDiff

/-- The chart preserves orientation. -/
theorem preserves_chart (v : List (Fin (n - 1) × Bool)) (hi : 0 < i.val) {a : ℝ} (ha : 0 < a) :
    (Manifold.Orientation.euclidean 3).Preserves
      (thickenedOrientation Surface.torusOrientation) (chart v i a) := by
  intro x
  set A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p =>
    point (a * p 0) (windowAngle v (p 1)) (midLog i + halfGap i / 3 * p 2) with hA
  have hA' : A = fun p => chartLinear v i a p + point 0 (centreAngle v) (midLog i) :=
    funext fun p => point_eq_linear_add v i a p
  have hd : 0 < (fderiv ℝ A x).det := by
    rw [hA', fderiv_add_const, ContinuousLinearMap.fderiv]
    exact det_chartLinear_pos v hi ha
  refine Manifold.Orientation.PreservesAt.comp (g := Lens.torusCover) (f := A)
    (Lens.preserves_torusCover (A x))
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hd)
    (Lens.contMDiff_torusCover.mdifferentiableAt (by simp)) ?_
  rw [hA']
  exact ((chartLinear v i a).differentiableAt.add_const _).mdifferentiableAt

/-- A small scale. -/
theorem scale_mul_lt {a : ℝ} (ha : 0 ≤ a) (ha' : a * (3 * radius + 4) ≤ 1 / n) :
    a * (2 * (radius + 2)) < 2 * Real.pi := by
  have := six_le_radius
  have h1 : (1 / n : ℝ) ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    · rw [div_le_one (by exact_mod_cast h)]
      exact_mod_cast h
  have h2 := mul_le_mul_of_nonneg_left (show 2 * (radius + 2) ≤ 3 * radius + 4 by linarith) ha
  have := Real.two_le_pi
  linarith

/-- Two numbers in one interval shorter than a period with the same point on the circle are
equal. -/
theorem eq_of_exp_eq {x y : ℝ} (h : Circle.exp x = Circle.exp y) (hlt : |x - y| < 2 * Real.pi) :
    x = y := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  rw [hk, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
  have h1 : |(k : ℝ)| < 1 :=
    lt_of_mul_lt_mul_right (by rwa [one_mul]) Real.two_pi_pos.le
  rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h1
  rw [hk, h1, Int.cast_zero, zero_mul, add_zero]

/-- The chart is injective on the window. -/
theorem injOn_chart (v : List (Fin (n - 1) × Bool)) (hi : 0 < i.val) {a : ℝ} (ha : 0 < a)
    (ha' : a * (3 * radius + 4) ≤ 1 / n) :
    InjOn (chart v i a) CrossingWindow.window := by
  rintro p ⟨p0, p1, -⟩ q ⟨q0, q1, -⟩ h
  rw [chart_apply, chart_apply, Prod.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have d0 : |p 0 - q 0| ≤ 2 * (radius + 2) := (abs_sub _ _).trans (by linarith)
  have d1 : |p 1 - q 1| ≤ 2 * (radius + 1) := (abs_sub _ _).trans (by linarith)
  have e0 : p 0 = q 0 := mul_left_cancel₀ ha.ne' <| eq_of_exp_eq h0 <| by
    rw [← mul_sub, abs_mul, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left d0 ha.le).trans_lt (scale_mul_lt ha.le ha')
  have e1 : p 1 = q 1 := by
    have h := eq_of_exp_eq h1 (by
      rw [windowAngle, windowAngle, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
        abs_of_pos (angleScale_pos v)]
      refine (mul_le_mul_of_nonneg_left d1 (angleScale_pos v).le).trans_lt ?_
      linarith [two_mul_angleScale_mul_lt v])
    exact mul_left_cancel₀ (angleScale_pos v).ne' (add_left_cancel h)
  have e2 : p 2 = q 2 :=
    mul_left_cancel₀ (div_ne_zero (halfGap_pos hi).ne' three_ne_zero) (add_left_cancel h2)
  ext k
  fin_cases k <;> assumption

/-- The slot at the top of the crossing and the other one, before the word. -/
def crossSlot (v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (w : Fin 2) : Fin n :=
  (strandPerm v).symm (if w = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val, by omega⟩)

/-- The position of the slot after the word. -/
theorem strandPerm_crossSlot (v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) :
    ((strandPerm v) (crossSlot v i 0)).val = i.val + 1 ∧
      ((strandPerm v) (crossSlot v i 1)).val = i.val := by
  simp [crossSlot]

/-- The slots of a crossing are not the axis. -/
theorem crossSlot_ne (hi : 0 < i.val) (ho : o.val = 0) (hv : strandPerm v o = o) (w : Fin 2) :
    crossSlot v i w ≠ o := fun h => by
  have := strandPerm_crossSlot v i
  fin_cases w <;> simp only [Fin.zero_eta, Fin.mk_one] at h <;> rw [h, hv] at this <;> omega

/-- A slot which is not one of the two is at neither position. -/
theorem not_pair_of_ne {a : Fin n} (h : ∀ w, a ≠ crossSlot v i w) :
    (strandPerm v a).val ≠ i.val ∧ (strandPerm v a).val ≠ i.val + 1 := by
  have hs := strandPerm_crossSlot v i
  exact ⟨fun e => h 1 ((strandPerm v).injective (Fin.ext (e.trans hs.2.symm))),
    fun e => h 0 ((strandPerm v).injective (Fin.ext (e.trans hs.1.symm)))⟩

/-- The slot `a` at the angle `φ` is in a window. -/
def InWindow (v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (a : Fin n) (φ : ℝ) : Prop :=
  ∃ w θ, |θ| < radius ∧ φ = windowAngle v θ ∧ a = crossSlot v i w

/-- A point of the last unit which is in no window has the same coordinates in both crossings. -/
theorem pairCoord_cross_eq {φ : ℝ} {a : Fin n} (hw : ¬InWindow v i a φ) {c : ℝ} :
    pairCoord i (crossDir c) (crossHeight i 1) (strandPerm v a) (depth v φ - v.length) =
      pairCoord i (crossDir c) (crossHeight i (-1)) (strandPerm v a) (depth v φ - v.length) := by
  set s := depth v φ - v.length with hs
  by_cases hhill : hill (windowTime s) = 0
  · simp [pairCoord, crossHeight, hhill]
  · have hlt : |windowTime s| < radius := by
      by_contra hle
      exact hhill (hill_of_one_le (by linarith [six_le_radius, not_lt.1 hle]))
    have hφ : φ = windowAngle v (windowTime s) := by
      rw [hs, windowTime_depth_sub, windowAngle, mul_div_cancel₀ _ (angleScale_pos v).ne',
        add_sub_cancel]
    obtain ⟨h1, h2⟩ := not_pair_of_ne (v := v) (i := i) fun w hw' =>
      hw ⟨w, windowTime s, hlt, hφ, hw'⟩
    rw [pairCoord_other h1 h2, pairCoord_other h1 h2]

/-- The three loops near a letter at the end of a word. -/
structure Setting (v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (o : Fin n) (c : ℝ) : Prop
    where
  /-- The letter does not touch the axis. -/
  pos : 0 < i.val
  /-- The axis is the first slot. -/
  axis : o.val = 0
  /-- The word fixes the axis. -/
  fix : strandPerm v o = o
  /-- The scale is positive. -/
  scale_pos : 0 < c
  /-- The scale is small. -/
  scale_le : c * (3 * radius + 4) ≤ 1 / n

variable {c : ℝ}

/-- The letter at the end keeps the axis. -/
theorem Setting.fix_append (h : Setting v i o c) (b : Bool) :
    strandPerm (v ++ [(i, b)]) o = o := by
  rw [strandPerm_append_singleton, Equiv.Perm.mul_apply, h.fix]
  exact Fin.ext (adjSwap_val_other i (by have := h.pos; have := h.axis; omega)
    (by have := h.axis; omega))

/-- The scale is at most one. -/
theorem Setting.scale_le_one (h : Setting v i o c) : c ≤ 1 := by
  have h1 : (1 / n : ℝ) ≤ 1 := by
    have : 1 ≤ n := by have := i.isLt; omega
    rw [div_le_one (by positivity)]
    exact_mod_cast this
  nlinarith [h.scale_le, h.scale_pos, six_le_radius]

/-- The radii of the crossing loop of sign `ζ`. -/
abbrev crossR (v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (c ζ : ℝ) : Fin n → ℝ → ℝ :=
  pathLoopR (strandPerm (v ++ [(i, true)])) (wordPath v i (crossDir c) (crossHeight i ζ))
    (v.length + 1)

/-- The heights of the crossing loop of sign `ζ`. -/
abbrev crossZ (v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (c ζ : ℝ) : Fin n → ℝ → ℝ :=
  pathLoopZ (strandPerm (v ++ [(i, true)])) (wordPath v i (crossDir c) (crossHeight i ζ))
    (v.length + 1)

/-- The radii of the smoothing loop. -/
abbrev smoothR (v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (c : ℝ) : Fin n → ℝ → ℝ :=
  pathLoopR (strandPerm v) (wordPath v i (smoothDir c) (smoothHeight i)) (v.length + 1)

/-- The heights of the smoothing loop. -/
abbrev smoothZ (v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (c : ℝ) : Fin n → ℝ → ℝ :=
  pathLoopZ (strandPerm v) (wordPath v i (smoothDir c) (smoothHeight i)) (v.length + 1)

/-- The paths of a crossing loop. -/
theorem Setting.braidPath_cross (h : Setting v i o c) {ζ : ℝ} (hζ : |ζ| = 1) :
    IsBraidPath (strandPerm (v ++ [(i, true)])) (wordPath v i (crossDir c) (crossHeight i ζ))
      (v.length + 1) :=
  isBraidPath_cross h.pos true (isPairShape_cross h.pos h.scale_pos.le h.scale_le hζ)

/-- The paths of the smoothing loop. -/
theorem Setting.braidPath_smooth (h : Setting v i o c) :
    IsBraidPath (strandPerm v) (wordPath v i (smoothDir c) (smoothHeight i)) (v.length + 1) :=
  isBraidPath_smooth h.pos (isPairShape_smooth h.pos h.scale_pos.le h.scale_le)

/-- A crossing loop is a loop of configurations. -/
theorem Setting.confLoop_cross (h : Setting v i o c) {ζ : ℝ} (hζ : |ζ| = 1) :
    IsConfLoop (strandPerm (v ++ [(i, true)])) (crossR v i c ζ) (crossZ v i c ζ) :=
  isConfLoop_pairLoop (h.braidPath_cross hζ) h.pos
    (isPairShape_cross h.pos h.scale_pos.le h.scale_le hζ) h.scale_pos
    fun _ hs => le_abs_crossDir h.pos h.scale_pos.le hζ hs

/-- The smoothing loop is a loop of configurations. -/
theorem Setting.confLoop_smooth (h : Setting v i o c) :
    IsConfLoop (strandPerm v) (smoothR v i c) (smoothZ v i c) :=
  isConfLoop_pairLoop h.braidPath_smooth h.pos
    (isPairShape_smooth h.pos h.scale_pos.le h.scale_le) h.scale_pos
    fun _ hs => le_abs_smoothDir h.pos h.scale_pos.le hs

/-- A crossing loop and the smoothing loop agree outside the windows. -/
theorem Setting.rel_agree (h : Setting v i o c) {a : Fin n} (ha : a ≠ o) {φ : ℝ}
    (hlo : windowAngle v radius - 2 * Real.pi ≤ φ) (hhi : φ < windowAngle v radius)
    (hw : ¬InWindow v i a φ) :
    ∀ᶠ ψ in 𝓝 φ, rel o (crossR v i c 1) (crossZ v i c 1) a ψ =
      rel o (smoothR v i c) (smoothZ v i c) a ψ := by
  have hμ := angleScale_pos v
  have hR := six_le_radius
  have hwin : ∀ {θ : ℝ}, |θ| ≤ radius + 1 →
      0 ≤ windowAngle v θ ∧ windowAngle v θ ≤ 2 * Real.pi :=
    fun hθ => ⟨(windowAngle_mem v hθ).1.1, (windowAngle_mem v hθ).1.2⟩
  have hiff : ∀ ψ, (windowTime (depth v ψ - v.length) ≤ -(3 / 2) ↔
      ψ ≤ windowAngle v (-(3 / 2))) ∧ (3 / 2 ≤ windowTime (depth v ψ - v.length) ↔
      windowAngle v (3 / 2) ≤ ψ) := fun ψ => by
    rw [windowTime_depth_sub, div_le_iff₀ hμ, le_div_iff₀ hμ, windowAngle, windowAngle]
    constructor <;> constructor <;> intro <;> linarith
  by_cases hnear : φ < windowAngle v (-(3 / 2))
  · have hlo' : windowAngle v (3 / 2) - 2 * Real.pi < φ := by
      simp only [windowAngle] at hlo ⊢
      nlinarith
    have hcross := h.confLoop_cross (ζ := 1) abs_one
    have hsm := h.confLoop_smooth
    filter_upwards [Ioo_mem_nhds hlo' hnear] with ψ hψ
    rcases le_or_gt 0 ψ with h0 | h0
    · have hI : ψ ∈ Icc 0 (2 * Real.pi) := ⟨h0, hψ.2.le.trans (hwin (by
        rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith)).2⟩
      rcases le_or_gt (depth v ψ) v.length with hd | hd
      · rw [rel_eq_of_word (h.braidPath_cross abs_one) h.pos
            (isPairShape_cross h.pos h.scale_pos.le h.scale_le abs_one) a hI hd,
          rel_eq_of_word h.braidPath_smooth h.pos
            (isPairShape_smooth h.pos h.scale_pos.le h.scale_le) a hI hd]
      · obtain ⟨e1, e2⟩ := shapes_before i c 1 ((hiff ψ).1.2 hψ.2.le)
        rw [rel_eq_of_pair (h.braidPath_cross abs_one) h.pos h.axis h.fix ha hI hd.le,
          rel_eq_of_pair h.braidPath_smooth h.pos h.axis h.fix ha hI hd.le]
        simp only [pairCoord, e1, e2]
    · set ψ' := ψ + 2 * Real.pi with hψ'
      have h32 : windowAngle v (3 / 2) ≤ ψ' := by linarith [hψ.1]
      have hI : ψ' ∈ Icc 0 (2 * Real.pi) := ⟨le_trans (hwin (by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith)).1 h32, by linarith⟩
      have hd : (v.length : ℝ) ≤ depth v ψ' := by
        have := (hiff ψ').2.2 h32
        rw [windowTime, le_div_iff₀ windowScale_pos.1] at this
        linarith [windowScale_pos.1]
      have hπ := h.fix_append true
      have key : ∀ {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsConfLoop π r z → π o = o →
          rel o r z a ψ = rel o r z (π.symm a) ψ' := fun {π r z} hc hfix => by
        have h' := rel_add_turns hc hfix (π.symm a) ψ 1
        rw [zpow_one, Equiv.apply_symm_apply, Int.cast_one, one_mul] at h'
        rw [hψ', h']
      rw [key hcross hπ, key hsm h.fix,
        rel_eq_of_pair (h.braidPath_cross abs_one) h.pos h.axis h.fix (fun h' => ha (by
          rw [← (strandPerm (v ++ [(i, true)])).apply_symm_apply a, h', hπ])) hI hd,
        rel_eq_of_pair h.braidPath_smooth h.pos h.axis h.fix (fun h' => ha (by
          rw [← (strandPerm v).apply_symm_apply a, h', h.fix])) hI hd]
      have hk : strandPerm v ((strandPerm (v ++ [(i, true)])).symm a) =
          BraidGroup.adjSwap n i a := by
        have := (strandPerm (v ++ [(i, true)])).apply_symm_apply a
        conv_rhs => rw [← this]
        rw [strandPerm_append_singleton, Equiv.Perm.mul_apply, adjSwap_adjSwap]
      rw [hk, Equiv.apply_symm_apply]
      obtain ⟨e1, e2⟩ := shapes_after i c 1 ((hiff ψ').2.2 h32)
      set s := depth v ψ' - v.length
      by_cases ha1 : a.val = i.val
      · rw [pairCoord_upper (adjSwap_val_left i ha1), pairCoord_lower ha1, e1, e2, sub_eq_add_neg]
      by_cases ha2 : a.val = i.val + 1
      · rw [pairCoord_lower (adjSwap_val_right i ha2), pairCoord_upper ha2, e1, e2, sub_neg_eq_add,
          neg_neg]
      have hsw : BraidGroup.adjSwap n i a = a := Fin.ext (adjSwap_val_other i ha1 ha2)
      rw [hsw, pairCoord_other ha1 ha2, pairCoord_other ha1 ha2]
  · have hlo' : windowAngle v (-radius) < φ := by
      refine lt_of_lt_of_le ?_ (not_lt.1 hnear)
      simp only [windowAngle]
      nlinarith
    have hne : ∀ w, a ≠ crossSlot v i w := fun w hw' => hw ⟨w, (φ - centreAngle v) / angleScale v,
      by
        rw [abs_lt, lt_div_iff₀ hμ, div_lt_iff₀ hμ]
        simp only [windowAngle] at hlo' hhi
        constructor <;> linarith,
      by rw [windowAngle, mul_div_cancel₀ _ hμ.ne', add_sub_cancel], hw'⟩
    obtain ⟨h1, h2⟩ := not_pair_of_ne hne
    filter_upwards [Ioo_mem_nhds hlo' hhi] with ψ hψ
    have hR' : |(ψ - centreAngle v) / angleScale v| ≤ radius + 1 := by
      rw [abs_le, le_div_iff₀ hμ, div_le_iff₀ hμ]
      simp only [mem_Ioo, windowAngle] at hψ
      constructor <;> linarith [hψ.1, hψ.2]
    have hψ' : windowAngle v ((ψ - centreAngle v) / angleScale v) = ψ := by
      rw [windowAngle, mul_div_cancel₀ _ hμ.ne', add_sub_cancel]
    obtain ⟨hI, hd⟩ := windowAngle_mem v hR'
    rw [hψ'] at hI hd
    rw [rel_eq_of_pair (h.braidPath_cross abs_one) h.pos h.axis h.fix ha hI hd,
      rel_eq_of_pair h.braidPath_smooth h.pos h.axis h.fix ha hI hd, pairCoord_other h1 h2,
      pairCoord_other h1 h2]

variable {R : Type*} [CommRing R]

/-- The class of the closure of a word from a homotopic loop of a good width. -/
theorem closure_eq_mk (a z δ : R) {w : List (Fin (n - 1) × Bool)} {π : Equiv.Perm (Fin n)}
    {r z' : Fin n → ℝ → ℝ} (hπ : strandPerm w = π)
    (hh : ConfHomotopic (strandPerm w) (fun k θ => (ClosedBraid.strandPos w k θ).1)
      (fun k θ => (ClosedBraid.strandPos w k θ).2) r z')
    (h : IsConfLoop π r z') (h0 : π o = o) {ε : ℝ} (hε : IsTorusWidth o r z' ε) :
    closure a z δ o (BraidGroup.mk n (FreeGroup.mk w)) =
      Homfly.FramedSkein.mk _ a z δ _ (isBandFamily h h0 hε (isAxisBase_axisCycleMin h0)) := by
  subst hπ
  rw [closure, braidClass_mk, wordAxisClass, dif_pos h0,
    torusClass_eq_of_confHomotopic hh (ClosedBraid.isConfLoop_strandPos w) h h0,
    ← mk_eq_torusClass h h0 hε]
  rfl

/-- The bands of a pair loop through the windows. -/
theorem Setting.band_window (h : Setting v i o c) {π : Equiv.Perm (Fin n)} {X V : ℝ → ℝ}
    (hq : IsBraidPath π (wordPath v i X V) (v.length + 1))
    (hc : IsConfLoop π (pathLoopR π (wordPath v i X V) (v.length + 1))
      (pathLoopZ π (wordPath v i X V) (v.length + 1)))
    (hπ : π o = o) {k : Fin n} {u θ : ℝ} {l : ℤ} (hθ : |θ| ≤ radius + 1)
    (hu : angle π k u = windowAngle v θ + l * (2 * Real.pi)) (ha : (π ^ l) k ≠ o) (s : ℝ) :
    band o π (pathLoopR π (wordPath v i X V) (v.length + 1))
        (pathLoopZ π (wordPath v i X V) (v.length + 1)) (c / 2) k (u, s) =
      ((Circle.exp ((pairCoord i X V (strandPerm v ((π ^ l) k)) (1 / 2 + windowScale * θ)).2 +
        c / 2 * s), Circle.exp (windowAngle v θ)),
        (pairCoord i X V (strandPerm v ((π ^ l) k)) (1 / 2 + windowScale * θ)).1) := by
  obtain ⟨hI, hd⟩ := windowAngle_mem v hθ
  rw [band_eq_slotPoint hc hπ hu, slotPoint_of_pair hq h.pos h.axis h.fix ha hI hd,
    depth_windowAngle, add_sub_cancel_left]

/-- **The crossing relation at the end of a word.** -/
theorem closure_append_switch (a z δ : R) (v : List (Fin (n - 1) × Bool)) (hi : 0 < i.val)
    (ho : o.val = 0) (hv : strandPerm v o = o) :
    closure a z δ o (BraidGroup.mk n (FreeGroup.mk (v ++ [(i, true)]))) -
        closure a z δ o (BraidGroup.mk n (FreeGroup.mk (v ++ [(i, false)]))) =
      z • closure a z δ o (BraidGroup.mk n (FreeGroup.mk v)) := by
  have hR := six_le_radius
  have hn : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  -- the scale
  obtain ⟨ε₀, hε₀⟩ := exists_torusWidth (o := o)
    (isConfLoop_pathLoop (isBraidPath_strand v (Λ := v.length + 1) (by linarith))
      (strand_injective v)) hv
  obtain ⟨c, hc0, hcε, hcn⟩ : ∃ c > 0, c ≤ 2 * ε₀ ∧ c * (3 * radius + 4) ≤ 1 / n :=
    ⟨min (2 * ε₀) (1 / n / (3 * radius + 4)),
      lt_min (by linarith [hε₀.1]) (by positivity), min_le_left _ _,
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  have S : Setting v i o c := ⟨hi, ho, hv, hc0, hcn⟩
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by simp
  set π := strandPerm (v ++ [(i, true)]) with hπdef
  have hπ0 : π o = o := S.fix_append true
  have hπ' : strandPerm (v ++ [(i, false)]) = π := by
    rw [hπdef, strandPerm_append_singleton, strandPerm_append_singleton]
  have hwidth : ∀ {ζ : ℝ}, |ζ| = 1 →
      IsTorusWidth o (crossR v i c ζ) (crossZ v i c ζ) (c / 2) := fun hζ =>
    isTorusWidth_pairLoop (S.braidPath_cross hζ) hi ho hv hπ0
      (isPairShape_cross hi hc0.le hcn hζ) hc0 S.scale_le_one
      (fun _ hs => le_abs_crossDir hi hc0.le hζ hs) hε₀ hcε
  have hwidth0 : IsTorusWidth o (smoothR v i c) (smoothZ v i c) (c / 2) :=
    isTorusWidth_pairLoop S.braidPath_smooth hi ho hv hv (isPairShape_smooth hi hc0.le hcn) hc0
      S.scale_le_one (fun _ hs => le_abs_smoothDir hi hc0.le hs) hε₀ hcε
  have hh : ConfHomotopic (strandPerm (v ++ [(i, false)]))
      (fun k θ => (ClosedBraid.strandPos (v ++ [(i, false)]) k θ).1)
      (fun k θ => (ClosedBraid.strandPos (v ++ [(i, false)]) k θ).2)
      (crossR v i c (-1)) (crossZ v i c (-1)) := by
    have := confHomotopic_cross v hi false hc0 hcn
    simp only [letterSign, cond_false] at this
    unfold crossR crossZ
    rw [hπ'] at this ⊢
    exact this
  rw [closure_eq_mk a z δ rfl
      (show ConfHomotopic _ _ _ (crossR v i c 1) (crossZ v i c 1) from
        confHomotopic_cross v hi true hc0 hcn) (S.confLoop_cross h1) hπ0 (hwidth h1),
    closure_eq_mk a z δ hπ' hh (S.confLoop_cross h1') hπ0 (hwidth h1'),
    closure_eq_mk a z δ rfl (confHomotopic_smooth v hi hc0 hcn) S.confLoop_smooth hv hwidth0]
  -- the windows
  set f := axisCycleMin o π
  set f' := axisCycleMin o (strandPerm v)
  have hf : IsAxisBase o π f := isAxisBase_axisCycleMin hπ0
  have hf' : IsAxisBase o (strandPerm v) f' := isAxisBase_axisCycleMin hv
  obtain ⟨idx, pos, speed, hsp, hat, hmem⟩ := exists_windows hf
    (crossSlot_ne hi ho hv) (centreAngle v) (angleScale_pos v)
  obtain ⟨idx', pos', speed', hsp', hat', hmem'⟩ := exists_windows hf'
    (A := fun w => crossSlot v i (Fin.rev w)) (fun w => crossSlot_ne hi ho hv _) (centreAngle v)
    (angleScale_pos v)
  have hpic : ∀ {ζ : ℝ}, |ζ| = 1 → IsWindowed (chart v i c)
      (CrossingWindow.crossingPoint ζ 1)
      (fun k => band o π (crossR v i c ζ) (crossZ v i c ζ) (c / 2) (f k)) idx pos speed :=
    fun {ζ} hζ => ⟨hsp, fun w θ s hθ => by
      obtain ⟨l, hu, hl⟩ := hat w θ
      obtain ⟨e1, e2, -, -⟩ := shapes_window i c ζ hθ
      rw [S.band_window (S.braidPath_cross hζ) (S.confLoop_cross hζ) hπ0 hθ hu
        (hl ▸ crossSlot_ne hi ho hv w), hl, chart_apply]
      obtain ⟨hs0, hs1⟩ := strandPerm_crossSlot v i
      simp only [CrossingWindow.crossingPoint, point, strandSign]
      fin_cases w
      · simp only [Fin.zero_eta, pairCoord_upper hs0, e1, e2]
        refine Prod.ext (Prod.ext (congrArg Circle.exp ?_) ?_) ?_ <;> simp <;> ring
      · simp only [Fin.mk_one, pairCoord_lower hs1, e1, e2]
        refine Prod.ext (Prod.ext (congrArg Circle.exp ?_) ?_) ?_ <;> simp <;> ring⟩
  have hpic0 : IsWindowed (chart v i c) (CrossingWindow.smoothingPoint 1)
      (fun k => band o (strandPerm v) (smoothR v i c) (smoothZ v i c) (c / 2) (f' k))
      idx' pos' speed' := ⟨hsp', fun w θ s hθ => by
    obtain ⟨l, hu, hl⟩ := hat' w θ
    obtain ⟨-, -, e1, e2⟩ := shapes_window i c 1 hθ
    rw [S.band_window S.braidPath_smooth S.confLoop_smooth hv hθ hu
      (hl ▸ crossSlot_ne hi ho hv _), hl, chart_apply]
    obtain ⟨hs0, hs1⟩ := strandPerm_crossSlot v i
    simp only [CrossingWindow.smoothingPoint, point, strandSign]
    fin_cases w
    · simp only [show Fin.rev (0 : Fin 2) = 1 from rfl, Fin.zero_eta, pairCoord_lower hs1, e1, e2]
      refine Prod.ext (Prod.ext (congrArg Circle.exp ?_) ?_) ?_ <;> simp
      ring
    · simp only [show Fin.rev (1 : Fin 2) = 0 from rfl, Fin.mk_one, pairCoord_upper hs0, e1, e2]
      refine Prod.ext (Prod.ext (congrArg Circle.exp ?_) ?_) ?_ <;> simp
      ring⟩
  -- a turn around the window
  have hturn : ∀ t, ∃ (φ : ℝ) (l : ℤ), windowAngle v radius - 2 * Real.pi ≤ φ ∧
      φ < windowAngle v radius ∧ t = φ + l * (2 * Real.pi) := fun t => by
    obtain ⟨l, φ, hφ, hl⟩ := exists_int_mul_add_mem_Ico (t - windowAngle v radius)
    exact ⟨φ + windowAngle v radius - 2 * Real.pi, l + 1, by linarith [hφ.1], by linarith [hφ.2],
      by push_cast; linarith⟩
  have hinrange : ∀ {θ : ℝ}, |θ| < radius → windowAngle v radius - 2 * Real.pi ≤ windowAngle v θ ∧
      windowAngle v θ < windowAngle v radius := fun {θ} hθ => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hθ
    have := two_mul_angleScale_mul_lt v
    have := angleScale_pos v
    simp only [windowAngle]
    constructor <;> nlinarith
  have huniq : ∀ {φ φ' : ℝ} {l l' : ℤ}, windowAngle v radius - 2 * Real.pi ≤ φ →
      φ < windowAngle v radius → windowAngle v radius - 2 * Real.pi ≤ φ' →
      φ' < windowAngle v radius → φ + l * (2 * Real.pi) = φ' + l' * (2 * Real.pi) →
      φ = φ' ∧ l = l' := fun {φ φ' l l'} a1 a2 b1 b2 he => by
    have hll : ((l - l' : ℤ) : ℝ) * (2 * Real.pi) = φ' - φ := by push_cast; linarith
    have h : |((l - l' : ℤ) : ℝ)| < 1 := by
      refine lt_of_mul_lt_mul_right ?_ Real.two_pi_pos.le
      rw [one_mul, ← abs_of_pos Real.two_pi_pos, ← abs_mul, hll, abs_of_pos Real.two_pi_pos,
        abs_lt]
      constructor <;> linarith
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff, sub_eq_zero] at h
    subst h
    exact ⟨by linarith, rfl⟩
  have hout : ∀ k t, t ∉ windowSet idx pos speed k → ∀ φ (l : ℤ),
      angle π (f k) t = φ + l * (2 * Real.pi) → ¬InWindow v i ((π ^ l) (f k)) φ := by
    intro k t ht φ l hu ⟨w, θ, hθ, hφ, hw⟩
    exact ht ((hmem k t).2 ⟨w, θ, l, hθ, by rw [hu, hφ]; rfl, hw⟩)
  have hne : ∀ (k : Fin (numAxisCycles o π)) (l : ℤ), (π ^ l) (f k) ≠ o := fun k l he =>
    hf.1 k ((π ^ l).injective
      (he.trans (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hπ0 l).symm))
  refine CrossingWindow.mk_sub_mk_eq_smul (C := chart v i c) (e := 1) (contMDiff_chart v i c)
    (preserves_chart v hi hc0) (injOn_chart v hi hc0 hcn) abs_one
    (isBandFamily (S.confLoop_cross h1) hπ0 (hwidth h1) hf)
    (isBandFamily (S.confLoop_cross h1') hπ0 (hwidth h1') hf)
    (isBandFamily S.confLoop_smooth hv hwidth0 hf') (hpic h1) (hpic h1') hpic0 ?_ ?_ ?_ ?_
  · intro k t ht s _
    obtain ⟨l, φ, hφ, hl⟩ := exists_int_mul_add_mem_Ico (angle π (f k) t)
    have hu : angle π (f k) t = φ + l * (2 * Real.pi) := by linarith
    rw [band_eq_slotPoint (S.confLoop_cross h1') hπ0 hu,
      band_eq_slotPoint (S.confLoop_cross h1) hπ0 hu]
    have hI : φ ∈ Icc 0 (2 * Real.pi) := Ico_subset_Icc_self hφ
    rcases le_or_gt (depth v φ) v.length with hd | hd
    · simp only [slotPoint, rel_eq_of_word (S.braidPath_cross h1) hi
          (isPairShape_cross hi hc0.le hcn h1) _ hI hd,
        rel_eq_of_word (S.braidPath_cross h1') hi (isPairShape_cross hi hc0.le hcn h1') _ hI hd]
    · rw [slotPoint_of_pair (S.braidPath_cross h1') hi ho hv (hne k l) hI hd.le,
        slotPoint_of_pair (S.braidPath_cross h1) hi ho hv (hne k l) hI hd.le,
        pairCoord_cross_eq fun ⟨w, θ, hθ, hφ', hw⟩ =>
          ht ((hmem k t).2 ⟨w, θ, l, hθ, by rw [hu, hφ']; rfl, hw⟩)]
  · rintro k t ht s - ⟨p, ⟨-, hp1, hp2⟩, hp⟩
    rw [chart_apply] at hp
    have hR6 : |p 1| < radius + 1 := by linarith
    obtain ⟨l, hu⟩ : ∃ l : ℤ, angle π (f k) t = windowAngle v (p 1) + l * (2 * Real.pi) :=
      Circle.exp_eq_exp.1 (congrArg (fun x : (Circle × Circle) × ℝ => x.1.2) hp).symm
    rw [S.band_window (S.braidPath_cross h1) (S.confLoop_cross h1) hπ0 hR6.le hu (hne k l)] at hp
    obtain ⟨hk1, hk2⟩ := not_pair_of_ne (v := v) (i := i) fun w hw =>
      ht ((hmem k t).2 ⟨w, p 1, l, by linarith [CrossingWindow.six_lt_radius], hu, hw⟩)
    rw [pairCoord_other hk1 hk2] at hp
    refine ne_height_of_ne hi (strandPerm_val_ne_zero hv ho (hne k l)) hk1 hk2 ?_
      (congrArg Prod.snd hp)
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (by have := halfGap_pos hi; positivity)]
    calc halfGap i / 3 * |p 2| ≤ halfGap i / 3 * 3 :=
          mul_le_mul_of_nonneg_left hp2 (by have := halfGap_pos hi; positivity)
      _ = halfGap i := by ring
  · intro k t ht
    obtain ⟨φ, l, hlo, hhi, hu⟩ := hturn (angle (strandPerm v) (f' k) t)
    set b := (strandPerm v ^ l) (f' k)
    have hb : b ≠ o := fun he => hf'.1 k ((strandPerm v ^ l).injective
      (he.trans (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hv l).symm))
    have hnw : ¬InWindow v i b φ := fun ⟨w, θ, hθ, hφ, hw⟩ => ht ((hmem' k t).2
      ⟨Fin.rev w, θ, l, hθ, by rw [hu, hφ]; rfl, by rw [Fin.rev_rev]; exact hw⟩)
    obtain ⟨j, A, s, q, hs, hang, hq, hev⟩ := exists_piece (f' := f') S.confLoop_smooth hv
      (S.confLoop_cross h1) hπ0 hf hu hb
      ((S.rel_agree hb hlo hhi hnw).mono fun _ h => h.symm) (c / 2)
    refine ⟨j, A, s, hs, fun hmem0 => ?_, hev.mono fun u hu s _ => hu s⟩
    obtain ⟨w, θ, l', hθ, hu', hw⟩ := (hmem j _).1 hmem0
    obtain ⟨hφ, rfl⟩ := huniq hlo hhi (hinrange hθ).1 (hinrange hθ).2 (hang.symm.trans hu')
    exact hnw ⟨w, θ, hθ, hφ, hq.symm.trans hw⟩
  · intro k t ht
    obtain ⟨φ, l, hlo, hhi, hu⟩ := hturn (angle π (f k) t)
    have hnw := hout k t ht φ l hu
    obtain ⟨j, A, s, q, hs, hang, hq, hev⟩ := exists_piece (f' := f) (S.confLoop_cross h1) hπ0
      S.confLoop_smooth hv hf' hu (hne k l) (S.rel_agree (hne k l) hlo hhi hnw) (c / 2)
    refine ⟨j, A, s, hs, fun hmem0 => ?_, hev.mono fun u hu s _ => hu s⟩
    obtain ⟨w, θ, l', hθ, hu', hw⟩ := (hmem' j _).1 hmem0
    obtain ⟨hφ, rfl⟩ := huniq hlo hhi (hinrange hθ).1 (hinrange hθ).2 (hang.symm.trans hu')
    exact hnw ⟨Fin.rev w, θ, hθ, hφ, hq.symm.trans hw⟩

end Switch

variable {n : ℕ} {R : Type*} [CommRing R] (a z δ : R)

/-- **The crossing relation of toroidal closures.**  A generator inside a braid, away from the
axis, and its inverse differ by `z` times the braid without it. -/
theorem closure_switch {o : Fin n} (ho : o.val = 0) {i : Fin (n - 1)} (hi : 0 < i.val)
    {g : BraidGroup n} (hg : BraidGroup.toPerm n g o = o) (h : BraidGroup n) :
    closure a z δ o (g * BraidGroup.σ i * h) - closure a z δ o (g * (BraidGroup.σ i)⁻¹ * h) =
      z • closure a z δ o (g * h) := by
  have hswap : BraidGroup.toPerm n (BraidGroup.σ i) o = o := by
    rw [BraidGroup.toPerm, BraidGroup.lift_σ]
    exact Fin.ext (adjSwap_val_other i (by omega) (by omega))
  have hswap' : BraidGroup.toPerm n (BraidGroup.σ i)⁻¹ o = o := by
    rw [map_inv]
    exact Equiv.Perm.inv_eq_iff_eq.2 hswap.symm
  have h1 : BraidGroup.toPerm n (g * BraidGroup.σ i) o = o := by
    rw [map_mul, Equiv.Perm.mul_apply, hswap, hg]
  have h2 : BraidGroup.toPerm n (g * (BraidGroup.σ i)⁻¹) o = o := by
    rw [map_mul, Equiv.Perm.mul_apply, hswap', hg]
  rw [closure_mul_comm a z δ h h1, closure_mul_comm a z δ h h2, closure_mul_comm a z δ h hg]
  obtain ⟨w, hw⟩ := Homfly.LoopBands.exists_word (h * g)
  have hmul : ∀ x, BraidGroup.mk n (FreeGroup.mk (w ++ [x])) =
      h * g * BraidGroup.mk n (FreeGroup.mk [x]) := fun x => by
    rw [← hw, ← map_mul, FreeGroup.mul_mk]
  have hpos : BraidGroup.mk n (FreeGroup.mk [(i, true)]) = BraidGroup.σ i := rfl
  have hneg : BraidGroup.mk n (FreeGroup.mk [(i, false)]) = (BraidGroup.σ i)⁻¹ := by
    rw [← hpos, ← map_inv, FreeGroup.inv_mk]
    rfl
  have e1 : h * (g * BraidGroup.σ i) =
      BraidGroup.mk n (FreeGroup.mk (w ++ [(i, true)])) := by rw [hmul, hpos, mul_assoc]
  have e2 : h * (g * (BraidGroup.σ i)⁻¹) =
      BraidGroup.mk n (FreeGroup.mk (w ++ [(i, false)])) := by rw [hmul, hneg, mul_assoc]
  rw [e1, e2, ← hw]
  by_cases hfix : strandPerm w o = o
  · exact Switch.closure_append_switch a z δ w hi ho hfix
  · have hno : ∀ b, strandPerm (w ++ [(i, b)]) o ≠ o := fun b he => hfix (by
      rw [Braid.strandPerm_append_singleton, Equiv.Perm.mul_apply] at he
      have := congrArg (BraidGroup.adjSwap n i) he
      rw [adjSwap_adjSwap] at this
      exact this.trans (Fin.ext (adjSwap_val_other i (by omega) (by omega))))
    simp only [closure, braidClass_mk, wordAxisClass, dif_neg (hno true), dif_neg (hno false),
      dif_neg hfix]
    exact (sub_zero _).trans (smul_zero z).symm

/-- **The crossing relation round an axis.** -/
theorem value_switch {k j : ℕ} (hj : j < k) (g h : axisGroup k) :
    value a z δ k (g * strands k (BraidGroup.σNat (k + 1) j) * h) -
        value a z δ k (g * (strands k (BraidGroup.σNat (k + 1) j))⁻¹ * h) =
      z • value a z δ k (g * h) := by
  simp only [value, Subgroup.coe_mul, Subgroup.coe_inv, coe_strands_σNat hj,
    BraidGroup.σNat_of_lt (show j + 1 < k + 2 - 1 by omega)]
  exact closure_switch a z δ (by simp) (by simp) (mem_axisGroup.1 g.2) _

end SkeinStructure.TorusLoops
