/-
Sheared squares across a framed curve of space: existence, and persistence in families.
-/
import Canon.RibbonGraph.Boundary
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Compactness.Compact

/-!
# Sheared squares across a curve of space

Let `γ` be a curve of space and `V` a vector. The *sheared square* of `γ` at the parameter `s₀`
with the sizes `a`, `b` and the sign `ς` is the map

`q ↦ γ (s₀ + ς * a * (q.1 - 1 / 2)) + (-(ς * 2 * b) * (q.1 - 1 / 2) + b * (q.2 - 1 / 2)) • V`

of the plane: a piece of the band swept by the curve in the direction `V`, sheared so that the
curve crosses the unit square from its bottom base to its top base along the chord
`q.1 - 1 / 2 = ς * (q.2 - 1 / 2) / 2`. It is the square of a coupon that can be inserted on a
ribbon with core `γ` at any of its points.

All properties of the sheared square follow from one condition on the curve, which is open in
the curve: on the window `|s - s₀| ≤ ρ` the determinant of the velocity of the curve, the vector
`V` and a fixed vector `W` has the sign `ς`. Then the band map `(s, w) ↦ γ s + w • V` is an
injective immersion of the window, because the linear form `det3 · V W` is strictly monotone
along the curve and kills `V`.

## Main definitions

* `RibbonGraphB.shearedSquare`: the sheared square.

## Main statements

* `RibbonGraphB.injOn_shearedSquare`, `RibbonGraphB.injective_fderiv_shearedSquare`,
  `RibbonGraphB.eq_shearedSquare_iff`: under the condition on the window the sheared square is an
  injective immersion of the unit square, which the curve meets exactly along the chord.
* `RibbonGraphB.exists_shearedSquare_window`, `RibbonGraphB.exists_shearedSquare`: a curve with a
  framing vector independent of its velocity at `s₀` has sheared squares at `s₀` inside every
  neighbourhood of its point, with the framing on the front side.
* `RibbonGraphB.eventually_shearedSquare`: in a family of curves the sheared square with the
  same vector, sizes and sign keeps all these properties for the parameters near a given one.
* `RibbonGraphB.eventually_forall_shearedSquare_ne`: and it stays disjoint from a moving compact
  set.
* `RibbonGraphB.exists_shearedSquare_family`: existence and persistence together, for a family
  of framed curves that is jointly smooth over an open set of times.
-/

open Set Filter Function
open scoped Topology ContDiff

noncomputable section

namespace RibbonGraphB

/-- The sheared square of the curve `γ` in the direction `V`, at the parameter `s₀`, with the
sizes `a`, `b` and the sign `ς`: the point `q` of the plane is sent to the point of the curve
with parameter `s₀ + ς * a * (q.1 - 1 / 2)`, moved by the multiple
`-(ς * 2 * b) * (q.1 - 1 / 2) + b * (q.2 - 1 / 2)` of `V`. -/
def shearedSquare (γ : ℝ → ℝ × ℝ × ℝ) (V : ℝ × ℝ × ℝ) (s₀ a b ς : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  γ (s₀ + ς * a * (q.1 - 1 / 2)) + (-(ς * 2 * b) * (q.1 - 1 / 2) + b * (q.2 - 1 / 2)) • V

namespace ShearedSquare

/-- The determinant as a continuous linear form of its first vector. -/
def detFirst (b c : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (b.2.1 * c.2.2 - b.2.2 * c.2.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
    (b.1 * c.2.2 - b.2.2 * c.1) •
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    (b.1 * c.2.1 - b.2.1 * c.1) •
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The value of the form `detFirst b c` at a vector `a` is the determinant `det3 a b c`. -/
@[simp]
theorem detFirst_apply (a b c : ℝ × ℝ × ℝ) : detFirst b c a = det3 a b c := by
  simp only [detFirst, det3, add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- The determinant of three continuous families of vectors is continuous. -/
theorem continuous_det3 {X : Type*} [TopologicalSpace X] {f g h : X → ℝ × ℝ × ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x => det3 (f x) (g x) (h x) := by
  unfold det3
  fun_prop

/-- The determinant of a vector, a second vector and a third one does not change when a
multiple of the second vector is added to the first. -/
theorem det3_add_smul_self (a b c : ℝ × ℝ × ℝ) (w : ℝ) : det3 (a + w • b) b c = det3 a b c := by
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Two independent vectors of space have a vector with positive height outside their plane. -/
theorem exists_pos_det3_ne_zero {T ν : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![T, ν]) :
    ∃ V : ℝ × ℝ × ℝ, 0 < V.2.2 ∧ det3 T V ν ≠ 0 := by
  -- the coefficients of the linear form `V ↦ det3 T V ν`
  set n₁ : ℝ := T.2.2 * ν.2.1 - T.2.1 * ν.2.2 with hn₁
  set n₂ : ℝ := T.1 * ν.2.2 - T.2.2 * ν.1 with hn₂
  set n₃ : ℝ := T.2.1 * ν.1 - T.1 * ν.2.1 with hn₃
  have hform : ∀ V : ℝ × ℝ × ℝ, det3 T V ν = n₁ * V.1 + n₂ * V.2.1 + n₃ * V.2.2 := by
    intro V
    simp only [det3, hn₁, hn₂, hn₃]
    ring
  by_cases h3 : n₃ = 0
  · refine ⟨(n₁, n₂, 1), by norm_num, ?_⟩
    rw [hform]
    simp only [h3, zero_mul, add_zero]
    intro h0
    have h1 : n₁ = 0 := by nlinarith [sq_nonneg n₁, sq_nonneg n₂]
    have h2 : n₂ = 0 := by nlinarith [sq_nonneg n₁, sq_nonneg n₂]
    rw [LinearIndependent.pair_iff] at h
    have r1 := h ν.1 (-T.1) (by
      ext
      · simp; ring
      · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
          Prod.snd_zero, Prod.fst_zero]
        linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
        linarith)
    have r2 := h ν.2.1 (-T.2.1) (by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
        linarith
      · simp; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
        linarith)
    have r3 := h ν.2.2 (-T.2.2) (by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
        linarith
      · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
          Prod.snd_zero, Prod.fst_zero]
        linarith
      · simp; ring)
    have hT : T = 0 := by
      ext
      · simpa using r1.2
      · simpa using r2.2
      · simpa using r3.2
    have := h 1 0 (by simp [hT])
    exact one_ne_zero this.1
  · refine ⟨(0, 0, 1), by norm_num, ?_⟩
    rw [hform]
    simpa using h3

end ShearedSquare

open ShearedSquare

variable {γ : ℝ → ℝ × ℝ × ℝ} {V W : ℝ × ℝ × ℝ} {s₀ ρ a b ς : ℝ}

/-! ### The formula -/

/-- The sheared square of a curve of class `C^n` is of class `C^n`. -/
theorem contDiff_shearedSquare {n : WithTop ℕ∞} (hγ : ContDiff ℝ n γ) (V : ℝ × ℝ × ℝ)
    (s₀ a b ς : ℝ) : ContDiff ℝ n (shearedSquare γ V s₀ a b ς) := by
  unfold shearedSquare
  fun_prop

/-- The derivative of the sheared square. -/
theorem fderiv_shearedSquare_apply {q : ℝ × ℝ}
    (hγ : DifferentiableAt ℝ γ (s₀ + ς * a * (q.1 - 1 / 2))) (v : ℝ × ℝ) :
    fderiv ℝ (shearedSquare γ V s₀ a b ς) q v =
      (ς * a * v.1) • deriv γ (s₀ + ς * a * (q.1 - 1 / 2)) +
        (-(ς * 2 * b) * v.1 + b * v.2) • V := by
  have hσ : HasFDerivAt (fun q : ℝ × ℝ => s₀ + ς * a * (q.1 - 1 / 2))
      ((ς * a) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).sub_const (1 / 2 : ℝ)).const_mul (ς * a)).const_add s₀
  have hτ : HasFDerivAt
      (fun q : ℝ × ℝ => -(ς * 2 * b) * (q.1 - 1 / 2) + b * (q.2 - 1 / 2))
      ((-(ς * 2 * b)) • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).sub_const (1 / 2 : ℝ)).const_mul (-(ς * 2 * b))).add
      (((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).sub_const (1 / 2 : ℝ)).const_mul b)
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => γ (s₀ + ς * a * (q.1 - 1 / 2))) _ q :=
    hγ.hasDerivAt.hasFDerivAt.comp q hσ
  have h : HasFDerivAt (shearedSquare γ V s₀ a b ς) _ q := h1.add (hτ.smul_const V)
  rw [h.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

/-- The derivative of the sheared square along its first variable. -/
theorem fderiv_shearedSquare_one_zero {q : ℝ × ℝ}
    (hγ : DifferentiableAt ℝ γ (s₀ + ς * a * (q.1 - 1 / 2))) :
    fderiv ℝ (shearedSquare γ V s₀ a b ς) q (1, 0) =
      (ς * a) • deriv γ (s₀ + ς * a * (q.1 - 1 / 2)) - (ς * 2 * b) • V := by
  rw [fderiv_shearedSquare_apply hγ]
  simp only [mul_one, mul_zero, add_zero]
  rw [neg_smul]
  exact (sub_eq_add_neg _ _).symm

/-- The derivative of the sheared square along its second variable. -/
theorem fderiv_shearedSquare_zero_one {q : ℝ × ℝ}
    (hγ : DifferentiableAt ℝ γ (s₀ + ς * a * (q.1 - 1 / 2))) :
    fderiv ℝ (shearedSquare γ V s₀ a b ς) q (0, 1) = b • V := by
  rw [fderiv_shearedSquare_apply hγ]
  simp

/-- The points of the chord of the sheared square are points of the curve. -/
theorem shearedSquare_of_chord (γ : ℝ → ℝ × ℝ × ℝ) (V : ℝ × ℝ × ℝ) (s₀ a b : ℝ)
    (hς : ς = 1 ∨ ς = -1) {q : ℝ × ℝ} (hq : q.1 - 1 / 2 = ς * (q.2 - 1 / 2) / 2) :
    shearedSquare γ V s₀ a b ς q = γ (s₀ + a * (q.2 - 1 / 2) / 2) := by
  have hς2 : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  have h1 : s₀ + ς * a * (q.1 - 1 / 2) = s₀ + a * (q.2 - 1 / 2) / 2 := by
    rw [hq]
    linear_combination (a * (q.2 - 1 / 2) / 2) * hς2
  have h2 : -(ς * 2 * b) * (q.1 - 1 / 2) + b * (q.2 - 1 / 2) = 0 := by
    rw [hq]
    linear_combination (-(b * (q.2 - 1 / 2))) * hς2
  unfold shearedSquare
  rw [h1, h2, zero_smul, add_zero]

/-! ### The window -/

/-- On a window on which the determinant of the velocity of the curve with `V` and a fixed
vector has a constant sign, the band map `(s, w) ↦ γ s + w • V` is injective. -/
theorem eq_and_eq_of_add_smul_eq_add_smul (hγ : Differentiable ℝ γ) (hς : ς = 1 ∨ ς = -1)
    (hdet : ∀ s, |s - s₀| ≤ ρ → 0 < ς * det3 (deriv γ s) V W) {s s' w w' : ℝ}
    (hs : |s - s₀| ≤ ρ) (hs' : |s' - s₀| ≤ ρ) (h : γ s + w • V = γ s' + w' • V) :
    s = s' ∧ w = w' := by
  have hV : V ≠ 0 := by
    rintro rfl
    have := hdet s hs
    simp [det3] at this
  have hς0 : ς ≠ 0 := by rcases hς with rfl | rfl <;> norm_num
  -- the linear form `det3 · V W` along the curve
  have hder : ∀ x, HasDerivAt (fun s => ς * det3 (γ s) V W) (ς * det3 (deriv γ x) V W) x := by
    intro x
    have := ((detFirst V W).hasFDerivAt.comp_hasDerivAt x (hγ x).hasDerivAt).const_mul ς
    simpa using this
  have hmono : StrictMonoOn (fun s => ς * det3 (γ s) V W) (Icc (s₀ - ρ) (s₀ + ρ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (hder x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hder x).deriv]
    exact hdet x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hmem : ∀ {x : ℝ}, |x - s₀| ≤ ρ → x ∈ Icc (s₀ - ρ) (s₀ + ρ) := fun hx =>
    ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩
  have hval : ς * det3 (γ s) V W = ς * det3 (γ s') V W := by
    rw [← det3_add_smul_self (γ s) V W w, h, det3_add_smul_self]
  have hss : s = s' := hmono.injOn (hmem hs) (hmem hs') hval
  refine ⟨hss, ?_⟩
  subst hss
  have hw : (w - w') • V = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel h
  rcases smul_eq_zero.1 hw with h0 | h0
  · linarith
  · exact absurd h0 hV

/-- On a window on which the determinant of the velocity of the curve with `V` and a fixed
vector does not vanish, a combination of the velocity and `V` vanishes only if its coefficients
do. -/
theorem eq_zero_and_eq_zero_of_smul_add_smul_eq_zero
    (hdet : ∀ s, |s - s₀| ≤ ρ → 0 < ς * det3 (deriv γ s) V W) {s x y : ℝ} (hs : |s - s₀| ≤ ρ)
    (h : x • deriv γ s + y • V = 0) : x = 0 ∧ y = 0 := by
  have hpos := hdet s hs
  have hV : V ≠ 0 := by
    rintro rfl
    simp [det3] at hpos
  have h1 : x * det3 (deriv γ s) V W = 0 := by
    have := congrArg (fun p => det3 p V W) h
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero] at this ⊢
    linarith
  have hx : x = 0 := by
    rcases mul_eq_zero.1 h1 with h0 | h0
    · exact h0
    · rw [h0, mul_zero] at hpos
      exact absurd hpos (lt_irrefl _)
  subst hx
  rw [zero_smul, zero_add] at h
  exact ⟨rfl, (smul_eq_zero.1 h).resolve_right hV⟩

/-- On a window on which the determinant of the velocity of the curve with `V` and a fixed
vector does not vanish, the velocity is independent of `V`. -/
theorem linearIndependent_deriv_of_window
    (hdet : ∀ s, |s - s₀| ≤ ρ → 0 < ς * det3 (deriv γ s) V W) {s : ℝ} (hs : |s - s₀| ≤ ρ) :
    LinearIndependent ℝ ![deriv γ s, V] :=
  LinearIndependent.pair_iff.2 fun _ _ h =>
    eq_zero_and_eq_zero_of_smul_add_smul_eq_zero hdet hs h

/-- The first variable of a point of the unit square gives a parameter of the window. -/
theorem abs_shearedSquare_param_le (hς : ς = 1 ∨ ς = -1) (ha : 0 < a) (haρ : a ≤ 2 * ρ)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) : |s₀ + ς * a * (q.1 - 1 / 2) - s₀| ≤ ρ := by
  have h1 : |q.1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  have h2 : |ς| = 1 := by rcases hς with rfl | rfl <;> norm_num
  rw [add_sub_cancel_left, abs_mul, abs_mul, h2, one_mul, abs_of_pos ha]
  nlinarith [abs_nonneg (q.1 - 1 / 2)]

/-- The sheared square is injective on the unit square. -/
theorem injOn_shearedSquare (hγ : Differentiable ℝ γ) (hς : ς = 1 ∨ ς = -1)
    (hdet : ∀ s, |s - s₀| ≤ ρ → 0 < ς * det3 (deriv γ s) V W) (ha : 0 < a) (haρ : a ≤ 2 * ρ)
    (hb : 0 < b) : InjOn (shearedSquare γ V s₀ a b ς) unitSquare := by
  intro q hq q' hq' h
  have hς0 : ς ≠ 0 := by rcases hς with rfl | rfl <;> norm_num
  obtain ⟨h1, h2⟩ := eq_and_eq_of_add_smul_eq_add_smul hγ hς hdet
    (abs_shearedSquare_param_le hς ha haρ hq) (abs_shearedSquare_param_le hς ha haρ hq') h
  have e1 : q.1 = q'.1 := by
    have : ς * a * (q.1 - q'.1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (mul_ne_zero hς0 ha.ne')
    · linarith
  have e2 : q.2 = q'.2 := by
    rw [e1] at h2
    have : b * (q.2 - q'.2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hb.ne'
    · linarith
  exact Prod.ext e1 e2

/-- The derivative of the sheared square is injective at the points of the unit square. -/
theorem injective_fderiv_shearedSquare (hγ : Differentiable ℝ γ) (hς : ς = 1 ∨ ς = -1)
    (hdet : ∀ s, |s - s₀| ≤ ρ → 0 < ς * det3 (deriv γ s) V W) (ha : 0 < a) (haρ : a ≤ 2 * ρ)
    (hb : 0 < b) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    Injective (fderiv ℝ (shearedSquare γ V s₀ a b ς) q) := by
  have hς0 : ς ≠ 0 := by rcases hς with rfl | rfl <;> norm_num
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_shearedSquare_apply (hγ _)] at hv
  obtain ⟨h1, h2⟩ := eq_zero_and_eq_zero_of_smul_add_smul_eq_zero hdet
    (abs_shearedSquare_param_le hς ha haρ hq) hv
  have e1 : v.1 = 0 := by
    rcases mul_eq_zero.1 h1 with h0 | h0
    · exact absurd h0 (mul_ne_zero hς0 ha.ne')
    · exact h0
  have e2 : v.2 = 0 := by
    rw [e1, mul_zero, zero_add] at h2
    exact (mul_eq_zero.1 h2).resolve_left hb.ne'
  exact Prod.ext e1 e2

/-- The curve meets the sheared square exactly along its chord: a point of the curve with
parameter in the window is the image of a point `q` of the unit square if and only if `q` is on
the chord and the parameter is the one of that point of the chord. -/
theorem eq_shearedSquare_iff (hγ : Differentiable ℝ γ) (hς : ς = 1 ∨ ς = -1)
    (hdet : ∀ s, |s - s₀| ≤ ρ → 0 < ς * det3 (deriv γ s) V W) (ha : 0 < a) (haρ : a ≤ 2 * ρ)
    (hb : 0 < b) {q : ℝ × ℝ} (hq : q ∈ unitSquare) {s : ℝ} (hs : |s - s₀| ≤ ρ) :
    γ s = shearedSquare γ V s₀ a b ς q ↔
      q.1 - 1 / 2 = ς * (q.2 - 1 / 2) / 2 ∧ s = s₀ + a * (q.2 - 1 / 2) / 2 := by
  have hς2 : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  constructor
  · intro h
    have h' : γ s + (0 : ℝ) • V = γ (s₀ + ς * a * (q.1 - 1 / 2)) +
        (-(ς * 2 * b) * (q.1 - 1 / 2) + b * (q.2 - 1 / 2)) • V := by
      rw [zero_smul, add_zero]
      exact h
    obtain ⟨h1, h2⟩ := eq_and_eq_of_add_smul_eq_add_smul hγ hς hdet hs
      (abs_shearedSquare_param_le hς ha haρ hq) h'
    have e1 : q.1 - 1 / 2 = ς * (q.2 - 1 / 2) / 2 := by
      have h3 : b * (-(ς * 2) * (q.1 - 1 / 2) + (q.2 - 1 / 2)) = 0 := by linarith
      have h4 := (mul_eq_zero.1 h3).resolve_left hb.ne'
      linear_combination (-(q.1 - 1 / 2)) * hς2 + (-ς / 2) * h4
    refine ⟨e1, ?_⟩
    rw [h1, e1]
    linear_combination (a * (q.2 - 1 / 2) / 2) * hς2
  · rintro ⟨h1, rfl⟩
    exact (shearedSquare_of_chord γ V s₀ a b hς h1).symm

/-! ### Existence -/

/-- A curve with a framing vector independent of its velocity at `s₀` has a vector `V` with
positive height, a sign `ς` and a window about `s₀` on which the determinant of the velocity
with `V` and the framing vector at `s₀`, and with `V` and the framing vector at the same
parameter, both have the sign `ς`. -/
theorem exists_shearedSquare_window {ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ 1 γ)
    (hν : Continuous ν) (s₀ : ℝ) (h : LinearIndependent ℝ ![deriv γ s₀, ν s₀]) :
    ∃ V : ℝ × ℝ × ℝ, 0 < V.2.2 ∧ ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ∃ ρ > 0,
      (∀ s, |s - s₀| ≤ ρ → 0 < ς * det3 (deriv γ s) V (ν s₀)) ∧
      ∀ s, |s - s₀| ≤ ρ → 0 < ς * det3 (deriv γ s) V (ν s) := by
  obtain ⟨V, hVpos, hV⟩ := exists_pos_det3_ne_zero h
  obtain ⟨ς, hς, hpos⟩ : ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ 0 < ς * det3 (deriv γ s₀) V (ν s₀) := by
    rcases lt_or_gt_of_ne hV with hneg | hpos
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hd : Continuous (deriv γ) := hγ.continuous_deriv_one
  have c1 : Continuous fun s => ς * det3 (deriv γ s) V (ν s₀) :=
    continuous_const.mul (continuous_det3 hd continuous_const continuous_const)
  have c2 : Continuous fun s => ς * det3 (deriv γ s) V (ν s) :=
    continuous_const.mul (continuous_det3 hd continuous_const hν)
  have e1 : ∀ᶠ s in 𝓝 s₀, 0 < ς * det3 (deriv γ s) V (ν s₀) :=
    c1.continuousAt.eventually_const_lt hpos
  have e2 : ∀ᶠ s in 𝓝 s₀, 0 < ς * det3 (deriv γ s) V (ν s) :=
    c2.continuousAt.eventually_const_lt hpos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  refine ⟨V, hVpos, ς, hς, ε / 2, by positivity, fun s hs => ?_, fun s hs => ?_⟩
  · exact (hball (by rw [Real.dist_eq]; linarith)).1
  · exact (hball (by rw [Real.dist_eq]; linarith)).2

/-- The sheared squares of small sizes at `s₀` lie in a given neighbourhood of the point of the
curve at `s₀`. -/
theorem exists_forall_shearedSquare_mem (hγ : Continuous γ) (V : ℝ × ℝ × ℝ) (s₀ : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) {U : Set (ℝ × ℝ × ℝ)} (hU : U ∈ 𝓝 (γ s₀)) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ ρ ∧ 0 < b ∧ ∀ ς : ℝ, (ς = 1 ∨ ς = -1) → ∀ q ∈ unitSquare,
      shearedSquare γ V s₀ a b ς q ∈ U := by
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨δ, hδ, hδγ⟩ := Metric.continuousAt_iff.1 hγ.continuousAt (η / 2) (by positivity)
  have hV : 0 < ‖V‖ + 1 := by positivity
  refine ⟨min ρ δ, η / (4 * (‖V‖ + 1)), lt_min hρ hδ, min_le_left _ _, by positivity,
    fun ς hς q hq => hball ?_⟩
  set a := min ρ δ with ha
  set b := η / (4 * (‖V‖ + 1)) with hb
  have hb0 : 0 < b := by positivity
  have hς1 : |ς| = 1 := by rcases hς with rfl | rfl <;> norm_num
  have h1 : |q.1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  have h2 : |q.2 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have ha0 : 0 < a := lt_min hρ hδ
  have hdist : dist (s₀ + ς * a * (q.1 - 1 / 2)) s₀ < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_mul, hς1, one_mul, abs_of_pos ha0]
    have : a ≤ δ := min_le_right _ _
    nlinarith [abs_nonneg (q.1 - 1 / 2)]
  have hcoef : |(-(ς * 2 * b) * (q.1 - 1 / 2) + b * (q.2 - 1 / 2))| ≤ 3 / 2 * b := by
    have e1 : |(-(ς * 2 * b) * (q.1 - 1 / 2))| ≤ b := by
      rw [abs_mul, abs_neg, abs_mul, abs_mul, hς1, abs_of_pos hb0]
      norm_num
      nlinarith [abs_nonneg (q.1 - 1 / 2)]
    have e2 : |b * (q.2 - 1 / 2)| ≤ b / 2 := by
      rw [abs_mul, abs_of_pos hb0]
      nlinarith [abs_nonneg (q.2 - 1 / 2)]
    calc |(-(ς * 2 * b) * (q.1 - 1 / 2) + b * (q.2 - 1 / 2))|
        ≤ |(-(ς * 2 * b) * (q.1 - 1 / 2))| + |b * (q.2 - 1 / 2)| := abs_add_le _ _
      _ ≤ 3 / 2 * b := by linarith
  have hnorm : ‖(-(ς * 2 * b) * (q.1 - 1 / 2) + b * (q.2 - 1 / 2)) • V‖ < η / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hbV : b * (‖V‖ + 1) = η / 4 := by
      rw [hb]
      field_simp
    calc |(-(ς * 2 * b) * (q.1 - 1 / 2) + b * (q.2 - 1 / 2))| * ‖V‖
        ≤ 3 / 2 * b * ‖V‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      _ < η / 2 := by nlinarith [norm_nonneg V]
  rw [Metric.mem_ball]
  calc dist (shearedSquare γ V s₀ a b ς q) (γ s₀)
      ≤ dist (shearedSquare γ V s₀ a b ς q) (γ (s₀ + ς * a * (q.1 - 1 / 2))) +
        dist (γ (s₀ + ς * a * (q.1 - 1 / 2))) (γ s₀) := dist_triangle _ _ _
    _ < η / 2 + η / 2 := by
      refine add_lt_add ?_ (hδγ hdist)
      rw [dist_eq_norm, shearedSquare, add_sub_cancel_left]
      exact hnorm
    _ = η := add_halves η

/-- **Existence of sheared squares.** A smooth curve `γ` with a continuous framing `ν`
independent of its velocity at `s₀` has a vector `V₀` of positive height and a window of radius
`ρ` about `s₀` such that every neighbourhood of the point `γ s₀` contains a sheared square of
`γ` at `s₀` in the direction `V₀`, of size `a ≤ ρ` along the curve, which is injective on the
unit square and meets the part of the curve with parameters in the window exactly along its
chord; along the window the framing of the curve is on the front side of the square, and the
velocity of the curve is independent of `V₀`. -/
theorem exists_shearedSquare {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (hν : Continuous ν)
    (s₀ : ℝ) (h : LinearIndependent ℝ ![deriv γ s₀, ν s₀]) :
    ∃ V₀ : ℝ × ℝ × ℝ, 0 < V₀.2.2 ∧ ∃ ρ > 0, ∀ U ∈ 𝓝 (γ s₀), ∃ a b : ℝ, 0 < a ∧ a ≤ ρ ∧ 0 < b ∧
      ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧
      (∀ q ∈ unitSquare, shearedSquare γ V₀ s₀ a b ς q ∈ U) ∧
      InjOn (shearedSquare γ V₀ s₀ a b ς) unitSquare ∧
      (∀ q ∈ unitSquare, ∀ s, |s - s₀| ≤ ρ → γ s = shearedSquare γ V₀ s₀ a b ς q →
        q.1 - 1 / 2 = ς * (q.2 - 1 / 2) / 2 ∧ s = s₀ + a * (q.2 - 1 / 2) / 2) ∧
      (∀ s, |s - s₀| ≤ ρ → 0 < ς * det3 (deriv γ s) V₀ (ν s)) ∧
      ∀ s, |s - s₀| ≤ ρ → LinearIndependent ℝ ![deriv γ s, V₀] := by
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by norm_cast)
  have hγd : Differentiable ℝ γ := hγ1.differentiable one_ne_zero
  obtain ⟨V, hVpos, ς, hς, ρ, hρ, hW, hfr⟩ := exists_shearedSquare_window hγ1 hν s₀ h
  refine ⟨V, hVpos, ρ, hρ, fun U hU => ?_⟩
  obtain ⟨a, b, ha, haρ, hb, hmem⟩ := exists_forall_shearedSquare_mem hγ1.continuous V s₀ hρ hU
  have haρ' : a ≤ 2 * ρ := by linarith
  exact ⟨a, b, ha, haρ, hb, ς, hς, hmem ς hς, injOn_shearedSquare hγd hς hW ha haρ' hb,
    fun q hq s hs hqs => (eq_shearedSquare_iff hγd hς hW ha haρ' hb hq hs).1 hqs, hfr,
    fun s hs => linearIndependent_deriv_of_window hW hs⟩

/-! ### Persistence in families -/

section Family

variable {P : Type*} [TopologicalSpace P] {Γ N : P → ℝ → ℝ × ℝ × ℝ} {p₀ : P}

/-- In a family of curves with jointly continuous velocities and a jointly continuous family of
vectors, the sign of the determinant of the velocity, a fixed vector and the vector of the
family persists on a window for the parameters near a given one. -/
theorem eventually_forall_det3_pos
    (hΓ' : Continuous fun z : P × ℝ => deriv (Γ z.1) z.2) (hN : Continuous (uncurry N))
    (V : ℝ × ℝ × ℝ) (s₀ ρ ς : ℝ)
    (h : ∀ s, |s - s₀| ≤ ρ → 0 < ς * det3 (deriv (Γ p₀) s) V (N p₀ s)) :
    ∀ᶠ p in 𝓝 p₀, ∀ s, |s - s₀| ≤ ρ → 0 < ς * det3 (deriv (Γ p) s) V (N p s) := by
  have hc : Continuous fun z : P × ℝ => ς * det3 (deriv (Γ z.1) z.2) V (N z.1 z.2) :=
    continuous_const.mul (continuous_det3 hΓ' continuous_const hN)
  have hK : IsCompact (Metric.closedBall s₀ ρ) := isCompact_closedBall s₀ ρ
  have := hK.eventually_forall_of_forall_eventually (x₀ := p₀)
    (P := fun p s => 0 < ς * det3 (deriv (Γ p) s) V (N p s)) fun s hs =>
      hc.continuousAt.eventually_const_lt (h s (by simpa [Real.dist_eq] using hs))
  filter_upwards [this] with p hp s hs
  exact hp s (by simpa [Real.dist_eq] using hs)

/-- The sheared squares of a jointly continuous family of curves are jointly continuous. -/
theorem continuous_shearedSquare_family (hΓ : Continuous (uncurry Γ)) (V : ℝ × ℝ × ℝ)
    (s₀ a b ς : ℝ) :
    Continuous fun z : P × ℝ × ℝ => shearedSquare (Γ z.1) V s₀ a b ς z.2 := by
  have h1 : Continuous fun z : P × ℝ × ℝ => Γ z.1 (s₀ + ς * a * (z.2.1 - 1 / 2)) :=
    hΓ.comp (continuous_fst.prodMk (by fun_prop))
  unfold shearedSquare
  exact h1.add (by fun_prop)

/-- In a jointly continuous family of curves, the sheared square with fixed vector, sizes and
sign stays in an open set for the parameters near a given one. -/
theorem eventually_forall_shearedSquare_mem (hΓ : Continuous (uncurry Γ)) (V : ℝ × ℝ × ℝ)
    (s₀ a b ς : ℝ) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (h : ∀ q ∈ unitSquare, shearedSquare (Γ p₀) V s₀ a b ς q ∈ U) :
    ∀ᶠ p in 𝓝 p₀, ∀ q ∈ unitSquare, shearedSquare (Γ p) V s₀ a b ς q ∈ U := by
  have hK : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  exact hK.eventually_forall_of_forall_eventually fun q hq =>
    (continuous_shearedSquare_family hΓ V s₀ a b ς).continuousAt.eventually
      (hU.mem_nhds (h q hq))

/-- In a jointly continuous family of curves, the sheared square with fixed vector, sizes and
sign stays disjoint from the image of a compact set under a jointly continuous family of maps,
for the parameters near a given one. -/
theorem eventually_forall_shearedSquare_ne (hΓ : Continuous (uncurry Γ)) (V : ℝ × ℝ × ℝ)
    (s₀ a b ς : ℝ) {X : Type*} [TopologicalSpace X] {F : P → X → ℝ × ℝ × ℝ}
    (hF : Continuous (uncurry F)) {S : Set X} (hS : IsCompact S)
    (h : ∀ q ∈ unitSquare, ∀ x ∈ S, shearedSquare (Γ p₀) V s₀ a b ς q ≠ F p₀ x) :
    ∀ᶠ p in 𝓝 p₀, ∀ q ∈ unitSquare, ∀ x ∈ S, shearedSquare (Γ p) V s₀ a b ς q ≠ F p x := by
  have hK : IsCompact (unitSquare ×ˢ S) := (isCompact_Icc.prod isCompact_Icc).prod hS
  have hc1 : Continuous fun z : P × (ℝ × ℝ) × X => shearedSquare (Γ z.1) V s₀ a b ς z.2.1 :=
    (continuous_shearedSquare_family hΓ V s₀ a b ς).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hc2 : Continuous fun z : P × (ℝ × ℝ) × X => F z.1 z.2.2 :=
    hF.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have := hK.eventually_forall_of_forall_eventually (x₀ := p₀)
    (P := fun p (y : (ℝ × ℝ) × X) => shearedSquare (Γ p) V s₀ a b ς y.1 ≠ F p y.2)
    fun y hy => (isOpen_ne_fun hc1 hc2).mem_nhds (h y.1 hy.1 y.2 hy.2)
  filter_upwards [this] with p hp q hq x hx
  exact hp (q, x) ⟨hq, hx⟩

/-- **Persistence of sheared squares.** Let `Γ` be a family of differentiable curves, jointly
continuous with jointly continuous velocities, and `N` a jointly continuous family of framings.
If at the parameter `p₀` the determinants of the velocity with `V` and `W`, and with `V` and
the framing, have the sign `ς` on the window of radius `ρ` about `s₀`, and the sheared square
with the sizes `a ≤ 2 * ρ` and `b` lies in the open set `U`, then for all parameters near `p₀`
the sheared square of the curve `Γ p` with the same vector, sizes and sign lies in `U`, is an
injective immersion of the unit square, meets the part of the curve with parameters in the
window exactly along its chord, and has the framing on its front side along the window. -/
theorem eventually_shearedSquare (hΓd : ∀ p, Differentiable ℝ (Γ p))
    (hΓ : Continuous (uncurry Γ)) (hΓ' : Continuous fun z : P × ℝ => deriv (Γ z.1) z.2)
    (hN : Continuous (uncurry N)) (hς : ς = 1 ∨ ς = -1) (ha : 0 < a) (haρ : a ≤ 2 * ρ)
    (hb : 0 < b) (hW : ∀ s, |s - s₀| ≤ ρ → 0 < ς * det3 (deriv (Γ p₀) s) V W)
    (hfr : ∀ s, |s - s₀| ≤ ρ → 0 < ς * det3 (deriv (Γ p₀) s) V (N p₀ s))
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hmem : ∀ q ∈ unitSquare, shearedSquare (Γ p₀) V s₀ a b ς q ∈ U) :
    ∀ᶠ p in 𝓝 p₀, (∀ s, |s - s₀| ≤ ρ → 0 < ς * det3 (deriv (Γ p) s) V W) ∧
      (∀ q ∈ unitSquare, shearedSquare (Γ p) V s₀ a b ς q ∈ U) ∧
      InjOn (shearedSquare (Γ p) V s₀ a b ς) unitSquare ∧
      (∀ q ∈ unitSquare, Injective (fderiv ℝ (shearedSquare (Γ p) V s₀ a b ς) q)) ∧
      (∀ q ∈ unitSquare, ∀ s, |s - s₀| ≤ ρ → (Γ p s = shearedSquare (Γ p) V s₀ a b ς q ↔
        q.1 - 1 / 2 = ς * (q.2 - 1 / 2) / 2 ∧ s = s₀ + a * (q.2 - 1 / 2) / 2)) ∧
      ∀ s, |s - s₀| ≤ ρ → 0 < ς * det3 (deriv (Γ p) s) V (N p s) := by
  have e1 := eventually_forall_det3_pos (N := fun _ _ => W) hΓ' continuous_const V s₀ ρ ς hW
  have e2 := eventually_forall_det3_pos hΓ' hN V s₀ ρ ς hfr
  have e3 := eventually_forall_shearedSquare_mem hΓ V s₀ a b ς hU hmem
  filter_upwards [e1, e2, e3] with p h1 h2 h3
  exact ⟨h1, h3, injOn_shearedSquare (hΓd p) hς h1 ha haρ hb,
    fun q hq => injective_fderiv_shearedSquare (hΓd p) hς h1 ha haρ hb hq,
    fun q hq s hs => eq_shearedSquare_iff (hΓd p) hς h1 ha haρ hb hq hs, h2⟩

end Family

/-- The sheared squares of a family of curves which is jointly of class `C^n` over a set of
parameters of the family are jointly of class `C^n` over that set. -/
theorem contDiffOn_shearedSquare_family {n : WithTop ℕ∞} {I : Set ℝ} {G : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : ContDiffOn ℝ n G (I ×ˢ univ)) (V : ℝ × ℝ × ℝ) (s₀ a b ς : ℝ) :
    ContDiffOn ℝ n (fun z : ℝ × ℝ × ℝ => shearedSquare (fun s => G (z.1, s)) V s₀ a b ς z.2)
      (I ×ˢ univ) := by
  have h1 : ContDiffOn ℝ n (fun z : ℝ × ℝ × ℝ => G (z.1, s₀ + ς * a * (z.2.1 - 1 / 2)))
      (I ×ˢ univ) :=
    hG.comp (f := fun z : ℝ × ℝ × ℝ => (z.1, s₀ + ς * a * (z.2.1 - 1 / 2)))
      (by fun_prop : ContDiff ℝ n _).contDiffOn fun z hz => ⟨hz.1, mem_univ _⟩
  have h2 : ContDiff ℝ n fun z : ℝ × ℝ × ℝ =>
      (-(ς * 2 * b) * (z.2.1 - 1 / 2) + b * (z.2.2 - 1 / 2)) • V := by
    fun_prop
  exact h1.add h2.contDiffOn

/-- **Sheared squares in a smooth family of framed curves.** Let `G` be a family of curves,
jointly smooth in the time and the parameter over an open set `I` of times, and `N` a jointly
continuous family of framings, independent of the velocity at the time `t₀` and the parameter
`s₀`. Then there are a vector `V` of positive height, a sign `ς` and a window of radius
`ρ ≤ ρ₀` about `s₀` such that every open neighbourhood `U` of the point `G (t₀, s₀)` contains,
for all times `t` near `t₀`, the sheared square of the curve at the time `t` with one and the
same vector, sizes and sign; each of these squares is an injective immersion of the unit square,
meets the part of its curve with parameters in the window exactly along its chord, and has the
framing on its front side along the window. The last clause is the condition on the window from
which these properties follow, with the framing vector at `(t₀, s₀)` as the fixed vector. -/
theorem exists_shearedSquare_family {I : Set ℝ} (hI : IsOpen I) {G N : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : ContDiffOn ℝ ∞ G (I ×ˢ univ)) (hN : ContinuousOn N (I ×ˢ univ)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) (s₀ : ℝ)
    (h : LinearIndependent ℝ ![deriv (fun s => G (t₀, s)) s₀, N (t₀, s₀)]) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) :
    ∃ V : ℝ × ℝ × ℝ, 0 < V.2.2 ∧ ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧
      ∀ U : Set (ℝ × ℝ × ℝ), IsOpen U → G (t₀, s₀) ∈ U → ∃ a b : ℝ, 0 < a ∧ a ≤ ρ ∧ 0 < b ∧
        ∃ ε > 0, Ioo (t₀ - ε) (t₀ + ε) ⊆ I ∧ ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
          (∀ q ∈ unitSquare, shearedSquare (fun s => G (t, s)) V s₀ a b ς q ∈ U) ∧
          InjOn (shearedSquare (fun s => G (t, s)) V s₀ a b ς) unitSquare ∧
          (∀ q ∈ unitSquare,
            Injective (fderiv ℝ (shearedSquare (fun s => G (t, s)) V s₀ a b ς) q)) ∧
          (∀ q ∈ unitSquare, ∀ s, |s - s₀| ≤ ρ →
            (G (t, s) = shearedSquare (fun s => G (t, s)) V s₀ a b ς q ↔
              q.1 - 1 / 2 = ς * (q.2 - 1 / 2) / 2 ∧ s = s₀ + a * (q.2 - 1 / 2) / 2)) ∧
          (∀ s, |s - s₀| ≤ ρ → 0 < ς * det3 (deriv (fun s => G (t, s)) s) V (N (t, s))) ∧
          ∀ s, |s - s₀| ≤ ρ → 0 < ς * det3 (deriv (fun s => G (t, s)) s) V (N (t₀, s₀)) := by
  have hopen : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have hG1 : ContDiffOn ℝ 1 G (I ×ˢ univ) := hG.of_le (by norm_cast)
  have hslice : ∀ t ∈ I, ContDiff ℝ 1 fun s => G (t, s) := fun t ht =>
    hG1.comp_contDiff (f := fun s : ℝ => (t, s)) (by fun_prop) fun s => ⟨ht, mem_univ _⟩
  have hderiv : ∀ t ∈ I, ∀ s, deriv (fun s => G (t, s)) s = fderiv ℝ G (t, s) (0, 1) := by
    intro t ht s
    have h1 : HasDerivAt (fun s : ℝ => (t, s)) ((0 : ℝ), (1 : ℝ)) s :=
      (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
    have h2 : HasFDerivAt G (fderiv ℝ G (t, s)) (t, s) :=
      ((hG1.differentiableOn one_ne_zero).differentiableAt
        (hopen.mem_nhds ⟨ht, mem_univ _⟩)).hasFDerivAt
    exact (h2.comp_hasDerivAt s h1).deriv
  -- the family over the subtype of the times
  set Γ : I → ℝ → ℝ × ℝ × ℝ := fun p s => G (p, s) with hΓdef
  set N' : I → ℝ → ℝ × ℝ × ℝ := fun p s => N (p, s) with hN'def
  have hemb : Continuous fun z : I × ℝ => ((z.1 : ℝ), z.2) := by fun_prop
  have hmaps : ∀ z : I × ℝ, ((z.1 : ℝ), z.2) ∈ I ×ˢ (univ : Set ℝ) := fun z =>
    ⟨z.1.2, mem_univ _⟩
  have hΓ : Continuous (uncurry Γ) := hG.continuousOn.comp_continuous hemb hmaps
  have hNc : Continuous (uncurry N') := hN.comp_continuous hemb hmaps
  have hΓ' : Continuous fun z : I × ℝ => deriv (Γ z.1) z.2 := by
    have : (fun z : I × ℝ => deriv (Γ z.1) z.2) =
        fun z : I × ℝ => fderiv ℝ G ((z.1 : ℝ), z.2) (0, 1) :=
      funext fun z => hderiv z.1 z.1.2 z.2
    rw [this]
    exact ((hG1.continuousOn_fderiv_of_isOpen hopen le_rfl).comp_continuous hemb
      hmaps).clm_apply continuous_const
  have hΓd : ∀ p : I, Differentiable ℝ (Γ p) := fun p =>
    (hslice p p.2).differentiable one_ne_zero
  obtain ⟨V, hVpos, ς, hς, ρ₁, hρ₁, hW, hfr⟩ := exists_shearedSquare_window (hslice t₀ ht₀)
    (ν := fun s => N (t₀, s))
    (hN.comp_continuous (f := fun s : ℝ => (t₀, s)) (by fun_prop) fun s => ⟨ht₀, mem_univ _⟩)
    s₀ h
  have hρ : 0 < min ρ₁ ρ₀ := lt_min hρ₁ hρ₀
  refine ⟨V, hVpos, ς, hς, min ρ₁ ρ₀, hρ, min_le_right _ _, fun U hU hmem => ?_⟩
  obtain ⟨a, b, ha, haρ, hb, hsq⟩ :=
    exists_forall_shearedSquare_mem (hslice t₀ ht₀).continuous V s₀ hρ (hU.mem_nhds hmem)
  have hev := eventually_shearedSquare (p₀ := (⟨t₀, ht₀⟩ : I)) (W := N (t₀, s₀)) hΓd hΓ hΓ' hNc
    hς ha (by linarith : a ≤ 2 * min ρ₁ ρ₀) hb
    (fun s hs => hW s (hs.trans (min_le_left _ _)))
    (fun s hs => hfr s (hs.trans (min_le_left _ _))) hU (hsq ς hς)
  obtain ⟨u, hu, hsub⟩ := (mem_nhds_subtype I ⟨t₀, ht₀⟩ _).1 hev
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hu (hI.mem_nhds ht₀))
  have hmemI : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), t ∈ u ∩ I := fun t ht =>
    hball (by rw [Real.ball_eq_Ioo]; exact ht)
  refine ⟨a, b, ha, haρ, hb, ε, hε, fun t ht => (hmemI t ht).2, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    hsub (show (⟨t, (hmemI t ht).2⟩ : I) ∈ Subtype.val ⁻¹' u from (hmemI t ht).1)
  exact ⟨h2, h3, h4, h5, h6, h1⟩

end RibbonGraphB
