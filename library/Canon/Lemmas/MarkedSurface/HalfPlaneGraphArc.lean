/-
Arcs of the closed half-plane that are graphs over the boundary line are irreducible diagrams.
-/
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams
import Canon.Lemmas.Skein.MarkedHalfPlane

/-!
# Graph arcs of the half-plane

Let `φ` be a continuous real function that is positive on the open interval `(p, q)` and
vanishes outside it.  Its graph over `[p, q]`, the set of the points `(φ w, w)` of the closed
half-plane `EuclideanHalfSpace 2`, is an arc from the boundary point `(0, p)` to the boundary
point `(0, q)` through the open half-plane.  When these two points are the marked points on it,
the arc is a curve diagram and an irreducible one.

* Away from its ends the arc lies in the open half-plane, where the map
  `(x₀, x₁) ↦ (x₁ - c, x₀ - φ x₁)` is a planar chart in which the arc is the real axis.
* At the end `(0, p)` the arc may be tangent to the boundary line to any order.  A chart of
  the part `x₁ < q` of the half-plane onto an open part of the closed upper half-plane opens
  the cusp between the arc and the boundary line: it keeps `u + v = x₁ - p` and sends the
  point at height `x₀` over `x₁` to the height `v = transfer (φ x₁) (max (x₁ - p) 0) x₀`, where
  `transfer Φ B` is the piecewise linear bijection of `[0, ∞)` that sends `Φ` to `B` and has
  slope `1` above `Φ`.  In this chart the arc is the ray from `0` through `i`.  The reflection
  `x₁ ↦ p + q - x₁` carries the other end to this one.
* The second coordinate is injective on the arc, so the arc contains no circle: no loop of it
  can be removed and it has no monogon.

## Main results

* `MarkedSurface.HalfPlaneGraphArc.isIrreducible_graphArc`: the arc is an irreducible diagram.
* `MarkedSurface.HalfPlaneGraphArc.isConnected_graphArc_diff`: the arc without its two ends
  is connected.
* `MarkedSurface.HalfPlaneGraphArc.curve_image_eq_graphArc`,
  `MarkedSurface.HalfPlaneGraphArc.arch_image_eq_graphArc`: the arcs
  `Skein.HalfPlaneCrossing.curve` and `Skein.arch id` of the half-plane are graph arcs.
-/

open scoped Manifold
open Set Topology

namespace MarkedSurface.HalfPlaneGraphArc

open Skein.HalfPlaneBand

/-! ### Coordinates of the half-plane -/

/-- The coordinates of a point of the closed half-plane depend continuously on it. -/
theorem continuous_val (i : Fin 2) : Continuous fun x : EuclideanHalfSpace 2 => x.val i :=
  (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

/-- The point `(max (f a) 0, g a)` of the half-plane depends continuously on `a` when `f` and
`g` are continuous. -/
theorem continuous_pt {α : Type*} [TopologicalSpace α] {f g : α → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun a => pt (f a) (g a) := by
  unfold pt
  refine (𝓡∂ 2).continuous_symm.comp ?_
  have h : Continuous fun a : α => (![f a, g a] : Fin 2 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact hf
    · exact hg
  exact (PiLp.continuous_toLp 2 _).comp h

/-- A point of the closed half-plane is the point with its own two coordinates. -/
theorem pt_val_self (x : EuclideanHalfSpace 2) : pt (x.val 0) (x.val 1) = x := by
  apply EuclideanHalfSpace.ext
  rw [pt_val, max_eq_left x.property]
  ext i
  fin_cases i <;> rfl

/-- The real part of `a + b i`. -/
theorem re_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp

/-- The imaginary part of `a + b i`. -/
theorem im_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp

/-! ### The transfer function -/

/-- The piecewise linear map of `[0, ∞)` that sends `Φ` to `B`: it is `t ↦ B t / Φ` on `[0, Φ]`
and `t ↦ B + (t - Φ)` above `Φ`.  For `Φ = 0` it is `t ↦ t`, when `B = 0`. -/
noncomputable def transfer (Φ B t : ℝ) : ℝ :=
  B * min (t / Φ) 1 + max (t - Φ) 0

/-- The transfer function takes nonnegative values. -/
theorem transfer_nonneg {Φ B t : ℝ} (hΦ : 0 ≤ Φ) (hB : 0 ≤ B) (ht : 0 ≤ t) :
    0 ≤ transfer Φ B t :=
  add_nonneg (mul_nonneg hB (le_min (div_nonneg ht hΦ) zero_le_one)) (le_max_right _ _)

/-- The transfer function sends `Φ` to `B`. -/
theorem transfer_self {Φ B : ℝ} (h : Φ = 0 → B = 0) : transfer Φ B Φ = B := by
  unfold transfer
  by_cases hΦ : Φ = 0
  · rw [h hΦ, hΦ]
    simp
  · rw [div_self hΦ, min_self, sub_self, max_self, mul_one, add_zero]

/-- The transfer function from `B` to `Φ` undoes the transfer function from `Φ` to `B`. -/
theorem transfer_transfer {Φ B t : ℝ} (hΦ : 0 ≤ Φ) (hB : 0 ≤ B) (h : Φ = 0 ↔ B = 0)
    (ht : 0 ≤ t) : transfer B Φ (transfer Φ B t) = t := by
  unfold transfer
  by_cases hΦ0 : Φ = 0
  · have hB0 : B = 0 := h.1 hΦ0
    rw [hΦ0, hB0]
    simp [ht]
  · have hB0 : B ≠ 0 := fun e => hΦ0 (h.2 e)
    have hΦp : 0 < Φ := lt_of_le_of_ne hΦ (Ne.symm hΦ0)
    have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    rcases le_or_gt t Φ with htΦ | htΦ
    · have h1 : t / Φ ≤ 1 := (div_le_one hΦp).2 htΦ
      rw [min_eq_left h1, max_eq_right (sub_nonpos.2 htΦ), add_zero]
      have h2 : B * (t / Φ) / B = t / Φ := by field_simp
      have h3 : B * (t / Φ) - B ≤ 0 := by nlinarith
      rw [h2, min_eq_left h1, max_eq_right h3, add_zero]
      field_simp
    · have h1 : 1 ≤ t / Φ := (one_le_div hΦp).2 htΦ.le
      rw [min_eq_right h1, max_eq_left (sub_nonneg.2 htΦ.le), mul_one]
      have h2 : 1 ≤ (B + (t - Φ)) / B := (one_le_div hBp).2 (by linarith)
      rw [min_eq_right h2, max_eq_left (by linarith), mul_one]
      ring

/-- The transfer function is continuous in its three arguments at a point where `B` vanishes
if `Φ` does. -/
theorem continuousAt_transfer {X : Type*} [TopologicalSpace X] {d m n : X → ℝ} {x : X}
    (hd : ContinuousAt d x) (hm : ContinuousAt m x) (hn : ContinuousAt n x)
    (hd0 : ∀ y, 0 ≤ d y) (hn0 : ∀ y, 0 ≤ n y) (h : d x = 0 → m x = 0) :
    ContinuousAt (fun y => transfer (d y) (m y) (n y)) x := by
  unfold transfer
  refine ContinuousAt.add ?_ ((hn.sub hd).max continuousAt_const)
  by_cases hdx : d x = 0
  · have hmx : m x = 0 := h hdx
    have h0 : m x * min (n x / d x) 1 = 0 := by rw [hmx, zero_mul]
    rw [ContinuousAt, h0]
    have hm' : Filter.Tendsto (fun y => |m y|) (𝓝 x) (𝓝 0) := by
      have h2 : Filter.Tendsto (fun y => |m y|) (𝓝 x) (𝓝 |m x|) := hm.abs
      rwa [hmx, abs_zero] at h2
    refine squeeze_zero_norm (fun y => ?_) hm'
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |min (n y / d y) 1| ≤ 1 := by
      rw [abs_of_nonneg (le_min (div_nonneg (hn0 y) (hd0 y)) zero_le_one)]
      exact min_le_right _ _
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  · exact hm.mul ((hn.div hd hdx).min continuousAt_const)

/-- The point `(max (f a) 0, g a)` of the half-plane depends continuously on `a` in a set on
which `f` and `g` are continuous. -/
theorem continuousOn_pt {α : Type*} [TopologicalSpace α] {f g : α → ℝ} {s : Set α}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun a => pt (f a) (g a)) s := by
  unfold pt
  refine (𝓡∂ 2).continuous_symm.comp_continuousOn ?_
  have h : ContinuousOn (fun a : α => (![f a, g a] : Fin 2 → ℝ)) s := by
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · exact hf
    · exact hg
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn h

/-! ### Bump functions and their graphs -/

/-- The function `φ` is continuous, positive on the open interval `(p, q)` and zero outside
it, and the interval is not empty. -/
structure IsBump (φ : ℝ → ℝ) (p q : ℝ) : Prop where
  /-- The function is continuous. -/
  continuous : Continuous φ
  /-- The function is positive inside the interval. -/
  pos : ∀ w, p < w → w < q → 0 < φ w
  /-- The function vanishes outside the open interval. -/
  zero : ∀ w, w ≤ p ∨ q ≤ w → φ w = 0
  /-- The interval is not empty. -/
  lt : p < q

/-- The graph of `φ` over the interval `[p, q]` of the boundary line of the closed half-plane:
the points `(φ w, w)` with `p ≤ w ≤ q`. -/
def graphArc (φ : ℝ → ℝ) (p q : ℝ) : Set (EuclideanHalfSpace 2) :=
  {x | p ≤ x.val 1 ∧ x.val 1 ≤ q ∧ x.val 0 = φ (x.val 1)}

section Graph

variable {φ : ℝ → ℝ} {p q : ℝ}

/-- A bump function vanishes exactly outside its open interval. -/
theorem IsBump.eq_zero_iff (h : IsBump φ p q) (w : ℝ) : φ w = 0 ↔ w ≤ p ∨ q ≤ w := by
  refine ⟨fun e => ?_, h.zero w⟩
  by_contra hc
  rw [not_or, not_le, not_le] at hc
  exact (h.pos w hc.1 hc.2).ne' e

/-- A bump function is nonnegative. -/
theorem IsBump.nonneg (h : IsBump φ p q) (w : ℝ) : 0 ≤ φ w := by
  by_cases hw : w ≤ p ∨ q ≤ w
  · exact (h.zero w hw).ge
  · rw [not_or, not_le, not_le] at hw
    exact (h.pos w hw.1 hw.2).le

/-- The reflected bump function `w ↦ φ (p + q - w)`. -/
theorem IsBump.reflect (h : IsBump φ p q) : IsBump (fun w => φ (p + q - w)) p q :=
  ⟨h.continuous.comp (continuous_const.sub continuous_id),
    fun w h1 h2 => h.pos _ (by linarith) (by linarith),
    fun w hw => h.zero _ (by rcases hw with hw | hw <;> [right; left] <;> linarith), h.lt⟩

/-- The graph arc is the image of the interval `[p, q]` under `w ↦ (φ w, w)`. -/
theorem graphArc_eq_image (h : IsBump φ p q) :
    graphArc φ p q = (fun w => pt (φ w) w) '' Icc p q := by
  ext x
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨x.val 1, ⟨h1, h2⟩, ?_⟩
    change pt (φ (x.val 1)) (x.val 1) = x
    rw [← h3]
    exact pt_val_self x
  · rintro ⟨w, hw, rfl⟩
    change p ≤ (pt (φ w) w).val 1 ∧ (pt (φ w) w).val 1 ≤ q ∧
      (pt (φ w) w).val 0 = φ ((pt (φ w) w).val 1)
    rw [pt_val_one, pt_val_zero, max_eq_left (h.nonneg w)]
    exact ⟨hw.1, hw.2, rfl⟩

/-! ### The planar charts at the inner points -/

/-- The chart of the open half-plane that straightens the graph of `φ`: the map
`(x₀, x₁) ↦ (x₁ - c) + (x₀ - φ x₁) i`, with inverse `z ↦ (im z + φ (re z + c), re z + c)`. -/
noncomputable def planarChart (hφ : Continuous φ) (c : ℝ) :
    OpenPartialHomeomorph (EuclideanHalfSpace 2) ℂ where
  toFun x := ((x.val 1 - c : ℝ) : ℂ) + ((x.val 0 - φ (x.val 1) : ℝ) : ℂ) * Complex.I
  invFun z := pt (z.im + φ (z.re + c)) (z.re + c)
  source := {x | 0 < x.val 0}
  target := {z | 0 < z.im + φ (z.re + c)}
  map_source' := by
    intro x hx
    change 0 < (_ : ℂ).im + φ ((_ : ℂ).re + c)
    rw [re_add_mul_I, im_add_mul_I, sub_add_cancel, sub_add_cancel]
    exact hx
  map_target' := by
    intro z hz
    change 0 < (pt _ _).val 0
    rw [pt_val_zero]
    exact lt_max_of_lt_left hz
  left_inv' := by
    intro x hx
    rw [re_add_mul_I, im_add_mul_I, sub_add_cancel, sub_add_cancel]
    exact pt_val_self x
  right_inv' := by
    intro z hz
    have hz' : 0 < z.im + φ (z.re + c) := hz
    apply Complex.ext
    · rw [re_add_mul_I, pt_val_one]
      ring
    · rw [im_add_mul_I, pt_val_zero, pt_val_one, max_eq_left hz'.le]
      ring
  open_source := isOpen_lt continuous_const (continuous_val 0)
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := by
    have h0 := continuous_val 0
    have h1 := continuous_val 1
    exact Continuous.continuousOn (by fun_prop)
  continuousOn_invFun := (continuous_pt (by fun_prop) (by fun_prop)).continuousOn

/-- At a point that is not an end, the graph arc is a line in a planar chart. -/
theorem planarAt_graphArc (h : IsBump φ p q) {x : EuclideanHalfSpace 2}
    (hx : x ∈ graphArc φ p q) (hxp : x.val 1 ≠ p) (hxq : x.val 1 ≠ q) :
    PlanarAt (graphArc φ p q) x {z | z.im = 0} := by
  obtain ⟨h1, h2, h3⟩ := hx
  have hpos : 0 < x.val 0 := by
    rw [h3]
    exact h.pos _ (lt_of_le_of_ne h1 (Ne.symm hxp)) (lt_of_le_of_ne h2 hxq)
  refine ⟨planarChart h.continuous (x.val 1), hpos, ?_, ?_⟩
  · change ((x.val 1 - x.val 1 : ℝ) : ℂ) + ((x.val 0 - φ (x.val 1) : ℝ) : ℂ) * Complex.I = 0
    rw [h3]
    simp
  · rw [image_inter_source_eq_iff]
    intro y hy
    have hy0 : 0 < y.val 0 := hy
    change y ∈ graphArc φ p q ↔ (((y.val 1 - x.val 1 : ℝ) : ℂ) +
      ((y.val 0 - φ (y.val 1) : ℝ) : ℂ) * Complex.I).im = 0
    rw [im_add_mul_I]
    constructor
    · rintro ⟨-, -, e⟩
      rw [e, sub_self]
    · intro e
      have e' : y.val 0 = φ (y.val 1) := by linarith
      have hne : ¬ (y.val 1 ≤ p ∨ q ≤ y.val 1) := fun hc => by
        rw [e', h.zero _ hc] at hy0
        exact lt_irrefl _ hy0
      rw [not_or, not_le, not_le] at hne
      exact ⟨hne.1.le, hne.2.le, e'⟩

/-! ### The half-plane charts at the two ends -/

/-- The chart of the part `x₁ < q` of the closed half-plane onto an open part of the closed
upper half-plane that opens the cusp between the graph of `φ` and the boundary line at the end
`(0, p)`: the point `(x₀, x₁)` goes to `u + v i` with `u + v = x₁ - p` and
`v = transfer (φ x₁) (max (x₁ - p) 0) x₀`. -/
noncomputable def endChart (h : IsBump φ p q) :
    OpenPartialHomeomorph (EuclideanHalfSpace 2) halfPlane where
  toFun x := ⟨((x.val 1 - p - transfer (φ (x.val 1)) (max (x.val 1 - p) 0) (x.val 0) : ℝ) : ℂ) +
      ((transfer (φ (x.val 1)) (max (x.val 1 - p) 0) (x.val 0) : ℝ) : ℂ) * Complex.I, by
    change 0 ≤ (_ : ℂ).im
    rw [im_add_mul_I]
    exact transfer_nonneg (h.nonneg _) (le_max_right _ _) x.property⟩
  invFun w := pt (transfer (max ((w : ℂ).re + (w : ℂ).im) 0) (φ (p + ((w : ℂ).re + (w : ℂ).im)))
    (w : ℂ).im) (p + ((w : ℂ).re + (w : ℂ).im))
  source := {x | x.val 1 < q}
  target := {w | p + ((w : ℂ).re + (w : ℂ).im) < q}
  map_source' := by
    intro x hx
    have hx' : x.val 1 < q := hx
    change p + ((_ : ℂ).re + (_ : ℂ).im) < q
    rw [re_add_mul_I, im_add_mul_I]
    linarith
  map_target' := by
    intro w hw
    change (pt _ _).val 1 < q
    rw [pt_val_one]
    exact hw
  left_inv' := by
    intro x hx
    have hx' : x.val 1 < q := hx
    change pt (transfer (max ((_ : ℂ).re + (_ : ℂ).im) 0) (φ (p + ((_ : ℂ).re + (_ : ℂ).im)))
      (_ : ℂ).im) (p + ((_ : ℂ).re + (_ : ℂ).im)) = x
    rw [re_add_mul_I, im_add_mul_I]
    have e : x.val 1 - p - transfer (φ (x.val 1)) (max (x.val 1 - p) 0) (x.val 0) +
        transfer (φ (x.val 1)) (max (x.val 1 - p) 0) (x.val 0) = x.val 1 - p := by ring
    have e' : p + (x.val 1 - p) = x.val 1 := by ring
    rw [e, e', transfer_transfer (h.nonneg _) (le_max_right _ _) ?_ x.property]
    · exact pt_val_self x
    · rw [h.eq_zero_iff, max_eq_right_iff, sub_nonpos]
      exact ⟨fun hc => hc.resolve_right (not_le.2 hx'), Or.inl⟩
  right_inv' := by
    intro w hw
    have hw' : p + ((w : ℂ).re + (w : ℂ).im) < q := hw
    have hw0 : 0 ≤ (w : ℂ).im := w.property
    have hX : 0 ≤ transfer (max ((w : ℂ).re + (w : ℂ).im) 0)
        (φ (p + ((w : ℂ).re + (w : ℂ).im))) (w : ℂ).im :=
      transfer_nonneg (le_max_right _ _) (h.nonneg _) hw0
    have e : p + ((w : ℂ).re + (w : ℂ).im) - p = (w : ℂ).re + (w : ℂ).im := by ring
    have key : transfer (φ (p + ((w : ℂ).re + (w : ℂ).im))) (max ((w : ℂ).re + (w : ℂ).im) 0)
        (transfer (max ((w : ℂ).re + (w : ℂ).im) 0) (φ (p + ((w : ℂ).re + (w : ℂ).im)))
          (w : ℂ).im) = (w : ℂ).im := by
      refine transfer_transfer (le_max_right _ _) (h.nonneg _) ?_ hw0
      rw [h.eq_zero_iff, max_eq_right_iff]
      constructor
      · intro hc
        left
        linarith
      · intro hc
        rcases hc with hc | hc
        · linarith
        · exact absurd hw' (not_lt.2 hc)
    apply Subtype.ext
    apply Complex.ext
    · rw [re_add_mul_I, pt_val_one, pt_val_zero, max_eq_left hX, e, key]
      ring
    · rw [im_add_mul_I, pt_val_one, pt_val_zero, max_eq_left hX, e, key]
  open_source := isOpen_lt (continuous_val 1) continuous_const
  open_target := isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun := by
    have h0 := continuous_val 0
    have h1 := continuous_val 1
    have hV : ContinuousOn (fun x : EuclideanHalfSpace 2 =>
        transfer (φ (x.val 1)) (max (x.val 1 - p) 0) (x.val 0)) {x | x.val 1 < q} := by
      intro x hx
      have hx' : x.val 1 < q := hx
      refine (continuousAt_transfer (d := fun y : EuclideanHalfSpace 2 => φ (y.val 1))
        (m := fun y : EuclideanHalfSpace 2 => max (y.val 1 - p) 0)
        (n := fun y : EuclideanHalfSpace 2 => y.val 0) ?_ ?_ h0.continuousAt
        (fun y => h.nonneg _) (fun y => y.property) ?_).continuousWithinAt
      · exact (h.continuous.comp h1).continuousAt
      · exact ((h1.sub continuous_const).max continuous_const).continuousAt
      · intro hd
        rw [max_eq_right_iff, sub_nonpos]
        exact ((h.eq_zero_iff _).1 hd).resolve_right (not_le.2 hx')
    rw [Topology.IsEmbedding.subtypeVal.continuousOn_iff]
    exact (Complex.continuous_ofReal.comp_continuousOn
      (((h1.sub continuous_const).continuousOn).sub hV)).add
      ((Complex.continuous_ofReal.comp_continuousOn hV).mul continuousOn_const)
  continuousOn_invFun := by
    have hre : Continuous fun w : halfPlane => (w : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have him : Continuous fun w : halfPlane => (w : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    refine continuousOn_pt ?_ (continuous_const.add (hre.add him)).continuousOn
    intro w hw
    have hw' : p + ((w : ℂ).re + (w : ℂ).im) < q := hw
    refine (continuousAt_transfer (d := fun y : halfPlane => max ((y : ℂ).re + (y : ℂ).im) 0)
      (m := fun y : halfPlane => φ (p + ((y : ℂ).re + (y : ℂ).im)))
      (n := fun y : halfPlane => (y : ℂ).im) ?_ ?_ him.continuousAt
      (fun y => le_max_right _ _) (fun y => y.property) ?_).continuousWithinAt
    · exact ((hre.add him).max continuous_const).continuousAt
    · exact (h.continuous.comp (continuous_const.add (hre.add him))).continuousAt
    · intro hd
      rw [max_eq_right_iff] at hd
      exact h.zero _ (Or.inl (by linarith))

/-- At its end `(0, p)` the graph arc is a ray in a half-plane chart: the ray from `0` through
`i`. -/
theorem halfPlanarAt_graphArc_left (h : IsBump φ p q) {x : EuclideanHalfSpace 2}
    (hx : x ∈ graphArc φ p q) (hxp : x.val 1 = p) :
    HalfPlanarAt (graphArc φ p q) x (star {Complex.I}) := by
  have hx0 : x.val 0 = 0 := by
    rw [hx.2.2, hxp]
    exact h.zero p (Or.inl le_rfl)
  refine ⟨endChart h, ?_, ?_, ?_⟩
  · change x.val 1 < q
    rw [hxp]
    exact h.lt
  · change ((x.val 1 - p - transfer (φ (x.val 1)) (max (x.val 1 - p) 0) (x.val 0) : ℝ) : ℂ) +
      ((transfer (φ (x.val 1)) (max (x.val 1 - p) 0) (x.val 0) : ℝ) : ℂ) * Complex.I = 0
    have e : transfer (φ (x.val 1)) (max (x.val 1 - p) 0) (x.val 0) = 0 := by
      rw [hx0, hxp, h.zero p (Or.inl le_rfl), sub_self, max_self]
      exact transfer_self fun _ => rfl
    rw [e, hxp]
    simp
  · rw [image_inter_source_eq_iff]
    intro y hy
    have hy1 : y.val 1 < q := hy
    change y ∈ graphArc φ p q ↔
      ((y.val 1 - p - transfer (φ (y.val 1)) (max (y.val 1 - p) 0) (y.val 0) : ℝ) : ℂ) +
        ((transfer (φ (y.val 1)) (max (y.val 1 - p) 0) (y.val 0) : ℝ) : ℂ) * Complex.I ∈
          star {Complex.I}
    have hiff : φ (y.val 1) = 0 ↔ max (y.val 1 - p) 0 = 0 := by
      rw [h.eq_zero_iff, max_eq_right_iff, sub_nonpos]
      exact ⟨fun hc => hc.resolve_right (not_le.2 hy1), Or.inl⟩
    constructor
    · rintro ⟨h1, -, h3⟩
      have e : transfer (φ (y.val 1)) (max (y.val 1 - p) 0) (y.val 0) = y.val 1 - p := by
        rw [h3, transfer_self hiff.1, max_eq_left (sub_nonneg.2 h1)]
      refine ⟨Complex.I, Finset.mem_singleton_self _, y.val 1 - p, sub_nonneg.2 h1, ?_⟩
      rw [e, sub_self]
      simp
    · rintro ⟨u, hu, t, -, e⟩
      rw [Finset.mem_singleton] at hu
      subst hu
      have hre := congrArg Complex.re e
      rw [re_add_mul_I] at hre
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self] at hre
      have hV : transfer (φ (y.val 1)) (max (y.val 1 - p) 0) (y.val 0) = y.val 1 - p := by
        linarith
      have hV0 : 0 ≤ y.val 1 - p := by
        rw [← hV]
        exact transfer_nonneg (h.nonneg _) (le_max_right _ _) y.property
      have hB : max (y.val 1 - p) 0 = y.val 1 - p := max_eq_left hV0
      have hinv := transfer_transfer (h.nonneg (y.val 1)) (le_max_right (y.val 1 - p) 0) hiff
        y.property
      rw [hV] at hinv
      nth_rewrite 2 [← hB] at hinv
      rw [transfer_self hiff.2] at hinv
      exact ⟨sub_nonneg.1 hV0, hy1.le, hinv.symm⟩

/-- The reflection `(x₀, x₁) ↦ (x₀, c - x₁)` of the closed half-plane. -/
noncomputable def reflect (c : ℝ) : EuclideanHalfSpace 2 ≃ₜ EuclideanHalfSpace 2 where
  toFun x := pt (x.val 0) (c - x.val 1)
  invFun x := pt (x.val 0) (c - x.val 1)
  left_inv x := by
    change pt ((pt (x.val 0) (c - x.val 1)).val 0) (c - (pt (x.val 0) (c - x.val 1)).val 1) = x
    rw [pt_val_zero, pt_val_one, max_eq_left x.property, sub_sub_cancel]
    exact pt_val_self x
  right_inv x := by
    change pt ((pt (x.val 0) (c - x.val 1)).val 0) (c - (pt (x.val 0) (c - x.val 1)).val 1) = x
    rw [pt_val_zero, pt_val_one, max_eq_left x.property, sub_sub_cancel]
    exact pt_val_self x
  continuous_toFun := continuous_pt (continuous_val 0) (continuous_const.sub (continuous_val 1))
  continuous_invFun := continuous_pt (continuous_val 0) (continuous_const.sub (continuous_val 1))

/-- The first coordinate of the reflected point. -/
theorem reflect_val_zero (c : ℝ) (x : EuclideanHalfSpace 2) : (reflect c x).val 0 = x.val 0 := by
  change (pt (x.val 0) (c - x.val 1)).val 0 = x.val 0
  rw [pt_val_zero, max_eq_left x.property]

/-- The second coordinate of the reflected point. -/
theorem reflect_val_one (c : ℝ) (x : EuclideanHalfSpace 2) :
    (reflect c x).val 1 = c - x.val 1 := by
  change (pt (x.val 0) (c - x.val 1)).val 1 = c - x.val 1
  rw [pt_val_one]

/-- The reflection is an involution. -/
theorem reflect_reflect (c : ℝ) (x : EuclideanHalfSpace 2) : reflect c (reflect c x) = x :=
  (reflect c).left_inv x

/-- The reflection maps the graph of `φ` into the graph of the reflected function. -/
theorem reflect_mem_graphArc {x : EuclideanHalfSpace 2} (hx : x ∈ graphArc φ p q) :
    reflect (p + q) x ∈ graphArc (fun w => φ (p + q - w)) p q := by
  obtain ⟨h1, h2, h3⟩ := hx
  change p ≤ (reflect (p + q) x).val 1 ∧ (reflect (p + q) x).val 1 ≤ q ∧
    (reflect (p + q) x).val 0 = φ (p + q - (reflect (p + q) x).val 1)
  rw [reflect_val_zero, reflect_val_one, sub_sub_cancel]
  exact ⟨by linarith, by linarith, h3⟩

/-- The reflection maps the graph of the reflected function onto the graph of `φ`. -/
theorem reflect_image_graphArc :
    reflect (p + q) '' graphArc (fun w => φ (p + q - w)) p q = graphArc φ p q := by
  have hrr : (fun w => (fun w => φ (p + q - w)) (p + q - w)) = φ := by
    funext w
    simp
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := reflect_mem_graphArc hy
    rwa [hrr] at this
  · intro hx
    exact ⟨reflect (p + q) x, reflect_mem_graphArc hx, reflect_reflect _ x⟩

/-- At its end `(0, q)` the graph arc is a ray in a half-plane chart. -/
theorem halfPlanarAt_graphArc_right (h : IsBump φ p q) {x : EuclideanHalfSpace 2}
    (hx : x ∈ graphArc φ p q) (hxq : x.val 1 = q) :
    HalfPlanarAt (graphArc φ p q) x (star {Complex.I}) := by
  have h1 := (halfPlanarAt_graphArc_left h.reflect (reflect_mem_graphArc hx)
    (by rw [reflect_val_one, hxq]; ring)).image (reflect (p + q))
  rwa [reflect_image_graphArc, reflect_reflect] at h1

/-! ### The graph arc is an irreducible diagram -/

variable {M : Set (EuclideanHalfSpace 2)}

/-- The graph of a bump function over `[p, q]` is a curve diagram of the half-plane when the
marked points on it are its two ends `(0, p)` and `(0, q)`: an arc between two marked points of
the boundary. -/
theorem isCurveDiagram_graphArc (h : IsBump φ p q)
    (hM : ∀ x ∈ graphArc φ p q, x ∈ M ↔ x.val 1 = p ∨ x.val 1 = q) :
    IsCurveDiagram M (graphArc φ p q) := by
  refine ⟨?_, fun x hx hxM => Or.inl (planarAt_graphArc h hx
    (fun e => hxM ((hM x hx).2 (Or.inl e))) (fun e => hxM ((hM x hx).2 (Or.inr e)))),
    fun x hx hxM => ?_, ?_⟩
  · rw [graphArc_eq_image h]
    exact isCompact_Icc.image (continuous_pt h.continuous continuous_id)
  · refine ⟨{Complex.I}, Finset.singleton_nonempty _, by simp, Or.inr ⟨by simp, ?_⟩⟩
    rcases (hM x hx).1 hxM with e | e
    · exact halfPlanarAt_graphArc_left h hx e
    · exact halfPlanarAt_graphArc_right h hx e
  · refine (Set.toFinite ({pt 0 p, pt 0 q} : Set (EuclideanHalfSpace 2))).subset ?_
    rintro x ⟨hx, hxM⟩
    rw [← pt_val_self x, hx.2.2]
    rcases (hM x hx).1 hxM with e | e
    · rw [e, h.zero p (Or.inl le_rfl)]
      exact Or.inl rfl
    · rw [e, h.zero q (Or.inr le_rfl)]
      exact Or.inr rfl

/-- The graph of a bump function over `[p, q]` is an irreducible diagram of the half-plane when
the marked points on it are its two ends: a simple arc, which contains no circle. -/
theorem isIrreducible_graphArc (h : IsBump φ p q)
    (hM : ∀ x ∈ graphArc φ p q, x ∈ M ↔ x.val 1 = p ∨ x.val 1 = q) :
    IsIrreducible M (graphArc φ p q) := by
  have hc : ContinuousOn (fun x : EuclideanHalfSpace 2 => x.val 1) (graphArc φ p q) :=
    (continuous_val 1).continuousOn
  have hinj : InjOn (fun x : EuclideanHalfSpace 2 => x.val 1) (graphArc φ p q) := by
    intro x hx y hy e
    have e' : x.val 1 = y.val 1 := e
    rw [← pt_val_self x, ← pt_val_self y, hx.2.2, hy.2.2, e']
  exact ⟨isCurveDiagram_graphArc h hM, fun x hx hxM => planarAt_graphArc h hx
    (fun e => hxM ((hM x hx).2 (Or.inl e))) (fun e => hxM ((hM x hx).2 (Or.inr e))),
    fun K' => not_isLoopRemoval_of_injOn hc hinj, fun K' y => not_isLoopRemoval_of_injOn hc hinj,
    not_hasMonogon_of_injOn hc hinj⟩

/-- The graph of a bump function over `[p, q]` without its two ends is connected. -/
theorem isConnected_graphArc_diff (h : IsBump φ p q)
    (hM : ∀ x ∈ graphArc φ p q, x ∈ M ↔ x.val 1 = p ∨ x.val 1 = q) :
    IsConnected (graphArc φ p q \ M) := by
  have e : graphArc φ p q \ M = (fun w => pt (φ w) w) '' Ioo p q := by
    ext x
    constructor
    · rintro ⟨hx, hxM⟩
      refine ⟨x.val 1, ⟨lt_of_le_of_ne hx.1 fun e => hxM ((hM x hx).2 (Or.inl e.symm)),
        lt_of_le_of_ne hx.2.1 fun e => hxM ((hM x hx).2 (Or.inr e))⟩, ?_⟩
      change pt (φ (x.val 1)) (x.val 1) = x
      rw [← hx.2.2]
      exact pt_val_self x
    · rintro ⟨w, hw, rfl⟩
      have hmem : pt (φ w) w ∈ graphArc φ p q := by
        rw [graphArc_eq_image h]
        exact ⟨w, ⟨hw.1.le, hw.2.le⟩, rfl⟩
      refine ⟨hmem, fun hxM => ?_⟩
      have h1 := (hM _ hmem).1 hxM
      rw [pt_val_one] at h1
      rcases h1 with h1 | h1
      · exact hw.1.ne' h1
      · exact hw.2.ne h1
  rw [e]
  exact (isConnected_Ioo h.lt).image _ (continuous_pt h.continuous continuous_id).continuousOn

end Graph

/-! ### Two families of graph arcs -/

section Families

open Skein.HalfPlaneCrossing

/-- The function `w ↦ X w * cut p q w` is a bump function on `(p, q)` when `X` is continuous and
positive. -/
theorem isBump_mul_cut {X : ℝ → ℝ} (hX : Continuous X) (hX0 : ∀ w, 0 < X w) {p q : ℝ}
    (hpq : p < q) : IsBump (fun w => X w * cut p q w) p q := by
  refine ⟨hX.mul (contDiff_cut p q).continuous, fun w h1 h2 => ?_, fun w hw => ?_, hpq⟩
  · refine mul_pos (hX0 w) (lt_of_le_of_ne (cut_nonneg p q w) fun e => ?_)
    rcases cut_eq_zero_iff.1 e.symm with h | h <;> linarith
  · rw [cut_eq_zero_iff.2 hw, mul_zero]

/-- The image of `[0, 1]` under the curve `t ↦ (X w * cut p q w, w)`, where `w = param p q t`,
is the graph of `w ↦ X w * cut p q w` over `[p, q]`. -/
theorem curve_image_eq_graphArc {X : ℝ → ℝ} (hX0 : ∀ w, 0 < X w) {p q : ℝ} (hpq : p < q) :
    curve X (fun w => w) p q '' Icc 0 1 = graphArc (fun w => X w * cut p q w) p q := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hw := param_mem_Icc hpq.le ht
    exact ⟨by rw [curve_val_one]; exact hw.1, by rw [curve_val_one]; exact hw.2,
      by rw [curve_val_zero fun w => (hX0 w).le, curve_val_one]⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨t, ht, e⟩ := exists_param_eq hpq ⟨h1, h2⟩
    refine ⟨t, ht, ?_⟩
    have h3' : x.val 0 = X (x.val 1) * cut p q (x.val 1) := h3
    rw [curve, e, ← h3']
    exact pt_val_self x

/-- The function `w ↦ max (w (1 - w)) 0` is a bump function on `(0, 1)`. -/
theorem isBump_arch : IsBump (fun w : ℝ => max (w * (1 - w)) 0) 0 1 := by
  refine ⟨(continuous_id.mul (continuous_const.sub continuous_id)).max continuous_const,
    fun w h1 h2 => lt_max_of_lt_left (mul_pos h1 (by linarith)), fun w hw => ?_, one_pos⟩
  refine max_eq_right ?_
  rcases hw with hw | hw <;> nlinarith

/-- The arc `t ↦ (t (1 - t), t)` over `[0, 1]` is the graph of `w ↦ max (w (1 - w)) 0` over
`[0, 1]`. -/
theorem arch_image_eq_graphArc :
    Skein.arch id '' Icc 0 1 = graphArc (fun w : ℝ => max (w * (1 - w)) 0) 0 1 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [Skein.MarkedHalfPlane.arch_eq_pt]
    exact ⟨by rw [pt_val_one]; exact ht.1, by rw [pt_val_one]; exact ht.2,
      by rw [pt_val_zero, pt_val_one]; rfl⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨x.val 1, ⟨h1, h2⟩, ?_⟩
    have h3' : x.val 0 = max (x.val 1 * (1 - x.val 1)) 0 := h3
    have h4 : x.val 1 * (1 - x.val 1) = x.val 0 := by
      rw [h3', max_eq_left (mul_nonneg h1 (by linarith))]
    rw [Skein.MarkedHalfPlane.arch_eq_pt, h4]
    exact pt_val_self x

end Families

end MarkedSurface.HalfPlaneGraphArc
