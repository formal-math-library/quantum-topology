/-
Smooth squeezes of space towards a point, affine on a box and fixed outside a larger one.
-/
import Canon.Lemmas.RibbonGraph.DiagramMap
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Squeezes of space on a box

A box is given by its lowest corner `a` and its highest corner `b`. For `0 < r`, `s < 1` and a
centre `c` in the box, `RibbonGraphB.boxSqueeze r a b c s` is a smooth injective map of space that
keeps the orientation, is the identity outside the box widened by `r`, and is the homothety of
centre `c` and ratio `1 - s` inside the box. It moves the coordinates one after another, the
height first, so the new height depends on the old point through the height stage alone.

## Main definitions

* `RibbonGraphB.plateau`: a smooth bump, `1` on an interval and `0` outside a larger one.
* `RibbonGraphB.squeezeLine`: the squeeze of the line.
* `RibbonGraphB.boxSqueeze`: the squeeze of space.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- A smooth function of the line with values in `[0, 1]`, equal to `1` on `[a, b]` and to `0`
outside `(a - r, b + r)`, increasing before `a` and decreasing after `b`. -/
def plateau (r a b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (a - r)) / r) * Real.smoothTransition ((b + r - t) / r)

/-- The plateau is smooth. -/
theorem contDiff_plateau (r a b : ℝ) : ContDiff ℝ ∞ (plateau r a b) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

/-- The plateau is not negative. -/
theorem plateau_nonneg (r a b t : ℝ) : 0 ≤ plateau r a b t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The plateau is at most one. -/
theorem plateau_le_one (r a b t : ℝ) : plateau r a b t ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

variable {r : ℝ} (hr : 0 < r)
include hr

/-- The plateau is one on the interval. -/
theorem plateau_eq_one {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) : plateau r a b t = 1 := by
  rw [plateau, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · rw [le_div_iff₀ hr]; linarith
  · rw [le_div_iff₀ hr]; linarith

/-- The plateau is zero outside the widened interval. -/
theorem plateau_eq_zero {a b t : ℝ} (h : t ≤ a - r ∨ b + r ≤ t) : plateau r a b t = 0 := by
  rcases h with h | h
  · rw [plateau, Real.smoothTransition.zero_of_nonpos, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (x := (b + r - t) / r), mul_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le

/-- The plateau does not grow away from a point of the interval. -/
theorem sub_mul_deriv_plateau_nonpos {a b c t : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    (t - c) * deriv (plateau r a b) t ≤ 0 := by
  set f : ℝ → ℝ := fun u => Real.smoothTransition ((u - (a - r)) / r) with hf
  set g : ℝ → ℝ := fun u => Real.smoothTransition ((b + r - u) / r) with hg
  have hfd : Differentiable ℝ f :=
    (Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp)).comp
      ((differentiable_id.sub (differentiable_const _)).div_const _)
  have hgd : Differentiable ℝ g :=
    (Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp)).comp
      (((differentiable_const _).sub differentiable_id).div_const _)
  have hfm : 0 ≤ deriv f t :=
    (Real.smoothTransition.monotone.comp fun u v huv => by
      exact (div_le_div_iff_of_pos_right hr).2 (by linarith)).deriv_nonneg
  have hgm : deriv g t ≤ 0 :=
    Antitone.deriv_nonpos fun u v huv =>
      Real.smoothTransition.monotone ((div_le_div_iff_of_pos_right hr).2 (by linarith))
  have hmax : ∀ {h : ℝ → ℝ}, (∀ u, h u ≤ 1) → h t = 1 → deriv h t = 0 := fun hle h1 =>
    IsLocalMax.deriv_eq_zero (Eventually.of_forall fun u => (hle u).trans h1.ge)
  have hd : deriv (plateau r a b) t = deriv f t * g t + f t * deriv g t :=
    deriv_mul hfd.differentiableAt hgd.differentiableAt
  rw [hd]
  rcases le_total t c with h | h
  · have hg0 : deriv g t = 0 := hmax (fun u => Real.smoothTransition.le_one _)
      (Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hr]; linarith))
    rw [hg0, mul_zero, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (mul_nonneg hfm (Real.smoothTransition.nonneg _))
  · have hf0 : deriv f t = 0 := hmax (fun u => Real.smoothTransition.le_one _)
      (Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hr]; linarith))
    rw [hf0, zero_mul, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) hgm)

omit hr

/-- The squeeze of the line with the weight `w`: it brings `t` nearer to `c` by the fraction
`w` times the plateau. -/
def squeezeLine (r a b c w t : ℝ) : ℝ :=
  t - w * plateau r a b t * (t - c)

/-- The squeeze of the line is smooth in the weight and the point. -/
theorem contDiff_squeezeLine (r a b c : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => squeezeLine r a b c p.1 p.2 :=
  contDiff_snd.sub ((contDiff_fst.mul ((contDiff_plateau r a b).comp contDiff_snd)).mul
    (contDiff_snd.sub contDiff_const))

include hr

/-- The squeeze of the line has positive derivative for weights below one. -/
theorem deriv_squeezeLine_pos {a b c w t : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (hw : 0 ≤ w)
    (hw1 : w < 1) : 0 < deriv (squeezeLine r a b c w) t := by
  have hp : DifferentiableAt ℝ (plateau r a b) t :=
    ((contDiff_plateau r a b).differentiable (by simp)).differentiableAt
  have hd : HasDerivAt (squeezeLine r a b c w)
      (1 - (w * deriv (plateau r a b) t * (t - c) + w * plateau r a b t * 1)) t :=
    (hasDerivAt_id t).sub ((hp.hasDerivAt.const_mul w).mul ((hasDerivAt_id t).sub_const c))
  rw [hd.deriv]
  have h1 := sub_mul_deriv_plateau_nonpos hr (t := t) hac hcb
  have h2 := plateau_le_one r a b t
  nlinarith [plateau_nonneg r a b t]

/-- The squeeze of the line is strictly increasing for weights below one. -/
theorem strictMono_squeezeLine {a b c w : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (hw : 0 ≤ w)
    (hw1 : w < 1) : StrictMono (squeezeLine r a b c w) :=
  strictMono_of_deriv_pos fun _ => deriv_squeezeLine_pos hr hac hcb hw hw1

/-- Inside the interval the squeeze of the line is the homothety. -/
theorem squeezeLine_eq {a b c w t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    squeezeLine r a b c w t = c + (1 - w) * (t - c) := by
  rw [squeezeLine, plateau_eq_one hr ha hb]
  ring

/-- Outside the widened interval the squeeze of the line fixes the points. -/
theorem squeezeLine_eq_self {a b c w t : ℝ} (h : t ≤ a - r ∨ b + r ≤ t) :
    squeezeLine r a b c w t = t := by
  rw [squeezeLine, plateau_eq_zero hr h]
  ring

omit hr

variable (r) (a b c : ℝ × ℝ × ℝ) (s : ℝ)

/-- The first stage of the squeeze of space, on the height. -/
def squeezeHeight (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.1, x.2.1, squeezeLine r a.2.2 b.2.2 c.2.2
    (s * plateau r a.1 b.1 x.1 * plateau r a.2.1 b.2.1 x.2.1) x.2.2)

/-- The second stage of the squeeze of space, on the first coordinate. -/
def squeezeFirst (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (squeezeLine r a.1 b.1 c.1
    (s * plateau r a.2.1 b.2.1 x.2.1 * plateau r a.2.2 b.2.2 x.2.2) x.1, x.2.1, x.2.2)

/-- The last stage of the squeeze of space, on the second coordinate. -/
def squeezeSecond (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.1, squeezeLine r a.2.1 b.2.1 c.2.1
    (s * plateau r a.1 b.1 x.1 * plateau r a.2.2 b.2.2 x.2.2) x.2.1, x.2.2)

/-- The squeeze of space on the box with corners `a` and `b`, towards `c` by the fraction `s`:
the stages on the height, on the first and on the second coordinate, in this order. -/
def boxSqueeze (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  squeezeSecond r a b c s (squeezeFirst r a b c s (squeezeHeight r a b c s x))

/-- The squeeze of space is smooth in the fraction and the point. -/
theorem contDiff_boxSqueeze :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => boxSqueeze r a b c p.1 p.2 := by
  have hp : ∀ (u v : ℝ) {f : ℝ × ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun p => plateau r u v (f p) := fun u v _ hf =>
    (contDiff_plateau r u v).comp hf
  have hl : ∀ (u v e : ℝ) {f g : ℝ × ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun p => squeezeLine r u v e (f p) (g p) := fun u v e _ _ hf hg =>
    (contDiff_squeezeLine r u v e).comp (hf.prodMk hg)
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ =>
      (p.1, squeezeHeight r a b c p.1 p.2) := by
    refine contDiff_fst.prodMk ?_
    unfold squeezeHeight
    exact (contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
        (hl _ _ _ ((contDiff_fst.mul (hp _ _ (contDiff_fst.comp contDiff_snd))).mul
          (hp _ _ (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))))
          (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => (p.1, squeezeFirst r a b c p.1 p.2) := by
    refine contDiff_fst.prodMk ?_
    unfold squeezeFirst
    exact (hl _ _ _ ((contDiff_fst.mul
        (hp _ _ (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).mul
          (hp _ _ (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
        (contDiff_fst.comp contDiff_snd)).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => squeezeSecond r a b c p.1 p.2 := by
    unfold squeezeSecond
    exact (contDiff_fst.comp contDiff_snd).prodMk
      ((hl _ _ _ ((contDiff_fst.mul (hp _ _ (contDiff_fst.comp contDiff_snd))).mul
          (hp _ _ (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
          (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  exact h3.comp (h2.comp h1)

/-- The squeeze by a given fraction is smooth. -/
theorem contDiff_boxSqueeze_right : ContDiff ℝ ∞ (boxSqueeze r a b c s) :=
  (contDiff_boxSqueeze r a b c).comp (contDiff_const.prodMk contDiff_id)

/-- The squeeze by the fraction zero is the identity. -/
theorem boxSqueeze_zero (x : ℝ × ℝ × ℝ) : boxSqueeze r a b c 0 x = x := by
  simp [boxSqueeze, squeezeSecond, squeezeFirst, squeezeHeight, squeezeLine]

/-- The height after the squeeze is the height after its first stage. -/
theorem boxSqueeze_height (x : ℝ × ℝ × ℝ) :
    (boxSqueeze r a b c s x).2.2 = squeezeLine r a.2.2 b.2.2 c.2.2
      (s * plateau r a.1 b.1 x.1 * plateau r a.2.1 b.2.1 x.2.1) x.2.2 :=
  rfl

variable {r a b c s}

/-- The open box widened by `r`. -/
def wideBox (r : ℝ) (a b : ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioo (a.1 - r) (b.1 + r) ×ˢ Ioo (a.2.1 - r) (b.2.1 + r) ×ˢ Ioo (a.2.2 - r) (b.2.2 + r)

include hr

/-- Outside the widened box the squeeze fixes the points. -/
theorem boxSqueeze_eq_self {x : ℝ × ℝ × ℝ} (hx : x ∉ wideBox r a b) :
    boxSqueeze r a b c s x = x := by
  simp only [wideBox, mem_prod, mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with h | h | h <;>
    simp [boxSqueeze, squeezeSecond, squeezeFirst, squeezeHeight, squeezeLine,
      plateau_eq_zero hr h]

variable (hac : a.1 ≤ c.1 ∧ a.2.1 ≤ c.2.1 ∧ a.2.2 ≤ c.2.2)
  (hcb : c.1 ≤ b.1 ∧ c.2.1 ≤ b.2.1 ∧ c.2.2 ≤ b.2.2) (hs : s ∈ Ico (0 : ℝ) 1)
include hac hcb hs

omit hr hac hcb in
/-- The weights of the stages lie in `[0, 1)`. -/
theorem weight_mem (u v u' v' t t' : ℝ) :
    0 ≤ s * plateau r u v t * plateau r u' v' t' ∧
      s * plateau r u v t * plateau r u' v' t' < 1 := by
  refine ⟨mul_nonneg (mul_nonneg hs.1 (plateau_nonneg _ _ _ _)) (plateau_nonneg _ _ _ _),
    lt_of_le_of_lt ?_ hs.2⟩
  exact (mul_le_of_le_one_right (mul_nonneg hs.1 (plateau_nonneg _ _ _ _))
    (plateau_le_one _ _ _ _)).trans (mul_le_of_le_one_right hs.1 (plateau_le_one _ _ _ _))

/-- The squeeze of space is injective. -/
theorem boxSqueeze_injective : Function.Injective (boxSqueeze r a b c s) := by
  have hm : ∀ {u v e : ℝ}, u ≤ e → e ≤ v → ∀ {w : ℝ}, (0 ≤ w ∧ w < 1) →
      Function.Injective (squeezeLine r u v e w) := fun h h' _ hw =>
    (strictMono_squeezeLine hr h h' hw.1 hw.2).injective
  show Function.Injective
    (squeezeSecond r a b c s ∘ squeezeFirst r a b c s ∘ squeezeHeight r a b c s)
  refine Function.Injective.comp ?_ (Function.Injective.comp ?_ ?_)
  · intro x y h
    simp only [squeezeSecond, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [h1, h3] at h2
    exact Prod.ext h1 (Prod.ext (hm hac.2.1 hcb.2.1 (weight_mem hs _ _ _ _ _ _) h2) h3)
  · intro x y h
    simp only [squeezeFirst, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [h2, h3] at h1
    exact Prod.ext (hm hac.1 hcb.1 (weight_mem hs _ _ _ _ _ _) h1) (Prod.ext h2 h3)
  · intro x y h
    simp only [squeezeHeight, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [h1, h2] at h3
    exact Prod.ext h1 (Prod.ext h2 (hm hac.2.2 hcb.2.2 (weight_mem hs _ _ _ _ _ _) h3))

/-- The squeeze carries the widened box into itself. -/
theorem boxSqueeze_mem_wideBox {x : ℝ × ℝ × ℝ} (hx : x ∈ wideBox r a b) :
    boxSqueeze r a b c s x ∈ wideBox r a b := by
  by_contra h
  rw [boxSqueeze_injective hr hac hcb hs (boxSqueeze_eq_self hr h)] at h
  exact h hx

/-- The squeeze keeps the orientation. -/
theorem det3_fderiv_boxSqueeze_pos (x : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (boxSqueeze r a b c s) x (1, 0, 0))
      (fderiv ℝ (boxSqueeze r a b c s) x (0, 1, 0))
      (fderiv ℝ (boxSqueeze r a b c s) x (0, 0, 1)) := by
  have hp : ∀ (u v : ℝ), Differentiable ℝ (plateau r u v) := fun u v =>
    (contDiff_plateau r u v).differentiable (by simp)
  have hl : ∀ (u v e : ℝ) {f g : ℝ × ℝ × ℝ → ℝ}, Differentiable ℝ f → Differentiable ℝ g →
      Differentiable ℝ fun y => squeezeLine r u v e (f y) (g y) := fun u v e _ _ hf hg =>
    ((contDiff_squeezeLine r u v e).differentiable (by simp)).comp (hf.prodMk hg)
  -- a stage moves one coordinate, so only one entry of the diagonal is not trivial
  have stage : ∀ (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (y : ℝ × ℝ × ℝ), Differentiable ℝ f →
      ((∀ z, (f z).1 = z.1 ∧ (f z).2.1 = z.2.1) ∧
          0 < deriv (fun t => (f (y.1, y.2.1, t)).2.2) y.2.2 ∨
        (∀ z, (f z).2 = z.2) ∧ 0 < deriv (fun t => (f (t, y.2)).1) y.1 ∨
        (∀ z, (f z).1 = z.1 ∧ (f z).2.2 = z.2.2) ∧
          0 < deriv (fun t => (f (y.1, t, y.2.2)).2.1) y.2.1) →
      0 < det3 (fderiv ℝ f y (1, 0, 0)) (fderiv ℝ f y (0, 1, 0)) (fderiv ℝ f y (0, 0, 1)) := by
    intro f y hf h
    have hF : HasFDerivAt f (fderiv ℝ f y) y := (hf y).hasFDerivAt
    have d1 : ∀ v, (fderiv ℝ f y v).1 = fderiv ℝ (fun z => (f z).1) y v := fun v => by
      have := (hasFDerivAt_fst (𝕜 := ℝ) (p := f y)).comp y hF
      rw [show fderiv ℝ (fun z => (f z).1) y = _ from this.fderiv]
      rfl
    have d2 : ∀ v, (fderiv ℝ f y v).2.1 = fderiv ℝ (fun z => (f z).2.1) y v := fun v => by
      have := ((hasFDerivAt_fst (𝕜 := ℝ)).comp _ (hasFDerivAt_snd (p := f y))).comp y hF
      rw [show fderiv ℝ (fun z => (f z).2.1) y = _ from this.fderiv]
      rfl
    have d3 : ∀ v, (fderiv ℝ f y v).2.2 = fderiv ℝ (fun z => (f z).2.2) y v := fun v => by
      have := ((hasFDerivAt_snd (𝕜 := ℝ)).comp _ (hasFDerivAt_snd (p := f y))).comp y hF
      rw [show fderiv ℝ (fun z => (f z).2.2) y = _ from this.fderiv]
      rfl
    have e1 : ∀ v, (∀ z, (f z).1 = z.1) → (fderiv ℝ f y v).1 = v.1 := fun v h => by
      rw [d1, funext h, fderiv_fst]; rfl
    have e2 : ∀ v, (∀ z, (f z).2.1 = z.2.1) → (fderiv ℝ f y v).2.1 = v.2.1 := fun v h => by
      have : HasFDerivAt (fun z : ℝ × ℝ × ℝ => z.2.1)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) y :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      rw [d2, funext h, show fderiv ℝ (fun z : ℝ × ℝ × ℝ => z.2.1) y = _ from this.fderiv]
      rfl
    have e3 : ∀ v, (∀ z, (f z).2.2 = z.2.2) → (fderiv ℝ f y v).2.2 = v.2.2 := fun v h => by
      have : HasFDerivAt (fun z : ℝ × ℝ × ℝ => z.2.2)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) y :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      rw [d3, funext h, show fderiv ℝ (fun z : ℝ × ℝ × ℝ => z.2.2) y = _ from this.fderiv]
      rfl
    have line : ∀ (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (γ : ℝ → ℝ × ℝ × ℝ) (v : ℝ × ℝ × ℝ) (t₀ : ℝ),
        γ t₀ = y → HasDerivAt γ v t₀ →
          HasDerivAt (fun t => L (f (γ t))) (L (fderiv ℝ f y v)) t₀ := by
      intro L γ v t₀ ht hγ
      exact L.hasFDerivAt.comp_hasDerivAt t₀ ((ht ▸ hF : HasFDerivAt f (fderiv ℝ f y)
        (γ t₀)).comp_hasDerivAt t₀ hγ)
    rcases h with ⟨hz, hpos⟩ | ⟨hz, hpos⟩ | ⟨hz, hpos⟩
    · have hh := line ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        (fun t => (y.1, y.2.1, t)) (0, 0, 1) y.2.2 rfl
        ((hasDerivAt_const _ y.1).prodMk ((hasDerivAt_const _ y.2.1).prodMk (hasDerivAt_id y.2.2)))
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at hh
      rw [hh.deriv] at hpos
      simp only [det3, e1 _ fun z => (hz z).1, e2 _ fun z => (hz z).2]
      linarith
    · have hh := line (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (fun t => (t, y.2)) (1, 0, 0) y.1 rfl
        ((hasDerivAt_id y.1).prodMk (hasDerivAt_const _ y.2))
      simp only [ContinuousLinearMap.coe_fst'] at hh
      rw [hh.deriv] at hpos
      simp only [det3, e2 _ fun z => congrArg Prod.fst (hz z),
        e3 _ fun z => congrArg Prod.snd (hz z)]
      linarith
    · have hh := line ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        (fun t => (y.1, t, y.2.2)) (0, 1, 0) y.2.1 rfl
        ((hasDerivAt_const _ y.1).prodMk ((hasDerivAt_id y.2.1).prodMk (hasDerivAt_const _ y.2.2)))
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.coe_fst'] at hh
      rw [hh.deriv] at hpos
      simp only [det3, e1 _ fun z => (hz z).1, e3 _ fun z => (hz z).2]
      linarith
  have g1d : Differentiable ℝ (squeezeHeight r a b c s) :=
    differentiable_fst.prodMk ((differentiable_fst.comp differentiable_snd).prodMk
      (hl _ _ _ (((differentiable_const s).mul ((hp _ _).comp differentiable_fst)).mul
        ((hp _ _).comp (differentiable_fst.comp differentiable_snd)))
        (differentiable_snd.comp differentiable_snd)))
  have g2d : Differentiable ℝ (squeezeFirst r a b c s) :=
    (hl _ _ _ (((differentiable_const s).mul
      ((hp _ _).comp (differentiable_fst.comp differentiable_snd))).mul
        ((hp _ _).comp (differentiable_snd.comp differentiable_snd))) differentiable_fst).prodMk
      ((differentiable_fst.comp differentiable_snd).prodMk
        (differentiable_snd.comp differentiable_snd))
  have g3d : Differentiable ℝ (squeezeSecond r a b c s) :=
    differentiable_fst.prodMk ((hl _ _ _
      (((differentiable_const s).mul ((hp _ _).comp differentiable_fst)).mul
        ((hp _ _).comp (differentiable_snd.comp differentiable_snd)))
        (differentiable_fst.comp differentiable_snd)).prodMk
      (differentiable_snd.comp differentiable_snd))
  have hd : ∀ {u v e : ℝ}, u ≤ e → e ≤ v → ∀ {w : ℝ}, (0 ≤ w ∧ w < 1) → ∀ t,
      0 < deriv (squeezeLine r u v e w) t := fun h h' _ hw t =>
    deriv_squeezeLine_pos hr h h' hw.1 hw.2
  have c1 := stage _ x g1d (Or.inl ⟨fun z => ⟨rfl, rfl⟩,
    hd hac.2.2 hcb.2.2 (weight_mem hs a.1 b.1 a.2.1 b.2.1 x.1 x.2.1) _⟩)
  set y := squeezeHeight r a b c s x with hy
  have c2 := stage _ y g2d (Or.inr (Or.inl ⟨fun z => rfl,
    hd hac.1 hcb.1 (weight_mem hs a.2.1 b.2.1 a.2.2 b.2.2 y.2.1 y.2.2) _⟩))
  set z := squeezeFirst r a b c s y with hz
  have c3 := stage _ z g3d (Or.inr (Or.inr ⟨fun z => ⟨rfl, rfl⟩,
    hd hac.2.1 hcb.2.1 (weight_mem hs a.1 b.1 a.2.2 b.2.2 z.1 z.2.2) _⟩))
  have hF : HasFDerivAt (boxSqueeze r a b c s) ((fderiv ℝ (squeezeSecond r a b c s) z).comp
      ((fderiv ℝ (squeezeFirst r a b c s) y).comp (fderiv ℝ (squeezeHeight r a b c s) x))) x :=
    HasFDerivAt.comp (f := fun u => squeezeFirst r a b c s (squeezeHeight r a b c s u)) x
      (g3d z).hasFDerivAt
      (HasFDerivAt.comp (f := squeezeHeight r a b c s) x (g2d y).hasFDerivAt (g1d x).hasFDerivAt)
  rw [hF.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [det3_map, det3_map (fderiv ℝ (squeezeFirst r a b c s) y)]
  exact mul_pos c3 (mul_pos c2 c1)

/-- Where the first two coordinates lie in the box and the squeezed height does too, the squeeze
is the homothety on the first two coordinates and the squeeze of the line on the height. -/
theorem boxSqueeze_eq_of_height_mem {x : ℝ × ℝ × ℝ} (h1 : x.1 ∈ Icc a.1 b.1)
    (h2 : x.2.1 ∈ Icc a.2.1 b.2.1)
    (h3 : squeezeLine r a.2.2 b.2.2 c.2.2 s x.2.2 ∈ Icc a.2.2 b.2.2) :
    boxSqueeze r a b c s x = (c.1 + (1 - s) * (x.1 - c.1), c.2.1 + (1 - s) * (x.2.1 - c.2.1),
      squeezeLine r a.2.2 b.2.2 c.2.2 s x.2.2) := by
  have hH : squeezeHeight r a b c s x =
      (x.1, x.2.1, squeezeLine r a.2.2 b.2.2 c.2.2 s x.2.2) := by
    rw [squeezeHeight, plateau_eq_one hr h1.1 h1.2, plateau_eq_one hr h2.1 h2.2, mul_one, mul_one]
  have hF : squeezeFirst r a b c s (x.1, x.2.1, squeezeLine r a.2.2 b.2.2 c.2.2 s x.2.2) =
      (c.1 + (1 - s) * (x.1 - c.1), x.2.1, squeezeLine r a.2.2 b.2.2 c.2.2 s x.2.2) := by
    rw [squeezeFirst, plateau_eq_one hr h2.1 h2.2, plateau_eq_one hr h3.1 h3.2, mul_one, mul_one,
      squeezeLine_eq hr h1.1 h1.2]
  have hm : c.1 + (1 - s) * (x.1 - c.1) ∈ Icc a.1 b.1 := by
    constructor <;> nlinarith [h1.1, h1.2, hac.1, hcb.1, hs.1, hs.2]
  rw [boxSqueeze, hH, hF, squeezeSecond, plateau_eq_one hr hm.1 hm.2,
    plateau_eq_one hr h3.1 h3.2, mul_one, mul_one, squeezeLine_eq hr h2.1 h2.2]

/-- In the box the squeeze is the homothety of centre `c` and ratio `1 - s`. -/
theorem boxSqueeze_eq {x : ℝ × ℝ × ℝ} (h1 : x.1 ∈ Icc a.1 b.1) (h2 : x.2.1 ∈ Icc a.2.1 b.2.1)
    (h3 : x.2.2 ∈ Icc a.2.2 b.2.2) :
    boxSqueeze r a b c s x = c + (1 - s) • (x - c) := by
  have hm : squeezeLine r a.2.2 b.2.2 c.2.2 s x.2.2 ∈ Icc a.2.2 b.2.2 := by
    rw [squeezeLine_eq hr h3.1 h3.2]
    constructor <;> nlinarith [h3.1, h3.2, hac.2.2, hcb.2.2, hs.1, hs.2]
  rw [boxSqueeze_eq_of_height_mem hr hac hcb hs h1 h2 hm, squeezeLine_eq hr h3.1 h3.2]
  ext <;> simp

end RibbonGraphB

end
