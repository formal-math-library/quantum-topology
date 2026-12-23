/-
The figure of a framed parametrised curve: change of parameter, images under maps of space, and
the tubes of vertical ribbons as unions of such figures.
-/
import Canon.Lemmas.RibbonGraph.CurveFigure
import Canon.Lemmas.RibbonGraph.TubeCalculus

/-!
# Calculus of curve figures

The figure of a framed curve `γ` over a set of parameters (`RibbonGraphB.curveFigureOn`) records
the points of the curve with their tangent directions and their framing vectors up to positive
multiples and multiples of the velocity. This file gives the rules for computing with it.

## Main results

* `RibbonGraphB.curveFigureOn_congr`: curves and framings that agree on a closed interval have
  the same figure over it.
* `RibbonGraphB.curveFigureOn_comp_affine_of_pos`, `RibbonGraphB.curveFigureOn_comp_affine_of_neg`,
  `RibbonGraphB.curveFigure_comp_affine`, `RibbonGraphB.curveFigure_comp_affine_rev`: affine
  changes of parameter; a decreasing one reverses the direction.
* `RibbonGraphB.curveFigure_comp_of_deriv_pos`: an increasing change of parameter of the unit
  interval keeps the figure.
* `RibbonGraphB.curveFigureOn_map`, `RibbonGraphB.curveFigureOn_map_tube_const`,
  `RibbonGraphB.curveFigureOn_map_squeeze`: the image of a curve figure under a map of space.
* `RibbonGraphB.Boundary.tubeFigure_eq_iSup_curveFigure`,
  `RibbonGraphB.Boundary.cylinder_eq_iSup_curveFigure`: the tube of an object carried along a
  path of blocks is the union of the figures of the world lines of its points.
-/

open CategoryTheory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-! ### Congruence -/

/-- Two differentiable curves that agree on a closed interval with more than one point, framed
by fields that agree on the interval, have the same figure over the interval. -/
theorem curveFigureOn_congr {a b : ℝ} (hab : a < b) {γ γ' ν ν' : ℝ → ℝ × ℝ × ℝ}
    (hγ : Differentiable ℝ γ) (hγ' : Differentiable ℝ γ') (h : EqOn γ γ' (Icc a b))
    (hν : EqOn ν ν' (Icc a b)) (σ : ℝ) (X : C) :
    curveFigureOn (Icc a b) γ ν σ X = curveFigureOn (Icc a b) γ' ν' σ X := by
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    exact ⟨s, hs, x, hx, y, hy, e, by
      rw [h hs, hν hs, deriv_eq_of_eqOn_Icc hab (hγ s) (hγ' s) h hs]⟩
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    exact ⟨s, hs, x, hx, y, hy, e, by
      rw [h hs, hν hs, deriv_eq_of_eqOn_Icc hab (hγ s) (hγ' s) h hs]⟩

/-! ### Changes of parameter -/

/-- The velocity of a curve after an affine change of parameter. -/
theorem deriv_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (γ : ℝ → E)
    (k m s : ℝ) : deriv (fun s => γ (k * s + m)) s = k • deriv γ (k * s + m) := by
  have h := deriv_comp_mul_left k (fun x => γ (x + m)) s
  rw [deriv_comp_add_const] at h
  exact h

/-- An increasing affine change of parameter: the figure of the curve `s ↦ γ (k * s + m)` over
a set of parameters is the figure of `γ` over the image of the set, when `k` is positive. -/
theorem curveFigureOn_comp_affine_of_pos (I : Set ℝ) (γ ν : ℝ → ℝ × ℝ × ℝ) (σ : ℝ) (X : C)
    {k : ℝ} (hk : 0 < k) (m : ℝ) :
    curveFigureOn I (fun s => γ (k * s + m)) (fun s => ν (k * s + m)) σ X =
      curveFigureOn ((fun s => k * s + m) '' I) γ ν σ X := by
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    refine ⟨k * s + m, ⟨s, hs, rfl⟩, x * k, mul_pos hx hk, y, hy, e * k, ?_⟩
    simp only [deriv_comp_affine, smul_smul]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show (x * σ * k) • _ = (x * k * σ) • _
      rw [mul_right_comm]
    · rfl
  · rintro ⟨_, ⟨s, hs, rfl⟩, x, hx, y, hy, e, rfl⟩
    refine ⟨s, hs, x / k, div_pos hx hk, y, hy, e / k, ?_⟩
    simp only [deriv_comp_affine, smul_smul]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show (x * σ) • _ = (x / k * σ * k) • _
      congr 1
      field_simp
    · show y • _ + e • _ = y • _ + (e / k * k) • _
      rw [div_mul_cancel₀ e hk.ne']

/-- A decreasing affine change of parameter: the figure of the curve `s ↦ γ (k * s + m)` over
a set of parameters is the figure of `γ`, with the opposite direction, over the image of the
set, when `k` is negative. -/
theorem curveFigureOn_comp_affine_of_neg (I : Set ℝ) (γ ν : ℝ → ℝ × ℝ × ℝ) (σ : ℝ) (X : C)
    {k : ℝ} (hk : k < 0) (m : ℝ) :
    curveFigureOn I (fun s => γ (k * s + m)) (fun s => ν (k * s + m)) σ X =
      curveFigureOn ((fun s => k * s + m) '' I) γ ν (-σ) X := by
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    refine ⟨k * s + m, ⟨s, hs, rfl⟩, x * -k, mul_pos hx (neg_pos.2 hk), y, hy, e * k, ?_⟩
    simp only [deriv_comp_affine, smul_smul]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show (x * σ * k) • _ = (x * -k * -σ) • _
      congr 1
      ring
    · rfl
  · rintro ⟨_, ⟨s, hs, rfl⟩, x, hx, y, hy, e, rfl⟩
    refine ⟨s, hs, x / -k, div_pos hx (neg_pos.2 hk), y, hy, e / k, ?_⟩
    simp only [deriv_comp_affine, smul_smul]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show (x * -σ) • _ = (x / -k * σ * k) • _
      congr 1
      have hk' : -k ≠ 0 := neg_ne_zero.2 hk.ne
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hk']
      ring
    · show y • _ + e • _ = y • _ + (e / k * k) • _
      rw [div_mul_cancel₀ e hk.ne]

/-- The part of a curve over the interval `[a, b]`, run over the unit interval at constant
speed, has the figure of the curve over `[a, b]`. -/
theorem curveFigure_comp_affine {a b : ℝ} (hab : a < b) (γ ν : ℝ → ℝ × ℝ × ℝ) (σ : ℝ) (X : C) :
    curveFigure (fun s => γ (a + (b - a) * s)) (fun s => ν (a + (b - a) * s)) σ X =
      curveFigureOn (Icc a b) γ ν σ X := by
  have e1 : (fun s => γ (a + (b - a) * s)) = fun s => γ ((b - a) * s + a) := by
    funext s; rw [add_comm]
  have e2 : (fun s => ν (a + (b - a) * s)) = fun s => ν ((b - a) * s + a) := by
    funext s; rw [add_comm]
  have e3 : (fun s => (b - a) * s + a) '' Icc (0 : ℝ) 1 = Icc a b := by
    rw [Set.image_affine_Icc' (sub_pos.2 hab)]
    congr 1 <;> ring
  rw [curveFigure, e1, e2, curveFigureOn_comp_affine_of_pos _ _ _ _ _ (sub_pos.2 hab), e3]

/-- The part of a curve over the interval `[a, b]`, run backwards over the unit interval at
constant speed, has the figure of the curve over `[a, b]` with the opposite direction. -/
theorem curveFigure_comp_affine_rev {a b : ℝ} (hab : a < b) (γ ν : ℝ → ℝ × ℝ × ℝ) (σ : ℝ)
    (X : C) :
    curveFigure (fun s => γ (b - (b - a) * s)) (fun s => ν (b - (b - a) * s)) σ X =
      curveFigureOn (Icc a b) γ ν (-σ) X := by
  have e1 : (fun s => γ (b - (b - a) * s)) = fun s => γ (-(b - a) * s + b) := by
    funext s; congr 1; ring
  have e2 : (fun s => ν (b - (b - a) * s)) = fun s => ν (-(b - a) * s + b) := by
    funext s; congr 1; ring
  have e3 : (fun s => -(b - a) * s + b) '' Icc (0 : ℝ) 1 = Icc a b := by
    ext x
    constructor
    · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
      constructor <;> nlinarith
    · rintro ⟨h0, h1⟩
      have hba : 0 < b - a := sub_pos.2 hab
      refine ⟨(b - x) / (b - a), ⟨div_nonneg (by linarith) hba.le,
        (div_le_one hba).2 (by linarith)⟩, ?_⟩
      field_simp
      ring
  rw [curveFigure, e1, e2,
    curveFigureOn_comp_affine_of_neg _ _ _ _ _ (neg_neg_of_pos (sub_pos.2 hab)), e3]

/-- An increasing change of parameter of the unit interval keeps the figure of a curve: if `ρ`
is differentiable with positive derivative on `[0, 1]`, `ρ 0 = 0` and `ρ 1 = 1`, the curve
`γ ∘ ρ` framed by `ν ∘ ρ` has the figure of `γ` framed by `ν`. -/
theorem curveFigure_comp_of_deriv_pos {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) (h0 : ρ 0 = 0)
    (h1 : ρ 1 = 1) (hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv ρ s) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : Differentiable ℝ γ) (ν : ℝ → ℝ × ℝ × ℝ) (σ : ℝ) (X : C) :
    curveFigure (γ ∘ ρ) (ν ∘ ρ) σ X = curveFigure γ ν σ X := by
  have hd : ∀ s, deriv (γ ∘ ρ) s = deriv ρ s • deriv γ (ρ s) := fun s =>
    deriv.scomp s (hγ (ρ s)) (hρ s)
  have hmono : StrictMonoOn ρ (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hρ.continuous.continuousOn fun x hx =>
      hpos x (interior_subset hx)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ρ s ∈ Icc (0 : ℝ) 1 := by
    intro s hs
    constructor
    · rw [← h0]
      exact hmono.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1
    · rw [← h1]
      exact hmono.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2
  have hsurj : ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, ρ s = t := by
    intro t ht
    have h := intermediate_value_Icc (zero_le_one' ℝ) hρ.continuous.continuousOn
    rw [h0, h1] at h
    exact h ht
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    refine ⟨ρ s, hmem s hs, x * deriv ρ s, mul_pos hx (hpos s hs), y, hy, e * deriv ρ s, ?_⟩
    rw [hd, smul_smul, smul_smul]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show (x * σ * deriv ρ s) • _ = (x * deriv ρ s * σ) • _
    rw [mul_right_comm]
  · rintro ⟨t, ht, x, hx, y, hy, e, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hsurj t ht
    have hp := hpos s hs
    refine ⟨s, hs, x / deriv ρ s, div_pos hx hp, y, hy, e / deriv ρ s, ?_⟩
    rw [hd, smul_smul, smul_smul]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show (x * σ) • _ = (x / deriv ρ s * σ * deriv ρ s) • _
      congr 1
      field_simp
    · show y • _ + e • _ = y • _ + (e / deriv ρ s * deriv ρ s) • _
      rw [div_mul_cancel₀ e hp.ne']
      rfl

/-! ### Images under maps of space -/

/-- The image of the figure of a framed curve under a differentiable map of space is the figure
of the image curve, framed by the images of the framing vectors under the derivative of the
map. -/
theorem curveFigureOn_map {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : Differentiable ℝ Θ)
    {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) (I : Set ℝ) (ν : ℝ → ℝ × ℝ × ℝ) (σ : ℝ)
    (X : C) :
    (curveFigureOn I γ ν σ X).map Θ =
      curveFigureOn I (Θ ∘ γ) (fun s => fderiv ℝ Θ (γ s) (ν s)) σ X := by
  have hd : ∀ s, deriv (Θ ∘ γ) s = fderiv ℝ Θ (γ s) (deriv γ s) := fun s =>
    fderiv_comp_deriv s (hΘ (γ s)) (hγ s)
  refine Prod.ext (Set.ext fun z => ?_) (image_empty _)
  constructor
  · rintro ⟨_, ⟨s, hs, x, hx, y, hy, e, rfl⟩, rfl⟩
    exact ⟨s, hs, x, hx, y, hy, e, by
      simp only [hd, map_add, map_smul, Function.comp_apply]⟩
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    exact ⟨_, ⟨s, hs, x, hx, y, hy, e, rfl⟩, by
      simp only [hd, map_add, map_smul, Function.comp_apply]⟩

/-- The image of the figure of a framed curve under a block, applied at all heights: the curve
is moved by the block, and the horizontal part of the framing by the linear part of the
block. -/
theorem curveFigureOn_map_tube_const (m : Block) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ)
    (I : Set ℝ) (ν : ℝ → ℝ × ℝ × ℝ) (σ : ℝ) (X : C) :
    (curveFigureOn I γ ν σ X).map (Block.tube fun _ => m) =
      curveFigureOn I (Block.tube (fun _ => m) ∘ γ)
        (fun s => ((m.lin ((ν s).1, (ν s).2.1)).1, (m.lin ((ν s).1, (ν s).2.1)).2, (ν s).2.2))
        σ X := by
  have hP : ContDiff ℝ ∞ fun _ : ℝ => m := contDiff_const
  rw [curveFigureOn_map ((Block.contDiff_tube hP).differentiable (by simp)) hγ]
  congr 1
  funext s
  rw [Block.fderiv_tube hP, Block.deriv_tube_const_height]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

/-- The image of the figure of a framed curve under the retraction of the cube onto a half: the
curve is retracted, and the vertical component of the framing is halved. -/
theorem curveFigureOn_map_squeeze (top : Bool) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ)
    (I : Set ℝ) (ν : ℝ → ℝ × ℝ × ℝ) (σ : ℝ) (X : C) :
    (curveFigureOn I γ ν σ X).map (squeeze top) =
      curveFigureOn I (squeeze top ∘ γ) (fun s => ((ν s).1, (ν s).2.1, (ν s).2.2 / 2)) σ X := by
  rw [curveFigureOn_map (fun p => (hasFDerivAt_squeeze top p).differentiableAt) hγ]
  congr 1
  funext s
  rw [(hasFDerivAt_squeeze top (γ s)).fderiv, squeezeL_apply]

/-! ### Tubes as unions of curves -/

/-- The tube of an object carried along a smooth path of blocks is the union of the figures of
the world lines of its points: the point at the position `p`, framed by `v`, follows the curve
`τ ↦ ((P τ).app p, τ)`, framed by `τ ↦ ((P τ).lin v, 0)`, and is directed upwards exactly when
its direction is `+`. -/
theorem Boundary.tubeFigure_eq_iSup_curveFigure (A : Boundary C) {P : ℝ → Block}
    (hP : ContDiff ℝ ∞ P) :
    A.tubeFigure P = ⨆ a ∈ A.pts,
      curveFigure (fun τ => (((P τ).app a.1).1, ((P τ).app a.1).2, τ))
        (fun τ => (((P τ).lin a.2.1).1, ((P τ).lin a.2.1).2, 0)) (outward a.2.2.2) a.2.2.1 := by
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · rw [Boundary.mem_tubeFigure_fst A hP]
    simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
      exact ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
      exact ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
  · rw [Boundary.tubeFigure_snd]
    simp only [Prod.snd_iSup, iSup_eq_iUnion]
    symm
    simp only [curveFigure, curveFigureOn, iUnion_empty]

/-- The figure of vertical ribbons over an object is the union of the figures of the vertical
segments over its points, each framed by the framing vector of its point and directed upwards
exactly when the direction of the point is `+`. -/
theorem Boundary.cylinder_eq_iSup_curveFigure (A : Boundary C) :
    A.cylinder = ⨆ a ∈ A.pts,
      curveFigure (fun τ => (a.1.1, a.1.2, τ)) (fun _ => (a.2.1.1, a.2.1.2, 0))
        (outward a.2.2.2) a.2.2.1 := by
  have hd : ∀ (p : ℝ × ℝ) (t : ℝ), deriv (fun τ : ℝ => ((p.1, p.2, τ) : ℝ × ℝ × ℝ)) t =
      (0, 0, 1) := fun p t =>
    ((hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk (hasDerivAt_id t))).deriv
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
      refine ⟨a, ha, t, ht, x, hx, y, hy, w, ?_⟩
      rw [hd]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
      · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
      · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
      refine ⟨a, ha, t, ht, x, hx, y, hy, w, ?_⟩
      rw [hd]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
      · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
      · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  · simp only [Prod.snd_iSup, iSup_eq_iUnion]
    symm
    simp only [curveFigure, curveFigureOn, Boundary.cylinder, iUnion_empty]

end RibbonGraphB

end
