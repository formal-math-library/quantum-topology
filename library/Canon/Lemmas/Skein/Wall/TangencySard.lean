/-
Sard's lemma for the tangencies of a three-parameter pencil of functions on the plane.
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Sard's lemma for the tangencies of a three-parameter pencil

Let `x`, `a`, `b` be smooth functions on an open set `U` of the plane of `(u, s)` and `β` a smooth
function of `u`, positive over `U`.  For `w = (w₀, w₁, w₂)` consider the member
`G = x + β (u) (w₀ + w₁ a + w₂ b)` of the pencil.  A *tangency* of `G` is a point where `G` and
its derivative in `s` vanish; it is *nondegenerate* when the derivative in `u` and the second
derivative in `s` do not vanish there.  The theorem of this file says that for almost every `w`
all tangencies of `G` in `U`, at the points where the derivatives of `a` and `b` in `s` do not
both vanish, are nondegenerate (`Skein.KRel.ae_forall_nondegenerate_tangency`).  It is the
measure-theoretic step in making the tangencies of a family of tangle germs with a wall
generic; the model in one variable is `Skein.KRel.ae_forall_deriv_add_mul_ne_zero`.

## The proof

Over the points where the derivative of `a` in `s` does not vanish, the two equations of a
tangency at the point `p` with a given `w₂` have exactly one solution
`(w₀, w₁) = (theta₀, theta₁) (w₂, p)`, so the parameters with a tangency are the values of the
map `theta : (w₂, p) ↦ (w₀, w₁, w₂)` between open sets of `ℝ³`.  Differentiating the two
equations along a line in the direction `(0, δp)` shows that the differential of `theta` kills
`(0, δp)` as soon as `δp` is killed by the differential of the pair (`G`, derivative of `G` in
`s`) for the frozen parameters; such a `δp ≠ 0` exists exactly at the degenerate tangencies.  So
the parameters with a degenerate tangency are critical values of `theta`, and these form a null
set (`MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`).  The points where the
derivative of `b` in `s` does not vanish are treated by exchanging `a` and `b`, which exchanges
`w₁` and `w₂`.
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

namespace Skein.KRel

namespace TangencySard

/-- The derivative of a function of `(u, s)` in the variable `s`. -/
def ds (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ h p (0, 1)

/-- The derivative of a function of `(u, s)` in the variable `u`. -/
def du (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ h p (1, 0)

/-- The derivative of a function of `(u, s)` along a vector, from its two partial
derivatives. -/
theorem fderiv_apply_mk (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (c d : ℝ) :
    fderiv ℝ h p (c, d) = c * du h p + d * ds h p := by
  have hcd : ((c, d) : ℝ × ℝ) = c • ((1 : ℝ), (0 : ℝ)) + d • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [hcd, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, du, ds]

/-- The derivative in `s` of a differentiable function of `(u, s)`. -/
theorem hasDerivAt_snd {h : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hh : DifferentiableAt ℝ h p) :
    HasDerivAt (fun s => h (p.1, s)) (ds h p) p.2 := by
  have h1 : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact hh.hasFDerivAt.comp_hasDerivAt p.2 h1

/-- The derivative in `u` of a differentiable function of `(u, s)`. -/
theorem hasDerivAt_fst {h : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hh : DifferentiableAt ℝ h p) :
    HasDerivAt (fun u => h (u, p.2)) (du h p) p.1 := by
  have h1 : HasDerivAt (fun u : ℝ => (u, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact hh.hasFDerivAt.comp_hasDerivAt p.1 h1

variable {U : Set (ℝ × ℝ)} {h : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-- A smooth function on an open set of the plane is differentiable at its points. -/
theorem differentiableAt_of_contDiffOn (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) (hp : p ∈ U) :
    DifferentiableAt ℝ h p :=
  (hh.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)

/-- The derivative in `s` of a smooth function on an open set of the plane is differentiable at
its points. -/
theorem differentiableAt_ds (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) (hp : p ∈ U) :
    DifferentiableAt ℝ (ds h) p := by
  have h1 : ContDiffAt ℝ ∞ h p := hh.contDiffAt (hU.mem_nhds hp)
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ h) p := h1.fderiv_right (by norm_cast)
  have h3 : ContDiffAt ℝ 1 (fun p => fderiv ℝ h p ((0 : ℝ), (1 : ℝ))) p :=
    h2.clm_apply contDiffAt_const
  exact h3.differentiableAt one_ne_zero


section Theta

variable (x a b : ℝ × ℝ → ℝ) (β : ℝ → ℝ)

/-- The parameter `w₁` of the member of the pencil that is tangent at the point `q.2` with the
parameter `w₂ = q.1`, where the derivative of `a` in `s` does not vanish. -/
def theta₁ (q : ℝ × ℝ × ℝ) : ℝ :=
  -(ds x q.2 / β q.2.1 + q.1 * ds b q.2) / ds a q.2

/-- The parameter `w₀` of the member of the pencil that is tangent at the point `q.2` with the
parameter `w₂ = q.1`. -/
def theta₀ (q : ℝ × ℝ × ℝ) : ℝ :=
  -(x q.2 / β q.2.1) - theta₁ x a b β q * a q.2 - q.1 * b q.2

/-- The parameters of the member of the pencil that is tangent at the point `q.2` with the
parameter `w₂ = q.1`. -/
def theta (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (theta₀ x a b β q, theta₁ x a b β q, q.1)

variable {x a b β}

/-- The member of the pencil with the parameters `theta q` vanishes at the point `q.2`. -/
theorem pencil_theta {q : ℝ × ℝ × ℝ} (hβq : β q.2.1 ≠ 0) :
    x q.2 + β q.2.1 * (theta₀ x a b β q + theta₁ x a b β q * a q.2 + q.1 * b q.2) = 0 := by
  unfold theta₀
  field_simp
  ring

/-- The derivative in `s` of the member of the pencil with the parameters `theta q` vanishes
at the point `q.2`. -/
theorem ds_pencil_theta {q : ℝ × ℝ × ℝ} (hβq : β q.2.1 ≠ 0) (haq : ds a q.2 ≠ 0) :
    ds x q.2 + β q.2.1 * (theta₁ x a b β q * ds a q.2 + q.1 * ds b q.2) = 0 := by
  unfold theta₁
  field_simp
  ring

variable {U : Set (ℝ × ℝ)}

/-- The parameter `w₁` is a differentiable function of the point and of `w₂`. -/
theorem differentiableAt_theta₁ (hU : IsOpen U) (hx : ContDiffOn ℝ ∞ x U)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) (hβ : ContDiff ℝ ∞ β)
    {q : ℝ × ℝ × ℝ} (hq : q.2 ∈ U) (hβq : β q.2.1 ≠ 0) (haq : ds a q.2 ≠ 0) :
    DifferentiableAt ℝ (theta₁ x a b β) q := by
  have h1 : DifferentiableAt ℝ (ds x) q.2 := differentiableAt_ds hU hx hq
  have h2 : DifferentiableAt ℝ (ds b) q.2 := differentiableAt_ds hU hb hq
  have h3 : DifferentiableAt ℝ (ds a) q.2 := differentiableAt_ds hU ha hq
  have h4 : DifferentiableAt ℝ β q.2.1 := (hβ.differentiable (by simp)).differentiableAt
  unfold theta₁
  fun_prop (disch := assumption)

/-- The parameter `w₀` is a differentiable function of the point and of `w₂`. -/
theorem differentiableAt_theta₀ (hU : IsOpen U) (hx : ContDiffOn ℝ ∞ x U)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) (hβ : ContDiff ℝ ∞ β)
    {q : ℝ × ℝ × ℝ} (hq : q.2 ∈ U) (hβq : β q.2.1 ≠ 0) (haq : ds a q.2 ≠ 0) :
    DifferentiableAt ℝ (theta₀ x a b β) q := by
  have h1 : DifferentiableAt ℝ x q.2 := differentiableAt_of_contDiffOn hU hx hq
  have h2 : DifferentiableAt ℝ b q.2 := differentiableAt_of_contDiffOn hU hb hq
  have h3 : DifferentiableAt ℝ a q.2 := differentiableAt_of_contDiffOn hU ha hq
  have h4 : DifferentiableAt ℝ β q.2.1 := (hβ.differentiable (by simp)).differentiableAt
  have h5 := differentiableAt_theta₁ hU hx ha hb hβ hq hβq haq
  unfold theta₀
  fun_prop (disch := assumption)

end Theta


section Kernel

variable {x a b : ℝ × ℝ → ℝ} {β : ℝ → ℝ} {U : Set (ℝ × ℝ)}

/-- The derivative of a function along a line. -/
theorem hasDerivAt_line {θ : ℝ × ℝ × ℝ → ℝ} {L : ℝ × ℝ × ℝ →L[ℝ] ℝ} {q₀ : ℝ × ℝ × ℝ}
    (hθ : HasFDerivAt θ L q₀) (v : ℝ × ℝ × ℝ) :
    HasDerivAt (fun τ : ℝ => θ (q₀ + τ • v)) (L v) 0 := by
  have hγ : HasDerivAt (fun τ : ℝ => q₀ + τ • v) v 0 := by
    simpa using HasDerivAt.const_add q₀ ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hθ' : HasFDerivAt θ L (q₀ + (0 : ℝ) • v) := by simpa using hθ
  exact hθ'.comp_hasDerivAt 0 hγ

/-- The derivative along a line of a function of the point `q.2`. -/
theorem hasDerivAt_line_snd {h : ℝ × ℝ → ℝ} {q₀ : ℝ × ℝ × ℝ} (hh : DifferentiableAt ℝ h q₀.2)
    (c d : ℝ) :
    HasDerivAt (fun τ : ℝ => h (q₀ + τ • ((0 : ℝ), ((c, d) : ℝ × ℝ))).2)
      (c * du h q₀.2 + d * ds h q₀.2) 0 := by
  rw [← fderiv_apply_mk]
  exact hasDerivAt_line (hh.hasFDerivAt.comp q₀ hasFDerivAt_snd) (0, (c, d))

/-- The derivative along a line of a function of the coordinate `u = q.2.1`. -/
theorem hasDerivAt_line_fst {β : ℝ → ℝ} {q₀ : ℝ × ℝ × ℝ} (hβ : DifferentiableAt ℝ β q₀.2.1)
    (c d : ℝ) :
    HasDerivAt (fun τ : ℝ => β (q₀ + τ • ((0 : ℝ), ((c, d) : ℝ × ℝ))).2.1)
      (deriv β q₀.2.1 * c) 0 := by
  have hL : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q₀ :=
    hasFDerivAt_fst.comp q₀ hasFDerivAt_snd
  have hg : HasDerivAt (fun τ : ℝ => (q₀ + τ • ((0 : ℝ), ((c, d) : ℝ × ℝ))).2.1) c 0 :=
    hasDerivAt_line hL (0, (c, d))
  exact HasDerivAt.comp_of_eq (0 : ℝ) hβ.hasDerivAt hg (by simp)

/-- Near a point where the derivative of `a` in `s` does not vanish, a line stays in the set
where it does not vanish. -/
theorem eventually_mem_line (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) {q₀ : ℝ × ℝ × ℝ}
    (hq : q₀.2 ∈ U) (haq : ds a q₀.2 ≠ 0) (v : ℝ × ℝ × ℝ) :
    ∀ᶠ τ : ℝ in 𝓝 0, (q₀ + τ • v).2 ∈ U ∧ ds a (q₀ + τ • v).2 ≠ 0 := by
  have hcont : ContinuousOn (ds a) U := fun p hp =>
    (differentiableAt_ds hU ha hp).continuousAt.continuousWithinAt
  have hΩ : IsOpen (U ∩ ds a ⁻¹' {y | y ≠ 0}) := hcont.isOpen_inter_preimage hU isOpen_ne
  have hline : Continuous (fun τ : ℝ => (q₀ + τ • v).2) := by fun_prop
  have hmem : (fun τ : ℝ => (q₀ + τ • v).2) ⁻¹' (U ∩ ds a ⁻¹' {y | y ≠ 0}) ∈ 𝓝 (0 : ℝ) :=
    (hΩ.preimage hline).mem_nhds (by simpa using And.intro hq haq)
  filter_upwards [hmem] with τ hτ using hτ

/-- **The derivative of the first tangency equation along a line.**  Along the line through
`q₀` in the direction `(0, (c, d))` the members of the pencil with the parameters `theta` vanish
at the points `q.2`; the derivative of this identity at `q₀`. -/
theorem pencil_line_eq (hU : IsOpen U) (hx : ContDiffOn ℝ ∞ x U) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hβ : ContDiff ℝ ∞ β) (hβpos : ∀ p ∈ U, 0 < β p.1)
    {q₀ : ℝ × ℝ × ℝ} (hq : q₀.2 ∈ U) (haq : ds a q₀.2 ≠ 0) (c d : ℝ) :
    c * (du x q₀.2 + deriv β q₀.2.1 * (theta₀ x a b β q₀ + theta₁ x a b β q₀ * a q₀.2 +
          q₀.1 * b q₀.2) +
        β q₀.2.1 * (theta₁ x a b β q₀ * du a q₀.2 + q₀.1 * du b q₀.2)) +
      β q₀.2.1 * (fderiv ℝ (theta₀ x a b β) q₀ (0, (c, d)) +
        a q₀.2 * fderiv ℝ (theta₁ x a b β) q₀ (0, (c, d))) = 0 := by
  have hβq : β q₀.2.1 ≠ 0 := (hβpos _ hq).ne'
  have hX := hasDerivAt_line_snd (q₀ := q₀) (differentiableAt_of_contDiffOn hU hx hq) c d
  have hA := hasDerivAt_line_snd (q₀ := q₀) (differentiableAt_of_contDiffOn hU ha hq) c d
  have hB := hasDerivAt_line_snd (q₀ := q₀) (differentiableAt_of_contDiffOn hU hb hq) c d
  have hβ' := hasDerivAt_line_fst (q₀ := q₀)
    (hβ.differentiable (by simp)).differentiableAt c d
  have hθ₀ := hasDerivAt_line
    (differentiableAt_theta₀ hU hx ha hb hβ hq hβq haq).hasFDerivAt (0, (c, d))
  have hθ₁ := hasDerivAt_line
    (differentiableAt_theta₁ hU hx ha hb hβ hq hβq haq).hasFDerivAt (0, (c, d))
  have hT : HasDerivAt (fun τ : ℝ => (q₀ + τ • ((0 : ℝ), ((c, d) : ℝ × ℝ))).1) 0 0 :=
    hasDerivAt_line (hasFDerivAt_fst (p := q₀)) (0, (c, d))
  have hE := hX.add (hβ'.mul ((hθ₀.add (hθ₁.mul hA)).add (hT.mul hB)))
  have h0 : HasDerivAt (fun τ : ℝ => x (q₀ + τ • ((0 : ℝ), ((c, d) : ℝ × ℝ))).2 +
      β (q₀ + τ • ((0 : ℝ), ((c, d) : ℝ × ℝ))).2.1 *
        (theta₀ x a b β (q₀ + τ • ((0 : ℝ), ((c, d) : ℝ × ℝ))) +
          theta₁ x a b β (q₀ + τ • ((0 : ℝ), ((c, d) : ℝ × ℝ))) *
            a (q₀ + τ • ((0 : ℝ), ((c, d) : ℝ × ℝ))).2 +
          (q₀ + τ • ((0 : ℝ), ((c, d) : ℝ × ℝ))).1 *
            b (q₀ + τ • ((0 : ℝ), ((c, d) : ℝ × ℝ))).2)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_mem_line hU ha hq haq (0, (c, d))] with τ hτ
    exact pencil_theta (hβpos _ hτ.1).ne'
  have key := hE.unique h0
  simp only [Pi.add_apply, Pi.mul_apply, zero_smul, add_zero] at key
  have hT1 := ds_pencil_theta (x := x) (a := a) (b := b) (β := β) (q := q₀) hβq haq
  linear_combination key - d * hT1

/-- **The derivative of the second tangency equation along a line.**  Along the line through
`q₀` in the direction `(0, (c, d))` the derivatives in `s` of the members of the pencil with the
parameters `theta` vanish at the points `q.2`; the derivative of this identity at `q₀`. -/
theorem ds_pencil_line_eq (hU : IsOpen U) (hx : ContDiffOn ℝ ∞ x U) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hβ : ContDiff ℝ ∞ β) (hβpos : ∀ p ∈ U, 0 < β p.1)
    {q₀ : ℝ × ℝ × ℝ} (hq : q₀.2 ∈ U) (haq : ds a q₀.2 ≠ 0) (c d : ℝ) :
    c * (du (ds x) q₀.2 + deriv β q₀.2.1 * (theta₁ x a b β q₀ * ds a q₀.2 + q₀.1 * ds b q₀.2) +
        β q₀.2.1 * (theta₁ x a b β q₀ * du (ds a) q₀.2 + q₀.1 * du (ds b) q₀.2)) +
      d * (ds (ds x) q₀.2 +
        β q₀.2.1 * (theta₁ x a b β q₀ * ds (ds a) q₀.2 + q₀.1 * ds (ds b) q₀.2)) +
      β q₀.2.1 * ds a q₀.2 * fderiv ℝ (theta₁ x a b β) q₀ (0, (c, d)) = 0 := by
  have hβq : β q₀.2.1 ≠ 0 := (hβpos _ hq).ne'
  have hX := hasDerivAt_line_snd (q₀ := q₀) (differentiableAt_ds hU hx hq) c d
  have hA := hasDerivAt_line_snd (q₀ := q₀) (differentiableAt_ds hU ha hq) c d
  have hB := hasDerivAt_line_snd (q₀ := q₀) (differentiableAt_ds hU hb hq) c d
  have hβ' := hasDerivAt_line_fst (q₀ := q₀)
    (hβ.differentiable (by simp)).differentiableAt c d
  have hθ₁ := hasDerivAt_line
    (differentiableAt_theta₁ hU hx ha hb hβ hq hβq haq).hasFDerivAt (0, (c, d))
  have hT : HasDerivAt (fun τ : ℝ => (q₀ + τ • ((0 : ℝ), ((c, d) : ℝ × ℝ))).1) 0 0 :=
    hasDerivAt_line (hasFDerivAt_fst (p := q₀)) (0, (c, d))
  have hE := hX.add (hβ'.mul ((hθ₁.mul hA).add (hT.mul hB)))
  have h0 : HasDerivAt (fun τ : ℝ => ds x (q₀ + τ • ((0 : ℝ), ((c, d) : ℝ × ℝ))).2 +
      β (q₀ + τ • ((0 : ℝ), ((c, d) : ℝ × ℝ))).2.1 *
        (theta₁ x a b β (q₀ + τ • ((0 : ℝ), ((c, d) : ℝ × ℝ))) *
            ds a (q₀ + τ • ((0 : ℝ), ((c, d) : ℝ × ℝ))).2 +
          (q₀ + τ • ((0 : ℝ), ((c, d) : ℝ × ℝ))).1 *
            ds b (q₀ + τ • ((0 : ℝ), ((c, d) : ℝ × ℝ))).2)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_mem_line hU ha hq haq (0, (c, d))] with τ hτ
    exact ds_pencil_theta (hβpos _ hτ.1).ne' hτ.2
  have key := hE.unique h0
  simp only [Pi.add_apply, Pi.mul_apply, zero_smul, add_zero] at key
  linear_combination key

/-- The differential of the parameters `theta` at a point where the derivative of `a` in `s`
does not vanish. -/
theorem hasFDerivAt_theta (hU : IsOpen U) (hx : ContDiffOn ℝ ∞ x U) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hβ : ContDiff ℝ ∞ β) {q : ℝ × ℝ × ℝ} (hq : q.2 ∈ U)
    (hβq : β q.2.1 ≠ 0) (haq : ds a q.2 ≠ 0) :
    HasFDerivAt (theta x a b β)
      ((fderiv ℝ (theta₀ x a b β) q).prod
        ((fderiv ℝ (theta₁ x a b β) q).prod (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))) q :=
  (differentiableAt_theta₀ hU hx ha hb hβ hq hβq haq).hasFDerivAt.prodMk
    ((differentiableAt_theta₁ hU hx ha hb hβ hq hβq haq).hasFDerivAt.prodMk hasFDerivAt_fst)

/-- **The degenerate tangencies are critical points.**  At a point where the member of the
pencil with the parameters `theta q₀` has a degenerate tangency (its derivative in `u` or its
second derivative in `s` vanishes), the differential of `theta` is not invertible: it kills a
nonzero vector `(0, (c, d))`. -/
theorem det_eq_zero_of_degenerate (hU : IsOpen U) (hx : ContDiffOn ℝ ∞ x U)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) (hβ : ContDiff ℝ ∞ β)
    (hβpos : ∀ p ∈ U, 0 < β p.1) {q₀ : ℝ × ℝ × ℝ} (hq : q₀.2 ∈ U) (haq : ds a q₀.2 ≠ 0)
    (hdeg : du x q₀.2 + deriv β q₀.2.1 * (theta₀ x a b β q₀ + theta₁ x a b β q₀ * a q₀.2 +
          q₀.1 * b q₀.2) +
        β q₀.2.1 * (theta₁ x a b β q₀ * du a q₀.2 + q₀.1 * du b q₀.2) = 0 ∨
      ds (ds x) q₀.2 +
        β q₀.2.1 * (theta₁ x a b β q₀ * ds (ds a) q₀.2 + q₀.1 * ds (ds b) q₀.2) = 0) :
    ((fderiv ℝ (theta₀ x a b β) q₀).prod
      ((fderiv ℝ (theta₁ x a b β) q₀).prod (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))).det = 0 := by
  have hβq : β q₀.2.1 ≠ 0 := (hβpos _ hq).ne'
  -- a nonzero direction `(c, d)` killed by the differentials of `theta₀` and `theta₁`
  obtain ⟨c, d, hcd, h0, h1⟩ : ∃ c d : ℝ, ¬(c = 0 ∧ d = 0) ∧
      fderiv ℝ (theta₀ x a b β) q₀ (0, (c, d)) = 0 ∧
      fderiv ℝ (theta₁ x a b β) q₀ (0, (c, d)) = 0 := by
    have e1 := pencil_line_eq hU hx ha hb hβ hβpos hq haq
    have e2 := ds_pencil_line_eq hU hx ha hb hβ hβpos hq haq
    generalize ds (ds x) q₀.2 +
      β q₀.2.1 * (theta₁ x a b β q₀ * ds (ds a) q₀.2 + q₀.1 * ds (ds b) q₀.2) = S at e2 hdeg
    generalize du (ds x) q₀.2 +
      deriv β q₀.2.1 * (theta₁ x a b β q₀ * ds a q₀.2 + q₀.1 * ds b q₀.2) +
      β q₀.2.1 * (theta₁ x a b β q₀ * du (ds a) q₀.2 + q₀.1 * du (ds b) q₀.2) = M at e2
    generalize du x q₀.2 + deriv β q₀.2.1 * (theta₀ x a b β q₀ + theta₁ x a b β q₀ * a q₀.2 +
        q₀.1 * b q₀.2) +
      β q₀.2.1 * (theta₁ x a b β q₀ * du a q₀.2 + q₀.1 * du b q₀.2) = N at e1 hdeg
    have hker : ∀ c d : ℝ, c * M + d * S = 0 → c * N = 0 →
        fderiv ℝ (theta₀ x a b β) q₀ (0, (c, d)) = 0 ∧
          fderiv ℝ (theta₁ x a b β) q₀ (0, (c, d)) = 0 := by
      intro c d hMS hcN
      have hL1 : fderiv ℝ (theta₁ x a b β) q₀ (0, (c, d)) = 0 := by
        have h : β q₀.2.1 * ds a q₀.2 * fderiv ℝ (theta₁ x a b β) q₀ (0, (c, d)) = 0 := by
          linear_combination e2 c d - hMS
        exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero hβq haq)
      have hL0 : fderiv ℝ (theta₀ x a b β) q₀ (0, (c, d)) = 0 := by
        have h : β q₀.2.1 * fderiv ℝ (theta₀ x a b β) q₀ (0, (c, d)) = 0 := by
          have h' := e1 c d
          rw [hL1] at h'
          linear_combination h' - hcN
        exact (mul_eq_zero.1 h).resolve_left hβq
      exact ⟨hL0, hL1⟩
    by_cases hS : S = 0
    · obtain ⟨h0, h1⟩ := hker 0 1 (by rw [hS]; ring) (by ring)
      exact ⟨0, 1, by simp, h0, h1⟩
    · obtain ⟨h0, h1⟩ := hker S (-M) (by ring) (by rw [hdeg.resolve_right hS]; ring)
      exact ⟨S, -M, fun h => hS h.1, h0, h1⟩
  -- the differential of `theta` kills the vector `(0, (c, d))`
  rw [ContinuousLinearMap.det]
  refine LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun hker => hcd ?_
  have hmem : ((0 : ℝ), ((c, d) : ℝ × ℝ)) ∈ LinearMap.ker
      (((fderiv ℝ (theta₀ x a b β) q₀).prod ((fderiv ℝ (theta₁ x a b β) q₀).prod
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))) : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ) := by
    rw [LinearMap.mem_ker]
    simp [h0, h1]
  rw [hker, Submodule.mem_bot] at hmem
  simpa using hmem

/-- The Lebesgue measure of the space of parameters is a Haar measure. -/
theorem isAddHaarMeasure_volume : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure :=
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  Measure.prod.instIsAddHaarMeasure _ _

/-- **The parameters with a degenerate tangency form a null set**, for the tangencies at
the points where the derivative of `a` in `s` does not vanish: they are critical values of
`theta`. -/
theorem measure_degenerate_eq_zero (hU : IsOpen U) (hx : ContDiffOn ℝ ∞ x U)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) (hβ : ContDiff ℝ ∞ β)
    (hβpos : ∀ p ∈ U, 0 < β p.1) :
    volume {w : ℝ × ℝ × ℝ | ∃ p ∈ U, ds a p ≠ 0 ∧
      x p + β p.1 * (w.1 + w.2.1 * a p + w.2.2 * b p) = 0 ∧
      ds x p + β p.1 * (w.2.1 * ds a p + w.2.2 * ds b p) = 0 ∧
      (du x p + deriv β p.1 * (w.1 + w.2.1 * a p + w.2.2 * b p) +
          β p.1 * (w.2.1 * du a p + w.2.2 * du b p) = 0 ∨
        ds (ds x) p + β p.1 * (w.2.1 * ds (ds a) p + w.2.2 * ds (ds b) p) = 0)} = 0 := by
  have := isAddHaarMeasure_volume
  have hnull : volume (theta x a b β '' {q : ℝ × ℝ × ℝ | q.2 ∈ U ∧ ds a q.2 ≠ 0 ∧
      (du x q.2 + deriv β q.2.1 * (theta₀ x a b β q + theta₁ x a b β q * a q.2 + q.1 * b q.2) +
          β q.2.1 * (theta₁ x a b β q * du a q.2 + q.1 * du b q.2) = 0 ∨
        ds (ds x) q.2 +
          β q.2.1 * (theta₁ x a b β q * ds (ds a) q.2 + q.1 * ds (ds b) q.2) = 0)}) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun q => (fderiv ℝ (theta₀ x a b β) q).prod
        ((fderiv ℝ (theta₁ x a b β) q).prod (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))))
      (fun q hq => ?_) (fun q hq => ?_)
    · exact (hasFDerivAt_theta hU hx ha hb hβ hq.1 (hβpos _ hq.1).ne' hq.2.1).hasFDerivWithinAt
    · exact det_eq_zero_of_degenerate hU hx ha hb hβ hβpos hq.1 hq.2.1 hq.2.2
  refine measure_mono_null ?_ hnull
  rintro w ⟨p, hp, hap, h0, h1, hdeg⟩
  have hβp : β p.1 ≠ 0 := (hβpos p hp).ne'
  have hw1 : theta₁ x a b β (w.2.2, p) = w.2.1 := by
    show -(ds x p / β p.1 + w.2.2 * ds b p) / ds a p = w.2.1
    field_simp
    linear_combination -h1
  have hw0 : theta₀ x a b β (w.2.2, p) = w.1 := by
    show -(x p / β p.1) - theta₁ x a b β (w.2.2, p) * a p - w.2.2 * b p = w.1
    rw [hw1]
    field_simp
    linear_combination -h0
  refine ⟨(w.2.2, p), ⟨hp, hap, ?_⟩, ?_⟩
  · show du x p + deriv β p.1 * (theta₀ x a b β (w.2.2, p) + theta₁ x a b β (w.2.2, p) * a p +
          w.2.2 * b p) +
        β p.1 * (theta₁ x a b β (w.2.2, p) * du a p + w.2.2 * du b p) = 0 ∨
      ds (ds x) p +
        β p.1 * (theta₁ x a b β (w.2.2, p) * ds (ds a) p + w.2.2 * ds (ds b) p) = 0
    rw [hw0, hw1]
    exact hdeg
  · show (theta₀ x a b β (w.2.2, p), theta₁ x a b β (w.2.2, p), w.2.2) = w
    rw [hw0, hw1]

end Kernel


section Pencil

variable {x a b : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-- The derivative in `s` of a member of the pencil. -/
theorem hasDerivAt_pencil_snd (hx : DifferentiableAt ℝ x p) (ha : DifferentiableAt ℝ a p)
    (hb : DifferentiableAt ℝ b p) (β₀ w₀ w₁ w₂ : ℝ) :
    HasDerivAt (fun s => x (p.1, s) + β₀ * (w₀ + w₁ * a (p.1, s) + w₂ * b (p.1, s)))
      (ds x p + β₀ * (w₁ * ds a p + w₂ * ds b p)) p.2 := by
  have h := (hasDerivAt_snd hx).add (((((hasDerivAt_snd ha).const_mul w₁).const_add w₀).add
    ((hasDerivAt_snd hb).const_mul w₂)).const_mul β₀)
  exact h

/-- The derivative in `u` of a member of the pencil. -/
theorem hasDerivAt_pencil_fst (hx : DifferentiableAt ℝ x p) (ha : DifferentiableAt ℝ a p)
    (hb : DifferentiableAt ℝ b p) {β : ℝ → ℝ} (hβ : DifferentiableAt ℝ β p.1) (w₀ w₁ w₂ : ℝ) :
    HasDerivAt (fun u => x (u, p.2) + β u * (w₀ + w₁ * a (u, p.2) + w₂ * b (u, p.2)))
      (du x p + deriv β p.1 * (w₀ + w₁ * a p + w₂ * b p) +
        β p.1 * (w₁ * du a p + w₂ * du b p)) p.1 := by
  have h := (hasDerivAt_fst hx).add (hβ.hasDerivAt.mul
    ((((hasDerivAt_fst ha).const_mul w₁).const_add w₀).add ((hasDerivAt_fst hb).const_mul w₂)))
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, Prod.mk.eta]
  ring

/-- The second derivative in `s` of a member of the pencil. -/
theorem deriv_deriv_pencil_snd {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hx : ContDiffOn ℝ ∞ x U)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) (hp : p ∈ U) (β₀ w₀ w₁ w₂ : ℝ) :
    deriv (deriv fun s => x (p.1, s) + β₀ * (w₀ + w₁ * a (p.1, s) + w₂ * b (p.1, s))) p.2 =
      ds (ds x) p + β₀ * (w₁ * ds (ds a) p + w₂ * ds (ds b) p) := by
  have hmem : ∀ᶠ s in 𝓝 p.2, (p.1, s) ∈ U := by
    have hc : Continuous (fun s : ℝ => (p.1, s)) := by fun_prop
    exact hc.continuousAt.eventually (hU.mem_nhds hp)
  have hev : (deriv fun s => x (p.1, s) + β₀ * (w₀ + w₁ * a (p.1, s) + w₂ * b (p.1, s)))
      =ᶠ[𝓝 p.2] fun s => ds x (p.1, s) + β₀ * (0 + w₁ * ds a (p.1, s) + w₂ * ds b (p.1, s)) := by
    filter_upwards [hmem] with s hs
    have h := (hasDerivAt_pencil_snd (p := (p.1, s)) (differentiableAt_of_contDiffOn hU hx hs)
      (differentiableAt_of_contDiffOn hU ha hs) (differentiableAt_of_contDiffOn hU hb hs)
      β₀ w₀ w₁ w₂).deriv
    exact h.trans (by ring)
  rw [hev.deriv_eq]
  exact (hasDerivAt_pencil_snd (differentiableAt_ds hU hx hp) (differentiableAt_ds hU ha hp)
    (differentiableAt_ds hU hb hp) β₀ 0 w₁ w₂).deriv

end Pencil

end TangencySard

open TangencySard in
/-- **Sard for the tangencies of a three-parameter pencil.**  `x`, `a`, `b` smooth on the open
set `U` of the plane of `(u, s)`, `β` smooth and positive over `U`.  For almost every
`w = (w₀, w₁, w₂)` the function `G = x + β (u) (w₀ + w₁ a + w₂ b)` has only nondegenerate
tangencies in `U`, at the points where `∂a/∂s` and `∂b/∂s` do not both vanish: if `G = 0` and
`∂G/∂s = 0` at `p` then `∂G/∂u ≠ 0` and `∂²G/∂s² ≠ 0` at `p`. -/
theorem ae_forall_nondegenerate_tangency {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {x a b : ℝ × ℝ → ℝ} {β : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x U) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hβ : ContDiff ℝ ∞ β) (hβpos : ∀ p ∈ U, 0 < β p.1) :
    ∀ᵐ w ∂(volume : Measure (ℝ × ℝ × ℝ)), ∀ p ∈ U,
      x p + β p.1 * (w.1 + w.2.1 * a p + w.2.2 * b p) = 0 →
      deriv (fun s => x (p.1, s) + β p.1 * (w.1 + w.2.1 * a (p.1, s) + w.2.2 * b (p.1, s)))
        p.2 = 0 →
      (deriv (fun s => a (p.1, s)) p.2 ≠ 0 ∨ deriv (fun s => b (p.1, s)) p.2 ≠ 0) →
      deriv (fun u => x (u, p.2) + β u * (w.1 + w.2.1 * a (u, p.2) + w.2.2 * b (u, p.2)))
          p.1 ≠ 0 ∧
        deriv (deriv fun s => x (p.1, s) + β p.1 * (w.1 + w.2.1 * a (p.1, s) +
          w.2.2 * b (p.1, s))) p.2 ≠ 0 := by
  have hA := measure_degenerate_eq_zero hU hx ha hb hβ hβpos
  have hB := measure_degenerate_eq_zero hU hx hb ha hβ hβpos
  have := isAddHaarMeasure_volume
  have hB' := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (f := fun w : ℝ × ℝ × ℝ => (w.1, w.2.2, w.2.1))
    (by fun_prop : Differentiable ℝ fun w : ℝ × ℝ × ℝ => (w.1, w.2.2, w.2.1)).differentiableOn hB
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA, measure_eq_zero_iff_ae_notMem.1 hB']
    with w hwA hwB p hp h0 h1 hab
  have hxp := differentiableAt_of_contDiffOn hU hx hp
  have hap := differentiableAt_of_contDiffOn hU ha hp
  have hbp := differentiableAt_of_contDiffOn hU hb hp
  rw [(hasDerivAt_pencil_snd hxp hap hbp (β p.1) w.1 w.2.1 w.2.2).deriv] at h1
  rw [(hasDerivAt_snd hap).deriv, (hasDerivAt_snd hbp).deriv] at hab
  rw [(hasDerivAt_pencil_fst hxp hap hbp (hβ.differentiable (by simp)).differentiableAt
    w.1 w.2.1 w.2.2).deriv, deriv_deriv_pencil_snd hU hx ha hb hp]
  by_contra hcon
  have hdeg : du x p + deriv β p.1 * (w.1 + w.2.1 * a p + w.2.2 * b p) +
        β p.1 * (w.2.1 * du a p + w.2.2 * du b p) = 0 ∨
      ds (ds x) p + β p.1 * (w.2.1 * ds (ds a) p + w.2.2 * ds (ds b) p) = 0 := by
    by_contra h
    rw [not_or] at h
    exact hcon h
  rcases hab with hap' | hbp'
  · exact hwA ⟨p, hp, hap', h0, h1, hdeg⟩
  · refine hwB ⟨(w.1, w.2.2, w.2.1), ⟨p, hp, hbp', ?_, ?_, ?_⟩, rfl⟩
    · linear_combination h0
    · linear_combination h1
    · rcases hdeg with h | h
      · left
        linear_combination h
      · right
        linear_combination h

end Skein.KRel
