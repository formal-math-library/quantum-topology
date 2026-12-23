/-
The linear equation of Gray's trick and the transport of a one-form along a flow, in a vector
space.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Gray's trick in a vector space

For a one-form `a` with a two-form `B` that is non-degenerate on the kernel of `a`, the equation
`B V = μ a - r`, `a V = 0` has exactly one solution `(V, μ)`, which depends smoothly on `(a, B, r)`.
For a family `a` of one-forms with `r` its time derivative and a map `Φ` whose time derivative is
`V`, the value of `a` on a transported vector satisfies `g' = μ g`.

## Main results

* `GrayTrick.contDiffAt_solve`: the solution is smooth.
* `GrayTrick.hasDerivAt_transport`: the differential equation of a transported vector.
-/

open Function Set
open scoped ContDiff Topology

noncomputable section

namespace GrayTrick

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear map `(V, μ) ↦ (B V - μ a, a V)`. -/
def operator (a : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) : (E × ℝ) →L[ℝ] (E →L[ℝ] ℝ) × ℝ :=
  (B.comp (ContinuousLinearMap.fst ℝ E ℝ) - (ContinuousLinearMap.snd ℝ E ℝ).smulRight a).prod
    (a.comp (ContinuousLinearMap.fst ℝ E ℝ))

/-- The two components of `GrayTrick.operator`. -/
theorem operator_apply (a : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (p : E × ℝ) :
    operator a B p = (B p.1 - p.2 • a, a p.1) := by
  simp [operator]

/-- The two-form `B` is non-degenerate on the kernel of the non-zero one-form `a`. -/
structure IsNondegenerate (a : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) : Prop where
  /-- The one-form is not zero. -/
  exists_ne_zero : ∃ v, a v ≠ 0
  /-- A vector of the kernel orthogonal to the kernel is zero. -/
  eq_zero : ∀ u, a u = 0 → (∀ v, a v = 0 → B u v = 0) → u = 0

/-- The operator of a non-degenerate pair is injective. -/
theorem operator_injective {a : E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ} (h : IsNondegenerate a B) :
    Injective (operator a B) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨u, c⟩ hp
  rw [operator_apply, Prod.mk_eq_zero] at hp
  obtain ⟨h1, h2⟩ := hp
  have h1' : ∀ v, B u v = c * a v := fun v => by
    simpa [sub_eq_zero] using congrArg (fun T : E →L[ℝ] ℝ => T v) h1
  have hu : u = 0 := h.eq_zero u h2 fun v hv => by rw [h1', hv, mul_zero]
  obtain ⟨v, hv⟩ := h.exists_ne_zero
  have hc : c * a v = 0 := by rw [← h1', hu]; simp
  simp [hu, (mul_eq_zero.1 hc).resolve_right hv]

variable [FiniteDimensional ℝ E]

/-- The operator of a non-degenerate pair as an isomorphism. -/
def operatorEquiv {a : E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ} (h : IsNondegenerate a B) :
    (E × ℝ) ≃L[ℝ] (E →L[ℝ] ℝ) × ℝ :=
  (LinearMap.linearEquivOfInjective (operator a B).toLinearMap (operator_injective h) (by
    rw [Module.finrank_prod, Module.finrank_prod,
      ← LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap :
        (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ))]
    exact congrArg (· + Module.finrank ℝ ℝ) (Subspace.dual_finrank_eq).symm)).toContinuousLinearEquiv

/-- `GrayTrick.operatorEquiv` is `GrayTrick.operator`. -/
theorem coe_operatorEquiv {a : E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ} (h : IsNondegenerate a B) :
    (operatorEquiv h : (E × ℝ) →L[ℝ] (E →L[ℝ] ℝ) × ℝ) = operator a B := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp [operatorEquiv, LinearMap.linearEquivOfInjective_apply]

/-- The solution `(V, μ)` of `B V - μ a = -r`, `a V = 0`. -/
def solve (a : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (r : E →L[ℝ] ℝ) : E × ℝ :=
  (operator a B).inverse (-r, 0)

/-- The solution solves the equation. -/
theorem operator_solve {a : E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ} (h : IsNondegenerate a B)
    (r : E →L[ℝ] ℝ) : operator a B (solve a B r) = (-r, 0) := by
  rw [solve, ← coe_operatorEquiv h, ContinuousLinearMap.inverse_equiv]
  simp

/-- A solution is the solution. -/
theorem solve_eq {a : E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ} (h : IsNondegenerate a B)
    {r : E →L[ℝ] ℝ} {p : E × ℝ} (hp : operator a B p = (-r, 0)) : solve a B r = p :=
  operator_injective h ((operator_solve h r).trans hp.symm)

/-- The equation at the vector `u`. -/
theorem solve_apply {a : E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ} (h : IsNondegenerate a B)
    (r : E →L[ℝ] ℝ) (u : E) :
    r u + B (solve a B r).1 u = (solve a B r).2 * a u ∧ a (solve a B r).1 = 0 := by
  have hp := operator_solve h r
  rw [operator_apply, Prod.ext_iff] at hp
  refine ⟨?_, hp.2⟩
  have := congrArg (fun T : E →L[ℝ] ℝ => T u) hp.1
  simp at this
  linarith

omit [FiniteDimensional ℝ E] in
/-- The solution of a zero right-hand side is zero. -/
theorem solve_zero (a : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) : solve a B 0 = 0 := by
  simp [solve, Prod.mk_zero_zero]

/-- The solution depends smoothly on the data. -/
theorem contDiffAt_solve {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → E →L[ℝ] ℝ} {B : X → E →L[ℝ] E →L[ℝ] ℝ} {r : X → E →L[ℝ] ℝ} {x : X} {n : WithTop ℕ∞}
    (ha : ContDiffAt ℝ n a x) (hB : ContDiffAt ℝ n B x) (hr : ContDiffAt ℝ n r x)
    (h : IsNondegenerate (a x) (B x)) :
    ContDiffAt ℝ n (fun y => solve (a y) (B y) (r y)) x := by
  have h1 : ContDiffAt ℝ n (fun y => operator (a y) (B y)) x := by
    have e : (fun y => operator (a y) (B y)) = fun y =>
        (ContinuousLinearMap.inl ℝ (E →L[ℝ] ℝ) ℝ).comp
          ((B y).comp (ContinuousLinearMap.fst ℝ E ℝ) -
            ContinuousLinearMap.smulRightL ℝ (E × ℝ) (E →L[ℝ] ℝ)
              (ContinuousLinearMap.snd ℝ E ℝ) (a y)) +
        (ContinuousLinearMap.inr ℝ (E →L[ℝ] ℝ) ℝ).comp
          ((a y).comp (ContinuousLinearMap.fst ℝ E ℝ)) := by
      funext y
      refine ContinuousLinearMap.ext fun p => ?_
      simp [operator_apply]
    rw [e]
    exact (contDiffAt_const.clm_comp ((hB.clm_comp contDiffAt_const).sub
      (contDiffAt_const.clm_apply ha))).add
      (contDiffAt_const.clm_comp (ha.clm_comp contDiffAt_const))
  have : CompleteSpace (E × ℝ) := FiniteDimensional.complete ℝ _
  have h2 : ContDiffAt ℝ n
      (ContinuousLinearMap.inverse : ((E × ℝ) →L[ℝ] (E →L[ℝ] ℝ) × ℝ) → _)
      (operator (a x) (B x)) := by
    rw [← coe_operatorEquiv h]
    exact contDiffAt_map_inverse _
  exact (h2.comp x h1).clm_apply (hr.neg.prodMk contDiffAt_const)

/-- The antisymmetrised space derivative of a family `a` of one-forms: for a smooth family it is
the exterior derivative of `a (t, ·)`. -/
def curl (a : ℝ × E → E →L[ℝ] ℝ) (p : ℝ × E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (fderiv ℝ a p).comp (ContinuousLinearMap.inr ℝ ℝ E) -
    ((fderiv ℝ a p).comp (ContinuousLinearMap.inr ℝ ℝ E)).flip

omit [FiniteDimensional ℝ E] in
/-- The value of the curl. -/
theorem curl_apply (a : ℝ × E → E →L[ℝ] ℝ) (p : ℝ × E) (u v : E) :
    curl a p u v = fderiv ℝ a p (0, u) v - fderiv ℝ a p (0, v) u := by
  simp [curl]

omit [FiniteDimensional ℝ E] in
/-- **Transport of a one-form.**  If the time derivative of `Φ` at `(t, z)` is `F (t, Φ (t, z))`,
`a` vanishes on `F` and `∂ₜa + ι_F da = μ a` at `(t₀, Φ (t₀, z₀))`, then
`g t = a (D_zΦ w)` satisfies `g' = μ g` at `t₀`. -/
theorem hasDerivAt_transport {Φ : ℝ × E → E} {a : ℝ × E → E →L[ℝ] ℝ} {F : ℝ × E → E}
    {t₀ : ℝ} {z₀ : E} {μ : ℝ} (w : E)
    (hΦ : ContDiffAt ℝ 2 Φ (t₀, z₀)) (ha : DifferentiableAt ℝ a (t₀, Φ (t₀, z₀)))
    (hF : DifferentiableAt ℝ F (t₀, Φ (t₀, z₀)))
    (hflow : ∀ᶠ p in 𝓝 (t₀, z₀), fderiv ℝ Φ p (1, 0) = F (p.1, Φ p))
    (hker : ∀ᶠ q in 𝓝 (t₀, Φ (t₀, z₀)), a q (F q) = 0)
    (heq : ∀ u, fderiv ℝ a (t₀, Φ (t₀, z₀)) (1, 0) u +
      curl a (t₀, Φ (t₀, z₀)) (F (t₀, Φ (t₀, z₀))) u = μ * a (t₀, Φ (t₀, z₀)) u) :
    HasDerivAt (fun t => a (t, Φ (t, z₀)) (fderiv ℝ Φ (t, z₀) (0, w)))
      (μ * a (t₀, Φ (t₀, z₀)) (fderiv ℝ Φ (t₀, z₀) (0, w))) t₀ := by
  set y₀ := Φ (t₀, z₀) with hy₀
  set J := fderiv ℝ Φ (t₀, z₀) (0, w) with hJ
  set V := F (t₀, y₀) with hV
  have hΦd : DifferentiableAt ℝ Φ (t₀, z₀) := hΦ.differentiableAt (by norm_num)
  have hline : HasDerivAt (fun t : ℝ => (t, z₀)) ((1 : ℝ), (0 : E)) t₀ :=
    (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ z₀)
  have hG : HasFDerivAt (fun p : ℝ × E => F (p.1, Φ p))
      ((fderiv ℝ F (t₀, y₀)).comp
        ((ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ Φ (t₀, z₀)))) (t₀, z₀) :=
    HasFDerivAt.comp (g := F) (f := fun p : ℝ × E => (p.1, Φ p)) (t₀, z₀)
      hF.hasFDerivAt (hasFDerivAt_fst.prodMk hΦd.hasFDerivAt)
  have hD : DifferentiableAt ℝ (fderiv ℝ Φ) (t₀, z₀) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm : IsSymmSndFDerivAt ℝ Φ (t₀, z₀) := hΦ.isSymmSndFDerivAt (by simp)
  have hJ1 : HasDerivAt (fun t => fderiv ℝ Φ (t, z₀) (0, w))
      (fderiv ℝ F (t₀, y₀) (0, J)) t₀ := by
    have h1 : HasDerivAt (fun t => fderiv ℝ Φ (t, z₀))
        (fderiv ℝ (fderiv ℝ Φ) (t₀, z₀) (1, 0)) t₀ :=
      hD.hasFDerivAt.comp_hasDerivAt t₀ hline
    have h2 := h1.clm_apply (hasDerivAt_const t₀ ((0 : ℝ), w))
    refine h2.congr_deriv ?_
    rw [map_zero, add_zero, hsymm (1, 0) (0, w)]
    have h3 : fderiv ℝ (fun p => fderiv ℝ Φ p (1, 0)) (t₀, z₀) (0, w) =
        fderiv ℝ (fderiv ℝ Φ) (t₀, z₀) (0, w) (1, 0) := by
      rw [fderiv_clm_apply hD (differentiableAt_const _)]
      simp
    rw [← h3, Filter.EventuallyEq.fderiv_eq hflow, hG.fderiv]
    simp [hJ]
  have hy : HasDerivAt (fun t => Φ (t, z₀)) V t₀ :=
    (hΦd.hasFDerivAt.comp_hasDerivAt t₀ hline).congr_deriv hflow.self_of_nhds
  have ha1 : HasDerivAt (fun t => a (t, Φ (t, z₀))) (fderiv ℝ a (t₀, y₀) (1, V)) t₀ :=
    HasFDerivAt.comp_hasDerivAt (l := a) (f := fun t => (t, Φ (t, z₀))) t₀ ha.hasFDerivAt
      ((hasDerivAt_id t₀).prodMk hy)
  have hz : fderiv ℝ a (t₀, y₀) (0, J) V + a (t₀, y₀) (fderiv ℝ F (t₀, y₀) (0, J)) = 0 := by
    have h0 : fderiv ℝ (fun q => a q (F q)) (t₀, y₀) = 0 := by
      have : (fun q => a q (F q)) =ᶠ[𝓝 (t₀, y₀)] fun _ => (0 : ℝ) := hker
      rw [this.fderiv_eq, fderiv_fun_const]
      rfl
    rw [fderiv_clm_apply ha hF] at h0
    have := congrArg (fun T : ℝ × E →L[ℝ] ℝ => T (0, J)) h0
    simp at this
    linarith
  refine (ha1.clm_apply hJ1).congr_deriv ?_
  rw [show ((1 : ℝ), V) = (1, 0) + (0, V) by simp, map_add, add_apply]
  have hu := heq J
  rw [curl_apply] at hu
  linarith

end GrayTrick
