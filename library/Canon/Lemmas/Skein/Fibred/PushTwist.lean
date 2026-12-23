/-
Almost every horizontal push in a fibre chart makes the vertical points of a band germ simple.
-/
import Canon.Lemmas.Skein.Fibred.HalfTwistFraming
import Canon.Lemmas.Skein.Fibred.Push

/-!
# The twist function of a band germ after a generic horizontal push

Let `ψ : ℝ³ → M` be a fibre chart of a fibred map `p : M → F` over the chart `e` of the surface
and let `g` be a band germ in `M`.  The horizontal push `Skein.Fibred.pushMap ψ f μ b` moves the
point with coordinates `q` by the polynomial field `pertField 43 23 b`, damped by the cube of a
function `f` of the shadow and by a function `μ` of the height.  This file shows that for almost
every coefficient vector `b` the vertical points of the pushed band germ over the set where `f`
does not vanish are simple zeros of the twist function
(`Skein.Fibred.IsFibreChart.ae_twistDet_pushMap`).

Read in the chart, the shadow of the pushed point is the function
`Skein.Fibred.pushPlane f (b, q) = shadowL q + f (shadowL q) ^ 3 • pertField 43 23 b q`, and the
twist function of the pushed band is the determinant `Skein.Fibred.pushTwist` of the two
derivatives of `pushPlane f (b, ·)` along the band, a smooth function of the coefficients and of
the parameter of the core.  Its derivative in the direction of the coefficients is onto: the
fields `x ↦ sepFun s₀ (x - γ) • c`, `s₀ < 3`, vanish at the point `γ` of the core and have there
the derivative `u ↦ sepFun s₀ u • c`, and the three functionals `sepFun 0`, `sepFun 1`,
`sepFun 2` separate the vectors of space.  Parametric transversality
(`ParamTransversality.ae_injective_fderiv_inr`) then gives the simple zeros.

## Main definitions and results

* `Skein.Fibred.pushPlane`, `Skein.Fibred.IsFibreChart.chart_proj_pushMap`: the shadow of the
  horizontal push in the chart.
* `Skein.Fibred.pushVel`, `Skein.Fibred.pushTwist`: the velocities of the shadow of the pushed
  band and its twist function, in the chart.
* `Skein.Fibred.surjective_fderiv_pushTwist_inl`: the twist function is a submersion in the
  coefficients.
* `Skein.Fibred.ae_deriv_pushTwist_ne_zero`: almost every push has simple zeros, in the chart.
* `Skein.Fibred.IsFibreChart.ae_twistDet_pushMap`: almost every horizontal push makes the
  vertical points simple where it is switched on.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Function

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram Reidemeister Reidemeister.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-! ### The shadow of the horizontal push -/

/-- The shadow of the horizontal push read in a fibre chart, at the heights where the damping
function of the height is `1`: the point with coordinates `q` has shadow
`shadowL q + f (shadowL q) ^ 3 • pertField 43 23 b q`, a function of the pair `(b, q)`. -/
def pushPlane (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  shadowL z.2 + f (shadowL z.2) ^ 3 • pertField 43 23 z.1 z.2

/-- The shadow of the horizontal push is a smooth function of the coefficients and the point. -/
theorem contDiff_pushPlane {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pushPlane f) := by
  have h1 : ContDiff ℝ ∞ fun z : (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 3) => shadowL z.2 := shadowL.contDiff.comp contDiff_snd
  exact h1.add (((hf.comp h1).pow 3).smul (contDiff_pertField 43 23))

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- **The shadow of the horizontal push in the chart.**  At a point of the image of the fibre
chart at whose height the damping function `μ` is `1`, the shadow of the pushed point, read in
the base chart, is the function `pushPlane` of the coefficients and of the coordinates of the
point. -/
theorem IsFibreChart.chart_proj_pushMap (hψ : IsFibreChart o p e ψ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) {μ : ℝ → ℝ}
    (b : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) {x : M} (hx : x ∈ range ψ)
    (hμ : μ (fibreInv ψ x 2) = 1) :
    e (p (pushMap ψ f μ b x)) = pushPlane f (b, fibreInv ψ x) := by
  rw [pushMap, if_pos hx, hψ.chart_proj, hμ, mul_one, map_add, map_smul, shadowL_horizLift,
    pushPlane]


/-! ### Linear fields and the dependence of the push on the coefficients -/

/-- The polynomial fields contain the field `x ↦ sepFun s₀ (x - γ) • c`, for every index
`s₀ < 43`, every point `γ` and every vector `c` of the plane. -/
theorem exists_pertField_eq_sepFun_smul {s₀ : ℕ} (hs₀ : s₀ < 43) (γ : EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 2)) :
    ∃ β : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2),
      ∀ x, pertField 43 23 β x = sepFun s₀ (x - γ) • c := by
  classical
  set Q : Fin 2 → Polynomial ℝ := fun k =>
    Polynomial.C (c k) * (Polynomial.X - Polynomial.C (sepFun s₀ γ)) with hQ
  have hdeg : ∀ k, (Q k).natDegree < 23 + 1 := by
    intro k
    calc (Q k).natDegree ≤ (Polynomial.X - Polynomial.C (sepFun s₀ γ)).natDegree :=
          Polynomial.natDegree_C_mul_le _ _
      _ = 1 := Polynomial.natDegree_X_sub_C _
      _ < 23 + 1 := by norm_num
  refine ⟨fun s m => if (s : ℕ) = s₀ then
    ∑ k, (Q k).coeff m • EuclideanSpace.single k (1 : ℝ) else 0, fun x => ?_⟩
  rw [pertField_polynomial hs₀ Q hdeg x]
  ext k
  fin_cases k <;> simp [hQ, Fin.sum_univ_two, sepFun_sub] <;> ring

/-- A vector of space on which the functionals `sepFun 0`, `sepFun 1` and `sepFun 2` vanish is
zero. -/
theorem eq_zero_of_forall_sepFun_eq_zero {x : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ s < 3, sepFun s x = 0) : x = 0 := by
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  simp only [sepFun] at h0 h1 h2
  norm_num at h0 h1 h2
  ext k
  fin_cases k
  · simpa using h0
  · simpa using (by linarith : x 1 = 0)
  · simpa using (by linarith : x 2 = 0)

/-- The derivative of the shadow of the horizontal push with respect to the point is the
restriction of its derivative to the directions of the point. -/
theorem hasFDerivAt_pushPlane_right {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    (b : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun q' => pushPlane f (b, q'))
      ((fderiv ℝ (pushPlane f) (b, q)).comp
        (ContinuousLinearMap.inr ℝ (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 3)))) q := by
  have h1 : HasFDerivAt (pushPlane f) (fderiv ℝ (pushPlane f) (b, q)) (b, q) :=
    ((contDiff_pushPlane hf).differentiable (by simp) (b, q)).hasFDerivAt
  exact HasFDerivAt.comp (g := pushPlane f) q h1 (hasFDerivAt_prodMk_right (𝕜 := ℝ) b q)

/-- The derivative of the shadow of the horizontal push with respect to the point is an affine
function of the coefficients. -/
theorem fderiv_pushPlane_add_smul {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    (b β : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) (τ : ℝ)
    (q u : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (pushPlane f) (b + τ • β, q) (0, u) =
      fderiv ℝ (pushPlane f) (b, q) (0, u) +
        τ • (fderiv ℝ (pushPlane f) (β, q) (0, u) - shadowL u) := by
  have key : (fun q' => pushPlane f (b + τ • β, q')) =
      fun q' => pushPlane f (b, q') + τ • (pushPlane f (β, q') - shadowL q') := by
    funext q'
    simp only [pushPlane, pertField_add, pertField_smul]
    module
  have h1 := hasFDerivAt_pushPlane_right hf (b + τ • β) q
  rw [key] at h1
  have h2 := (hasFDerivAt_pushPlane_right hf b q).add
    (((hasFDerivAt_pushPlane_right hf β q).sub shadowL.hasFDerivAt).const_smul τ)
  have h3 := DFunLike.congr_fun (h1.unique h2) u
  simpa using h3

/-- The derivative at the point `γ` of the shadow of the horizontal push by the field
`x ↦ sepFun s₀ (x - γ) • c`. -/
theorem fderiv_pushPlane_sepFun_smul {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    {β : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)} {s₀ : ℕ}
    {γ : EuclideanSpace ℝ (Fin 3)} {c : EuclideanSpace ℝ (Fin 2)}
    (hβ : ∀ x, pertField 43 23 β x = sepFun s₀ (x - γ) • c) (u : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (pushPlane f) (β, γ) (0, u) - shadowL u =
      f (shadowL γ) ^ 3 • sepFun s₀ u • c := by
  have key : (fun q' => pushPlane f (β, q')) =
      fun q' => shadowL q' + f (shadowL q') ^ 3 • sepFunL s₀ (q' - γ) • c := by
    funext q'
    simp only [pushPlane, hβ, sepFunL_apply]
  have h1 := hasFDerivAt_pushPlane_right hf β γ
  rw [key] at h1
  have hc : HasFDerivAt (fun q' : EuclideanSpace ℝ (Fin 3) => f (shadowL q') ^ 3)
      (fderiv ℝ (fun q' : EuclideanSpace ℝ (Fin 3) => f (shadowL q') ^ 3) γ) γ :=
    (((hf.comp shadowL.contDiff).pow 3).differentiable (by simp) γ).hasFDerivAt
  have hF : HasFDerivAt (fun q' : EuclideanSpace ℝ (Fin 3) => sepFunL s₀ (q' - γ) • c)
      ((sepFunL s₀).smulRight c) γ := by
    have h5 : HasFDerivAt (sepFunL s₀) (sepFunL s₀) (γ - γ) := (sepFunL s₀).hasFDerivAt
    have h6 : HasFDerivAt (fun q' : EuclideanSpace ℝ (Fin 3) => q' - γ)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) γ := (hasFDerivAt_id γ).sub_const γ
    have h4 : HasFDerivAt (fun q' : EuclideanSpace ℝ (Fin 3) => sepFunL s₀ (q' - γ))
        ((sepFunL s₀).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) γ :=
      HasFDerivAt.comp (g := sepFunL s₀) γ h5 h6
    rw [ContinuousLinearMap.comp_id] at h4
    exact h4.smul_const c
  have h2 := shadowL.hasFDerivAt.add (hc.smul hF)
  have h3 := DFunLike.congr_fun (h1.unique h2) u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, sub_self, map_zero, zero_smul,
    smul_zero, add_zero, sepFunL_apply] at h3
  rw [h3, add_sub_cancel_left]

/-! ### The twist function of the pushed band in the chart -/

/-- The velocity of the shadow of the pushed band in the direction `d` of the plane of
parameters, at the parameter `z.2` of the core and for the coefficients `z.1`: the band is the
map `Γ : ℝ × ℝ → ℝ³` read in the fibre chart. -/
def pushVel (f : EuclideanSpace ℝ (Fin 2) → ℝ) (Γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (d : ℝ × ℝ) (z : (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  fderiv ℝ (pushPlane f) (z.1, Γ (z.2, 0)) (0, fderiv ℝ Γ (z.2, 0) d)

/-- The twist function of the pushed band read in the fibre chart, as a function of the
coefficients and of the parameter of the core: the determinant of the velocities of the shadow
along the core and across the band. -/
def pushTwist (f : EuclideanSpace ℝ (Fin 2) → ℝ) (Γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (z : (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) : ℝ :=
  planeDet (pushVel f Γ (1, 0) z) (pushVel f Γ (0, 1) z)

/-- The velocity of the shadow of the pushed band is a smooth function of the coefficients and
the parameter, where the band is smooth. -/
theorem contDiffAt_pushVel {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    {Γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {z : (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ}
    (hΓ : ContDiffAt ℝ ∞ Γ (z.2, 0)) (d : ℝ × ℝ) : ContDiffAt ℝ ∞ (pushVel f Γ d) z := by
  have h1 : ContDiffAt ℝ ∞
      (fun z : (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ => (z.2, (0 : ℝ))) z :=
    (contDiff_snd.prodMk contDiff_const).contDiffAt
  have h2 : ContDiffAt ℝ ∞
      (fun z : (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ => Γ (z.2, 0)) z :=
    ContDiffAt.comp (g := Γ) z hΓ h1
  have h3 : ContDiffAt ℝ ∞
      (fun z : (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ => (z.1, Γ (z.2, 0))) z :=
    contDiffAt_fst.prodMk h2
  have h4 : ContDiff ℝ ∞ (fderiv ℝ (pushPlane f)) :=
    (contDiff_pushPlane hf).fderiv_right (m := ∞) (by simp)
  have h5 : ContDiffAt ℝ ∞
      (fun z : (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
        fderiv ℝ (pushPlane f) (z.1, Γ (z.2, 0))) z :=
    ContDiffAt.comp (g := fderiv ℝ (pushPlane f)) z h4.contDiffAt h3
  have h6 : ContDiffAt ℝ ∞
      (fun z : (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
        fderiv ℝ Γ (z.2, 0)) z :=
    ContDiffAt.comp (g := fderiv ℝ Γ) z (hΓ.fderiv_right (m := ∞) (by simp)) h1
  have h7 : ContDiffAt ℝ ∞
      (fun z : (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
        ((0 : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)), fderiv ℝ Γ (z.2, 0) d)) z :=
    contDiffAt_const.prodMk (h6.clm_apply contDiffAt_const)
  exact h5.clm_apply h7

/-- The twist function of the pushed band is a smooth function of the coefficients and the
parameter, where the band is smooth. -/
theorem contDiffAt_pushTwist {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    {Γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {z : (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ}
    (hΓ : ContDiffAt ℝ ∞ Γ (z.2, 0)) : ContDiffAt ℝ ∞ (pushTwist f Γ) z := by
  have h1 := contDiffAt_pushVel hf hΓ (1, 0)
  have h2 := contDiffAt_pushVel hf hΓ (0, 1)
  have h3 : ContDiffAt ℝ ∞ (fun z => planeDetL (pushVel f Γ (1, 0) z) (pushVel f Γ (0, 1) z)) z :=
    (ContDiffAt.comp (g := planeDetL) z planeDetL.contDiff.contDiffAt h1).clm_apply h2
  have h4 : ContDiffAt ℝ ∞ (fun z => planeDet (pushVel f Γ (1, 0) z) (pushVel f Γ (0, 1) z)) z := by
    simpa only [planeDetL_apply] using h3
  exact h4

/-- The determinant of two vectors of the plane which move along lines is differentiable in the
parameter of the lines. -/
theorem hasDerivAt_planeDet_add_smul (V₁ N₁ V₂ N₂ : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun τ : ℝ => planeDet (V₁ + τ • N₁) (V₂ + τ • N₂))
      (planeDet N₁ V₂ + planeDet V₁ N₂) 0 := by
  have h : ∀ a n : ℝ, HasDerivAt (fun τ : ℝ => a + τ * n) n 0 := fun a n => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const n).const_add a
  have h1 : HasDerivAt (fun τ : ℝ => (V₁ 0 + τ * N₁ 0) * (V₂ 1 + τ * N₂ 1) -
      (V₁ 1 + τ * N₁ 1) * (V₂ 0 + τ * N₂ 0))
      (N₁ 0 * (V₂ 1 + 0 * N₂ 1) + (V₁ 0 + 0 * N₁ 0) * N₂ 1 -
        (N₁ 1 * (V₂ 0 + 0 * N₂ 0) + (V₁ 1 + 0 * N₁ 1) * N₂ 0)) 0 :=
    ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))
  have h2 : (fun τ : ℝ => planeDet (V₁ + τ • N₁) (V₂ + τ • N₂)) = fun τ : ℝ =>
      (V₁ 0 + τ * N₁ 0) * (V₂ 1 + τ * N₂ 1) - (V₁ 1 + τ * N₁ 1) * (V₂ 0 + τ * N₂ 0) := by
    funext τ
    simp [planeDet]
  have h3 : planeDet N₁ V₂ + planeDet V₁ N₂ = N₁ 0 * (V₂ 1 + 0 * N₂ 1) +
      (V₁ 0 + 0 * N₁ 0) * N₂ 1 - (N₁ 1 * (V₂ 0 + 0 * N₂ 0) + (V₁ 1 + 0 * N₁ 1) * N₂ 0) := by
    simp only [planeDet]
    ring
  rw [h2, h3]
  exact h1

/-- The derivative of the twist function of the pushed band in the direction `β` of the
coefficients. -/
theorem fderiv_pushTwist_inl {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    {Γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {b : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hΓ : ContDiffAt ℝ ∞ Γ (s, 0)) (β : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (pushTwist f Γ) (b, s) (β, 0) =
      planeDet (pushVel f Γ (1, 0) (β, s) - shadowL (fderiv ℝ Γ (s, 0) (1, 0)))
          (pushVel f Γ (0, 1) (b, s)) +
        planeDet (pushVel f Γ (1, 0) (b, s))
          (pushVel f Γ (0, 1) (β, s) - shadowL (fderiv ℝ Γ (s, 0) (0, 1))) := by
  have hG : HasFDerivAt (pushTwist f Γ) (fderiv ℝ (pushTwist f Γ) (b, s)) (b + (0 : ℝ) • β, s) := by
    rw [zero_smul, add_zero]
    exact ((contDiffAt_pushTwist (z := (b, s)) hf hΓ).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun τ : ℝ => (b + τ • β, s)) (β, (0 : ℝ)) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => b + τ • β) β 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const β).const_add b
    exact h1.prodMk (hasDerivAt_const (0 : ℝ) s)
  have h1 : HasDerivAt (pushTwist f Γ ∘ fun τ : ℝ => (b + τ • β, s))
      (fderiv ℝ (pushTwist f Γ) (b, s) (β, 0)) 0 := hG.comp_hasDerivAt (0 : ℝ) hline
  have h2 : (pushTwist f Γ ∘ fun τ : ℝ => (b + τ • β, s)) = fun τ : ℝ =>
      planeDet (pushVel f Γ (1, 0) (b, s) +
          τ • (pushVel f Γ (1, 0) (β, s) - shadowL (fderiv ℝ Γ (s, 0) (1, 0))))
        (pushVel f Γ (0, 1) (b, s) +
          τ • (pushVel f Γ (0, 1) (β, s) - shadowL (fderiv ℝ Γ (s, 0) (0, 1)))) := by
    funext τ
    simp only [Function.comp_apply, pushTwist, pushVel, fderiv_pushPlane_add_smul hf]
  rw [h2] at h1
  exact h1.unique (hasDerivAt_planeDet_add_smul _ _ _ _)

/-- **The twist function of the pushed band is a submersion in the coefficients.**  At a
parameter of the core at which the band read in the chart is an immersion, the push is switched
on and the two velocities of the shadow of the pushed band are not both zero, the derivative of
the twist function in the directions of the coefficients is onto. -/
theorem surjective_fderiv_pushTwist_inl {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ ∞ f) {Γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {b : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hΓ : ContDiffAt ℝ ∞ Γ (s, 0)) (hinj : Injective (fderiv ℝ Γ (s, 0)))
    (hfs : f (shadowL (Γ (s, 0))) ≠ 0)
    (hV : pushVel f Γ (1, 0) (b, s) ≠ 0 ∨ pushVel f Γ (0, 1) (b, s) ≠ 0) :
    Surjective (fderiv ℝ (pushTwist f Γ) (b, s) ∘L
      ContinuousLinearMap.inl ℝ (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) ℝ) := by
  suffices hex : ∃ β : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (pushTwist f Γ) (b, s) (β, 0) ≠ 0 by
    obtain ⟨β, hβ⟩ := hex
    intro y
    refine ⟨(y / fderiv ℝ (pushTwist f Γ) (b, s) (β, 0)) • β, ?_⟩
    rw [map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul,
      div_mul_cancel₀ _ hβ]
  by_contra hex
  have hall : ∀ β : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (pushTwist f Γ) (b, s) (β, 0) = 0 := fun β => by_contra fun h => hex ⟨β, h⟩
  set V₁ := pushVel f Γ (1, 0) (b, s) with hV₁
  set V₂ := pushVel f Γ (0, 1) (b, s) with hV₂
  set v := fderiv ℝ Γ (s, 0) (1, 0) with hv
  set w := fderiv ℝ Γ (s, 0) (0, 1) with hw
  -- the derivative in the direction of the field `x ↦ sepFun s₀ (x - Γ (s, 0)) • c`
  have hkey : ∀ s₀ < 3, ∀ c : EuclideanSpace ℝ (Fin 2),
      sepFun s₀ v * planeDet c V₂ + sepFun s₀ w * planeDet V₁ c = 0 := by
    intro s₀ hs₀ c
    obtain ⟨β, hβ⟩ := exists_pertField_eq_sepFun_smul (s₀ := s₀) (by omega) (Γ (s, 0)) c
    have h1 := fderiv_pushTwist_inl hf (b := b) hΓ β
    rw [hall β] at h1
    have h2 : pushVel f Γ (1, 0) (β, s) - shadowL v =
        f (shadowL (Γ (s, 0))) ^ 3 • sepFun s₀ v • c := fderiv_pushPlane_sepFun_smul hf hβ v
    have h3 : pushVel f Γ (0, 1) (β, s) - shadowL w =
        f (shadowL (Γ (s, 0))) ^ 3 • sepFun s₀ w • c := fderiv_pushPlane_sepFun_smul hf hβ w
    rw [h2, h3] at h1
    have h4 : planeDet (f (shadowL (Γ (s, 0))) ^ 3 • sepFun s₀ v • c) V₂ +
        planeDet V₁ (f (shadowL (Γ (s, 0))) ^ 3 • sepFun s₀ w • c) =
        f (shadowL (Γ (s, 0))) ^ 3 *
          (sepFun s₀ v * planeDet c V₂ + sepFun s₀ w * planeDet V₁ c) := by
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h4] at h1
    rcases mul_eq_zero.1 h1.symm with h5 | h5
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h5) hfs
    · exact h5
  -- hence the two velocities of the shadow vanish
  have hcoord : ∀ k : Fin 2, V₂ k = 0 ∧ V₁ k = 0 := by
    intro k
    have h1 : V₂ k • v - V₁ k • w = 0 := by
      refine eq_zero_of_forall_sepFun_eq_zero fun s₀ hs₀ => ?_
      have h2 : sepFun s₀ (V₂ k • v - V₁ k • w) = V₂ k * sepFun s₀ v - V₁ k * sepFun s₀ w := by
        rw [← sepFunL_apply, map_sub, map_smul, map_smul, sepFunL_apply, sepFunL_apply,
          smul_eq_mul, smul_eq_mul]
      rw [h2]
      fin_cases k
      · have h3 := hkey s₀ hs₀ (EuclideanSpace.single 1 (-1))
        simp only [planeDet] at h3
        simp at h3
        simp
        linarith
      · have h3 := hkey s₀ hs₀ (EuclideanSpace.single 0 1)
        simp only [planeDet] at h3
        simp at h3
        simp
        linarith
    have h2 : fderiv ℝ Γ (s, 0) (V₂ k, -V₁ k) = 0 := by
      have h3 : ((V₂ k, -V₁ k) : ℝ × ℝ) =
          V₂ k • ((1 : ℝ), (0 : ℝ)) + (-V₁ k) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [h3, map_add, map_smul, map_smul, ← hv, ← hw, neg_smul, ← sub_eq_add_neg]
      exact h1
    have h3 : ((V₂ k, -V₁ k) : ℝ × ℝ) = 0 := hinj (h2.trans (map_zero _).symm)
    have h4 := congrArg Prod.fst h3
    have h5 := congrArg Prod.snd h3
    simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h4 h5
    exact ⟨h4, h5⟩
  have hV₁0 : V₁ = 0 := by
    ext k
    simpa using (hcoord k).2
  have hV₂0 : V₂ = 0 := by
    ext k
    simpa using (hcoord k).1
  rcases hV with h | h
  · exact h hV₁0
  · exact h hV₂0

/-- The set of the pairs of coefficients and parameters of the core at which the parameter lies
in `U`, the push is switched on and the two velocities of the shadow of the pushed band are not
both zero. -/
def pushDomain (f : EuclideanSpace ℝ (Fin 2) → ℝ) (Γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (U : Set ℝ) : Set ((Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) :=
  {z | z.2 ∈ U ∧ f (shadowL (Γ (z.2, 0))) ≠ 0 ∧
    (pushVel f Γ (1, 0) z ≠ 0 ∨ pushVel f Γ (0, 1) z ≠ 0)}

/-- The domain of the twist function of the pushed band is open. -/
theorem isOpen_pushDomain {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    {Γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {U : Set ℝ} (hU : IsOpen U)
    (hΓ : ∀ s ∈ U, ContDiffAt ℝ ∞ Γ (s, 0)) : IsOpen (pushDomain f Γ U) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hzU, hfz, hV⟩
  have h1 : ∀ᶠ z' : (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ in 𝓝 z, z'.2 ∈ U :=
    continuous_snd.continuousAt.preimage_mem_nhds (hU.mem_nhds hzU)
  have h2 : ∀ᶠ z' : (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ in 𝓝 z,
      f (shadowL (Γ (z'.2, 0))) ≠ 0 := by
    have hc : ContinuousAt
        (fun z' : (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
          f (shadowL (Γ (z'.2, 0)))) z := by
      have hc1 : ContinuousAt
          (fun z' : (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ => (z'.2, (0 : ℝ))) z :=
        (continuous_snd.prodMk continuous_const).continuousAt
      have hc2 : ContinuousAt
          (fun z' : (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ => Γ (z'.2, 0)) z :=
        ContinuousAt.comp (g := Γ) (hΓ z.2 hzU).continuousAt hc1
      exact (hf.continuous.comp shadowL.continuous).continuousAt.comp hc2
    exact hc.eventually_ne hfz
  have h3 : ∀ᶠ z' : (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ in 𝓝 z,
      pushVel f Γ (1, 0) z' ≠ 0 ∨ pushVel f Γ (0, 1) z' ≠ 0 := by
    rcases hV with h | h
    · filter_upwards [(contDiffAt_pushVel hf (hΓ z.2 hzU) (1, 0)).continuousAt.eventually_ne h]
        with z' hz' using Or.inl hz'
    · filter_upwards [(contDiffAt_pushVel hf (hΓ z.2 hzU) (0, 1)).continuousAt.eventually_ne h]
        with z' hz' using Or.inr hz'
  filter_upwards [h1, h2, h3] with z' a1 a2 a3 using ⟨a1, a2, a3⟩

/-- **Almost every push makes the zeros of the twist function simple, in the chart.**  Let the
band `Γ : ℝ × ℝ → ℝ³`, read in the fibre chart, be smooth and an immersion at the parameters of
the core in the open set `U`.  For almost every coefficient vector `b`, at every parameter of `U`
at which the push is switched on and the two velocities of the shadow of the pushed band are not
both zero, a zero of the twist function of the pushed band is simple. -/
theorem ae_deriv_pushTwist_ne_zero {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    {Γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {U : Set ℝ} (hU : IsOpen U)
    (hΓ : ∀ s ∈ U, ContDiffAt ℝ ∞ Γ (s, 0)) (hinj : ∀ s ∈ U, Injective (fderiv ℝ Γ (s, 0)))
    (ν : Measure (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2))) [ν.IsAddHaarMeasure] :
    ∀ᵐ b ∂ν, ∀ s ∈ U, f (shadowL (Γ (s, 0))) ≠ 0 →
      (pushVel f Γ (1, 0) (b, s) ≠ 0 ∨ pushVel f Γ (0, 1) (b, s) ≠ 0) →
      pushTwist f Γ (b, s) = 0 → deriv (fun s' => pushTwist f Γ (b, s')) s ≠ 0 := by
  have hΩ := isOpen_pushDomain hf hU hΓ
  have hG : ContDiffOn ℝ 1 (pushTwist f Γ) (pushDomain f Γ U) := fun z hz =>
    ((contDiffAt_pushTwist hf (hΓ z.2 hz.1)).of_le (by simp)).contDiffWithinAt
  have h := ParamTransversality.ae_injective_fderiv_inr ν hΩ hG rfl fun z hz _ =>
    surjective_fderiv_pushTwist_inl (b := z.1) (s := z.2) hf (hΓ z.2 hz.1) (hinj z.2 hz.1)
      hz.2.1 hz.2.2
  filter_upwards [h] with b hb s hsU hfs hV h0 hd
  have hinj' := hb s ⟨hsU, hfs, hV⟩ h0
  have h1 : HasFDerivAt (pushTwist f Γ) (fderiv ℝ (pushTwist f Γ) (b, s)) (b, s) :=
    ((contDiffAt_pushTwist (z := (b, s)) hf (hΓ s hsU)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun s' : ℝ => (b, s')) ((0 : Fin 43 → Fin (23 + 1) →
      EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) s := (hasDerivAt_const s b).prodMk (hasDerivAt_id s)
  have h3 : HasDerivAt (pushTwist f Γ ∘ fun s' : ℝ => (b, s'))
      (fderiv ℝ (pushTwist f Γ) (b, s) (0, 1)) s := h1.comp_hasDerivAt s h2
  have h4 : fderiv ℝ (pushTwist f Γ) (b, s) (0, 1) = 0 := h3.deriv.symm.trans hd
  have h5 : (1 : ℝ) = 0 := hinj' (by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, h4, map_zero])
  exact one_ne_zero h5

/-! ### The pushed band germ in the chart -/

/-- A linear map of the plane of parameters into space whose values at the two basis vectors have
zero shadow is not injective. -/
theorem not_injective_of_shadowL_eq_zero {D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (h1 : shadowL (D (1, 0)) = 0) (h2 : shadowL (D (0, 1)) = 0) : ¬ Injective D := by
  intro hinj
  have a0 : D (1, 0) 0 = 0 := by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h1
  have a1 : D (1, 0) 1 = 0 := by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h1
  have b0 : D (0, 1) 0 = 0 := by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h2
  have b1 : D (0, 1) 1 = 0 := by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h2
  have h3 : D (D (0, 1) 2, -D (1, 0) 2) = 0 := by
    have h4 : ((D (0, 1) 2, -D (1, 0) 2) : ℝ × ℝ) =
        D (0, 1) 2 • ((1 : ℝ), (0 : ℝ)) + (-D (1, 0) 2) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [h4, map_add, map_smul, map_smul]
    ext k
    fin_cases k
    · simp [a0, b0]
    · simp [a1, b1]
    · simp
      ring
  have h5 : ((D (0, 1) 2, -D (1, 0) 2) : ℝ × ℝ) = 0 := hinj (h3.trans (map_zero D).symm)
  have a2 : D (1, 0) 2 = 0 := by simpa using congrArg Prod.snd h5
  have h6 : D (1, 0) = 0 := by
    ext k
    fin_cases k
    · simpa using a0
    · simpa using a1
    · simpa using a2
  have h7 : (((1 : ℝ), (0 : ℝ)) : ℝ × ℝ) = 0 := hinj (h6.trans (map_zero D).symm)
  exact one_ne_zero (congrArg Prod.fst h7)

/-- The velocity of the shadow of the horizontal push along a curve of the band read in the
chart. -/
theorem hasDerivAt_pushPlane_comp {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    {Γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {c : ℝ → ℝ × ℝ} {d : ℝ × ℝ} {t₀ : ℝ}
    (hc : HasDerivAt c d t₀) (hΓ : DifferentiableAt ℝ Γ (c t₀))
    (b : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t => pushPlane f (b, Γ (c t)))
      (fderiv ℝ (pushPlane f) (b, Γ (c t₀)) (0, fderiv ℝ Γ (c t₀) d)) t₀ := by
  have h1 : HasDerivAt (fun t => Γ (c t)) (fderiv ℝ Γ (c t₀) d) t₀ :=
    hΓ.hasFDerivAt.comp_hasDerivAt t₀ hc
  have h2 : HasDerivAt (fun t => (b, Γ (c t)))
      ((0 : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)), fderiv ℝ Γ (c t₀) d) t₀ :=
    (hasDerivAt_const t₀ b).prodMk h1
  have h3 : HasFDerivAt (pushPlane f) (fderiv ℝ (pushPlane f) (b, Γ (c t₀))) (b, Γ (c t₀)) :=
    ((contDiff_pushPlane hf).differentiable (by simp) _).hasFDerivAt
  have h4 : HasDerivAt (pushPlane f ∘ fun t => (b, Γ (c t)))
      (fderiv ℝ (pushPlane f) (b, Γ (c t₀)) (0, fderiv ℝ Γ (c t₀) d)) t₀ :=
    h3.comp_hasDerivAt t₀ h2
  simpa only [Function.comp_def] using h4

variable {n : ℕ} {g : Fin n → ℝ × ℝ → M}

/-- Near a parameter whose point lies in the image of the fibre chart and at whose height the
damping function `μ` is `1` nearby, the shadow of the pushed point of a smooth map `G` of the
plane of parameters is the function `pushPlane` of the map read in the chart. -/
theorem IsFibreChart.eventually_chart_proj_pushMap (hψ : IsFibreChart o p e ψ)
    {G : ℝ × ℝ → M} (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {μ : ℝ → ℝ} (b : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) {y₀ : ℝ × ℝ}
    (hy₀ : G y₀ ∈ range ψ) (hμ : ∀ᶠ z in 𝓝 (fibreInv ψ (G y₀) 2), μ z = 1) :
    ∀ᶠ y in 𝓝 y₀, G y ∈ range ψ ∧
      e (p (pushMap ψ f μ b (G y))) = pushPlane f (b, fibreInv ψ (G y)) := by
  have h1 : ∀ᶠ y in 𝓝 y₀, G y ∈ range ψ :=
    hG.continuous.continuousAt.preimage_mem_nhds (hψ.isOpen_range.mem_nhds hy₀)
  have h2 : ContinuousAt (fun y => heightL (fibreInv ψ (G y))) y₀ :=
    heightL.continuous.continuousAt.comp (hψ.contDiffAt_fibreInv_comp hG hy₀).continuousAt
  have h3 : ∀ᶠ y in 𝓝 y₀, μ (heightL (fibreInv ψ (G y))) = 1 := by
    have h4 : ∀ᶠ z in 𝓝 (heightL (fibreInv ψ (G y₀))), μ z = 1 := by
      rw [heightL_apply]
      exact hμ
    exact h2.eventually h4
  filter_upwards [h1, h3] with y hy hμy
  rw [heightL_apply] at hμy
  exact ⟨hy, hψ.chart_proj_pushMap f b hy hμy⟩

/-- **The velocities of the shadow of the pushed band.**  Near a parameter of the core whose
point lies in the image of the fibre chart and at whose height the damping function `μ` is `1`
nearby, the velocities of the shadow of the pushed band along the core and across the band are
the velocities `pushVel` computed in the chart. -/
theorem IsFibreChart.eventually_deriv_pushMap (hψ : IsFibreChart o p e ψ)
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ ∞ f) {μ : ℝ → ℝ} {b : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)}
    {Φ : M → M} (hΦ : ∀ x, Φ x = pushMap ψ f μ b x) (i : Fin n) {s : ℝ}
    (hs : g i (s, 0) ∈ range ψ) (hμ : ∀ᶠ z in 𝓝 (fibreInv ψ (g i (s, 0)) 2), μ z = 1) :
    ∀ᶠ s' in 𝓝 s, g i (s', 0) ∈ range ψ ∧
      deriv (fun σ => e (p (Φ (g i (σ, 0))))) s' =
        pushVel f (fun y => fibreInv ψ (g i y)) (1, 0) (b, s') ∧
      deriv (fun t => e (p (Φ (g i (s', t))))) 0 =
        pushVel f (fun y => fibreInv ψ (g i y)) (0, 1) (b, s') := by
  have hA := (hψ.eventually_chart_proj_pushMap (hg i) f b hs hμ).eventually_nhds
  have hc : ContinuousAt (fun s' : ℝ => (s', (0 : ℝ))) s := by fun_prop
  filter_upwards [hc.eventually hA] with s' hs'
  have hr : g i (s', 0) ∈ range ψ := hs'.self_of_nhds.1
  have hΓ : DifferentiableAt ℝ (fun y => fibreInv ψ (g i y)) (s', 0) :=
    (hψ.contDiffAt_fibreInv_comp (hg i) hr).differentiableAt (by simp)
  refine ⟨hr, ?_, ?_⟩
  · have hc1 : HasDerivAt (fun σ : ℝ => (σ, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s' :=
      (hasDerivAt_id s').prodMk (hasDerivAt_const s' (0 : ℝ))
    have h1 : (fun σ => e (p (Φ (g i (σ, 0))))) =ᶠ[𝓝 s']
        fun σ => pushPlane f (b, fibreInv ψ (g i (σ, 0))) := by
      filter_upwards [hc1.continuousAt.eventually hs'] with σ hσ
      rw [hΦ]
      exact hσ.2
    rw [h1.deriv_eq]
    exact (hasDerivAt_pushPlane_comp hf hc1 hΓ b).deriv
  · have hc2 : HasDerivAt (fun t : ℝ => (s', t)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) s').prodMk (hasDerivAt_id (0 : ℝ))
    have h1 : (fun t => e (p (Φ (g i (s', t))))) =ᶠ[𝓝 0]
        fun t => pushPlane f (b, fibreInv ψ (g i (s', t))) := by
      filter_upwards [hc2.continuousAt.eventually hs'] with t ht
      rw [hΦ]
      exact ht.2
    rw [h1.deriv_eq]
    exact (hasDerivAt_pushPlane_comp hf hc2 hΓ b).deriv

/-- The velocities of the shadow of the pushed band are not both zero, if the push is a
diffeomorphism of `M`: the pushed band is a band germ. -/
theorem IsFibreChart.pushVel_ne_zero_or (hψ : IsFibreChart o p e ψ)
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ ∞ f) {μ : ℝ → ℝ} {b : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)}
    (Φ : M ≃ₘ⟮I, I⟯ M) (hΦ : ∀ x, Φ x = pushMap ψ f μ b x) (i : Fin n) {s : ℝ}
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0)))
    (hs : g i (s, 0) ∈ range ψ) (hμ : ∀ᶠ z in 𝓝 (fibreInv ψ (g i (s, 0)) 2), μ z = 1) :
    pushVel f (fun y => fibreInv ψ (g i y)) (1, 0) (b, s) ≠ 0 ∨
      pushVel f (fun y => fibreInv ψ (g i y)) (0, 1) (b, s) ≠ 0 := by
  by_contra hV
  obtain ⟨hV₁, hV₂⟩ := not_or.1 hV
  rw [not_not] at hV₁ hV₂
  have hΦg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun y => Φ (g i y)) := Φ.contMDiff.comp (hg i)
  have hΦr : Φ (g i (s, 0)) ∈ range ψ := by
    rw [hΦ, pushMap, if_pos hs]
    exact mem_range_self _
  have hinjΦ : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun y => Φ (g i y)) (s, 0)) := by
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (Φ ∘ g i) (s, 0) =
        (mfderiv I I Φ (g i (s, 0))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0)) :=
      mfderiv_comp (s, 0) (Φ.mdifferentiable (by simp) _) ((hg i).mdifferentiableAt (by simp))
    have h2 : Injective (mfderiv I I Φ (g i (s, 0))) := by
      have h3 := (Φ.mfderivToContinuousLinearEquiv (by simp) (g i (s, 0))).injective
      intro a a' haa
      exact h3 haa
    have h4 : (fun y => Φ (g i y)) = Φ ∘ g i := rfl
    rw [h4, h1]
    exact h2.comp hinj
  have hD := hψ.injective_fderiv_fibreInv_comp hΦg hΦr hinjΦ
  have hc1 : HasDerivAt (fun σ : ℝ => (σ, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
  have hc2 : HasDerivAt (fun t : ℝ => (s, t)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))
  have e1 := (hψ.deriv_comp_curve hΦg hc1 hΦr).1
  have e2 := (hψ.deriv_comp_curve hΦg hc2 hΦr).1
  have hs0 := (hψ.eventually_deriv_pushMap hg hf hΦ i hs hμ).self_of_nhds
  refine not_injective_of_shadowL_eq_zero ?_ ?_ hD
  · rw [← e1, hs0.2.1]
    exact hV₁
  · rw [← e2, hs0.2.2]
    exact hV₂

set_option linter.unusedVariables false in
/-- **Almost every horizontal push makes the vertical points simple where it is
switched on.**  Let `μ` be `1` near the heights of the points of the cores of the band germ `g`
over the closed unit disc of the base chart.  For almost every coefficient vector `b`, if the
horizontal push with coefficients `b` is a diffeomorphism `Φ` of `M`, then the vertical points
of `Φ ∘ g` at the parameters whose core point lies over the set where `f` does not vanish are
simple zeros of the twist function, read in the base chart `e`. -/
theorem IsFibreChart.ae_twistDet_pushMap [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf1 : ∀ x, f x ≠ 0 → x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) {μ : ℝ → ℝ}
    (hμ : ContDiff ℝ ∞ μ)
    (hμ1 : ∀ i s, p (g i (s, 0)) ∈ e.symm '' Metric.closedBall 0 1 →
      ∀ᶠ z in 𝓝 (fibreInv ψ (g i (s, 0)) 2), μ z = 1)
    (ν : Measure (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2))) [ν.IsAddHaarMeasure] :
    ∀ᵐ b ∂ν, ∀ Φ : M ≃ₘ⟮I, I⟯ M, (∀ x, Φ x = pushMap ψ f μ b x) →
      ∀ i s, p (g i (s, 0)) ∈ e.symm '' {x | f x ≠ 0} →
        twistDet p e (fun i q => Φ (g i q)) i s = 0 →
        deriv (twistDet p e (fun i q => Φ (g i q)) i) s ≠ 0 := by
  have hcm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i) := hg.1
  have hae : ∀ i : Fin n, ∀ᵐ b ∂ν, ∀ s ∈ {s : ℝ | g i (s, 0) ∈ range ψ},
      f (shadowL (fibreInv ψ (g i (s, 0)))) ≠ 0 →
      (pushVel f (fun y => fibreInv ψ (g i y)) (1, 0) (b, s) ≠ 0 ∨
        pushVel f (fun y => fibreInv ψ (g i y)) (0, 1) (b, s) ≠ 0) →
      pushTwist f (fun y => fibreInv ψ (g i y)) (b, s) = 0 →
      deriv (fun s' => pushTwist f (fun y => fibreInv ψ (g i y)) (b, s')) s ≠ 0 := by
    intro i
    have hU : IsOpen {s : ℝ | g i (s, 0) ∈ range ψ} :=
      hψ.isOpen_range.preimage
        ((hcm i).continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, (0 : ℝ))))
    exact ae_deriv_pushTwist_ne_zero hf hU
      (fun s hs => hψ.contDiffAt_fibreInv_comp (hcm i) hs)
      (fun s hs => hψ.injective_fderiv_fibreInv_comp (hcm i) hs (hg.2.2.1 i s)) ν
  filter_upwards [ae_all_iff.2 hae] with b hb Φ hΦ i s hs h0
  obtain ⟨hsrc, hfe⟩ := hψ.mem_symm_image_iff.1 hs
  have hr : g i (s, 0) ∈ range ψ := hψ.mem_range _ (hg.2.2.2.2 i s) hsrc
  have hfs : f (shadowL (fibreInv ψ (g i (s, 0)))) ≠ 0 := by
    rw [← hψ.chart_proj_fibreInv hr]
    exact hfe
  have hμs : ∀ᶠ z in 𝓝 (fibreInv ψ (g i (s, 0)) 2), μ z = 1 :=
    hμ1 i s (hψ.mem_symm_image_iff.2 ⟨hsrc, Metric.ball_subset_closedBall (hf1 _ hfe)⟩)
  have hev := hψ.eventually_deriv_pushMap hcm hf hΦ i hr hμs
  have hev' : twistDet p e (fun i q => Φ (g i q)) i =ᶠ[𝓝 s]
      fun s' => pushTwist f (fun y => fibreInv ψ (g i y)) (b, s') := by
    filter_upwards [hev] with s' hs'
    simp only [twistDet, pushTwist]
    rw [hs'.2.1, hs'.2.2]
  have hV := hψ.pushVel_ne_zero_or hcm hf Φ hΦ i (hg.2.2.1 i s) hr hμs
  have hG0 : pushTwist f (fun y => fibreInv ψ (g i y)) (b, s) = 0 :=
    hev'.self_of_nhds.symm.trans h0
  rw [hev'.deriv_eq]
  exact hb i s hr hfs hV hG0

end Skein.Fibred
