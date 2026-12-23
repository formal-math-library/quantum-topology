/-
A horizontal push keeps the regularity of a band germ where it is switched off; the regularity
of a band germ over a set is checked in one fibre chart at each point.
-/
import Canon.Lemmas.Skein.Fibred.Push
import Canon.Lemmas.Skein.Fibred.HalfTwist
import Canon.Lemmas.Skein.Fibred.ChartChange

/-!
# Regularity of band germs under a horizontal push which is switched off

Let `p : M → F` be a fibred map and `g` a band germ in `M`.  The band germ is regular over a
subset `W` of `F` (`Skein.Fibred.IsRegularGermOver`) if the shadows of its cores are regular over
`W` and the zeros of its twist function over `W` are simple, in every fibre chart.

The first part of this file shows that the condition on the twist function needs only one fibre
chart at each point: under a change of fibre chart the twist function is multiplied by a
differentiable function without zeros.

The second part concerns the horizontal push `Skein.Fibred.pushMap` in a fibre chart `ψ` over
the base chart `e`, damped by the cube of a function `f` of the shadow.  Over the set where `f`
vanishes the push is the identity to the second order: read in the chart `ψ`, a map of the plane
of parameters and its image under the push differ by the cube of a function times a smooth map.
Hence, at the parameters whose core point lies over this set, the pushed band germ has the same
core point, the same velocity of the shadow of the core, the same value and the same derivative
of the twist function; and the core points of the pushed band germ over this set are exactly
those which the push does not move.

## Main results

* `Skein.Fibred.IsFibreChart.deriv_twistDet_ne_zero_of_imp`: simple zeros of the twist function
  do not depend on the fibre chart.
* `Skein.Fibred.isRegularGermOver_of_exists_isFibreChart`: regularity of a band germ over a set
  in one fibre chart at each point.
* `Skein.Fibred.fderiv_apply_eq_and_hasFDerivAt_of_eventuallyEq_add_pow_smul`: contact of the
  second order of `Γ` and `Γ + φ ^ 3 • Y` at a zero of `φ`.
* `Skein.Fibred.IsFibreChart.twistDet_pushMap_eq`: the velocity of the shadow and the twist
  function with its derivative at a parameter where the push is switched off.
* `Skein.Fibred.IsRegularGermOver.pushMap_diff`: the pushed band germ is regular over the part of
  a set over which the push is switched off.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram Reidemeister Reidemeister.Smooth

/-! ### Simple zeros of the twist function do not depend on the fibre chart -/

section OneChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {g : Fin n → ℝ × ℝ → M}

/-- If at a parameter the twist function of a band in a fibre chart does not vanish or has a
simple zero, then in a second fibre chart a zero of the twist function at this parameter is
simple. -/
theorem IsFibreChart.deriv_twistDet_ne_zero_of_imp (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) (i : Fin n)
    {s₀ : ℝ} (hs : g i (s₀, 0) ∈ range ψ) (hs' : g i (s₀, 0) ∈ range ψ')
    (himp : twistDet p e g i s₀ = 0 → deriv (twistDet p e g i) s₀ ≠ 0)
    (h0 : twistDet p e' g i s₀ = 0) : deriv (twistDet p e' g i) s₀ ≠ 0 := by
  obtain ⟨a, lam, ha, hpos, hev, -⟩ := h.exists_twist_transition h' hg i hs hs'
  have hev' : twistDet p e' g i =ᶠ[𝓝 s₀] fun s => a s * twistDet p e g i s := hev
  have ha0 : a s₀ ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have h0e : twistDet p e g i s₀ = 0 := by
    have h1 : twistDet p e' g i s₀ = a s₀ * twistDet p e g i s₀ := hev'.self_of_nhds
    rw [h0] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left ha0
  have hd : deriv (twistDet p e' g i) s₀ = a s₀ * deriv (twistDet p e g i) s₀ := by
    rw [hev'.deriv_eq]
    have hT := h.differentiableAt_twistDet hg i hs
    have hmul : HasDerivAt (fun s => a s * twistDet p e g i s)
        (deriv a s₀ * twistDet p e g i s₀ + a s₀ * deriv (twistDet p e g i) s₀) s₀ :=
      ha.hasDerivAt.mul hT.hasDerivAt
    rw [hmul.deriv, h0e, mul_zero, zero_add]
  rw [hd]
  exact mul_ne_zero ha0 (himp h0e)

/-- **Regularity of a band germ over a set can be checked in one fibre chart at each
point.** -/
theorem isRegularGermOver_of_exists_isFibreChart {o : Manifold.Orientation I M} {p : M → F}
    (_hp : IsFibred o p) {n : ℕ} {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g) {W : Set F}
    (hreg : IsRegularOver o p (fun i s => g i (s, 0)) W)
    (htw : ∀ i s, p (g i (s, 0)) ∈ W → ∃ e ψ, IsFibreChart o p e ψ ∧ p (g i (s, 0)) ∈ e.source ∧
      (twistDet p e g i s = 0 → deriv (twistDet p e g i) s ≠ 0)) :
    IsRegularGermOver o p g W := by
  refine ⟨hreg, fun e' ψ' h' i s hW hsrc' h0 => ?_⟩
  obtain ⟨e, ψ, h, hsrc, himp⟩ := htw i s hW
  have hint := hg.2.2.2.2 i s
  exact h.deriv_twistDet_ne_zero_of_imp h' hg.1 i (h.mem_range _ hint hsrc)
    (h'.mem_range _ hint hsrc') himp h0

end OneChart

/-! ### Contact of the second order -/

section Contact

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The derivative in a fixed direction of the product of a function and a map which both vanish
at a point, the function with its derivative, has derivative zero at this point. -/
theorem hasFDerivAt_fderiv_smul_apply_of_eq_zero {c : X → ℝ} {Z : X → V} {x₀ : X}
    (hc : ContDiffAt ℝ 2 c x₀) (hZ : ContDiffAt ℝ 2 Z x₀) (hc0 : c x₀ = 0)
    (hc1 : fderiv ℝ c x₀ = 0) (hZ0 : Z x₀ = 0) (w : X) :
    HasFDerivAt (fun x => fderiv ℝ (fun x : X => c x • Z x) x w) (0 : X →L[ℝ] V) x₀ := by
  have hcd : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ c x :=
    (hc.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  have hZd : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ Z x :=
    (hZ.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  have heq : (fun x => fderiv ℝ (fun x : X => c x • Z x) x w) =ᶠ[𝓝 x₀]
      fun x => c x • fderiv ℝ Z x w + fderiv ℝ c x w • Z x := by
    filter_upwards [hcd, hZd] with x h1 h2
    rw [fderiv_fun_smul h1 h2]
    simp
  have hc' : HasFDerivAt c (0 : X →L[ℝ] ℝ) x₀ := by
    rw [← hc1]
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  have hZ' : HasFDerivAt Z (fderiv ℝ Z x₀) x₀ := (hZ.differentiableAt (by simp)).hasFDerivAt
  have hdc : DifferentiableAt ℝ (fun x => fderiv ℝ c x w) x₀ :=
    ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const w)
  have hdZ : DifferentiableAt ℝ (fun x => fderiv ℝ Z x w) x₀ :=
    ((hZ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const w)
  have h1 := hc'.smul hdZ.hasFDerivAt
  have h2 := hdc.hasFDerivAt.smul hZ'
  have h3 := h1.add h2
  refine (h3.congr_of_eventuallyEq heq).congr_fderiv ?_
  simp [hc0, hc1, hZ0]

/-- **Contact of the second order.**  If near the point `x₀` the map `Γ'` is the map `Γ` plus
the cube of a function `φ` vanishing at `x₀` times a map `Y`, then the derivatives of `Γ'` and of
`Γ` in a fixed direction have the same value and the same derivative at `x₀`. -/
theorem fderiv_apply_eq_and_hasFDerivAt_of_eventuallyEq_add_pow_smul {Γ Γ' : X → V} {φ : X → ℝ}
    {Y : X → V} {x₀ : X} (hΓ : ContDiffAt ℝ 2 Γ x₀) (hφ : ContDiffAt ℝ 2 φ x₀)
    (hY : ContDiffAt ℝ 2 Y x₀) (hφ0 : φ x₀ = 0)
    (hev : Γ' =ᶠ[𝓝 x₀] fun x => Γ x + φ x ^ 3 • Y x) (w : X) :
    fderiv ℝ Γ' x₀ w = fderiv ℝ Γ x₀ w ∧
      HasFDerivAt (fun x => fderiv ℝ Γ' x w) (fderiv ℝ (fun x => fderiv ℝ Γ x w) x₀) x₀ := by
  set c : X → ℝ := fun x => φ x ^ 2 with hcdef
  set Z : X → V := fun x => φ x • Y x with hZdef
  have hc : ContDiffAt ℝ 2 c x₀ := hφ.pow 2
  have hZ : ContDiffAt ℝ 2 Z x₀ := hφ.smul hY
  have hc0 : c x₀ = 0 := by simp [hcdef, hφ0]
  have hZ0 : Z x₀ = 0 := by simp [hZdef, hφ0]
  have hc1 : fderiv ℝ c x₀ = 0 := by
    have h1 : HasFDerivAt c ((2 • φ x₀ ^ (2 - 1)) • fderiv ℝ φ x₀) x₀ :=
      (hφ.differentiableAt (by simp)).hasFDerivAt.pow 2
    rw [h1.fderiv, hφ0]
    simp
  have hΓd : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ Γ x :=
    (hΓ.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  have hcZd : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ (fun x => c x • Z x) x :=
    ((hc.smul hZ).eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  have hev' : Γ' =ᶠ[𝓝 x₀] fun x => Γ x + c x • Z x := by
    filter_upwards [hev] with x hx
    have h3 : φ x ^ 3 = φ x ^ 2 * φ x := by ring
    rw [hx, h3, mul_smul]
  have hfd : (fun x => fderiv ℝ Γ' x w) =ᶠ[𝓝 x₀]
      fun x => fderiv ℝ Γ x w + fderiv ℝ (fun x : X => c x • Z x) x w := by
    filter_upwards [hev'.eventuallyEq_nhds, hΓd, hcZd] with x hx h1 h2
    rw [hx.fderiv_eq, fderiv_fun_add h1 h2]
    rfl
  have h0 := hasFDerivAt_fderiv_smul_apply_of_eq_zero hc hZ hc0 hc1 hZ0 w
  have hdΓ : DifferentiableAt ℝ (fun x => fderiv ℝ Γ x w) x₀ :=
    ((hΓ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const w)
  constructor
  · have h1 : fderiv ℝ Γ' x₀ w =
        fderiv ℝ Γ x₀ w + fderiv ℝ (fun x : X => c x • Z x) x₀ w := hfd.self_of_nhds
    have h2 : fderiv ℝ (fun x : X => c x • Z x) x₀ = 0 := by
      rw [fderiv_fun_smul (hc.differentiableAt (by simp)) (hZ.differentiableAt (by simp)), hc0,
        hc1, hZ0]
      simp
    rw [h1, h2]
    simp
  · have h3 := hdΓ.hasFDerivAt.add h0
    rw [add_zero] at h3
    exact h3.congr_of_eventuallyEq hfd

/-- The derivative of the determinant of the horizontal parts of the two partial derivatives of
a map of the plane of parameters into space, along the first axis of parameters. -/
theorem hasDerivAt_planeDet_shadowL_fderiv {B : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    {L₁ L₂ : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (h₁ : HasFDerivAt (fun x => fderiv ℝ B x (1, 0)) L₁ (s, 0))
    (h₂ : HasFDerivAt (fun x => fderiv ℝ B x (0, 1)) L₂ (s, 0)) :
    HasDerivAt (fun s' : ℝ => planeDet (shadowL (fderiv ℝ B (s', 0) (1, 0)))
        (shadowL (fderiv ℝ B (s', 0) (0, 1))))
      (planeDet (shadowL (fderiv ℝ B (s, 0) (1, 0))) (shadowL (L₂ (1, 0))) +
        planeDet (shadowL (L₁ (1, 0))) (shadowL (fderiv ℝ B (s, 0) (0, 1)))) s := by
  have hγ : HasDerivAt (fun s' : ℝ => (s', (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
  have k₁ := shadowL.hasFDerivAt.comp_hasDerivAt s (h₁.comp_hasDerivAt s hγ)
  have k₂ := shadowL.hasFDerivAt.comp_hasDerivAt s (h₂.comp_hasDerivAt s hγ)
  have k := planeDetL.hasDerivAt_of_bilinear (fun _ => k₁) (fun _ => k₂)
  simp only [planeDetL_apply, Function.comp_apply] at k
  exact k

end Contact

/-! ### A horizontal push read in its fibre chart -/

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {f : EuclideanSpace ℝ (Fin 2) → ℝ} {μ : ℝ → ℝ}
  {b : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)}

/-- A horizontal push does not move the points of the image of the chart over which the damping
function of the shadow vanishes. -/
theorem IsFibreChart.pushMap_eq_self_of_apply_shadowL_eq_zero (hψ : IsFibreChart o p e ψ)
    {x : M} (hx : x ∈ range ψ) (hf0 : f (shadowL (fibreInv ψ x)) = 0) :
    pushMap ψ f μ b x = x := by
  obtain ⟨q, rfl⟩ := hx
  rw [hψ.fibreInv_apply] at hf0
  rw [hψ.pushMap_apply, hf0]
  simp

/-- The damping function of the shadow vanishes at the points of the image of the chart whose
shadow is not the image under the inverse base chart of a point where it does not vanish. -/
theorem IsFibreChart.apply_shadowL_fibreInv_eq_zero (hψ : IsFibreChart o p e ψ) {x : M}
    (hx : x ∈ range ψ) (hpx : p x ∉ e.symm '' {v | f v ≠ 0}) :
    f (shadowL (fibreInv ψ x)) = 0 := by
  by_contra hne
  refine hpx (hψ.mem_symm_image_iff.2 ⟨?_, ?_⟩)
  · obtain ⟨q, rfl⟩ := hx
    exact hψ.proj_mem_source q
  · rw [hψ.chart_proj_fibreInv hx]
    exact hne

/-- A horizontal push does not move the points whose shadow is not the image under the inverse
base chart of a point where the damping function does not vanish. -/
theorem IsFibreChart.pushMap_eq_self_of_proj_notMem (hψ : IsFibreChart o p e ψ) {x : M}
    (hpx : p x ∉ e.symm '' {v | f v ≠ 0}) : pushMap ψ f μ b x = x := by
  by_cases hx : x ∈ range ψ
  · exact hψ.pushMap_eq_self_of_apply_shadowL_eq_zero hx
      (hψ.apply_shadowL_fibreInv_eq_zero hx hpx)
  · exact pushMap_of_notMem f μ b hx

/-- Read in its fibre chart, a horizontal push changes a continuous map of the plane of
parameters, near a parameter whose point lies in the chart, by the cube of the damping function
of the shadow times a map given by the damping function of the height and the field. -/
theorem IsFibreChart.eventually_fibreInv_pushMap (hψ : IsFibreChart o p e ψ) {B : ℝ × ℝ → M}
    {x₀ : ℝ × ℝ} (hB : ContinuousAt B x₀) (hx : B x₀ ∈ range ψ) :
    (fun y => fibreInv ψ (pushMap ψ f μ b (B y))) =ᶠ[𝓝 x₀] fun y =>
      fibreInv ψ (B y) + f (shadowL (fibreInv ψ (B y))) ^ 3 •
        (μ (fibreInv ψ (B y) 2) • horizLift (pertField 43 23 b (fibreInv ψ (B y)))) := by
  filter_upwards [hB.preimage_mem_nhds (hψ.isOpen_range.mem_nhds hx)] with y hy
  obtain ⟨q, hq⟩ : B y ∈ range ψ := hy
  rw [← hq, hψ.pushMap_apply, hψ.fibreInv_apply, hψ.fibreInv_apply, mul_smul]

/-- **A horizontal push is the identity to the second order where the damping function of the
shadow vanishes.**  Read in the fibre chart of the push, a smooth map of the plane of parameters
and its image under the push have, at a parameter whose point lies over a zero of the damping
function, the same derivative in every direction, and these derivatives have the same
derivative. -/
theorem IsFibreChart.fderiv_fibreInv_pushMap_apply (hψ : IsFibreChart o p e ψ)
    (hf : ContDiff ℝ ∞ f) (hμ : ContDiff ℝ ∞ μ) {B : ℝ × ℝ → M}
    (hB : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ B) {x₀ : ℝ × ℝ} (hx : B x₀ ∈ range ψ)
    (hf0 : f (shadowL (fibreInv ψ (B x₀))) = 0) (w : ℝ × ℝ) :
    fderiv ℝ (fun y => fibreInv ψ (pushMap ψ f μ b (B y))) x₀ w =
        fderiv ℝ (fun y => fibreInv ψ (B y)) x₀ w ∧
      HasFDerivAt (fun x => fderiv ℝ (fun y => fibreInv ψ (pushMap ψ f μ b (B y))) x w)
        (fderiv ℝ (fun x => fderiv ℝ (fun y => fibreInv ψ (B y)) x w) x₀) x₀ := by
  have hΓ : ContDiffAt ℝ ∞ (fun y => fibreInv ψ (B y)) x₀ := hψ.contDiffAt_fibreInv_comp hB hx
  have hφ : ContDiffAt ℝ ∞ (fun y => f (shadowL (fibreInv ψ (B y)))) x₀ :=
    hf.contDiffAt.comp x₀ (shadowL.contDiff.contDiffAt.comp x₀ hΓ)
  have hh : ContDiffAt ℝ ∞ (fun y => μ (fibreInv ψ (B y) 2)) x₀ :=
    hμ.contDiffAt.comp x₀ (heightL.contDiff.contDiffAt.comp x₀ hΓ)
  obtain ⟨P, hPdef, hPs⟩ : ∃ P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
      (∀ x, pertField 43 23 b x = P x) ∧ ContDiff ℝ ∞ P :=
    ⟨_, fun _ => rfl, contDiff_pertField_right 43 23 b⟩
  have hev := hψ.eventually_fibreInv_pushMap (f := f) (μ := μ) (b := b)
    hB.continuous.continuousAt hx
  simp only [hPdef] at hev
  have hY : ContDiffAt ℝ ∞ (fun y => μ (fibreInv ψ (B y) 2) •
      horizLift (P (fibreInv ψ (B y)))) x₀ :=
    hh.smul (horizLift.contDiff.contDiffAt.comp x₀ (hPs.contDiffAt.comp x₀ hΓ))
  exact fderiv_apply_eq_and_hasFDerivAt_of_eventuallyEq_add_pow_smul
    (hΓ.of_le ENat.LEInfty.out) (hφ.of_le ENat.LEInfty.out) (hY.of_le ENat.LEInfty.out) hf0 hev w

variable {n : ℕ} {g : Fin n → ℝ × ℝ → M}

/-- **A horizontal push keeps the velocity of the shadow of a core and the twist function with
its derivative where it is switched off**, read in the fibre chart of the push: at a parameter
whose core point lies in the chart, over a zero of the damping function of the shadow. -/
theorem IsFibreChart.twistDet_pushMap_eq (hψ : IsFibreChart o p e ψ) (hf : ContDiff ℝ ∞ f)
    (hμ : ContDiff ℝ ∞ μ) {Φ : M → M} (hΦs : ContMDiff I I ∞ Φ)
    (hΦ : ∀ x, Φ x = pushMap ψ f μ b x) (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i))
    (i : Fin n) {s : ℝ} (hs : g i (s, 0) ∈ range ψ)
    (hf0 : f (shadowL (fibreInv ψ (g i (s, 0)))) = 0) :
    deriv (fun s' => e (p (Φ (g i (s', 0))))) s = deriv (fun s' => e (p (g i (s', 0)))) s ∧
      twistDet p e (fun i q => Φ (g i q)) i s = twistDet p e g i s ∧
      deriv (twistDet p e (fun i q => Φ (g i q)) i) s = deriv (twistDet p e g i) s := by
  have hg' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q => Φ (g i q) := fun i => hΦs.comp (hg i)
  have hfixs : Φ (g i (s, 0)) = g i (s, 0) := by
    rw [hΦ]
    exact hψ.pushMap_eq_self_of_apply_shadowL_eq_zero hs hf0
  have hs' : Φ (g i (s, 0)) ∈ range ψ := by
    rw [hfixs]
    exact hs
  have hΓ' : (fun y => fibreInv ψ (Φ (g i y))) =
      fun y => fibreInv ψ (pushMap ψ f μ b (g i y)) := by
    funext y
    rw [hΦ]
  obtain ⟨hv1, hd1⟩ := hψ.fderiv_fibreInv_pushMap_apply (b := b) hf hμ (hg i) hs hf0
    ((1 : ℝ), (0 : ℝ))
  obtain ⟨hv2, hd2⟩ := hψ.fderiv_fibreInv_pushMap_apply (b := b) hf hμ (hg i) hs hf0
    ((0 : ℝ), (1 : ℝ))
  rw [← hΓ'] at hv1 hd1 hv2 hd2
  have hγ : HasDerivAt (fun s' : ℝ => (s', (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
  have hT' : twistDet p e (fun i q => Φ (g i q)) i s = twistDet p e g i s := by
    rw [hψ.twistDet_eq hg' i hs', hψ.twistDet_eq hg i hs, hv1, hv2]
  refine ⟨?_, hT', ?_⟩
  · rw [(hψ.deriv_comp_curve (hg' i) hγ hs').1, (hψ.deriv_comp_curve (hg i) hγ hs).1, hv1]
  · have hcont : ContinuousAt (fun s' : ℝ => g i (s', 0)) s :=
      (hg i).continuous.continuousAt.comp (by fun_prop)
    have hcont' : ContinuousAt (fun s' : ℝ => Φ (g i (s', 0))) s :=
      (hg' i).continuous.continuousAt.comp (f := fun s' : ℝ => (s', (0 : ℝ))) (by fun_prop)
    have hev : twistDet p e g i =ᶠ[𝓝 s] fun s' =>
        planeDet (shadowL (fderiv ℝ (fun y => fibreInv ψ (g i y)) (s', 0) (1, 0)))
          (shadowL (fderiv ℝ (fun y => fibreInv ψ (g i y)) (s', 0) (0, 1))) := by
      filter_upwards [hcont.preimage_mem_nhds (hψ.isOpen_range.mem_nhds hs)] with s' hs''
      exact hψ.twistDet_eq hg i hs''
    have hev' : twistDet p e (fun i q => Φ (g i q)) i =ᶠ[𝓝 s] fun s' =>
        planeDet (shadowL (fderiv ℝ (fun y => fibreInv ψ (Φ (g i y))) (s', 0) (1, 0)))
          (shadowL (fderiv ℝ (fun y => fibreInv ψ (Φ (g i y))) (s', 0) (0, 1))) := by
      filter_upwards [hcont'.preimage_mem_nhds (hψ.isOpen_range.mem_nhds hs')] with s' hs''
      exact hψ.twistDet_eq hg' i hs''
    have hdiff : ∀ w : ℝ × ℝ, HasFDerivAt (fun x => fderiv ℝ (fun y => fibreInv ψ (g i y)) x w)
        (fderiv ℝ (fun x => fderiv ℝ (fun y => fibreInv ψ (g i y)) x w) (s, 0)) (s, 0) := by
      intro w
      have h1 : ContDiffAt ℝ ∞ (fun y => fibreInv ψ (g i y)) (s, 0) :=
        hψ.contDiffAt_fibreInv_comp (hg i) hs
      exact (((h1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const w)).hasFDerivAt
    have hD := (hasDerivAt_planeDet_shadowL_fderiv (hdiff (1, 0))
      (hdiff (0, 1))).congr_of_eventuallyEq hev
    have hD' := (hasDerivAt_planeDet_shadowL_fderiv hd1 hd2).congr_of_eventuallyEq hev'
    rw [hD.deriv, hD'.deriv, hv1, hv2]

end Push

/-! ### The twist function only depends on the band near its core -/

section Local

variable {M F : Type*} [TopologicalSpace F]

/-- The twist function of a band in a fibre chart only depends on the band near its core: two
families which agree on an open set of parameters have the same twist function near the
parameters of the core in this set. -/
theorem twistDet_eventuallyEq_of_forall_mem_eq {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    {g g' : Fin n → ℝ × ℝ → M} {i : Fin n} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hgg : ∀ q ∈ U, g' i q = g i q) {s : ℝ} (hs : (s, (0 : ℝ)) ∈ U) :
    twistDet p e g' i =ᶠ[𝓝 s] twistDet p e g i := by
  have hcont : Continuous fun s' : ℝ => (s', (0 : ℝ)) := by fun_prop
  filter_upwards [(hU.preimage hcont).mem_nhds hs] with s' hs'
  have h1 : (fun s => e (p (g' i (s, 0)))) =ᶠ[𝓝 s'] fun s => e (p (g i (s, 0))) := by
    filter_upwards [(hU.preimage hcont).mem_nhds hs'] with s'' hs''
    rw [hgg _ hs'']
  have hcont2 : Continuous fun t : ℝ => (s', t) := by fun_prop
  have h2 : (fun t => e (p (g' i (s', t)))) =ᶠ[𝓝 0] fun t => e (p (g i (s', t))) := by
    filter_upwards [(hU.preimage hcont2).mem_nhds hs'] with t ht
    rw [hgg _ ht]
  rw [twistDet, twistDet, h1.deriv_eq, h2.deriv_eq]

end Local

/-! ### Regularity where the push is switched off -/

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- **A horizontal push keeps the regularity where it is switched off.**  If the
horizontal push with coefficients `b` is a diffeomorphism `Φ` of `M` and the band germ `g` is
regular over the set `R` of the surface, then `Φ ∘ g` is regular over the part of `R` over which
`f` vanishes: there the push is the identity to the second order, because the damping function
is a cube. -/
theorem IsRegularGermOver.pushMap_diff [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (_hp : IsFibred o p)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf1 : ∀ x, f x ≠ 0 → x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) {μ : ℝ → ℝ}
    (hμ : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ)
    {b : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)} (Φ : M ≃ₘ⟮I, I⟯ M)
    (hΦ : ∀ x, Φ x = pushMap ψ f μ b x) {R : Set F} (hR : IsRegularGermOver o p g R) :
    IsRegularGermOver o p (fun i q => Φ (g i q)) (R \ e.symm '' {x | f x ≠ 0}) := by
  have hsm := hg.1
  have hint := hg.2.2.2.2
  have hsm' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q => Φ (g i q) := fun i =>
    Φ.contMDiff.comp (hsm i)
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => ((s, 0) : ℝ × ℝ) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hcont : Continuous fun s' : ℝ => (s', (0 : ℝ)) := by fun_prop
  have hK : IsCompact (ψ '' pushCyl μ) := (isCompact_pushCyl hμc).image hψ.contMDiff.continuous
  have hKψ : ψ '' pushCyl μ ⊆ range ψ := image_subset_range _ _
  -- the core points of the pushed band over the set where the push is switched off are not moved
  have hunt : ∀ i s, p (Φ (g i (s, 0))) ∉ e.symm '' {x | f x ≠ 0} →
      Φ (g i (s, 0)) = g i (s, 0) := by
    intro i s h
    have h1 : Φ (Φ (g i (s, 0))) = Φ (g i (s, 0)) := by
      rw [hΦ (Φ (g i (s, 0)))]
      exact hψ.pushMap_eq_self_of_proj_notMem h
    exact Φ.injective h1
  -- near a parameter whose point lies outside the compact set, the push does nothing
  have hout : ∀ i s, g i (s, 0) ∉ ψ '' pushCyl μ →
      ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (s, (0 : ℝ)) ∈ U ∧ ∀ q ∈ U, Φ (g i q) = g i q := by
    intro i s hs
    refine ⟨g i ⁻¹' (ψ '' pushCyl μ)ᶜ, hK.isClosed.isOpen_compl.preimage (hsm i).continuous,
      hs, fun q hq => ?_⟩
    rw [hΦ]
    exact hψ.pushMap_of_notMem_image hf1 b hq
  have hsrcK : ∀ i s, g i (s, 0) ∈ ψ '' pushCyl μ → p (g i (s, 0)) ∈ e.source := by
    intro i s hs
    obtain ⟨q, hq⟩ := hKψ hs
    rw [← hq]
    exact hψ.proj_mem_source q
  -- the velocities of the shadows of the cores at the untouched parameters, in every chart
  have hvel : ∀ i s, Φ (g i (s, 0)) = g i (s, 0) → p (g i (s, 0)) ∉ e.symm '' {x | f x ≠ 0} →
      ∀ e₁ ψ₁, IsFibreChart o p e₁ ψ₁ → p (g i (s, 0)) ∈ e₁.source →
        deriv (fun s' => e₁ (p (Φ (g i (s', 0))))) s =
          deriv (fun s' => e₁ (p (g i (s', 0)))) s := by
    intro i s hfixs hO e₁ ψ₁ h₁ hsrc₁
    by_cases hsK : g i (s, 0) ∈ ψ '' pushCyl μ
    · have hs : g i (s, 0) ∈ range ψ := hKψ hsK
      have hf0 := hψ.apply_shadowL_fibreInv_eq_zero hs hO
      obtain ⟨L, hL⟩ := hψ.exists_linearEquiv_deriv h₁ (hsrcK i s hsK) hsrc₁
      have hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s' : ℝ => g i (s', 0) := (hsm i).comp hline
      have hc' : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s' : ℝ => Φ (g i (s', 0)) := Φ.contMDiff.comp hc
      rw [hL (fun s' => Φ (g i (s', 0))) s hc'.contMDiffAt (by rw [hfixs]; exact hint i s)
        (by rw [hfixs]), hL (fun s' => g i (s', 0)) s hc.contMDiffAt (hint i s) rfl,
        (hψ.twistDet_pushMap_eq hf hμ Φ.contMDiff hΦ hsm i hs hf0).1]
    · obtain ⟨U, hU, hsU, hUeq⟩ := hout i s hsK
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [(hU.preimage hcont).mem_nhds hsU] with s' hs'
      rw [hUeq _ hs']
  -- the zeros of the twist function at the untouched parameters, in every chart
  have htw : ∀ i s, Φ (g i (s, 0)) = g i (s, 0) →
      p (g i (s, 0)) ∈ R \ e.symm '' {x | f x ≠ 0} →
      ∀ e₁ ψ₁, IsFibreChart o p e₁ ψ₁ → p (g i (s, 0)) ∈ e₁.source →
        twistDet p e₁ (fun i q => Φ (g i q)) i s = 0 →
        deriv (twistDet p e₁ (fun i q => Φ (g i q)) i) s ≠ 0 := by
    intro i s hfixs hRO e₁ ψ₁ h₁ hsrc₁ h0
    by_cases hsK : g i (s, 0) ∈ ψ '' pushCyl μ
    · have hs : g i (s, 0) ∈ range ψ := hKψ hsK
      have hf0 := hψ.apply_shadowL_fibreInv_eq_zero hs hRO.2
      obtain ⟨-, hT, hdT⟩ := hψ.twistDet_pushMap_eq hf hμ Φ.contMDiff hΦ hsm i hs hf0
      have hs' : Φ (g i (s, 0)) ∈ range ψ := by
        rw [hfixs]
        exact hs
      have hs₁ : Φ (g i (s, 0)) ∈ range ψ₁ := by
        rw [hfixs]
        exact h₁.mem_range _ (hint i s) hsrc₁
      refine hψ.deriv_twistDet_ne_zero_of_imp h₁ hsm' i hs' hs₁ (fun h0' => ?_) h0
      rw [hdT]
      exact hR.2 e ψ hψ i s hRO.1 (hsrcK i s hsK) (by rw [← hT]; exact h0')
    · obtain ⟨U, hU, hsU, hUeq⟩ := hout i s hsK
      have hev : twistDet p e₁ (fun i q => Φ (g i q)) i =ᶠ[𝓝 s] twistDet p e₁ g i :=
        twistDet_eventuallyEq_of_forall_mem_eq hU hUeq hsU
      rw [hev.deriv_eq]
      exact hR.2 e₁ ψ₁ h₁ i s hRO.1 hsrc₁ (by rw [← hev.self_of_nhds]; exact h0)
  refine ⟨⟨fun e₁ ψ₁ h₁ i s hQ hsrc => ?_, fun e₁ ψ₁ h₁ i j s s' hQ hsrc hij hne => ?_,
    fun i j k s s' s'' hQ hij hjk => ?_⟩, fun e₁ ψ₁ h₁ i s hQ hsrc h0 => ?_⟩
  · have hQ' : p (Φ (g i (s, 0))) ∈ R \ e.symm '' {x | f x ≠ 0} := hQ
    have hfixs := hunt i s hQ'.2
    have hsrc' : p (Φ (g i (s, 0))) ∈ e₁.source := hsrc
    rw [hfixs] at hQ' hsrc'
    change deriv (fun s' => e₁ (p (Φ (g i (s', 0))))) s ≠ 0
    rw [hvel i s hfixs hQ'.2 e₁ ψ₁ h₁ hsrc']
    exact hR.1.1 e₁ ψ₁ h₁ i s hQ'.1 hsrc'
  · have hQ' : p (Φ (g i (s, 0))) ∈ R \ e.symm '' {x | f x ≠ 0} := hQ
    have hij' : p (Φ (g i (s, 0))) = p (Φ (g j (s', 0))) := hij
    have hQj : p (Φ (g j (s', 0))) ∈ R \ e.symm '' {x | f x ≠ 0} := by
      rw [← hij']
      exact hQ'
    have hfi := hunt i s hQ'.2
    have hfj := hunt j s' hQj.2
    have hsrc' : p (Φ (g i (s, 0))) ∈ e₁.source := hsrc
    rw [hfi] at hQ' hsrc' hij'
    rw [hfj] at hQj hij'
    have hsrcj : p (g j (s', 0)) ∈ e₁.source := by
      rw [← hij']
      exact hsrc'
    change LinearIndependent ℝ ![deriv (fun s' => e₁ (p (Φ (g i (s', 0))))) s,
      deriv (fun s' => e₁ (p (Φ (g j (s', 0))))) s']
    rw [hvel i s hfi hQ'.2 e₁ ψ₁ h₁ hsrc', hvel j s' hfj hQj.2 e₁ ψ₁ h₁ hsrcj]
    exact hR.1.2.1 e₁ ψ₁ h₁ i j s s' hQ'.1 hsrc' hij' hne
  · have hQ' : p (Φ (g i (s, 0))) ∈ R \ e.symm '' {x | f x ≠ 0} := hQ
    have hij' : p (Φ (g i (s, 0))) = p (Φ (g j (s', 0))) := hij
    have hjk' : p (Φ (g j (s', 0))) = p (Φ (g k (s'', 0))) := hjk
    have hQj : p (Φ (g j (s', 0))) ∈ R \ e.symm '' {x | f x ≠ 0} := by
      rw [← hij']
      exact hQ'
    have hQk : p (Φ (g k (s'', 0))) ∈ R \ e.symm '' {x | f x ≠ 0} := by
      rw [← hjk']
      exact hQj
    have hfi := hunt i s hQ'.2
    have hfj := hunt j s' hQj.2
    have hfk := hunt k s'' hQk.2
    rw [hfi] at hQ' hij'
    rw [hfj] at hij' hjk'
    rw [hfk] at hjk'
    exact hR.1.2.2 i j k s s' s'' hQ'.1 hij' hjk'
  · have hQ' : p (Φ (g i (s, 0))) ∈ R \ e.symm '' {x | f x ≠ 0} := hQ
    have hfixs := hunt i s hQ'.2
    have hsrc' : p (Φ (g i (s, 0))) ∈ e₁.source := hsrc
    rw [hfixs] at hQ' hsrc'
    exact htw i s hfixs hQ' e₁ ψ₁ h₁ hsrc' h0

end Flat

end Skein.Fibred
