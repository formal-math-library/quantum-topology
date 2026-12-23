/-
Closed two-forms around one and two vertical lines.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.Angle
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.TorusIntegral
import Canon.Lemmas.Analysis.Hadamard
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Closed two-forms on thick annuli and their products

A closed two-form on a thick annulus around a vertical line has a primitive.  On the product of
two thick annuli it has one if its integral over the torus of their core circles vanishes: the
product retracts to the torus, and a periodic two-form of the plane with integral zero over the
period square has a periodic primitive.

## Main results

* `Manifold3.KKT.NormalForm.hasPrimitiveOn_annulus`: one annulus.
* `Manifold3.KKT.NormalForm.hasPrimitiveOn_annulus_prod`: the product of two.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT.NormalForm

open Manifold

/-- The area form of the plane. -/
def planeArea : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  covectorWedge (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- A two-form of the plane is its coefficient times the area form. -/
theorem eq_smul_planeArea (σ : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ) :
    σ = σ ![(1, 0), (0, 1)] • planeArea := by
  refine ContinuousAlternatingMap.ext_fin_two fun a b => ?_
  let N : ℝ × ℝ → ℝ × ℝ → ℝ := fun x y => σ ![x, y]
  have hadd : ∀ x x' y, N (x + x') y = N x y + N x' y := fun x x' y => σ.map_vecCons_add ![y] x x'
  have hsmul : ∀ (r : ℝ) x y, N (r • x) y = r * N x y :=
    fun r x y => σ.map_vecCons_smul ![y] r x
  have hswap : ∀ x y, N x y = -N y x := fun x y => by
    have h := σ.toAlternatingMap.map_swap ![y, x] (show (0 : Fin 2) ≠ 1 by decide)
    have he : (![y, x] ∘ Equiv.swap (0 : Fin 2) 1) = ![x, y] := by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [he] at h
    exact h
  have hx : ∀ x : ℝ × ℝ, x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := fun x => by
    simp
  show N a b = N (1, 0) (0, 1) * planeArea ![a, b]
  rw [planeArea, covectorWedge_apply]
  conv_lhs => rw [hx a, hadd, hsmul, hsmul, hswap (1, 0) b, hswap (0, 1) b, hx b, hadd, hadd,
    hsmul, hsmul, hsmul, hsmul]
  have h0 : ∀ x, N x x = 0 := fun x => by linarith [hswap x x]
  rw [h0, h0, hswap (0, 1) (1, 0)]
  show _ = N (1, 0) (0, 1) * (a.1 * b.2 - b.1 * a.2)
  ring

/-- **A doubly periodic function with integral zero** is the coefficient of the differential of a
doubly periodic one-form. -/
theorem exists_periodic_primitive {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hu : ∀ u v, f (u + 1, v) = f (u, v)) (hv : ∀ u v, f (u, v + 1) = f (u, v))
    (h0 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (u, v)) = 0) :
    ∃ η : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ, ContDiff ℝ ∞ η ∧
      (∀ (u v : ℝ) (j k : ℤ), η (u + j, v + k) = η (u, v)) ∧
      ∀ p, extDeriv 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ) η p = f p • planeArea := by
  let g : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..1, f (u, v)
  let F : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, g s
  let G : ℝ × ℝ → ℝ := fun p => (∫ t in (0 : ℝ)..p.2, f (p.1, t)) - p.2 * g p.1
  have hg : ContDiff ℝ ∞ g :=
    contDiff_intervalIntegral_of_contDiff (ψ := fun u v => f (u, v)) hf
  have hline : ∀ u, Continuous fun t : ℝ => f (u, t) := fun u =>
    hf.continuous.comp (by fun_prop)
  have hF' : ∀ u, HasDerivAt F (g u) u := fun u =>
    hg.continuous.integral_hasStrictDerivAt 0 u |>.hasDerivAt
  have hF : ContDiff ℝ ∞ F := by
    refine contDiff_infty_iff_deriv.2 ⟨fun u => (hF' u).differentiableAt, ?_⟩
    rw [show deriv F = g from funext fun u => (hF' u).deriv]
    exact hg
  have hG : ContDiff ℝ ∞ G := by
    refine ContDiff.sub ?_ (contDiff_snd.mul (hg.comp contDiff_fst))
    have h := contDiff_intervalIntegral_of_contDiff
      (ψ := fun (p : ℝ × ℝ) (x : ℝ) => f (p.1, p.2 * x))
      (hf.comp ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).mul contDiff_snd)))
    have he : (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..p.2, f (p.1, t)) =
        fun p => p.2 * ∫ x in (0 : ℝ)..1, f (p.1, p.2 * x) := by
      funext p
      have := intervalIntegral.smul_integral_comp_mul_left (fun t => f (p.1, t)) p.2
        (a := 0) (b := 1)
      rw [mul_zero, mul_one] at this
      exact this.symm
    rw [he]
    exact contDiff_snd.mul h
  have hG' : ∀ u v, HasDerivAt (fun v => G (u, v)) (f (u, v) - g u) v := fun u v => by
    have h := (((hline u).integral_hasStrictDerivAt 0 v).hasDerivAt).sub
      ((hasDerivAt_id' v).mul_const (g u))
    exact h.congr_deriv (by rw [one_mul])
  have hgu : Function.Periodic g 1 := fun u => by simp [g, hu]
  have hFp : Function.Periodic F 1 := fun u => by
    show (∫ s in (0 : ℝ)..u + 1, g s) = ∫ s in (0 : ℝ)..u, g s
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := u)
      (hg.continuous.intervalIntegrable 0 u) (hg.continuous.intervalIntegrable u (u + 1)),
      Function.Periodic.intervalIntegral_add_eq hgu u 0, zero_add, h0, add_zero]
  have hGu : ∀ v, Function.Periodic (fun u => G (u, v)) 1 := fun v u => by simp [G, hu, hgu u]
  have hGv : ∀ u, Function.Periodic (fun v => G (u, v)) 1 := fun u v => by
    show (∫ t in (0 : ℝ)..v + 1, f (u, t)) - (v + 1) * g u =
      (∫ t in (0 : ℝ)..v, f (u, t)) - v * g u
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := v)
      ((hline u).intervalIntegrable 0 v) ((hline u).intervalIntegrable v (v + 1)),
      Function.Periodic.intervalIntegral_add_eq (f := fun t => f (u, t)) (fun t => hv u t) v 0,
      zero_add]
    show _ + g u - _ = _
    ring
  let e : (ℝ × ℝ →L[ℝ] ℝ) → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
  let η : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := fun p =>
    F p.1 • e (ContinuousLinearMap.snd ℝ ℝ ℝ) - G p • e (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hη : ContDiff ℝ ∞ η :=
    ((hF.comp contDiff_fst).smul contDiff_const).sub (hG.smul contDiff_const)
  refine ⟨η, hη, fun u v j k => ?_, fun p => ContinuousAlternatingMap.ext_fin_two fun (a b : ℝ × ℝ) => ?_⟩
  · have h1 : F (u + j) = F u := by simpa using hFp.int_mul j u
    have h2 : G (u + j, v + k) = G (u, v) := by
      have := (hGu (v + k)).int_mul j u
      simp only [mul_one] at this
      rw [this]
      simpa using (hGv u).int_mul k v
    simp only [η, h1, h2]
  · have hd : ∀ b : ℝ × ℝ, HasFDerivAt (fun y => η y ![b])
        (b.2 • (fderiv ℝ (fun y : ℝ × ℝ => F y.1) p) - b.1 • fderiv ℝ G p) p := fun b => by
      have h1 : (fun y => η y ![b]) = fun y => b.2 • F y.1 - b.1 • G y := by
        funext y
        show F y.1 * b.2 - G y * b.1 = b.2 * F y.1 - b.1 * G y
        ring
      rw [h1]
      exact ((((hF.comp contDiff_fst).differentiable (by simp) p).hasFDerivAt.const_smul b.2)).sub
        (((hG.differentiable (by simp) p).hasFDerivAt).const_smul b.1)
    refine (Manifold.extDeriv_oneForm_apply (hη.differentiable (by simp) p) a b).trans ?_
    rw [(hd a).fderiv, (hd b).fderiv]
    show b.2 * fderiv ℝ (fun y : ℝ × ℝ => F y.1) p a - b.1 * fderiv ℝ G p a -
      (a.2 * fderiv ℝ (fun y : ℝ × ℝ => F y.1) p b - a.1 * fderiv ℝ G p b) =
      f p * planeArea ![a, b]
    have hFd : fderiv ℝ (fun y : ℝ × ℝ => F y.1) p =
        g p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ :=
      ((hF' p.1).comp_hasFDerivAt p hasFDerivAt_fst).fderiv
    have hG01 : fderiv ℝ G p (0, 1) = f p - g p.1 := by
      have h1 : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
      have h2 : HasFDerivAt G (fderiv ℝ G p) ((fun t : ℝ => (p.1, t)) p.2) :=
        (hG.differentiable (by simp) p).hasFDerivAt
      exact (h2.comp_hasDerivAt p.2 h1).unique (hG' p.1 p.2)
    have hlin : ∀ x : ℝ × ℝ,
        fderiv ℝ G p x = x.1 * fderiv ℝ G p (1, 0) + x.2 * (f p - g p.1) := fun x => by
      conv_lhs => rw [show x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) by simp]
      rw [map_add, map_smul, map_smul, hG01]
      rfl
    rw [planeArea, covectorWedge_apply, hFd, hlin a, hlin b]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring

/-- The thick annulus around the vertical line over `c`. -/
def annulus (c : ℂ) : Set (ℝ × ℂ) :=
  {p | |p.1| < 1 ∧ 2 / 5 < ‖p.2 - c‖ ∧ ‖p.2 - c‖ < 109 / 100}

theorem isOpen_annulus (c : ℂ) : IsOpen (annulus c) :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    ((isOpen_lt continuous_const (continuous_snd.sub continuous_const).norm).inter
      (isOpen_lt (continuous_snd.sub continuous_const).norm continuous_const))

theorem loop_mem_annulus {c w : ℂ} (hw : ‖w‖ = 1) (u : ℝ) : loop c w u ∈ annulus c := by
  refine ⟨by simp [loop], ?_, ?_⟩ <;> rw [norm_loop_sub hw] <;> norm_num

theorem ne_of_mem_annulus {c : ℂ} {p : (ℝ × ℂ)} (hp : p ∈ annulus c) : p.2 ≠ c := fun h => by
  have := hp.2.1
  rw [h, sub_self, norm_zero] at this
  linarith

/-- The homotopy from the projection to the circle to the identity of the annulus. -/
def shrink (c : ℂ) (q : (ℝ × ℂ) × ℝ) : (ℝ × ℂ) :=
  (Real.smoothTransition q.2 * q.1.1,
    c + (((1 - Real.smoothTransition q.2) * ‖q.1.2 - c‖⁻¹ + Real.smoothTransition q.2 : ℝ) : ℂ) *
      (q.1.2 - c))

theorem shrink_one (c : ℂ) (p : (ℝ × ℂ)) : shrink c (p, 1) = p := by
  simp [shrink]

theorem shrink_zero (c : ℂ) (p : (ℝ × ℂ)) : shrink c (p, 0) = retract c p := by
  simp [shrink, retract]

theorem shrink_mem {c : ℂ} {p : (ℝ × ℂ)} (hp : p ∈ annulus c) (t : ℝ) :
    shrink c (p, t) ∈ annulus c := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hs0 := Real.smoothTransition.nonneg t
  have hs1 := Real.smoothTransition.le_one t
  set s := Real.smoothTransition t
  have hn : 0 < ‖p.2 - c‖ := lt_trans (by norm_num) h2
  have he : ‖(shrink c (p, t)).2 - c‖ = (1 - s) + s * ‖p.2 - c‖ := by
    show ‖c + _ * _ - c‖ = _
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (add_nonneg (mul_nonneg (sub_nonneg.2 hs1) (inv_nonneg.2 hn.le)) hs0)]
    rw [add_mul, mul_assoc, inv_mul_cancel₀ hn.ne', mul_one]
  refine ⟨?_, ?_, ?_⟩
  · show |s * p.1| < 1
    rw [abs_mul, abs_of_nonneg hs0]
    nlinarith [abs_nonneg p.1]
  · rw [he]; nlinarith
  · rw [he]; nlinarith

theorem contDiffAt_shrink {c : ℂ} {q : (ℝ × ℂ) × ℝ} (hq : q.1.2 ≠ c) :
    ContDiffAt ℝ ∞ (shrink c) q := by
  have hs : ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × ℝ => Real.smoothTransition q.2) q :=
    (Real.smoothTransition.contDiff.comp contDiff_snd).contDiffAt
  have hd : ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × ℝ => q.1.2 - c) q :=
    ((contDiff_snd.comp contDiff_fst).sub contDiff_const).contDiffAt
  have hn : ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × ℝ => ‖q.1.2 - c‖⁻¹) q :=
    (hd.norm ℝ (sub_ne_zero.2 hq)).inv (norm_ne_zero_iff.2 (sub_ne_zero.2 hq))
  exact (hs.mul (contDiff_fst.comp contDiff_fst).contDiffAt).prodMk
    (contDiffAt_const.add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp q
        (((contDiffAt_const.sub hs).mul hn).add hs)).mul hd))

/-- A map of a normed space and a time smooth at a point is smooth there for the product
structure. -/
theorem contMDiffAt_prod_time {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {f : P × ℝ → Q} {x : P × ℝ}
    (h : ContDiffAt ℝ ∞ f x) : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ)) 𝓘(ℝ, Q) ∞ f x := by
  have h' : ContMDiffAt 𝓘(ℝ, P × ℝ) 𝓘(ℝ, Q) ∞ f x := h.contMDiffAt
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h'
  exact h'

/-- **A closed two-form on a thick annulus has a primitive.** -/
theorem hasPrimitiveOn_annulus (c : ℂ)
    {ν : (p : (ℝ × ℂ)) → TangentSpace 𝓘(ℝ, (ℝ × ℂ)) p [⋀^Fin 2]→L[ℝ] ℝ}
    (hν : IsSmoothFormOn 𝓘(ℝ, (ℝ × ℂ)) (annulus c) ν)
    (hd : ∀ p ∈ annulus c, extDeriv 𝓘(ℝ, (ℝ × ℂ)) ν p = 0) :
    HasPrimitiveOn 𝓘(ℝ, (ℝ × ℂ)) (annulus c) ν := by
  refine HasPrimitiveOn.of_homotopy (G := shrink c) (isOpen_annulus c) (fun p hp t => ⟨shrink_mem hp t, ?_⟩)
    (fun p _ => shrink_one c p) hν hd ⟨0, isSmoothFormOn_zero, fun p hp => ?_⟩
  · exact contMDiffAt_prod_time (contDiffAt_shrink (q := (p, t)) (ne_of_mem_annulus hp))
  · have hz : extDeriv 𝓘(ℝ, (ℝ × ℂ)) (0 : (p : (ℝ × ℂ)) → TangentSpace 𝓘(ℝ, (ℝ × ℂ)) p
      [⋀^Fin 1]→L[ℝ] ℝ) p =
        0 := by
      have h := congrFun (Manifold.extDeriv_smul (I := 𝓘(ℝ, (ℝ × ℂ))) 0
        (0 : (p : (ℝ × ℂ)) → TangentSpace 𝓘(ℝ, (ℝ × ℂ)) p [⋀^Fin 1]→L[ℝ] ℝ)) p
      simpa using h
    rw [hz]
    have hev : (fun y => shrink c (y, 0)) =ᶠ[𝓝 p] fun y => loop c 1 (branch c 1 p y) :=
      eventually_of_mem ((isOpen_branchDomain c p).mem_nhds
        (mem_branchDomain_self (ne_of_mem_annulus hp)))
        fun y hy => (shrink_zero c y).trans (loop_branch norm_one hy).symm
    have hb := (hasFDerivAt_branch 1 (mem_branchDomain_self (ne_of_mem_annulus hp)))
    have hL := ((contDiff_loop c 1).differentiable (by simp) (branch c 1 p p)).hasFDerivAt
    refine (ContinuousAlternatingMap.ext_fin_two (β := 0) fun a b => ?_).symm
    show ν _ (fun i => mfderiv 𝓘(ℝ, (ℝ × ℂ)) 𝓘(ℝ, (ℝ × ℂ)) (fun y => shrink c (y, 0)) p
      (![a, b] i)) = 0
    rw [hev.mfderiv_eq, mfderiv_eq_fderiv,
      show (fun y => loop c 1 (branch c 1 p y)) = loop c 1 ∘ branch c 1 p from rfl,
      (hL.comp p hb).fderiv]
    set v : (ℝ × ℂ) := fderiv ℝ (loop c 1) (branch c 1 p p) 1 with hv
    have hfun : (fun i => ((fderiv ℝ (loop c 1) (branch c 1 p p)).comp (winding c p)) (![a, b] i)) =
        fun i => winding c p (![a, b] i) • v := funext fun i => by
      rw [hv, ← map_smul, smul_eq_mul, mul_one]
      rfl
    let N : (ℝ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ := ν (shrink c (p, 0))
    refine (congrArg (fun g : Fin 2 → (ℝ × ℂ) => N g) hfun).trans ?_
    show N (fun i => winding c p (![a, b] i) • v) = 0
    rw [ContinuousAlternatingMap.map_smul_univ,
      ContinuousAlternatingMap.map_eq_zero_of_eq N (fun _ : Fin 2 => v) (i := 0) (j := 1) rfl
        (by decide),
      smul_zero]

/-- **A closed two-form on the product of two thick annuli with integral zero over the torus of
their circles has a primitive.** -/
theorem hasPrimitiveOn_annulus_prod {c c' w w' : ℂ} (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1)
    {ν : (p : (ℝ × ℂ) × (ℝ × ℂ)) → TangentSpace 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) p [⋀^Fin 2]→L[ℝ] ℝ}
    (hν : IsSmoothFormOn 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (annulus c ×ˢ annulus c') ν)
    (hd : ∀ p ∈ annulus c ×ˢ annulus c', extDeriv 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ν p = 0)
    (h0 : torusIntegral 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (fun q => (loop c w q.1, loop c' w' q.2)) ν = 0) :
    HasPrimitiveOn 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (annulus c ×ˢ annulus c') ν := by
  set A : Set ((ℝ × ℂ) × (ℝ × ℂ)) := annulus c ×ˢ annulus c'
  have hA : IsOpen A := (isOpen_annulus c).prod (isOpen_annulus c')
  set T : ℝ × ℝ → (ℝ × ℂ) × (ℝ × ℂ) := fun q => (loop c w q.1, loop c' w' q.2) with hT
  have hTs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ∞ T :=
    (((contDiff_loop c w).comp contDiff_fst).prodMk
      ((contDiff_loop c' w').comp contDiff_snd)).contMDiff
  have hTA : ∀ q, T q ∈ A := fun q => ⟨loop_mem_annulus hw _, loop_mem_annulus hw' _⟩
  let σ : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ := pullback 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) T ν
  have hσ : ContDiff ℝ ∞ σ := hν.contDiff_pullback hTs hTA
  have hper : ∀ d : ℝ × ℝ, (∀ q, T (q + d) = T q) → ∀ q, σ (q + d) = σ q := fun d hd' q => by
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) T (q + d) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) T q := by
      rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
      conv_rhs => rw [show T = fun y => T (y + d) from funext fun y => (hd' y).symm]
      rw [fderiv_comp_add_right]
    refine ContinuousAlternatingMap.ext fun v => ?_
    show ν (T (q + d)) (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) T (q + d) (v i)) =
      ν (T q) (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) T q (v i))
    rw [h1, hd' q]
    rfl
  obtain ⟨η, hη, hηp, hηd⟩ := exists_periodic_primitive (f := fun q => σ q ![(1, 0), (0, 1)])
    ((ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ ![((1 : ℝ), (0 : ℝ)), (0, 1)]).contDiff.comp hσ)
    (fun u v => by
      have := hper (1, 0) (fun q => by simp [T, loop_add_one]) (u, v)
      rw [Prod.mk_add_mk, add_zero] at this
      rw [this])
    (fun u v => by
      have := hper (0, 1) (fun q => by simp [T, loop_add_one]) (u, v)
      rw [Prod.mk_add_mk, add_zero] at this
      rw [this]) h0
  let dL : (ℝ × ℂ) × (ℝ × ℂ) → ((ℝ × ℂ) × (ℝ × ℂ) →L[ℝ] ℝ × ℝ) := fun p =>
    ((winding c p.1).comp (ContinuousLinearMap.fst ℝ (ℝ × ℂ) (ℝ × ℂ))).prod
      ((winding c' p.2).comp (ContinuousLinearMap.snd ℝ (ℝ × ℂ) (ℝ × ℂ)))
  let ξ : (p : (ℝ × ℂ) × (ℝ × ℂ)) → TangentSpace 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) p [⋀^Fin 1]→L[ℝ] ℝ := fun
    p =>
    (η (branch c w p.1 p.1, branch c' w' p.2 p.2)).compContinuousLinearMap (dL p)
  refine HasPrimitiveOn.of_homotopy (G := fun q => (shrink c (q.1.1, q.2), shrink c' (q.1.2, q.2)))
    hA (fun p hp t => ⟨⟨shrink_mem hp.1 t, shrink_mem hp.2 t⟩, ?_⟩)
    (fun p _ => Prod.ext (shrink_one c p.1) (shrink_one c' p.2)) hν hd ?_
  · exact contMDiffAt_prod_time (((contDiffAt_shrink (c := c) (q := (p.1, t)) (ne_of_mem_annulus hp.1)).comp
        (f := fun q : ((ℝ × ℂ) × (ℝ × ℂ)) × ℝ => (q.1.1, q.2)) (p, t)
        ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffAt).prodMk
      ((contDiffAt_shrink (c := c') (q := (p.2, t)) (ne_of_mem_annulus hp.2)).comp
        (f := fun q : ((ℝ × ℂ) × (ℝ × ℂ)) × ℝ => (q.1.2, q.2)) (p, t)
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffAt))
  have hloc : ∀ p₀ ∈ A, ∃ (V : Set ((ℝ × ℂ) × (ℝ × ℂ))) (L : (ℝ × ℂ) × (ℝ × ℂ) → ℝ × ℝ), IsOpen V ∧
    p₀ ∈ V ∧
      (∀ p ∈ V, ContMDiffAt 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) 𝓘(ℝ, ℝ × ℝ) ∞ L p) ∧
      (∀ p ∈ V, T (L p) = (retract c p.1, retract c' p.2)) ∧
      ∀ p ∈ V, pullback 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) 𝓘(ℝ, ℝ × ℝ) L η p = ξ p := by
    intro p₀ hp₀
    refine ⟨branchDomain c p₀.1 ×ˢ branchDomain c' p₀.2,
      fun p => (branch c w p₀.1 p.1, branch c' w' p₀.2 p.2),
      (isOpen_branchDomain c _).prod (isOpen_branchDomain c' _),
      ⟨mem_branchDomain_self (ne_of_mem_annulus hp₀.1),
        mem_branchDomain_self (ne_of_mem_annulus hp₀.2)⟩, fun p hp => ?_,
      fun p hp => Prod.ext (loop_branch hw hp.1) (loop_branch hw' hp.2), fun p hp => ?_⟩
    · exact (((contDiffAt_branch w hp.1).comp p contDiffAt_fst).prodMk
        ((contDiffAt_branch w' hp.2).comp p contDiffAt_snd)).contMDiffAt
    · obtain ⟨j, hj⟩ := exists_int_branch hw hp.1
        (mem_branchDomain_self (ne_of_mem_branchDomain hp.1).1)
      obtain ⟨k, hk⟩ := exists_int_branch hw' hp.2
        (mem_branchDomain_self (ne_of_mem_branchDomain hp.2).1)
      have hD : HasFDerivAt (fun p : (ℝ × ℂ) × (ℝ × ℂ) => (branch c w p₀.1 p.1, branch c' w' p₀.2
        p.2))
          (dL p) p :=
        ((hasFDerivAt_branch w hp.1).comp p hasFDerivAt_fst).prodMk
          ((hasFDerivAt_branch w' hp.2).comp p hasFDerivAt_snd)
      refine ContinuousAlternatingMap.ext fun v => ?_
      show η (branch c w p₀.1 p.1, branch c' w' p₀.2 p.2) (fun i => mfderiv 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ))
        𝓘(ℝ, ℝ × ℝ) (fun p : (ℝ × ℂ) × (ℝ × ℂ) => (branch c w p₀.1 p.1, branch c' w' p₀.2 p.2)) p
          (v i)) =
        η (branch c w p.1 p.1, branch c' w' p.2 p.2) fun i => dL p (v i)
      rw [mfderiv_eq_fderiv, hD.fderiv, hj, hk, hηp]
      rfl
  have hηs : IsSmoothFormOn 𝓘(ℝ, ℝ × ℝ) (univ : Set (ℝ × ℝ)) η :=
    isSmoothFormOn_self_iff.2 fun q _ => hη.contDiffAt
  refine ⟨ξ, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨V, L, hV, hpV, hL, -, he⟩ := hloc p hp
    exact (hηs.pullback hV hL (mapsTo_univ _ _)).congr hV (fun x hx => (he x hx).symm) p hpV
  · obtain ⟨V, L, hV, hpV, hL, hTL, he⟩ := hloc p hp
    rw [extDeriv_congr_of_eqOn hV (fun x hx => (he x hx).symm) hpV,
      hηs.extDeriv_pullback hV hL (mapsTo_univ _ _) hpV]
    have hev : (fun y : (ℝ × ℂ) × (ℝ × ℂ) => (shrink c (y.1, 0), shrink c' (y.2, 0))) =ᶠ[𝓝 p] T ∘
      L :=
      eventually_of_mem (hV.mem_nhds hpV) fun y hy => by
        simp only [Function.comp_apply, hTL y hy, shrink_zero]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, pullback_apply, hηd, ← eq_smul_planeArea (σ (L p)), hev.mfderiv_eq,
      mfderiv_comp p (hTs.mdifferentiableAt (by simp)) ((hL p hpV).mdifferentiableAt (by simp))]
    exact congrArg (fun z => ν z _) hev.self_of_nhds.symm

end Manifold3.KKT.NormalForm

end
