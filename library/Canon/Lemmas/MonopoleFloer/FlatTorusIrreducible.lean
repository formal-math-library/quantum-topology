/-
A non-degenerate irreducible critical point of monopole Floer theory on the flat three-torus.
-/
import Canon.Lemmas.Manifold.TorusSmoothPrimitive
import Canon.Lemmas.MonopoleFloer.FlatTorus

/-!
# A non-degenerate irreducible critical point

On the flat three-torus perturb the functional so that a constant one-form is added to the curvature
equation.  Then the flat connection with the constant spinor `1` is an irreducible critical point.
It is non-degenerate: in the linearised equations the part of the spinor that is not a gauge
direction satisfies `Δ h = h`, with the sum of the second derivatives for `Δ`.

The file speaks of the vector field along straight lines only, so that it does not depend on the
definition of non-degeneracy.

## Main results

* `Manifold.FlatTorus.eq_zero_of_laplace_eq_self`: a smooth solution of `Δ h = h` vanishes.
* `MonopoleFloer.irreducibleDerivative_eq`: the derivative of the vector field at the point.
* `MonopoleFloer.exists_eq_gaugeDirection_of_irreducibleDerivative`: a tangent variation with its
  image in the direction of the gauge orbit is itself in this direction.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten

noncomputable section

namespace Manifold.FlatTorus

variable {d : ℕ}

/-- A smooth function on the torus that is the sum of its second derivatives vanishes. -/
theorem eq_zero_of_laplace_eq_self {h : FlatTorus d → ℝ} (hh : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ h)
    (hl : ∀ q, ∑ i, frameDeriv torusFrame i (frameDeriv torusFrame i h) q = h q)
    (q : FlatTorus d) : h q = 0 := by
  have hc : ∀ j, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (frameDeriv torusFrame j h) :=
    contMDiff_frameDeriv_torusFrame hh
  have h1 : ∀ j q, frameDeriv torusFrame j (fun p => h p * frameDeriv torusFrame j h p) q =
      h q * frameDeriv torusFrame j (frameDeriv torusFrame j h) q +
        frameDeriv torusFrame j h q ^ 2 := fun j q => by
    rw [frameDeriv_fun_mul torusFrame j (hh.mdifferentiableAt (by simp))
      ((hc j).mdifferentiableAt (by simp)), sq]
  have hi : ∀ j, Integrable (fun q => frameDeriv torusFrame j
      (fun p => h p * frameDeriv torusFrame j h p) q) (haar d) := fun j =>
    (memLp_haar_of_continuous
      (contMDiff_frameDeriv_torusFrame (hh.mul (hc j)) j).continuous 1).integrable le_rfl
  have h2 : ∫ q, (h q ^ 2 + ∑ j, frameDeriv torusFrame j h q ^ 2) ∂haar d = 0 := by
    have e : (fun q => h q ^ 2 + ∑ j, frameDeriv torusFrame j h q ^ 2) = fun q =>
        ∑ j, frameDeriv torusFrame j (fun p => h p * frameDeriv torusFrame j h p) q := by
      funext q
      simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hl q, sq]
    rw [e, integral_finsetSum _ fun j _ => hi j]
    exact Finset.sum_eq_zero fun j _ => integral_frameDeriv_eq_zero (hh.mul (hc j)) j
  have hcont : Continuous fun q => h q ^ 2 + ∑ j, frameDeriv torusFrame j h q ^ 2 :=
    (hh.continuous.pow 2).add (continuous_finsetSum _ fun j _ => (hc j).continuous.pow 2)
  have h0 : ∀ q, 0 ≤ ∑ j, frameDeriv torusFrame j h q ^ 2 := fun q =>
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have h3 := eq_zero_of_integral_eq_zero hcont (fun q => add_nonneg (sq_nonneg _) (h0 q)) h2 q
  exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith [h0 q, sq_nonneg (h q)])

end Manifold.FlatTorus

namespace MonopoleFloer

variable {v : Tangent (FlatTorus 3)}

/-- The irreducible point moved by `s` times the variation `v`. -/
def irreducibleLine (v : Tangent (FlatTorus 3)) (s : ℝ) : BlownUp (FlatTorus 3) :=
  ⟨0 + s • v.1, 1 + s * v.2.1, (fun _ => 1) + s • v.2.2⟩

/-- The linearised Dirac equation at the irreducible point. -/
def irreducibleSpinor (v : Tangent (FlatTorus 3)) (y : FlatTorus 3) : ℍ[ℝ] :=
  -(∑ i, imQ (Pi.single i 1) * frameDeriv torusFrame i v.2.2 y) +
    (1 / 2 : ℝ) • (imQ (v.1 y) * unitI)

/-- The perturbed Dirac operator near the irreducible point. -/
theorem spinorGradient_irreducibleLine (hv : IsSmoothField (v.1, v.2.2)) (s : ℝ)
    (y : FlatTorus 3) :
    spinorGradient isLocalFrameOn_torus (torusFrame 0) constantPerturbation
      (irreducibleLine v s) y = s • irreducibleSpinor v y +
        (s * s) • (1 / 2 : ℝ) • (imQ (v.1 y) * v.2.2 y * unitI) := by
  have hb : blownPerturbation constantPerturbation (irreducibleLine v s) y = 0 := by
    unfold blownPerturbation
    split_ifs <;> simp [constantPerturbation]
  have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun z => s • v.2.2 z) y :=
    ((s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hv.2).mdifferentiableAt (n := ∞) (by simp)
  have hd : ∀ i, frameDeriv torusFrame i (fun z => 1 + s • v.2.2 z) y =
      s • frameDeriv torusFrame i v.2.2 y := fun i => by
    rw [frameDeriv_fun_add torusFrame i mdifferentiableAt_const hs, frameDeriv_fun_const, zero_add]
    exact frameDeriv_clm_apply torusFrame i (s • ContinuousLinearMap.id ℝ ℍ[ℝ])
      (hv.2.mdifferentiableAt (by simp))
  have hq : imQ (s • v.1 y) = s • imQ (v.1 y) := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [spinorGradient, hb, diracOperator_torus, add_zero]
  show -(∑ i, imQ (Pi.single i 1) * frameDeriv torusFrame i (fun z => 1 + s • v.2.2 z) y) +
    (1 / 2 : ℝ) • (imQ ((0 + s • v.1) y) * (1 + s • v.2.2 y) * unitI) = _
  simp only [hd, zero_add, Pi.smul_apply, hq, irreducibleSpinor, mul_smul_comm, mul_add, add_mul,
    smul_mul_assoc, mul_one, ← Finset.smul_sum]
  module

/-- The quadratic term in coordinates. -/
theorem im_quadratic_torus (ψ : ℍ[ℝ]) (k : Fin 3) :
    2 * (quadratic (Pi.single 0 1) ψ (Pi.single k 1)).im =
      ![ψ.re ^ 2 + ψ.imI ^ 2 - ψ.imJ ^ 2 - ψ.imK ^ 2, 2 * (ψ.re * ψ.imK + ψ.imI * ψ.imJ),
        2 * (ψ.imI * ψ.imK - ψ.re * ψ.imJ)] k := by
  fin_cases k <;>
    simp [quadratic, spinorInner, clifford, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;>
    ring

/-- The derivative of the quadratic term at the constant spinor. -/
theorem hasDerivAt_im_quadratic (t : ℝ) (η : ℍ[ℝ]) (k : Fin 3) :
    HasDerivAt (fun s : ℝ =>
      2 * (quadratic (Pi.single 0 1) ((1 + s * t) • (1 + s • η)) (Pi.single k 1)).im)
      (![2 * (t + η.re), 2 * η.imK, -(2 * η.imJ)] k) 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  have hb : ∀ c : ℝ, HasDerivAt (fun s : ℝ => (1 + s * t) * (s * c)) c 0 := fun c =>
    (((h.mul_const t).const_add 1).fun_mul (h.mul_const c)).congr_deriv (by simp)
  have ha : HasDerivAt (fun s : ℝ => 1 + s * t + (1 + s * t) * (s * η.re)) (t + η.re) 0 :=
    (((h.mul_const t).const_add 1).fun_add (hb η.re)).congr_deriv (by simp)
  simp only [im_quadratic_torus]
  fin_cases k
  · refine (((((ha.fun_pow 2).fun_add ((hb η.imI).fun_pow 2)).fun_sub
      ((hb η.imJ).fun_pow 2)).fun_sub ((hb η.imK).fun_pow 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_ <;> simp
  · refine ((((ha.fun_mul (hb η.imK)).fun_add ((hb η.imI).fun_mul
      (hb η.imJ))).const_mul 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_ <;> simp
  · refine (((((hb η.imI).fun_mul (hb η.imK)).fun_sub (ha.fun_mul
      (hb η.imJ))).const_mul 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_ <;> simp

/-- The derivative of `Λ` at the irreducible point. -/
theorem hasDerivAt_rate_irreducible (hv : IsSmoothField (v.1, v.2.2)) :
    rate isLocalFrameOn_torus (torusFrame 0) constantPerturbation (irreducibleLine v 0) = 0 ∧
      HasDerivAt (fun s => rate isLocalFrameOn_torus (torusFrame 0) constantPerturbation
        (irreducibleLine v s)) (∫ y, ⟪(1 : ℍ[ℝ]), irreducibleSpinor v y⟫ ∂haar 3) 0 := by
  set Q : FlatTorus 3 → ℍ[ℝ] := fun y => (1 / 2 : ℝ) • (imQ (v.1 y) * v.2.2 y * unitI) with hQ
  have hη : Continuous v.2.2 := hv.2.continuous
  have hv1 := hv.1.continuous
  have hb : Continuous fun y => imQ (v.1 y) := by
    have e : (fun y => imQ (v.1 y)) = fun y => ∑ i, v.1 y i • imQ (Pi.single i 1) := by
      funext y
      ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [e]
    fun_prop
  have hd : ∀ i, Continuous (frameDeriv torusFrame i v.2.2) := fun i =>
    (contMDiff_frameDeriv_torusFrame hv.2 i).continuous
  have hP : Continuous (irreducibleSpinor v) := by
    unfold irreducibleSpinor
    fun_prop
  have hQc : Continuous Q := by fun_prop
  have hint : ∀ f : FlatTorus 3 → ℝ, Continuous f → Integrable f (haar 3) := fun f hf =>
    (memLp_haar_of_continuous hf 1).integrable le_rfl
  have hr : ∀ s : ℝ, rate isLocalFrameOn_torus (torusFrame 0) constantPerturbation
      (irreducibleLine v s) = s * (∫ y, ⟪(1 : ℍ[ℝ]), irreducibleSpinor v y⟫ ∂haar 3) +
        s * s * ((∫ y, ⟪v.2.2 y, irreducibleSpinor v y⟫ ∂haar 3) +
          ∫ y, ⟪(1 : ℍ[ℝ]), Q y⟫ ∂haar 3) +
          s * s * s * ∫ y, ⟪v.2.2 y, Q y⟫ ∂haar 3 := fun s => by
    have e : ∀ y, ⟪(irreducibleLine v s).spinor y,
        spinorGradient isLocalFrameOn_torus (torusFrame 0) constantPerturbation
          (irreducibleLine v s) y⟫ =
        s * ⟪(1 : ℍ[ℝ]), irreducibleSpinor v y⟫ + s * s * (⟪v.2.2 y, irreducibleSpinor v y⟫ +
          ⟪(1 : ℍ[ℝ]), Q y⟫) + s * s * s * ⟪v.2.2 y, Q y⟫ := fun y => by
      rw [spinorGradient_irreducibleLine hv]
      show ⟪(1 : ℍ[ℝ]) + s • v.2.2 y, s • irreducibleSpinor v y + (s * s) • Q y⟫ = _
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [rate, frameVolume_torusFrame_eq_haar]
    simp only [e]
    have i1 : Integrable (fun y => ⟪(1 : ℍ[ℝ]), irreducibleSpinor v y⟫) (haar 3) :=
      hint _ (continuous_const.inner hP)
    have i2 := hint _ (hη.inner hP)
    have i3 : Integrable (fun y => ⟪(1 : ℍ[ℝ]), Q y⟫) (haar 3) :=
      hint _ (continuous_const.inner hQc)
    have i4 := hint _ (hη.inner hQc)
    rw [integral_add ((i1.const_mul s).fun_add ((i2.fun_add i3).const_mul _)) (i4.const_mul _),
      integral_add (i1.const_mul s) ((i2.fun_add i3).const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_add i2 i3]
  refine ⟨by simp [hr], ?_⟩
  simp only [hr]
  have h := hasDerivAt_id' (0 : ℝ)
  refine (((h.mul_const _).fun_add ((h.fun_mul h).mul_const _)).fun_add
    (((h.fun_mul h).fun_mul h).mul_const _)).congr_deriv ?_
  simp

/-- The derivative at the irreducible point of the vector field of the constant perturbation. -/
def irreducibleDerivative (v : Tangent (FlatTorus 3)) : Tangent (FlatTorus 3) :=
  (fun y k => deriv (fun s : ℝ => (blownGradient isLocalFrameOn_torus (torusFrame 0)
      constantPerturbation (irreducibleLine v s)).1 y k) 0,
    deriv (fun s : ℝ => (blownGradient isLocalFrameOn_torus (torusFrame 0) constantPerturbation
      (irreducibleLine v s)).2.1) 0,
    fun y => deriv (fun s : ℝ => (blownGradient isLocalFrameOn_torus (torusFrame 0)
      constantPerturbation (irreducibleLine v s)).2.2 y) 0)

/-- **The derivative of the vector field at the irreducible point.** -/
theorem irreducibleDerivative_eq (hv : IsSmoothField (v.1, v.2.2)) :
    irreducibleDerivative v =
      (fun y k => frameDeriv torusFrame (k + 1) (fun z => v.1 z (k + 2)) y -
          frameDeriv torusFrame (k + 2) (fun z => v.1 z (k + 1)) y -
          ![2 * (v.2.1 + (v.2.2 y).re), 2 * (v.2.2 y).imK, -(2 * (v.2.2 y).imJ)] k,
        ∫ y, ⟪(1 : ℍ[ℝ]), irreducibleSpinor v y⟫ ∂haar 3,
        fun y => irreducibleSpinor v y -
          (∫ y, ⟪(1 : ℍ[ℝ]), irreducibleSpinor v y⟫ ∂haar 3) • (1 : ℍ[ℝ])) := by
  obtain ⟨h0, hr⟩ := hasDerivAt_rate_irreducible hv
  have h := hasDerivAt_id' (0 : ℝ)
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · have hcomp : ∀ (s : ℝ) (i j : Fin 3), frameDeriv torusFrame i (fun z => (0 + s • v.1) z j) y =
        s * frameDeriv torusFrame i (fun z => v.1 z j) y := fun s i j => by
      rw [zero_add]
      exact frameDeriv_clm_apply torusFrame i (s • ContinuousLinearMap.id ℝ ℝ)
        ((contMDiff_pi_space.1 hv.1 j).mdifferentiableAt (by simp))
    set η := v.2.2 y with hη
    set t := v.2.1 with ht
    have e : (fun s : ℝ => (blownGradient isLocalFrameOn_torus (torusFrame 0) constantPerturbation
        (irreducibleLine v s)).1 y k) = fun s =>
        s * (frameDeriv torusFrame (k + 1) (fun z => v.1 z (k + 2)) y -
          frameDeriv torusFrame (k + 2) (fun z => v.1 z (k + 1)) y) -
        2 * (quadratic (Pi.single 0 1) ((1 + s * t) • (1 + s • η)) (Pi.single k 1)).im +
        if k = 0 then 1 else 0 := by
      funext s
      show starCurvature isLocalFrameOn_torus (torusFrame 0) (0 + s • v.1) y k -
        2 * (quadratic (direction isLocalFrameOn_torus (torusFrame 0) y)
          ((1 + s * t) • (1 + s • η)) (Pi.single k 1)).im + (if k = 0 then 1 else 0) = _
      rw [direction_torus, starCurvature_torus, hcomp, hcomp, mul_sub]
    refine ((congrArg (fun f => deriv f 0) e).trans
      (((h.mul_const _).fun_sub (hasDerivAt_im_quadratic t η k)).add_const _).deriv).trans ?_
    rw [one_mul]
  · refine ((hr.fun_mul ((h.mul_const v.2.1).const_add 1)).deriv).trans ?_
    simp [h0]
  · have e : (fun s : ℝ => (blownGradient isLocalFrameOn_torus (torusFrame 0) constantPerturbation
        (irreducibleLine v s)).2.2 y) = fun s =>
        s • irreducibleSpinor v y + (s * s) • (1 / 2 : ℝ) • (imQ (v.1 y) * v.2.2 y * unitI) -
          rate isLocalFrameOn_torus (torusFrame 0) constantPerturbation
            (irreducibleLine v s) • (1 + s • v.2.2 y) := by
      funext s
      rw [← spinorGradient_irreducibleLine hv]
      rfl
    refine ((congrArg (fun f => deriv f 0) e).trans
      (((h.smul_const _).fun_add ((h.fun_mul h).smul_const _)).fun_sub
        (hr.fun_smul ((h.smul_const _).const_add 1))).deriv).trans ?_
    simp [h0]

/-- The infinitesimal action of `i f` at the irreducible point in coordinates. -/
theorem gaugeDirection_irreduciblePoint (f : FlatTorus 3 → ℝ) :
    gaugeDirection (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
        irreduciblePoint f =
      (fun y k => -2 * frameDeriv torusFrame k f y, 0, fun y => f y • -unitI) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  simp [gaugeDirection, irreduciblePoint, spinorSMul, direction_torus, unitI]

/-- The derivative along a coordinate field of a combination of three functions. -/
theorem frameDeriv_torusFrame_combination {p q r : FlatTorus 3 → ℝ}
    (hp : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ p) (hq : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ q)
    (hr : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ r) (α β γ : ℝ) (i : Fin 3) (y : FlatTorus 3) :
    frameDeriv torusFrame i (fun z => α * p z + β * q z + γ * r z) y =
      α * frameDeriv torusFrame i p y + β * frameDeriv torusFrame i q y +
        γ * frameDeriv torusFrame i r y := by
  have hm : ∀ (α : ℝ) {p : FlatTorus 3 → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ p →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun z => α * p z) y ∧
        frameDeriv torusFrame i (fun z => α * p z) y = α * frameDeriv torusFrame i p y :=
    fun α p hp => ⟨(contMDiff_const.mul hp).mdifferentiableAt (by simp),
      frameDeriv_clm_apply torusFrame i (α • ContinuousLinearMap.id ℝ ℝ)
        (hp.mdifferentiableAt (by simp))⟩
  have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun z => α * p z + β * q z) y :=
    (hm α hp).1.add (hm β hq).1
  rw [frameDeriv_fun_add torusFrame i hs (hm γ hr).1,
    frameDeriv_fun_add torusFrame i (hm α hp).1 (hm β hq).1, (hm α hp).2, (hm β hq).2,
    (hm γ hr).2]

/-- The linearised equations in components: with the connection eliminated the components of the
spinor satisfy `Δ h = h`. -/
theorem eq_zero_of_irreducible_system {A B C E f : FlatTorus 3 → ℝ} {b : FlatTorus 3 → Fin 3 → ℝ}
    {t : ℝ} (hA : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ A) (hB : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ B)
    (hC : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ C) (hE : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ E)
    (h0 : ∀ y, b y 0 = 2 * frameDeriv torusFrame 0 B y + 2 * frameDeriv torusFrame 1 C y +
      2 * frameDeriv torusFrame 2 E y)
    (h1 : ∀ y, b y 1 = 2 * frameDeriv torusFrame 1 B y + -2 * frameDeriv torusFrame 0 C y +
      -2 * frameDeriv torusFrame 2 A y)
    (h2 : ∀ y, b y 2 = 2 * frameDeriv torusFrame 2 B y + 2 * frameDeriv torusFrame 1 A y +
      -2 * frameDeriv torusFrame 0 E y)
    (hf : ∀ y, f y = 1 * frameDeriv torusFrame 0 A y + 1 * frameDeriv torusFrame 1 E y +
      -1 * frameDeriv torusFrame 2 C y)
    (h : ∀ y k, frameDeriv torusFrame (k + 1) (fun z => b z (k + 2)) y -
      frameDeriv torusFrame (k + 2) (fun z => b z (k + 1)) y -
        ![2 * (t + A y), 2 * E y, -(2 * C y)] k = -2 * frameDeriv torusFrame k f y) :
    (∀ y, A y = -t) ∧ (∀ y, C y = 0) ∧ ∀ y, E y = 0 := by
  have hD : ∀ {p : FlatTorus 3 → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ p → ∀ i,
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (frameDeriv torusFrame i p) := contMDiff_frameDeriv_torusFrame
  have hs : ∀ {p : FlatTorus 3 → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ p → ∀ i j y,
      frameDeriv torusFrame i (frameDeriv torusFrame j p) y =
        frameDeriv torusFrame j (frameDeriv torusFrame i p) y := fun hp i j y =>
    frameDeriv_torusFrame_comm (contDiff_comp_proj_of_contMDiff hp) i j y
  have e0 : (fun z => b z 0) = _ := funext h0
  have e1 : (fun z => b z 1) = _ := funext h1
  have e2 : (fun z => b z 2) = _ := funext h2
  have ef : f = _ := funext hf
  have k0 := fun y => h y 0
  have k1 := fun y => h y 1
  have k2 := fun y => h y 2
  simp only [Fin.isValue, zero_add, e0, e1, e2, ef, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    frameDeriv_torusFrame_combination (hD hB _) (hD hC _) (hD hE _),
    frameDeriv_torusFrame_combination (hD hB _) (hD hC _) (hD hA _),
    frameDeriv_torusFrame_combination (hD hB _) (hD hA _) (hD hE _),
    frameDeriv_torusFrame_combination (hD hA _) (hD hE _) (hD hC _)] at k0 k1 k2
  have hAt : ∀ i, frameDeriv torusFrame i (fun y => t + A y) = frameDeriv torusFrame i A :=
    fun i => funext fun y => by
      rw [frameDeriv_fun_add torusFrame i mdifferentiableAt_const (hA.mdifferentiableAt (by simp)),
        frameDeriv_fun_const, zero_add]
  refine ⟨fun y => ?_, eq_zero_of_laplace_eq_self hC fun y => ?_,
    eq_zero_of_laplace_eq_self hE fun y => ?_⟩
  · have := eq_zero_of_laplace_eq_self (h := fun y => t + A y) (contMDiff_const.add hA)
      (fun y => by
        simp only [hAt, Fin.sum_univ_three]
        linarith [k0 y, hs hB 1 2 y, hs hE 1 0 y, hs hC 2 0 y]) y
    linarith
  · rw [Fin.sum_univ_three]
    linarith [k2 y, hs hB 0 1 y, hs hA 0 2 y, hs hE 1 2 y]
  · rw [Fin.sum_univ_three]
    linarith [k1 y, hs hB 0 2 y, hs hA 0 1 y, hs hC 1 2 y]

/-- **The critical point is non-degenerate**: a tangent variation with its image in the direction
of the gauge orbit is itself in this direction. -/
theorem exists_eq_gaugeDirection_of_irreducibleDerivative (hv : IsSmoothField (v.1, v.2.2))
    (ho : ∫ y, ⟪(1 : ℍ[ℝ]), v.2.2 y⟫ ∂haar 3 = 0) {f : FlatTorus 3 → ℝ}
    (h : irreducibleDerivative v = gaugeDirection (e := torusFrame (d := 3)) isLocalFrameOn_torus
      (torusFrame 0) irreduciblePoint f) :
    ∃ g : FlatTorus 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g ∧ v = gaugeDirection (e := torusFrame (d := 3))
      isLocalFrameOn_torus (torusFrame 0) irreduciblePoint g := by
  rw [irreducibleDerivative_eq hv, gaugeDirection_irreduciblePoint] at h
  have h1 : ∀ y k, _ := fun y k => congrFun (congrFun (congrArg Prod.fst h) y) k
  have h2 : ∫ y, ⟪(1 : ℍ[ℝ]), irreducibleSpinor v y⟫ ∂haar 3 = 0 := congrArg (fun w => w.2.1) h
  have h3 : ∀ y, irreducibleSpinor v y = f y • -unitI := fun y => by
    have := congrFun (congrArg (fun w => w.2.2) h) y
    simpa [h2] using this
  have hcomp : ∀ q : ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun y => ⟪q, v.2.2 y⟫) ∧
      ∀ i y, ⟪q, frameDeriv torusFrame i v.2.2 y⟫ =
        frameDeriv torusFrame i (fun z => ⟪q, v.2.2 z⟫) y := fun q =>
    ⟨(innerSL ℝ q).contMDiff.comp hv.2, fun i y =>
      (frameDeriv_clm_apply torusFrame i (innerSL ℝ q) (hv.2.mdifferentiableAt (by simp))).symm⟩
  obtain ⟨hA, dA⟩ := hcomp 1
  obtain ⟨hB, dB⟩ := hcomp unitI
  obtain ⟨hC, dC⟩ := hcomp unitJ
  obtain ⟨hE, dE⟩ := hcomp (imQ (Pi.single 2 1))
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, unitI, unitJ, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    at hA dA hB dB hC dC hE dE
  simp at hA dA hB dB hC dC hE dE
  have hre := fun y => congrArg (fun x : ℍ[ℝ] => x.re) (h3 y)
  have hi := fun y => congrArg (fun x : ℍ[ℝ] => x.imI) (h3 y)
  have hj := fun y => congrArg (fun x : ℍ[ℝ] => x.imJ) (h3 y)
  have hk := fun y => congrArg (fun x : ℍ[ℝ] => x.imK) (h3 y)
  simp [irreducibleSpinor, Fin.sum_univ_three, unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK, dA, dB,
    dC, dE] at hre hi hj hk
  obtain ⟨h4, h5, h6⟩ := eq_zero_of_irreducible_system (b := v.1) (t := v.2.1) (f := f) hA hB hC hE
    (fun y => by linarith [hre y]) (fun y => by linarith [hk y]) (fun y => by linarith [hj y])
    (fun y => by linarith [hi y]) h1
  have ht : v.2.1 = 0 := by
    have e : (fun y => ⟪(1 : ℍ[ℝ]), v.2.2 y⟫) = fun _ => -v.2.1 := funext fun y => by
      simp [Quaternion.inner_def, h4 y]
    rw [e] at ho
    simpa using ho
  refine ⟨fun y => -(v.2.2 y).imI, hB.neg, ?_⟩
  have hBn : ∀ k y, frameDeriv torusFrame k (fun y => -(v.2.2 y).imI) y =
      -frameDeriv torusFrame k (fun y => (v.2.2 y).imI) y := fun k y =>
    frameDeriv_clm_apply torusFrame k (-ContinuousLinearMap.id ℝ ℝ) (hB.mdifferentiableAt (by simp))
  rw [gaugeDirection_irreduciblePoint]
  simp only [h4, h5, h6, frameDeriv_fun_const] at hre hj hk
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ht (funext fun y => ?_))
  · refine Eq.trans ?_ (congrArg (-2 * ·) (hBn k y)).symm
    match k with
    | 0 => linarith [hre y]
    | 1 => linarith [hk y]
    | 2 => linarith [hj y]
  · ext <;> simp [h4, h5, h6, ht, unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

end MonopoleFloer
