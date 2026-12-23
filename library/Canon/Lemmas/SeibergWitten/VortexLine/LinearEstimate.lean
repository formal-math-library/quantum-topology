/-
The linear estimate near a vortex along a line.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.LowerBound
import Canon.Lemmas.SeibergWitten.VortexLine.Basic
import Canon.Lemmas.SeibergWitten.VortexLine.Family
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.VortexLine.LinearEstimate.Basic

/-!
# The linear estimate along a line

The linear part of the Seiberg-Witten equations near a vortex along a closed orbit is bounded below
up to the part of a field along the zero modes of the vortex, and the derivative of the vortex along
the line is a variable of its own. In the squares of the equations the mixed terms are derivatives
along the line: their integral over a period is zero.

## Main result

* `SeibergWitten.VortexLine.exists_le_line`: the estimate.
-/

open Complex MeasureTheory Metric Set SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexLine

/-- The squares of the two linear expressions. -/
theorem norm_sq_line {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (a b d e m : V)
    (ρ : ℝ) :
    ‖I • a + (ρ : ℂ) • b + m‖ ^ 2 + ‖(ρ : ℂ) • d - I • e‖ ^ 2 =
      ‖a‖ ^ 2 + ‖e‖ ^ 2 + ρ ^ 2 * (‖b‖ ^ 2 + ‖d‖ ^ 2) + ‖m‖ ^ 2 +
        (2 * (I * inner ℂ m a + ρ * inner ℂ m b) -
          2 * ρ * I * (inner ℂ a b + inner ℂ d e)).re := by
  rw [norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ),
    inner_re_symm (I • a + (ρ : ℂ) • b)]
  simp only [norm_smul, inner_add_right, inner_smul_left, inner_smul_right, conj_I, conj_ofReal,
    norm_I, norm_real, mul_pow, Real.norm_eq_abs, sq_abs, RCLike.re_to_complex]
  simp
  ring

variable {κ : ℝ} {q α : ℂ → ℂ} {n : ℕ} {x y : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {R : ℝ}

section Parameters

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {x y : P → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The components of a smooth family of pairs with parameters in a normed space. -/
private theorem contDiff_apply_parameters (hx : ContDiff ℝ ∞ fun p : P × ℂ => x p.1 p.2)
    (i : Fin 2) : ContDiff ℝ ∞ fun p : P × ℂ => x p.1 p.2 i :=
  ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hx

/-- Two smooth functions with parameters in a normed space are a smooth family of pairs. -/
private theorem contDiff_pair_parameters {f g : P × ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun p => (!₂[f p, g p] : EuclideanSpace ℂ (Fin 2)) := by
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm.contDiff).comp
    (contDiff_pi.2 fun i => ?_)
  fin_cases i <;> assumption

/-- The linearised vortex equation of a smooth family. -/
theorem contDiff_linearised_family (hq : ContDiff ℝ ∞ q) (hα : ContDiff ℝ ∞ α)
    (hx : ContDiff ℝ ∞ fun p : P × ℂ => x p.1 p.2) :
    ContDiff ℝ ∞ fun p : P × ℂ => linearised κ q α (x p.1) p.2 := by
  have h := contDiff_apply_parameters hx
  have hα' : ContDiff ℝ ∞ fun p : P × ℂ => α p.2 := hα.comp contDiff_snd
  have hq' : ContDiff ℝ ∞ fun p : P × ℂ => q p.2 := hq.comp contDiff_snd
  exact contDiff_pair_parameters
    ((contDiff_const.mul (contDiff_wirtinger_family (η := fun t z => x t z 0) (h 0)).1).add
      ((contDiff_const.mul (conjCLE.contDiff.comp hα')).mul (h 1)))
    (((contDiff_const.mul (contDiff_wirtinger_family (η := fun t z => x t z 1) (h 1)).2).sub
      ((contDiff_const.mul hq').mul (h 1))).sub ((contDiff_const.mul hα').mul (h 0)))

/-- The formal adjoint of a smooth family. -/
theorem contDiff_adjointLinearised_family (hq : ContDiff ℝ ∞ q) (hα : ContDiff ℝ ∞ α)
    (hy : ContDiff ℝ ∞ fun p : P × ℂ => y p.1 p.2) :
    ContDiff ℝ ∞ fun p : P × ℂ => adjointLinearised κ q α (y p.1) p.2 := by
  have h := contDiff_apply_parameters hy
  have hα' : ContDiff ℝ ∞ fun p : P × ℂ => α p.2 := hα.comp contDiff_snd
  have hq' : ContDiff ℝ ∞ fun p : P × ℂ => q p.2 := hq.comp contDiff_snd
  exact contDiff_pair_parameters
    ((contDiff_const.mul (contDiff_wirtinger_family (η := fun t z => y t z 0) (h 0)).2).neg.add
      ((contDiff_const.mul (conjCLE.contDiff.comp hα')).mul (h 1)))
    (((contDiff_const.mul (contDiff_wirtinger_family (η := fun t z => y t z 1) (h 1)).1).sub
      ((contDiff_const.mul (conjCLE.contDiff.comp hq')).mul (h 1))).neg.sub
        ((contDiff_const.mul hα').mul (h 0)))

end Parameters

section Squares

variable {a b d e m : ℂ → EuclideanSpace ℂ (Fin 2)} (ha : MemLp a 2) (hb : MemLp b 2)
  (hd : MemLp d 2) (he : MemLp e 2) (hm : MemLp m 2)
include ha hb hd he hm

/-- The integral of the squares of the two linear expressions. -/
theorem integral_norm_sq_line_add (hmb : ∫ z, inner ℂ (m z) (b z) = 0) (ρ : ℝ) :
    ∫ z, (‖I • a z + (ρ : ℂ) • b z + m z‖ ^ 2 + ‖(ρ : ℂ) • d z - I • e z‖ ^ 2) =
      (∫ z, ‖a z‖ ^ 2) + (∫ z, ‖e z‖ ^ 2) + ρ ^ 2 * ((∫ z, ‖b z‖ ^ 2) + ∫ z, ‖d z‖ ^ 2) +
        (∫ z, ‖m z‖ ^ 2) + (2 * I * ∫ z, inner ℂ (m z) (a z)).re -
          (2 * ρ * I * ((∫ z, inner ℂ (a z) (b z)) + ∫ z, inner ℂ (d z) (e z))).re := by
  have h1 : MemLp (I • a + (ρ : ℂ) • b + m) 2 :=
    ((ha.const_smul I).add (hb.const_smul _)).add hm
  have h2 : MemLp ((ρ : ℂ) • d - I • e) 2 := (hd.const_smul _).sub (he.const_smul I)
  have h3 := norm_sq_line (ha.toLp a) (hb.toLp b) (hd.toLp d) (he.toLp e) (hm.toLp m) ρ
  rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul,
    ← MemLp.toLp_const_smul, ← MemLp.toLp_add, ← MemLp.toLp_add, ← MemLp.toLp_sub] at h3
  simp only [norm_toLp_sq, inner_toLp, hmb] at h3
  refine (integral_add ((memLp_two_iff_integrable_sq_norm h1.1).1 h1)
    ((memLp_two_iff_integrable_sq_norm h2.1).1 h2)).trans (h3.trans ?_)
  simp only [mul_zero, add_zero, sub_re, ← mul_assoc]
  ring

/-- The integral of the squares if `m` is orthogonal to the other two terms. -/
theorem integral_norm_sq_line (hma : ∫ z, inner ℂ (m z) (a z) = 0)
    (hmb : ∫ z, inner ℂ (m z) (b z) = 0) (ρ : ℝ) :
    ∫ z, (‖I • a z + (ρ : ℂ) • b z + m z‖ ^ 2 + ‖(ρ : ℂ) • d z - I • e z‖ ^ 2) =
      (∫ z, ‖a z‖ ^ 2) + (∫ z, ‖e z‖ ^ 2) + ρ ^ 2 * ((∫ z, ‖b z‖ ^ 2) + ∫ z, ‖d z‖ ^ 2) +
        (∫ z, ‖m z‖ ^ 2) -
          (2 * ρ * I * ((∫ z, inner ℂ (a z) (b z)) + ∫ z, inner ℂ (d z) (e z))).re := by
  rw [integral_norm_sq_line_add ha hb hd he hm hmb, hma, mul_zero, zero_re, add_zero]

end Squares

/-- The coefficients of a zero mode are bounded by its square mean. -/
theorem exists_le_integral_norm_sq_sum (m : Module.Basis (Fin n) ℂ (zeroModes κ q α)) :
    ∃ c, 0 < c ∧ (∀ w : Fin n → ℂ,
      c * ‖w‖ ^ 2 ≤ ∫ z, ‖∑ j, w j • (m j : ℂ → EuclideanSpace ℂ (Fin 2)) z‖ ^ 2) ∧
      Continuous fun w : Fin n → ℂ =>
        ∫ z, ‖∑ j, w j • (m j : ℂ → EuclideanSpace ℂ (Fin 2)) z‖ ^ 2 := by
  let T : zeroModes κ q α →ₗ[ℂ] Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℂ) :=
    { toFun := fun e => e.2.2.1.toLp e
      map_add' := fun e f => MemLp.toLp_add _ _
      map_smul' := fun a e => MemLp.toLp_const_smul _ _ }
  have hT (e : zeroModes κ q α) (he : T e = 0) : e = 0 := by
    have h1 : (e : ℂ → EuclideanSpace ℂ (Fin 2)) =ᵐ[volume] 0 := (MemLp.toLp_eq_toLp_iff e.2.2.1
      MemLp.zero').1 (he.trans (MemLp.toLp_zero _).symm)
    exact Subtype.ext ((Continuous.ae_eq_iff_eq volume e.2.1.continuous continuous_const).1 h1)
  let L := T ∘ₗ m.equivFun.symm.toLinearMap
  have hL : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot'.2 fun w hw =>
    m.equivFun.symm.map_eq_zero_iff.1 (hT _ hw)
  obtain ⟨K, hK, h1⟩ := L.exists_antilipschitzWith hL
  have h2 (w : Fin n → ℂ) : ∫ z, ‖∑ j, w j • (m j : ℂ → EuclideanSpace ℂ (Fin 2)) z‖ ^ 2 =
      ‖L w‖ ^ 2 := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
      (norm_toLp_sq (m.equivFun.symm w).2.2.1).symm
    simp [Module.Basis.equivFun_symm_apply]
  refine ⟨(K : ℝ)⁻¹ ^ 2, by positivity, fun w => ?_, ?_⟩
  · rw [h2, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [inv_mul_le_iff₀ (by positivity)]
    simpa using h1.le_mul_dist w 0
  · simp only [h2]
    exact (L.continuous_of_finiteDimensional.norm).pow 2

/-- A continuous family of zero modes of a vortex. -/
structure IsModePath (κ : ℝ) (q α : ℂ → ℂ) (f : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) : Prop where
  mem_zeroModes (t : ℝ) : f t ∈ zeroModes κ q α
  continuous : Continuous fun p : ℝ × ℂ => f p.1 p.2
  continuous_integral : Continuous fun t => ∫ z, ‖f t z‖ ^ 2

theorem IsModePath.const_smul {f : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hf : IsModePath κ q α f)
    (c : ℂ) : IsModePath κ q α fun t z => c • f t z where
  mem_zeroModes t := (zeroModes κ q α).smul_mem c (hf.mem_zeroModes t)
  continuous := hf.continuous.const_smul c
  continuous_integral := by
    simpa only [norm_smul, mul_pow, integral_const_mul] using
      hf.continuous_integral.const_mul (‖c‖ ^ 2)

theorem IsModePath.of_basis (m : Module.Basis (Fin n) ℂ (zeroModes κ q α)) {s : ℝ → Fin n → ℂ}
    (hs : Continuous s) :
    IsModePath κ q α fun t => ∑ j, s t j • (m j : ℂ → EuclideanSpace ℂ (Fin 2)) where
  mem_zeroModes t := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (m j).2
  continuous := by
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact continuous_finsetSum _ fun j _ => ((continuous_apply j).comp
      (hs.comp continuous_fst)).smul ((m j).2.1.continuous.comp continuous_snd)
  continuous_integral := by
    obtain ⟨c, -, -, h⟩ := exists_le_integral_norm_sq_sum m
    simpa only [Finset.sum_apply, Pi.smul_apply, Function.comp_def] using h.comp hs

/-- **The linear estimate near a vortex along a closed orbit**, with one constant for all lengths
`l` of the orbit and all scales `ρ`, up to the part `P` along the zero modes. -/
theorem exists_le_line (h : IsVortex κ q α) (hκ : 0 < κ) :
    ∃ c, 0 < c ∧ ∀ (ρ l R : ℝ) (x y f : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) (P : ℝ → ℝ), 0 < ρ →
      0 < l → ContDiff ℝ ∞ (fun p : ℝ × ℂ => x p.1 p.2) →
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => y p.1 p.2) → IsModePath κ q α f → (∀ t, x (t + l) = x t) →
      (∀ t, y (t + l) = y t) → (∀ t z, R ≤ ‖z‖ → x t z = 0 ∧ y t z = 0) → Continuous P →
      (∀ t, 0 ≤ P t) → (∀ t, ∀ e ∈ zeroModes κ q α, ρ ^ 2 * ‖∫ z, inner ℂ (e z) (x t z)‖ ^ 2 +
        ‖∫ z, inner ℂ (e z) (deriv (fun s => x s z) t)‖ ^ 2 ≤ P t * ∫ z, ‖e z‖ ^ 2) →
      c * ∫ t in 0..l, ((∫ z, ‖f t z‖ ^ 2) + ∫ z, (‖deriv (fun s => x s z) t‖ ^ 2 +
          ‖deriv (fun s => y s z) t‖ ^ 2 + ρ ^ 2 * (‖x t z‖ ^ 2 + ‖y t z‖ ^ 2 +
            ‖fderiv ℝ (fun w => x t w 0) z‖ ^ 2 + ‖del q (fun w => x t w 1) z‖ ^ 2 +
            ‖dbar q (fun w => x t w 1) z‖ ^ 2 + ‖fderiv ℝ (fun w => y t w 0) z‖ ^ 2 +
            ‖del q (fun w => y t w 1) z‖ ^ 2 + ‖dbar q (fun w => y t w 1) z‖ ^ 2))) ≤
        (∫ t in 0..l, ∫ z, (‖I • deriv (fun s => x s z) t +
            (ρ : ℂ) • adjointLinearised κ q α (y t) z + f t z‖ ^ 2 +
          ‖(ρ : ℂ) • linearised κ q α (x t) z - I • deriv (fun s => y s z) t‖ ^ 2)) +
        ∫ t in 0..l, P t := by
  obtain ⟨c₁, hc₁, h₁⟩ := h.exists_le_adjointLinearised hκ
  obtain ⟨c₂, hc₂, h₂⟩ := exists_le_linearised hκ (∫ z, (1 - ‖α z‖ ^ 2))
  set c := min (1 / 2) (min (c₁ / 2) (c₂ / 2)) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c / 3, by positivity, fun ρ l R x y f P hρ hl hx hy hf hxl hyl h0 hPc hP0 hP => ?_⟩
  have hfm := hf.mem_zeroModes
  have hq := h.contDiff_connection
  have hα := h.contDiff_section
  -- the members of the families
  have hxt := fun t => contDiff_slice hx t
  have hyt := fun t => contDiff_slice hy t
  set A : ℝ × ℂ → EuclideanSpace ℂ (Fin 2) := fun p => deriv (fun s => x s p.2) p.1
  set E : ℝ × ℂ → EuclideanSpace ℂ (Fin 2) := fun p => deriv (fun s => y s p.2) p.1
  set B : ℝ × ℂ → EuclideanSpace ℂ (Fin 2) := fun p => adjointLinearised κ q α (y p.1) p.2
  set D : ℝ × ℂ → EuclideanSpace ℂ (Fin 2) := fun p => linearised κ q α (x p.1) p.2
  have hA : ContDiff ℝ ∞ A := contDiff_deriv hx
  have hE : ContDiff ℝ ∞ E := contDiff_deriv hy
  have hB : ContDiff ℝ ∞ B := contDiff_adjointLinearised_family hq hα hy
  have hD : ContDiff ℝ ∞ D := contDiff_linearised_family hq hα hx
  have hxc : ∀ t, HasCompactSupport (x t) := fun t =>
    .intro (isCompact_closedBall 0 R) fun z hz =>
      (h0 t z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le).1
  have hyc : ∀ t, HasCompactSupport (y t) := fun t =>
    .intro (isCompact_closedBall 0 R) fun z hz =>
      (h0 t z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le).2
  have hA0 : ∀ t z, R + 1 ≤ ‖z‖ → A (t, z) = 0 := fun t z hz => by
    simp only [A, fun s => (h0 s z (by linarith)).1, deriv_const]
  have hE0 : ∀ t z, R + 1 ≤ ‖z‖ → E (t, z) = 0 := fun t z hz => by
    simp only [E, fun s => (h0 s z (by linarith)).2, deriv_const]
  have hev : ∀ z : ℂ, R + 1 ≤ ‖z‖ → ∀ᶠ w in 𝓝 z, R ≤ ‖w‖ := fun z hz =>
    (continuous_norm.continuousAt.eventually (lt_mem_nhds (by linarith : R < ‖z‖))).mono
      fun w hw => hw.le
  have hB0 : ∀ t z, R + 1 ≤ ‖z‖ → B (t, z) = 0 := fun t z hz =>
    (linearised_of_eventuallyEq_zero ((hev z hz).mono fun w hw => (h0 t w hw).2)).2
  have hD0 : ∀ t z, R + 1 ≤ ‖z‖ → D (t, z) = 0 := fun t z hz =>
    (linearised_of_eventuallyEq_zero ((hev z hz).mono fun w hw => (h0 t w hw).1)).1
  have hLp : ∀ {F : ℝ × ℂ → EuclideanSpace ℂ (Fin 2)}, ContDiff ℝ ∞ F →
      (∀ t z, R + 1 ≤ ‖z‖ → F (t, z) = 0) → ∀ t, MemLp (fun z => F (t, z)) 2 := fun {F} hF h0 t =>
    (hF.continuous.comp (by fun_prop : Continuous fun z : ℂ => (t, z))).memLp_of_hasCompactSupport
      (.intro (isCompact_closedBall 0 (R + 1)) fun z hz =>
        h0 t z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le)
  -- the parts along the zero modes
  have hxA : ∀ t z, HasDerivAt (fun s => x s z) (A (t, z)) t := fun t z =>
    (hasDerivAt_time hx t z).differentiableAt.hasDerivAt
  have hmB : ∀ t, ∫ z, inner ℂ (f t z) (B (t, z)) = 0 := fun t => by
    refine (integral_inner_linearised hq hα (hfm t).1 (hyt t) (.inr (hyc t))).symm.trans ?_
    simp [(hfm t).2.2]
  set τ : ℝ → ℂ := fun t => ∫ z, inner ℂ (f t z) (A (t, z))
  have hτc : Continuous τ := continuous_integral (F := fun p => inner ℂ (f p.1 p.2) (A p))
    (R := R + 1) (hf.continuous.inner hA.continuous) fun t z hz => by
      rw [hA0 t z hz, inner_zero_right]
  -- the mixed terms are a derivative
  set G : ℝ → ℂ := fun t => (∫ z, inner ℂ (A (t, z)) (B (t, z))) +
    ∫ z, inner ℂ (D (t, z)) (E (t, z)) with hG
  have hGc : Continuous G :=
    (continuous_integral (hA.inner ℂ hB).continuous
      fun t z hz => by rw [hA0 t z hz, inner_zero_left]).add
    (continuous_integral (hD.inner ℂ hE).continuous
      fun t z hz => by rw [hD0 t z hz, inner_zero_left])
  have hG0 : ∫ t in 0..l, G t = 0 := by
    have h3 : ∀ t, HasDerivAt (fun t => ∫ z, inner ℂ (x t z) (B (t, z))) (G t) t := fun t => by
      have h4 := hasDerivAt_integral (R := R) (hx.inner ℂ hB)
        (fun t z hz => by rw [(h0 t z hz).1, inner_zero_left]) t
      have h5 : ∀ z, deriv (fun s => inner ℂ (x s z) (B (s, z))) t =
          inner ℂ (x t z) (adjointLinearised κ q α (fun w => E (t, w)) z) +
            inner ℂ (A (t, z)) (B (t, z)) := fun z =>
        ((hxA t z).inner ℂ (hasDerivAt_adjointLinearised hy t z)).deriv
      simp only [h5] at h4
      have h6 : ContDiff ℝ ∞ fun w => E (t, w) :=
        hE.comp (by fun_prop : ContDiff ℝ ∞ fun w => (t, w))
      have h7 : ∀ {F : ℂ → ℂ}, Continuous F → (∀ z, R + 1 ≤ ‖z‖ → F z = 0) → Integrable F :=
        fun {F} hF h0 => hF.integrable_of_hasCompactSupport
          (.intro (isCompact_closedBall 0 (R + 1)) fun z hz =>
            h0 z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le)
      have h8 : Integrable fun z => inner ℂ (x t z)
          (adjointLinearised κ q α (fun w => E (t, w)) z) :=
        h7 ((hxt t).continuous.inner (contDiff_adjointLinearised hq hα h6).continuous)
          fun z hz => by rw [(h0 t z (by linarith)).1, inner_zero_left]
      have h9 : Integrable fun z => inner ℂ (A (t, z)) (B (t, z)) :=
        h7 ((hA.inner ℂ hB).continuous.comp (by fun_prop : Continuous fun z : ℂ => (t, z)))
          fun z hz => by rw [hA0 t z hz, inner_zero_left]
      rwa [integral_add h8 h9, ← integral_inner_linearised hq hα (hxt t) h6 (.inl (hxc t)),
        add_comm] at h4
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h3 t)
      (hGc.intervalIntegrable _ _), sub_eq_zero]
    simp only [B, show x l = x 0 by simpa using hxl 0, show y l = y 0 by simpa using hyl 0]
  set Q : ℝ → ℝ := fun t => (∫ z, ‖A (t, z)‖ ^ 2) + (∫ z, ‖E (t, z)‖ ^ 2) +
    ρ ^ 2 * ((∫ z, ‖B (t, z)‖ ^ 2) + ∫ z, ‖D (t, z)‖ ^ 2) + ∫ z, ‖f t z‖ ^ 2 with hQ
  have hn : ∀ {F : ℝ × ℂ → EuclideanSpace ℂ (Fin 2)}, ContDiff ℝ ∞ F →
      (∀ t z, R + 1 ≤ ‖z‖ → F (t, z) = 0) → Continuous fun t => ∫ z, ‖F (t, z)‖ ^ 2 :=
    fun {F} hF h0 => continuous_integral (F := fun p => ‖F p‖ ^ 2) (R := R + 1)
      (hF.continuous.norm.pow 2) fun t z hz => by simp [h0 t z hz]
  have hQc : Continuous fun t => Q t + (2 * I * τ t).re :=
    ((((hn hA hA0).add (hn hE hE0)).add (((hn hB hB0).add (hn hD hD0)).const_mul _)).add
      hf.continuous_integral).add (continuous_re.comp (continuous_const.mul hτc))
  have hRHS : ∫ t in 0..l, ∫ z, (‖I • A (t, z) + (ρ : ℂ) • B (t, z) + f t z‖ ^ 2 +
      ‖(ρ : ℂ) • D (t, z) - I • E (t, z)‖ ^ 2) = ∫ t in 0..l, (Q t + (2 * I * τ t).re) := by
    simp only [fun t => integral_norm_sq_line_add (hLp hA hA0 t) (hLp hB hB0 t) (hLp hD hD0 t)
      (hLp hE hE0 t) (hfm t).2.1 (hmB t) ρ]
    have h3 : Continuous fun t => 2 * ρ * I * G t := continuous_const.mul hGc
    have h4 : ∫ t in 0..l, (2 * ρ * I * G t).re = 0 :=
      (reCLM.intervalIntegral_comp_comm (h3.intervalIntegrable 0 l)).trans (by
        rw [intervalIntegral.integral_const_mul, hG0, mul_zero, map_zero])
    refine (intervalIntegral.integral_sub (hQc.intervalIntegrable 0 l)
      ((continuous_re.comp h3).intervalIntegrable 0 l)).trans ?_
    rw [show ∫ t in 0..l, (re ∘ fun t => 2 * ρ * I * G t) t = 0 from h4, sub_zero]
  have hPc' : Continuous fun t => 3 * P t := hPc.const_mul _
  have hN0 : 0 ≤ ∫ t in 0..l, (Q t + (2 * I * τ t).re) := hRHS ▸
    intervalIntegral.integral_nonneg hl.le fun t _ => integral_nonneg fun z => by positivity
  suffices hs : c * ∫ t in 0..l, ((∫ z, ‖f t z‖ ^ 2) + ∫ z, (‖A (t, z)‖ ^ 2 + ‖E (t, z)‖ ^ 2 +
      ρ ^ 2 * (‖x t z‖ ^ 2 + ‖y t z‖ ^ 2 +
        ‖fderiv ℝ (fun w => x t w 0) z‖ ^ 2 + ‖del q (fun w => x t w 1) z‖ ^ 2 +
        ‖dbar q (fun w => x t w 1) z‖ ^ 2 + ‖fderiv ℝ (fun w => y t w 0) z‖ ^ 2 +
        ‖del q (fun w => y t w 1) z‖ ^ 2 + ‖dbar q (fun w => y t w 1) z‖ ^ 2))) ≤
      (∫ t in 0..l, (Q t + (2 * I * τ t).re)) + ∫ t in 0..l, 3 * P t by
    rw [intervalIntegral.integral_const_mul] at hs
    rw [hRHS]
    linarith
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hQc.intervalIntegrable 0 l) (hPc'.intervalIntegrable 0 l),
    intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hl.le]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity)
    (((hQc.add hPc').integrableOn_Icc).mono_set Ioc_subset_Icc_self) (ae_of_all _ fun t => ?_)
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hx1 := h₂ h le_rfl (hxt t) (hxc t) (div_nonneg (hP0 t) hρ2.le) fun e he => by
    rw [div_mul_eq_mul_div, le_div_iff₀' hρ2]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (hP t e he)
  have hy1 := h₁ (y t) (hyt t) (hyc t)
  have iA := (memLp_two_iff_integrable_sq_norm (hLp hA hA0 t).1).1 (hLp hA hA0 t)
  have iE := (memLp_two_iff_integrable_sq_norm (hLp hE hE0 t).1).1 (hLp hE hE0 t)
  have iX := integrable_graph hq (hxt t) (hxc t)
  have iY := integrable_graph hq (hyt t) (hyc t)
  set X : ℂ → ℝ := fun z => ‖x t z‖ ^ 2 + ‖wirtinger (fun w => x t w 0) z‖ ^ 2 +
      ‖wirtingerBar (fun w => x t w 0) z‖ ^ 2 + ‖del q (fun w => x t w 1) z‖ ^ 2 +
      ‖dbar q (fun w => x t w 1) z‖ ^ 2 with hX
  set Y : ℂ → ℝ := fun z => ‖y t z‖ ^ 2 + ‖wirtinger (fun w => y t w 0) z‖ ^ 2 +
      ‖wirtingerBar (fun w => y t w 0) z‖ ^ 2 + ‖del q (fun w => y t w 1) z‖ ^ 2 +
      ‖dbar q (fun w => y t w 1) z‖ ^ 2 with hY
  have h3 : ∫ z, (‖A (t, z)‖ ^ 2 + ‖E (t, z)‖ ^ 2 + ρ ^ 2 * (‖x t z‖ ^ 2 + ‖y t z‖ ^ 2 +
      ‖fderiv ℝ (fun w => x t w 0) z‖ ^ 2 + ‖del q (fun w => x t w 1) z‖ ^ 2 +
      ‖dbar q (fun w => x t w 1) z‖ ^ 2 + ‖fderiv ℝ (fun w => y t w 0) z‖ ^ 2 +
      ‖del q (fun w => y t w 1) z‖ ^ 2 + ‖dbar q (fun w => y t w 1) z‖ ^ 2)) ≤
      (∫ z, ‖A (t, z)‖ ^ 2) + (∫ z, ‖E (t, z)‖ ^ 2) + 2 * ρ ^ 2 * ((∫ z, X z) + ∫ z, Y z) := by
    have i3 : Integrable fun z => ‖A (t, z)‖ ^ 2 + ‖E (t, z)‖ ^ 2 := iA.add iE
    have i4 : Integrable fun z => 2 * ρ ^ 2 * (X z + Y z) := (iX.add iY).const_mul _
    rw [← integral_add iX iY, ← integral_const_mul, ← integral_add iA iE, ← integral_add i3 i4]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) (i3.add i4)
      (ae_of_all _ fun z => ?_)
    have h4 := norm_fderiv_sq_le (fun w => x t w 0) z
    have h5 := norm_fderiv_sq_le (fun w => y t w 0) z
    have h6 : ‖x t z‖ ^ 2 + ‖y t z‖ ^ 2 + ‖fderiv ℝ (fun w => x t w 0) z‖ ^ 2 +
        ‖del q (fun w => x t w 1) z‖ ^ 2 + ‖dbar q (fun w => x t w 1) z‖ ^ 2 +
        ‖fderiv ℝ (fun w => y t w 0) z‖ ^ 2 + ‖del q (fun w => y t w 1) z‖ ^ 2 +
        ‖dbar q (fun w => y t w 1) z‖ ^ 2 ≤ 2 * (X z + Y z) := by
      simp only [X, Y]
      linarith [sq_nonneg ‖x t z‖, sq_nonneg ‖y t z‖, sq_nonneg ‖del q (fun w => x t w 1) z‖,
        sq_nonneg ‖dbar q (fun w => x t w 1) z‖, sq_nonneg ‖del q (fun w => y t w 1) z‖,
        sq_nonneg ‖dbar q (fun w => y t w 1) z‖]
    have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg ρ)
    show _ ≤ ‖A (t, z)‖ ^ 2 + ‖E (t, z)‖ ^ 2 + 2 * ρ ^ 2 * (X z + Y z)
    linarith
  have hX0 : 0 ≤ ∫ z, X z := integral_nonneg fun z => by positivity
  have hY0 : 0 ≤ ∫ z, Y z := integral_nonneg fun z => by positivity
  have hA1 : 0 ≤ ∫ z, ‖A (t, z)‖ ^ 2 := integral_nonneg fun z => by positivity
  have hE1 : 0 ≤ ∫ z, ‖E (t, z)‖ ^ 2 := integral_nonneg fun z => by positivity
  have hf0 : 0 ≤ ∫ z, ‖f t z‖ ^ 2 := integral_nonneg fun z => by positivity
  have k1 : c ≤ 1 / 2 := min_le_left _ _
  have k3 : c ≤ c₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have k4 : c ≤ c₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have e1 := mul_le_mul_of_nonneg_left h3 hc0.le
  have e2 := mul_le_mul_of_nonneg_right k1 hf0
  have e3 := mul_le_mul_of_nonneg_right k1 (add_nonneg hA1 hE1)
  have e4 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right k3 hY0).trans
    ((by ring : c₁ / 2 * ∫ z, Y z = c₁ * (∫ z, Y z) / 2).trans_le
      (div_le_div_of_nonneg_right hy1 zero_le_two))) (sq_nonneg ρ)
  have e5 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right k4 hX0).trans
    ((by ring : c₂ / 2 * ∫ z, X z = c₂ * (∫ z, X z) / 2).trans_le
      (div_le_div_of_nonneg_right hx1 zero_le_two))) (sq_nonneg ρ)
  have hPt := hP0 t
  have e6 : -((∫ z, ‖f t z‖ ^ 2) / 2 + 2 * P t) ≤ (2 * I * τ t).re := by
    refine (neg_le_neg ?_).trans (neg_le_of_abs_le (abs_re_le_norm _))
    rw [norm_mul, norm_mul, norm_I, Complex.norm_ofNat, mul_one]
    have e7 : ‖τ t‖ ^ 2 ≤ P t * ∫ z, ‖f t z‖ ^ 2 :=
      (le_add_of_nonneg_left (by positivity)).trans (hP t _ (hfm t))
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    nlinarith [sq_nonneg ((∫ z, ‖f t z‖ ^ 2) / 2 - 2 * P t)]
  have e8 : ρ ^ 2 * (P t / ρ ^ 2) = P t := mul_div_cancel₀ _ hρ2.ne'
  simp only [hQ]
  linarith

end SeibergWitten.VortexLine
