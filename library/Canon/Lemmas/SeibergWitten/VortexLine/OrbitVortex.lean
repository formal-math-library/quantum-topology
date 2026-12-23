/-
Vortices along nondegenerate closed orbits.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.ModeWeights
import Canon.Lemmas.SeibergWitten.VortexLine.Along
import Canon.Lemmas.SeibergWitten.VortexLine.OrbitFlow
import Canon.Lemmas.SeibergWitten.VortexLine.RealPart

/-!
# Vortices along nondegenerate orbits

If the linear flow about a closed orbit is a rotation with constant speed, then the vortices of any
degree with their zeros at the orbit solve the equations exactly. Their zero modes turn with
different speeds. About other orbits there are vortices of degree one, whose zero modes are their
translations.

## Main result

* `SeibergWitten.VortexLine.LinearTube.exists_isModeFlow`: the solution and the linearised equation
  on the zero modes.
-/

open Complex InnerProductSpace Laplacian SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ : ℝ} {m : ℕ} {g : ℂ → ℝ}

/-- Functions of the plane decay if they agree near infinity with decaying ones. -/
private theorem hasDecay_of_eq {f a : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (ha : HasDecay fun p => a p.2)
    (h : ∀ z, 1 ≤ ‖z‖ → f z = a z) : HasDecay fun p => f p.2 := by
  have h1 : ContDiff ℝ ∞ fun z => f z - a z := hf.sub (ha.contDiff.comp (contDiff_prodMk_right 0))
  have h2 := hasDecay_snd h1 one_pos fun n => (LaplacianDecay.iteratedFDeriv_eventuallyEq
    (g := fun _ => 0) (fun z hz => sub_eq_zero.2 (h z hz.le)) n).trans_isBigO
      (Asymptotics.isBigO_of_le' (c := 0) _ fun z => by simp)
  simpa using h2.add ha

private theorem pair_zero : !₂[(0 : ℂ), 0] = 0 := by
  ext i
  fin_cases i <;> rfl

private theorem del_zero (q : ℂ → ℂ) (z : ℂ) :
    del q (fun _ => 0) z = 0 ∧ dbar q (fun _ => 0) z = 0 := by
  simp [del, dbar, wirtinger, wirtingerBar]

private theorem transport_zero (q : ℂ → ℂ) (ν : ℝ) (μ z : ℂ) :
    transport q ν μ (fun _ => 0) z = 0 ∧ cotransport q ν μ (fun _ => 0) z = 0 := by
  simp [transport, cotransport, along, del_zero, pair_zero]

private theorem linearised_zero (κ : ℝ) (q α : ℂ → ℂ) (z : ℂ) :
    adjointLinearised κ q α (fun _ => 0) z = 0 ∧ linearised κ q α (fun _ => 0) z = 0 := by
  simp [adjointLinearised, linearised, del_zero, wirtinger, wirtingerBar, pair_zero]

private theorem bracketFirst_zero (κ : ℝ) (u : EuclideanSpace ℂ (Fin 2)) :
    bracketFirst κ 0 u = 0 := by
  simp [bracketFirst, pair_zero]

/-- A vortex without zeros has no variations. -/
private theorem translationMode_eq_zero (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g)
    (h : IsVortex κ (realConnection g) fun z => z ^ 0 * Real.exp (g z)) (z : ℂ) :
    translationMode κ (realConnection g) (fun z => z ^ 0 * Real.exp (g z)) z = 0 := by
  have h1 : IsVortex κ (realConnection fun _ => 0) fun z =>
      (1 : Polynomial ℂ).eval z * Real.exp ((fun _ => 0 : ℂ → ℝ) z) := by
    have h2 : realConnection (fun _ => 0) = fun _ => 0 :=
      funext fun z => by simp [realConnection, wirtingerBar]
    rw [h2]
    constructor <;> simp [dbar, wirtinger, wirtingerBar, contDiff_const]
  have h2 : g = fun _ => 0 := (potential_eq hκ Polynomial.monic_one hg
    (by simpa using h)).symm.trans (potential_eq hκ Polynomial.monic_one contDiff_const h1)
  ext i
  fin_cases i <;> simp [translationMode, h2, del, wirtinger, realConnection, wirtingerBar]

/-- The correction of a vortex with one zero under rotations. -/
private def turn (κ : ℝ) (m : ℕ) (g : ℂ → ℝ) (z : ℂ) : ℂ :=
  (√(2 * κ) : ℂ)⁻¹ * (m - I * (z * conj (realConnection g z)))

section

variable (hg : ContDiff ℝ ∞ g)
include hg

private theorem conj_realConnection (z : ℂ) :
    conj (realConnection g z) = 2 * I * wirtinger (fun w => (g w : ℂ)) z := by
  have h1 := (wirtinger_conj ((ofRealCLM.contDiff.comp hg).differentiable (by simp) z)).1
  simp only [Function.comp_apply, ofRealCLM_apply, conj_ofReal] at h1
  rw [h1, realConnection]
  simp [Function.comp_def, conj_ofNat]

private theorem contDiff_turn : ContDiff ℝ ∞ (turn κ m g) := by
  have h1 : ContDiff ℝ ∞ (realConnection g) := (contDiff_const.mul
    (contDiff_wirtinger (ofRealCLM.contDiff.comp hg)).2).neg
  exact contDiff_const.mul (contDiff_const.sub (contDiff_const.mul
    (contDiff_id.mul (conjCLE.contDiff.comp h1))))

private theorem conj_turn (hr : ∀ z w, ‖z‖ = ‖w‖ → g z = g w) (z : ℂ) :
    conj (turn κ m g z) = turn κ m g z := by
  have h1 : fderiv ℝ (fun w => (g w : ℂ)) z (I * z) = 0 := by
    have h2 : HasDerivAt (fun t : ℝ => exp (t * I) * z) (I * z) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp).mul_const z
    have h3 := (((ofRealCLM.contDiff.comp hg).differentiable (by simp)
      z).hasFDerivAt).comp_hasDerivAt_of_eq 0 h2 (by simp)
    have h4 (t : ℝ) : g (exp (t * I) * z) = g z :=
      hr _ _ (by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul])
    simp only [Function.comp_def, ofRealCLM_apply, h4] at h3
    exact h3.unique (hasDerivAt_const _ _)
  have h2 := conj_realConnection hg z
  rw [fderiv_apply_eq, map_mul, conj_I] at h1
  simp only [turn, map_mul, map_sub, map_inv₀, conj_ofReal, map_natCast, conj_I, conj_conj]
  rw [h2, realConnection]
  linear_combination (√(2 * κ) : ℂ)⁻¹ * 2 * I * h1

end

variable (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g)
  (h : IsVortex κ (realConnection g) fun z => z ^ m * Real.exp (g z))
include hκ hg h

private theorem hasDecay_turn : HasDecay fun p : ℝ × ℂ => turn κ m g p.2 := by
  obtain ⟨a, c, ha, -, he⟩ := (isFramed_pow hκ hg h).exists_eq
  refine hasDecay_of_eq (a := fun z => (√(2 * κ) : ℂ)⁻¹ * I * (z * conj (a z))) (contDiff_turn hg)
    ((HasDecay.mul .snd ha.conj).const_mul _) fun z hz => ?_
  have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hz)
  have h1 := congrArg conj (he z hz).1
  simp only [map_add, map_div₀, map_mul, map_natCast, conj_I, conj_conj] at h1
  rw [turn, eq_sub_of_add_eq h1]
  linear_combination -((√(2 * κ) : ℂ)⁻¹ * I) * mul_div_cancel₀ (m * -I) hz0 +
    (√(2 * κ) : ℂ)⁻¹ * m * I_sq

private theorem wirtingerBar_turn (z : ℂ) : wirtingerBar (turn κ m g) z =
    -(z * √(κ / 2) * (1 - ‖z ^ m * (Real.exp (g z) : ℂ)‖ ^ 2) / 2) := by
  have hG : ContDiff ℝ ∞ fun w => (g w : ℂ) := ofRealCLM.contDiff.comp hg
  have hq := h.contDiff_connection.differentiable (by simp) z
  have hq' : DifferentiableAt ℝ (fun w => conj (realConnection g w)) z :=
    conjCLE.differentiableAt.comp z hq
  have h1 : wirtinger (realConnection g) z =
      I / 2 * (κ * (1 - ‖z ^ m * (Real.exp (g z) : ℂ)‖ ^ 2) : ℝ) := by
    have h2 : Δ (fun w => (g w : ℂ)) z = (Δ g z : ℝ) :=
      (contDiff_infty.1 hg 2).contDiffAt.laplacian_CLM_comp_left (l := ofRealCLM)
    have h3 := laplacian_eq_wirtinger (contDiff_infty.1 hG 2).contDiffAt (z := z)
    rw [← LowDimensionalTopology.TwistedHodge.wirtinger_wirtingerBar_comm (contDiff_infty.1 hG 2), h2] at h3
    have h4 : realConnection g = fun w => -(2 * I) * wirtingerBar (fun w => (g w : ℂ)) w :=
      funext fun w => (neg_mul _ _).symm
    rw [← h.curvature_eq, curvature_realConnection hg, h4, ofReal_neg, h3,
      (wirtinger_const_mul _ ((contDiff_wirtinger hG).2.differentiable (by simp) z)).1]
    ring
  have hi : DifferentiableAt ℂ (fun w : ℂ => w) z := differentiableAt_id
  have hs : (√(2 * κ) : ℂ)⁻¹ * κ = √(κ / 2) := by
    have h1 : √(2 * κ) * √(κ / 2) = κ := by
      rw [← Real.sqrt_mul (by positivity), show 2 * κ * (κ / 2) = κ ^ 2 by ring, Real.sqrt_sq hκ.le]
    rw [inv_mul_eq_iff_eq_mul₀ (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'),
      ← ofReal_mul, h1]
  have h2 : turn κ m g = fun w => (√(2 * κ) : ℂ)⁻¹ * m +
      -((√(2 * κ) : ℂ)⁻¹ * I) * (w * conj (realConnection g w)) := funext fun w => by
    rw [turn]
    ring
  have h3 : DifferentiableAt ℝ (fun w => w * conj (realConnection g w)) z :=
    (hi.restrictScalars ℝ).fun_mul hq'
  rw [h2, (wirtinger_add (differentiableAt_const _) (h3.const_mul _)).2,
    (wirtinger_const_mul _ h3).2, (wirtinger_mul (hi.restrictScalars ℝ) hq').2,
    (wirtinger_of_differentiableAt hi).2, (wirtinger_conj hq).2, h1,
    (wirtinger_of_differentiableAt (differentiableAt_const _)).2]
  simp only [map_mul, map_div₀, map_sub, map_pow, map_one, conj_I, conj_ofNat, conj_ofReal,
    ofReal_mul, ofReal_sub, ofReal_one, ofReal_pow]
  rw [← hs]
  linear_combination (√(2 * κ) : ℂ)⁻¹ * z * κ *
    (1 - (‖z ^ m * (Real.exp (g z) : ℂ)‖ : ℂ) ^ 2) / 2 * I_sq

private theorem del_eq_turn (z : ℂ) :
    z * del (realConnection g) (fun z => z ^ m * Real.exp (g z)) z =
      2 * √(2 * κ) * turn κ m g z * (z ^ m * Real.exp (g z)) := by
  have hG : DifferentiableAt ℝ (fun w => (g w : ℂ)) z :=
    (ofRealCLM.contDiff.comp hg).differentiable (by simp) z
  have hs : (√(2 * κ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have h1 : wirtinger (fun w => w ^ m * (Real.exp (g w) : ℂ)) z =
      (m * z ^ (m - 1) + z ^ m * wirtinger (fun w => (g w : ℂ)) z) * Real.exp (g z) := by
    have h2 : DifferentiableAt ℂ (fun w : ℂ => w ^ m) z := differentiableAt_id.pow m
    simp only [ofReal_exp]
    rw [(wirtinger_mul (h2.restrictScalars ℝ) hG.cexp).1, (wirtinger_exp hG).1,
      (wirtinger_of_differentiableAt h2).1]
    simp
    ring
  have h2 : z * (m * z ^ (m - 1)) = m * z ^ m := by
    obtain - | m := m
    · simp
    · rw [Nat.add_sub_cancel]
      ring
  rw [del, h1, conj_realConnection hg, turn, conj_realConnection hg]
  linear_combination (2 * Real.exp (g z) : ℂ) * h2 - 2 * (m - I * (z * (2 * I *
    wirtinger (fun w => (g w : ℂ)) z))) * (z ^ m * Real.exp (g z)) * mul_inv_cancel₀ hs +
      2 * z * z ^ m * wirtinger (fun w => (g w : ℂ)) z * Real.exp (g z) * I_sq

private theorem fderiv_turn (hr : ∀ z w, ‖z‖ = ‖w‖ → g z = g w) (z : ℂ) :
    fderiv ℝ (turn κ m g) z (I * z) = 0 := by
  have h1 := (wirtinger_conj ((contDiff_turn (κ := κ) (m := m) hg).differentiable (by simp) z)).1
  simp only [conj_turn hg hr] at h1
  rw [fderiv_apply_eq, h1, wirtingerBar_turn hκ hg h]
  simp only [map_mul, map_div₀, map_sub, map_pow, map_one, map_neg, conj_I, conj_ofNat, conj_ofReal]
  ring

/-- **A vortex along an elliptic orbit** and its zero modes. -/
theorem exists_isModeFlow_rotation {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {T : LinearTube e} {ν : ℝ} (hr : ∀ z w, ‖z‖ = ‖w‖ → g z = g w)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)
    (hT : ∀ k ∈ Finset.Icc 1 m, exp (I * ν * (k * T.period)) ≠ 1) :
    ∃ x y, IsFormalSolution κ (realConnection g) (fun z => z ^ m * Real.exp (g z)) T.period
        T.rotation T.shear x y ∧
      ∀ b : Module.Basis (Fin m) ℂ (zeroModes κ (realConnection g) fun z => z ^ m * Real.exp (g z)),
        (∀ j z, fderiv ℝ (fun w => (b j).1 w 0) z (I * z) = I * (j + 1 - m) * (b j).1 z 0 ∧
          fderiv ℝ (fun w => (b j).1 w 1) z (I * z) = I * j * (b j).1 z 1) →
        IsModeFlow T κ (realConnection g) (fun z => z ^ m * Real.exp (g z)) (y 1) b
          (fun _ => .pi fun j => (I * ν * (m - j)) • .proj j) 0 := by
  let x : ℕ → ℝ → ℂ → EuclideanSpace ℂ (Fin 2) := 0
  let y (n : ℕ) (t : ℝ) (z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
    !₂[if n = 1 then I * ν * turn κ m g z else 0, 0]
  have hx (n : ℕ) (t : ℝ) : x n t = fun _ => 0 := rfl
  have hy0 (n : ℕ) (hn : n ≠ 1) (t : ℝ) : y n t = fun _ => 0 := funext fun z => by
    simp [y, hn, pair_zero]
  refine ⟨x, y, ⟨rfl, rfl, funext fun t => hy0 0 zero_ne_one t,
    fun n => ⟨isDecaying_iff.2 .zero, ?_⟩, fun n t => ⟨rfl, rfl⟩, fun n t z => ?_,
      fun n t z => ?_⟩, ?_⟩
  · obtain rfl | hn := eq_or_ne n 1
    · exact ((hasDecay_turn hκ hg h).const_mul (I * ν)).isDecaying .zero
    · exact isDecaying_iff.2 (by simpa only [hy0 n hn] using .zero)
  · simp only [hx, bracketFirst_zero, Finset.sum_const_zero, add_zero, (hν t).1, (hν t).2,
      deriv_const, transport_zero, zero_add]
    obtain rfl | hn := eq_or_ne n 0
    · have h1 := wirtingerBar_turn hκ hg h z
      have h2 := del_eq_turn hκ hg h z
      have h3 := (wirtinger_const_mul (I * ν)
        ((contDiff_turn (κ := κ) (m := m) hg).differentiable (by simp) z)).2
      rw [if_pos rfl]
      ext i
      fin_cases i
      · change I * ((I * ν * z + 0 * conj z) * (I * √(κ / 2) *
          (1 - (‖z ^ m * (Real.exp (g z) : ℂ)‖ : ℂ) ^ 2))) +
            (-(2 * wirtingerBar (fun w => I * ν * turn κ m g w) z) +
              I * √(2 * κ) * conj (z ^ m * (Real.exp (g z) : ℂ)) * 0) = 0
        rw [h3, h1]
        linear_combination I * ν * z * √(κ / 2) *
          (1 - (‖z ^ m * (Real.exp (g z) : ℂ)‖ : ℂ) ^ 2) * I_sq
      · change I * ((I * ν * z + 0 * conj z) *
          (del (realConnection g) (fun z => z ^ m * (Real.exp (g z) : ℂ)) z / 2)) +
            (-del (realConnection g) (fun _ => 0) z -
              I * √(2 * κ) * (z ^ m * (Real.exp (g z) : ℂ)) * (I * ν * turn κ m g z)) = 0
        rw [(del_zero _ z).1]
        linear_combination I ^ 2 * ν / 2 * h2
    · rw [if_neg hn, smul_zero, hy0 _ (by simpa using hn) t, (linearised_zero κ _ _ z).1, add_zero]
  · have h1 (k k' : ℕ) : bracketSecond κ 0 (y k t z) 0 (y k' t z) = 0 := by
      simp [bracketSecond, y, pair_zero]
    have h2 : cotransport (realConnection g) ν 0 (y n t) z = 0 := by
      obtain rfl | hn := eq_or_ne n 1
      · have h3 : fderiv ℝ (fun w => I * ν * turn κ m g w) z (I * ν * z) = 0 := by
          rw [fderiv_const_mul ((contDiff_turn hg).differentiable (by simp) z),
            show I * ν * z = ν • (I * z) by rw [real_smul]; ring, map_smul, smul_apply,
            fderiv_turn hκ hg h hr, smul_zero, smul_zero]
        simp [cotransport, y, along, del_zero, flow, h3, pair_zero]
      · rw [hy0 n hn t, (transport_zero _ ν 0 z).2]
    have h3 : deriv (fun s => y n s z) t = 0 := deriv_const t (y n 0 z)
    simp only [hx, (linearised_zero κ _ _ z).2, (hν t).1, (hν t).2, h2, h3]
    simp [h1]
  · refine fun b hb' => ⟨contDiff_const, .zero, fun t z => ⟨rfl, rfl⟩, fun t z s => ?_,
      fun s hs hp => ?_⟩
    · have hX (s : Fin m → ℂ) (z : ℂ) (i : Fin 2) :
          (∑ j, s j • b j : zeroModes κ (realConnection g) _).1 z i = ∑ j, s j * (b j).1 z i := by
        simp
      have hX' (i : Fin 2) : fderiv ℝ (fun w => (∑ j, s j • b j : zeroModes κ (realConnection g)
          _).1 w i) z (I * ν * z) = ∑ j, s j * (ν * fderiv ℝ (fun w => (b j).1 w i) z (I * z)) := by
        have h1 (j : Fin m) : DifferentiableAt ℝ (fun w => (b j).1 w i) z :=
          (contDiff_apply (b j).2.1 i).differentiable (by simp) z
        simp only [hX]
        rw [fderiv_fun_sum fun j _ => (h1 j).const_mul (s j), sum_apply,
          show I * ν * z = ν • (I * z) by rw [real_smul]; ring]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [fderiv_const_mul (h1 j), smul_apply, map_smul, smul_eq_mul, real_smul]
      have hA := hX (fun j => I * ν * (m - j) * s j) z
      have h0 := hX s z
      rw [(hν t).1, (hν t).2]
      change adjointLinearised κ _ _ (fun _ => 0) z + _ + I • (_ +
        (∑ j : Fin m, (I * ν * (m - j) * s j) • b j : zeroModes κ (realConnection g) _).1 z) = 0
      rw [(linearised_zero κ _ _ z).1, zero_add]
      generalize (∑ j : Fin m, (I * ν * (m - j) * s j) • b j : zeroModes κ (realConnection g)
        _).1 = Z at *
      generalize (∑ j : Fin m, s j • b j : zeroModes κ (realConnection g) _).1 = X at *
      have h2 : fderiv ℝ (fun w => X w 0) z (I * ν * z) + Z z 0 = I * ν * X z 0 := by
        rw [hX', hA, h0, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(hb' j z).1]
        ring
      have h3 : fderiv ℝ (fun w => X w 1) z (I * ν * z) + Z z 1 = I * ν * m * X z 1 := by
        rw [hX', hA, h0, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(hb' j z).2]
        ring
      ext i
      fin_cases i
      · change √(2 * κ) * (I * conj (X z 1) * 0) + I * (fderiv ℝ (fun w => X w 0) z
          (I * ν * z + 0 * conj z) - I * ν * X z 0 + 0 * conj (X z 0) + Z z 0) = 0
        rw [zero_mul, add_zero]
        linear_combination I * h2
      · change √(2 * κ) * (I * conj (X z 0) * 0 - I * (I * ν * turn κ m g z) * X z 1) +
          I * (along (realConnection g) (fun w => X w 1) (I * ν * z + 0 * conj z) z + Z z 1) = 0
        have h4 : conj (realConnection g z) * (I * ν * z) = ν * (m - √(2 * κ) * turn κ m g z) := by
          have hs : (√(2 * κ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
          rw [turn, mul_inv_cancel_left₀ hs]
          ring
        have h5 : conj (conj (realConnection g z) * (I * ν * z)) =
            conj (realConnection g z) * (I * ν * z) := by
          simp only [h4, map_mul, map_sub, conj_ofReal, map_natCast, conj_turn hg hr]
        rw [zero_mul, add_zero, along_eq, conj_eq_iff_re.1 h5, h4]
        linear_combination I * h3
    · refine funext fun t => funext fun j => ?_
      have h1 (t : ℝ) : HasDerivAt (fun t : ℝ => s t j * exp (-(I * ν * (m - j)) * t)) 0 t := by
        refine ((hasDerivAt_pi.1 (hs t) j).mul (((hasDerivAt_id t).ofReal_comp.const_mul
          (-(I * ν * (m - j)))).cexp)).congr_deriv ?_
        simp
        ring
      have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
        (fun t => (h1 t).deriv) (t + T.period) t
      simp only [hp] at h2
      by_contra h3
      refine hT (m - j) (Finset.mem_Icc.2 ⟨Nat.sub_pos_of_lt j.2, Nat.sub_le m j⟩) ?_
      rw [Nat.cast_sub j.2.le, ← div_self (exp_ne_zero (-(I * ν * (m - j)) * t))]
      nth_rw 2 [← mul_left_cancel₀ h3 h2]
      rw [← exp_sub]
      push_cast
      ring_nf

/-- **The vortices along a nondegenerate orbit** and their zero modes. A vortex of degree more than
one needs an orbit about which the flow is a rotation. -/
theorem LinearTube.exists_isModeFlow {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (T : LinearTube e) (hr : ∀ z w, ‖z‖ = ‖w‖ → g z = g w)
    (hT : ∀ k : ℕ, 0 < k → ∀ w : ℝ → ℂ,
      (∀ t, HasDerivAt w (flow (T.rotation t) (T.shear t) (w t)) t) →
        (∀ t, w (t + k * T.period) = w t) → w = 0)
    (hT' : m ≤ 1 ∨ ∃ ν : ℝ, ∀ t, T.rotation t = ν ∧ T.shear t = 0) :
    ∃ x y, IsFormalSolution κ (realConnection g) (fun z => z ^ m * Real.exp (g z)) T.period
        T.rotation T.shear x y ∧
      ∃ (b : Module.Basis (Fin m) ℂ (zeroModes κ (realConnection g) fun z =>
          z ^ m * Real.exp (g z))) (A : _) (N : _),
        IsModeFlow T κ (realConnection g) (fun z => z ^ m * Real.exp (g z)) (y 1) b A N := by
  obtain hm | ⟨ν, hν⟩ := hT'
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · have h1 := translationMode_eq_zero hκ hg h
      obtain ⟨b, -⟩ := h.exists_basis_zeroModes_pow hκ hg
      refine ⟨fun _ _ _ => 0, fun _ _ _ => 0, ⟨rfl, rfl, rfl,
        fun _ => ⟨isDecaying_iff.2 .zero, isDecaying_iff.2 .zero⟩,
        fun _ _ => ⟨rfl, rfl⟩, fun n t z => ?_, fun n t z => ?_⟩, b, 0, 0, contDiff_const, .zero,
          fun _ _ => ⟨rfl, rfl⟩, fun t z s => ?_, fun _ _ _ => Subsingleton.elim _ _⟩
      · simp only [h1, transport_zero, linearised_zero, bracketFirst_zero]
        simp
      · simp only [transport_zero, linearised_zero]
        simp [bracketSecond, pair_zero]
      · rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty]
        change adjointLinearised κ _ _ (fun _ => 0) z + bracketFirst κ 0 _ +
          I • (transport _ _ _ (fun _ => 0) z + 0) = 0
        simp only [transport_zero, linearised_zero, bracketFirst_zero]
        simp
    · have h1 := h
      rw [← profileSection_eq_pow] at h1
      have h2 : IsProfile κ g := ⟨hg, hr, h1⟩
      obtain ⟨x, y, hxy⟩ := h2.exists_isFormalSolution hκ T.contDiff_rotation T.contDiff_shear
        T.rotation_add T.shear_add T.period_pos
      rw [← profileSection_eq_pow]
      exact ⟨x, y, hxy, (hxy.isCorrection h1 hκ.le).exists_isModeFlow hκ (h2.isFramed hκ)
        (h2.integral_eq hκ) fun w hw hp => hT 1 one_pos w hw (by simpa using hp)⟩
  · obtain ⟨b, hb⟩ := h.exists_basis_zeroModes_pow hκ hg
    suffices h1 : ∀ k ∈ Finset.Icc 1 m, exp (I * ν * (k * T.period)) ≠ 1 by
      obtain ⟨x, y, hxy, h2⟩ := exists_isModeFlow_rotation hκ hg h hr hν h1
      exact ⟨x, y, hxy, b, _, _, h2 b hb⟩
    intro k hk he
    have h1 := hT k (Finset.mem_Icc.1 hk).1 (fun t => exp (I * ν * t)) (fun t => ?_) fun t => ?_
    · exact exp_ne_zero _ (congrFun h1 0)
    · rw [(hν t).1, (hν t).2]
      refine (((hasDerivAt_id t).ofReal_comp.const_mul (I * ν : ℂ)).cexp).congr_deriv ?_
      simp [flow]
      ring
    · rw [ofReal_add, mul_add, exp_add]
      push_cast
      rw [he, mul_one]

end SeibergWitten.VortexLine
