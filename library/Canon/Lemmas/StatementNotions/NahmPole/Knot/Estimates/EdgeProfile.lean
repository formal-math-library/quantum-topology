/-
The functions of the angle that make the remainder of a model near the edge.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Potential
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Profile
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The remainder of a model near the edge

With `y = r sinh σ` the fields of a model, turned by the angle about the knot and less the pole
`t / y`, are smooth functions times `v - tanh σ q'`, `sech σ q' - t₀ / sinh σ` and
`exp (-Λ q) - 1 / sinh σ`.  These are `O(σ^(-1/2))` with derivatives `O(σ^(-3/2))`, so a smooth
multiple is `O(y^(-1/2))` with its derivatives along the edge.

## Main definitions

* `KapustinWitten.KnotEstimate.IsEdgeSmall f`: the two bounds.
* `KapustinWitten.KnotEstimate.edgeAngle`: `σ` on the three coordinates.

## Main results

* `KapustinWitten.KnotEstimate.IsEdgeSmall.exists_bound`: a multiple near a point of the edge.
* `KapustinWitten.KnotEstimate.IsModelPotential.isEdgeSmall_profiles`: the three functions.
-/

open Matrix Set Filter
open scoped Matrix.Norms.Frobenius Topology ContDiff

universe u

noncomputable section

namespace KapustinWitten.KnotEstimate

/-- A function of the angle is `O(s^(-1/2))` and its derivative `O(s^(-3/2))`. -/
def IsEdgeSmall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) : Prop :=
  ∃ C, ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
    ∃ f', HasDerivAt f f' s ∧ ‖f s‖ ≤ C * (√s / s) ∧ ‖f'‖ ≤ C * (√s / s ^ 2)

/-- The hyperbolic functions at a small argument. -/
theorem hyp_small {s : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 1 / 2) :
    s ≤ Real.sinh s ∧ Real.sinh s ≤ s + s ^ 2 ∧ 1 ≤ Real.cosh s ∧ Real.cosh s ≤ 1 + s ^ 2 := by
  have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le
    (show |s| ≤ 1 by rw [abs_of_nonneg hs]; linarith))).2
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le
    (show |-s| ≤ 1 by rw [abs_neg, abs_of_nonneg hs]; linarith))).2
  have h3 := Real.add_one_le_exp (-s)
  refine ⟨Real.self_le_sinh_iff.2 hs, ?_, Real.one_le_cosh s, ?_⟩
  · rw [Real.sinh_eq]; nlinarith
  · rw [Real.cosh_eq]; nlinarith

/-- The scalar differences at a small argument. -/
theorem hyp_differences {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) :
    |s⁻¹ - (Real.sinh s)⁻¹| ≤ 1 ∧ |(Real.cosh s)⁻¹ / s - (Real.sinh s)⁻¹| ≤ 2 ∧
      |Real.cosh s / Real.sinh s ^ 2 - (s ^ 2)⁻¹| ≤ 4 / s ∧
      |Real.cosh s / Real.sinh s ^ 2 - (Real.cosh s)⁻¹ / s ^ 2| ≤ 10 / s := by
  obtain ⟨h1, h2, h3, h4⟩ := hyp_small hs.le hs2
  set S := Real.sinh s
  set c := Real.cosh s
  have hS : 0 < S := hs.trans_le h1
  have hc : 0 < c := one_pos.trans_le h3
  have hSs : s * s ≤ s * S := mul_le_mul_of_nonneg_left h1 hs.le
  have hSS : s ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hs.le h1 2
  have hscale : s ^ 4 ≤ s ^ 2 * S ^ 2 := by nlinarith [sq_nonneg s]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> field_simp <;> nlinarith
  · have hc2 : s * s ≤ s * S * c := hSs.trans (le_mul_of_one_le_right (by positivity) h3)
    rw [abs_le]
    constructor <;> field_simp <;> nlinarith
  · have hu : S ^ 2 ≤ (s + s ^ 2) ^ 2 := pow_le_pow_left₀ hS.le h2 2
    have hcs : c * s ^ 2 ≤ (1 + s ^ 2) * s ^ 2 := by nlinarith [sq_nonneg s]
    rw [abs_le]
    constructor <;> field_simp <;>
      nlinarith [sq_nonneg s, pow_pos hs 3, mul_le_mul_of_nonneg_left hSS hs.le]
  · have hu : S ^ 2 ≤ (s + s ^ 2) ^ 2 := pow_le_pow_left₀ hS.le h2 2
    have hcc : c ^ 2 ≤ (1 + s ^ 2) ^ 2 := pow_le_pow_left₀ hc.le h4 2
    have hcs : c ^ 2 * s ^ 2 ≤ (1 + s ^ 2) ^ 2 * s ^ 2 :=
      mul_le_mul_of_nonneg_right hcc (sq_nonneg s)
    have hlow : s ^ 3 ≤ s * S ^ 2 * c := by
      have := mul_le_mul_of_nonneg_left hSS hs.le
      nlinarith [le_mul_of_one_le_right (show 0 ≤ s * S ^ 2 by positivity) h3]
    rw [abs_le]
    constructor <;> field_simp <;>
      nlinarith [sq_nonneg s, pow_pos hs 3, mul_le_mul_of_nonneg_left hs2 (sq_nonneg s),
        le_mul_of_one_le_right (sq_nonneg s) (one_le_pow₀ h3 (n := 2))]

/-- The angle from the knot on the three coordinates `(x¹, x², y)`. -/
def edgeAngle (x : Fin 3 → ℝ) : ℝ := Real.arsinh (x 2 * (√(x 0 ^ 2 + x 1 ^ 2))⁻¹)

/-- The angle is smooth off the knot's plane. -/
theorem contDiffAt_edgeAngle {x : Fin 3 → ℝ} (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k edgeAngle x :=
  Real.contDiff_arsinh.contDiffAt.comp x ((contDiff_apply ℝ ℝ (2 : Fin 3)).contDiffAt.mul
    (((((contDiff_apply ℝ ℝ (0 : Fin 3)).pow 2).add
      ((contDiff_apply ℝ ℝ (1 : Fin 3)).pow 2)).contDiffAt.sqrt hx).inv
        (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (by positivity) (Ne.symm hx)))))

/-- It is the angle of the four coordinates. -/
theorem edgeAngle_tail {z : Coord} (hz : 0 < z 3) (hr : z 1 ^ 2 + z 2 ^ 2 ≠ 0) :
    edgeAngle (Fin.tail z) = knotAngle z := by
  rw [← Real.arsinh_sinh (knotAngle z), sinh_knotAngle hz hr, div_eq_mul_inv]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous linear image of small functions is small. -/
theorem IsEdgeSmall.map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E}
    (hf : IsEdgeSmall f) (L : E →L[ℝ] F) : IsEdgeSmall fun s => L (f s) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨‖L‖ * C, fun s hs hs2 => ?_⟩
  obtain ⟨f', hd, h0, h1⟩ := hC s hs hs2
  refine ⟨L f', L.hasFDerivAt.comp_hasDerivAt s hd, ?_, ?_⟩ <;> rw [mul_assoc] <;>
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (by assumption) (norm_nonneg _))

/-- A sum of small functions is small. -/
theorem IsEdgeSmall.sum {α : Type*} [Fintype α] {f : α → ℝ → E} (hf : ∀ a, IsEdgeSmall (f a)) :
    IsEdgeSmall fun s => ∑ a, f a s := by
  choose C hC using hf
  refine ⟨∑ a, C a, fun s hs hs2 => ?_⟩
  choose f' hd h0 h1 using fun a => hC a s hs hs2
  refine ⟨∑ a, f' a, HasDerivAt.fun_sum fun a _ => hd a, ?_, ?_⟩ <;>
    rw [Finset.sum_mul] <;> refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  exacts [h0 a, h1 a]

/-- **A multiple near the edge.**  Near a point of the edge off the knot a smooth multiple of a
small function of the angle is `O(y^(-1/2))` with its derivatives along the edge. -/
theorem IsEdgeSmall.exists_bound {f : ℝ → E} (hf : IsEdgeSmall f) {K : Set (Fin 3 → ℝ)}
    (hK : IsCompact K) (hK0 : ∀ x ∈ K, x 0 ^ 2 + x 1 ^ 2 ≠ 0 ∧ edgeAngle x ≤ 1 / 2)
    {g : (Fin 3 → ℝ) → ℝ} (hg : ∀ x ∈ K, ContDiffAt ℝ 1 g x) :
    ∃ C, ∀ x ∈ K, 0 < x 2 → DifferentiableAt ℝ (fun w => g w • f (edgeAngle w)) x ∧
      ‖g x • f (edgeAngle x)‖ ≤ C * (√(x 2) / x 2) ∧
      ∀ j : Fin 2, ‖fderiv ℝ (fun w => g w • f (edgeAngle w)) x (Pi.single j.castSucc 1)‖ ≤
        C * (√(x 2) / x 2) := by
  obtain ⟨C, hC⟩ := hf
  set ρ : (Fin 3 → ℝ) → ℝ := fun x => (√(x 0 ^ 2 + x 1 ^ 2))⁻¹
  have hρ : ∀ x ∈ K, ContDiffAt ℝ 1 ρ x := fun x hx =>
    ((((contDiff_apply ℝ ℝ (0 : Fin 3)).pow 2).add
      ((contDiff_apply ℝ ℝ (1 : Fin 3)).pow 2)).contDiffAt.sqrt (hK0 x hx).1).inv
        (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (by positivity) (Ne.symm (hK0 x hx).1)))
  have hcb : ∀ {h : (Fin 3 → ℝ) → ℝ}, (∀ x ∈ K, ContDiffAt ℝ 1 h x) →
      ∃ B, 0 ≤ B ∧ ∀ x ∈ K, |h x| ≤ B ∧ ‖fderiv ℝ h x‖ ≤ B := fun {h} hh => by
    obtain ⟨B₁, h1⟩ := hK.exists_bound_of_continuousOn (f := h) fun x hx =>
      (hh x hx).continuousAt.continuousWithinAt
    obtain ⟨B₂, h2⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ h) fun x hx =>
      ((hh x hx).fderiv_right (m := 0) le_rfl).continuousAt.continuousWithinAt
    exact ⟨max 0 (max B₁ B₂), le_max_left _ _, fun x hx =>
      ⟨(h1 x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (h2 x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  obtain ⟨Bg, hBg0, hBg⟩ := hcb hg
  obtain ⟨Br, hBr0, hBr⟩ := hcb hρ
  -- the angle is at least a multiple of the height
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (f := fun x : Fin 3 → ℝ => √(x 0 ^ 2 + x 1 ^ 2)) (by fun_prop)
  set N := max (2 * M) 1 with hN
  have hN0 : 0 < N := one_pos.trans_le (le_max_right _ _)
  refine ⟨max 0 (Bg * (|C| * √N) + Bg * (|C| * √N * N * Br)), fun x hx hy => ?_⟩
  obtain ⟨hr, hσ2⟩ := hK0 x hx
  have hρ0 : 0 < ρ x :=
    inv_pos.2 (Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hr)))
  set σ := edgeAngle x with hσdef
  have hσ : 0 < σ := Real.arsinh_pos_iff.2 (mul_pos hy hρ0)
  have hlow : x 2 ≤ N * σ := by
    have h1 := (hyp_small hσ.le hσ2).2.1
    rw [show Real.sinh σ = x 2 * ρ x from Real.sinh_arsinh _] at h1
    have h2 : x 2 * ρ x ≤ 2 * σ := h1.trans (by
      have := mul_le_mul_of_nonneg_left hσ2 hσ.le
      linarith [sq σ, show σ ^ 2 ≤ σ by nlinarith])
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (x 0 ^ 2 + x 1 ^ 2))
    rw [mul_comm (x 2), ← mul_assoc, show √(x 0 ^ 2 + x 1 ^ 2) * ρ x = 1 from
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (by positivity) (Ne.symm hr))),
      one_mul] at h3
    refine h3.trans ?_
    calc √(x 0 ^ 2 + x 1 ^ 2) * (2 * σ) ≤ M * (2 * σ) := by
          gcongr; exact (le_abs_self _).trans (hM x hx)
      _ ≤ N * σ := by nlinarith [le_max_left (2 * M) 1]
  -- the two powers
  have hw : √σ / σ ≤ √N * (√(x 2) / x 2) := by
    rw [Real.sqrt_div_self, Real.sqrt_div_self, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 hy),
      ← div_eq_inv_mul, div_le_iff₀ (Real.sqrt_pos.2 hσ), ← Real.sqrt_mul hN0.le]
    exact Real.sqrt_le_sqrt hlow
  have hw2 : x 2 * (√σ / σ ^ 2) ≤ √N * N * (√(x 2) / x 2) := by
    calc x 2 * (√σ / σ ^ 2) ≤ N * σ * (√σ / σ ^ 2) :=
          mul_le_mul_of_nonneg_right hlow (by positivity)
      _ = N * (√σ / σ) := by field_simp
      _ ≤ N * (√N * (√(x 2) / x 2)) := mul_le_mul_of_nonneg_left hw hN0.le
      _ = _ := by ring
  obtain ⟨f', hd, h0, h1⟩ := hC σ hσ hσ2
  have hgd := ((hg x hx).differentiableAt one_ne_zero).hasFDerivAt
  have hin : HasFDerivAt (fun w : Fin 3 → ℝ => w 2 * ρ w)
      (x 2 • fderiv ℝ ρ x + ρ x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 2) x :=
    (hasFDerivAt_apply (2 : Fin 3) x).mul ((hρ x hx).differentiableAt one_ne_zero).hasFDerivAt
  have hσd := (Real.hasStrictDerivAt_arsinh (x 2 * ρ x)).hasDerivAt.comp_hasFDerivAt x hin
  have hfd : HasFDerivAt (fun w => g w • f (edgeAngle w)) _ x :=
    hgd.smul (hd.hasFDerivAt.comp x hσd)
  set w := √(x 2) / x 2
  have hw0 : 0 ≤ w := by positivity
  have hf0 : ‖f σ‖ ≤ |C| * √N * w := by
    refine h0.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg C)
  refine ⟨hfd.differentiableAt, ?_, fun j => ?_⟩
  · rw [norm_smul]
    refine (mul_le_mul (hBg x hx).1 hf0 (norm_nonneg _) hBg0).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans
      (le_max_right _ _)) hw0
  · rw [hfd.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul,
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ j.castSucc from (Fin.castSucc_lt_last j).ne'),
      mul_zero, add_zero]
    have he : ‖(Pi.single j.castSucc 1 : Fin 3 → ℝ)‖ = 1 := by rw [Pi.norm_single, norm_one]
    refine (norm_add_le _ _).trans ?_
    have e1 : ‖fderiv ℝ g x (Pi.single j.castSucc 1) • f σ‖ ≤ Bg * (|C| * √N * w) := by
      rw [norm_smul]
      refine mul_le_mul ?_ hf0 (norm_nonneg _) hBg0
      simpa [he] using (ContinuousLinearMap.le_opNorm _ (Pi.single j.castSucc 1)).trans
        (mul_le_mul_of_nonneg_right (hBg x hx).2 (norm_nonneg _))
    have e2 : ‖g x • (((√(1 + (x 2 * ρ x) ^ 2))⁻¹ *
        (x 2 * fderiv ℝ ρ x (Pi.single j.castSucc 1))) • f')‖ ≤
        Bg * (|C| * √N * N * Br * w) := by
      rw [norm_smul, norm_smul]
      refine mul_le_mul (hBg x hx).1 ?_ (by positivity) hBg0
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hy]
      have ha : |(√(1 + (x 2 * ρ x) ^ 2))⁻¹| ≤ 1 := by
        rw [abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith))
      have hb : |fderiv ℝ ρ x (Pi.single j.castSucc 1)| ≤ Br := by
        simpa [he] using (ContinuousLinearMap.le_opNorm _ (Pi.single j.castSucc 1)).trans
          (mul_le_mul_of_nonneg_right (hBr x hx).2 (norm_nonneg _))
      calc |(√(1 + (x 2 * ρ x) ^ 2))⁻¹| * (x 2 * |fderiv ℝ ρ x (Pi.single j.castSucc 1)|) * ‖f'‖
          ≤ 1 * (x 2 * Br) * (|C| * (√σ / σ ^ 2)) :=
            mul_le_mul (mul_le_mul ha (mul_le_mul_of_nonneg_left hb hy.le) (by positivity)
              zero_le_one) (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = |C| * Br * (x 2 * (√σ / σ ^ 2)) := by ring
        _ ≤ |C| * Br * (√N * N * w) := mul_le_mul_of_nonneg_left hw2 (by positivity)
        _ = _ := by ring
    rw [add_comm]
    refine (add_le_add e1 e2).trans ?_
    calc Bg * (|C| * √N * w) + Bg * (|C| * √N * N * Br * w) =
        (Bg * (|C| * √N) + Bg * (|C| * √N * N * Br)) * w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hw0

variable {n : Type u} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ} {ι : Type u} [Fintype ι] {e : ι → Matrix n n ℂ}
  {Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ} {m : ι → ℕ} {h : ι → Matrix n n ℂ}
  {Q : Coord → Matrix n n ℂ} {q : ℝ → Matrix n n ℂ}

/-- **The three functions are small.** -/
theorem IsModelPotential.isEdgeSmall_profiles (P : IsModelPotential G t H e Λ m h Q q)
    (hG : Gauge.IsCompactSimpleUnitaryGroup G) (ht : Gauge.IsPrincipalTriple G t) :
    IsEdgeSmall (fun s => t 0 + H - Real.tanh s • deriv q s) ∧
      IsEdgeSmall (fun s => (Real.cosh s)⁻¹ • deriv q s - (Real.sinh s)⁻¹ • t 0) ∧
      IsEdgeSmall (fun s => ∑ a, (Real.exp (-Λ a (q s)) - (Real.sinh s)⁻¹) • e a) := by
  obtain ⟨C, hC0, hC⟩ := exists_profile_rates hG ht P.roots P.ode P.tendsto
  set w := fun s => q s - Real.log s • t 0
  set w' := fun s => deriv q s - s⁻¹ • t 0
  set k := fun s : ℝ => √s / s
  have hk : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → 1 ≤ k s ∧ √s / s ^ 2 = k s / s ∧ √s ≤ 1 := fun s h1 h2 =>
    ⟨(le_div_iff₀ h1).2 (by
      nlinarith [Real.sq_sqrt h1.le, Real.sqrt_nonneg s,
        Real.sqrt_le_one.2 (show s ≤ 1 by linarith)]),
      by simp only [k]; rw [div_div, sq], Real.sqrt_le_one.2 (by linarith)⟩
  have hq : ∀ s, 0 < s → s ≤ 1 / 2 → ‖deriv q s‖ ≤ (C + ‖t 0‖) / s ∧
      ‖rootForce e Λ h (q s)‖ ≤ (C + ‖t 0‖) / s ^ 2 := fun s h1 h2 => by
    obtain ⟨-, hb, hc⟩ := hC s h1 h2
    obtain ⟨-, hk2, hk3⟩ := hk s h1 h2
    constructor
    · have h := norm_le_norm_sub_add (deriv q s) (s⁻¹ • t 0)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1.le)] at h
      refine h.trans ?_
      rw [add_div, div_eq_inv_mul ‖t 0‖]
      exact add_le_add_left (hb.trans (by
        rw [← mul_div_assoc]; gcongr; exact mul_le_of_le_one_right hC0 hk3)) _
    · have h := norm_le_norm_sub_add (rootForce e Λ h (q s)) (-((s ^ 2)⁻¹ • t 0))
      rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at h
      refine h.trans ?_
      rw [add_div, div_eq_inv_mul ‖t 0‖]
      exact add_le_add_left (hc.trans (by
        rw [← mul_div_assoc]; gcongr; exact mul_le_of_le_one_right hC0 hk3)) _
  have htanh : ∀ s : ℝ, HasDerivAt Real.tanh ((Real.cosh s ^ 2)⁻¹) s := fun s => by
    refine (((Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s)
      (Real.cosh_pos s).ne').congr_of_eventuallyEq
        (Eventually.of_forall fun r => Real.tanh_eq_sinh_div_cosh r)).congr_deriv ?_
    rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq, one_div]
  refine ⟨⟨‖t 0 + H‖ + 4 * (C + ‖t 0‖), fun s h1 h2 => ?_⟩,
    ⟨C + 14 * (C + ‖t 0‖), fun s h1 h2 => ?_⟩, IsEdgeSmall.sum fun a => ?_⟩
  · obtain ⟨hS, hS2, hc1, hc2⟩ := hyp_small h1.le h2
    obtain ⟨hk1, hk2, -⟩ := hk s h1 h2
    obtain ⟨hb, hc⟩ := hq s h1 h2
    set T := C + ‖t 0‖
    have hT : 0 ≤ T := by positivity
    have ht2 : |Real.tanh s| ≤ 2 * s := by
      rw [Real.tanh_eq_sinh_div_cosh, abs_of_nonneg (div_nonneg (h1.le.trans hS) (by linarith))]
      exact (div_le_self (h1.le.trans hS) hc1).trans (by nlinarith)
    have hsech : |(Real.cosh s ^ 2)⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hc1)
    refine ⟨_, (((htanh s).smul (P.ode s h1).2.2).const_sub (t 0 + H)), ?_, ?_⟩
    · refine (norm_sub_le _ _).trans ((add_le_add_right (a := ‖t 0 + H‖) ?_).trans
        (le_mul_of_one_le_right (by positivity) hk1))
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul ht2 hb (norm_nonneg _) (by positivity)).trans ?_
      rw [mul_assoc, mul_div_cancel₀ _ h1.ne']
      linarith
    · rw [norm_neg, hk2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine (add_le_add (mul_le_mul ht2 hc (norm_nonneg _) (by positivity))
        (mul_le_mul hsech hb (norm_nonneg _) zero_le_one)).trans ?_
      rw [← mul_div_assoc (‖t 0 + H‖ + 4 * T), le_div_iff₀ h1]
      have : (2 * s * (T / s ^ 2) + 1 * (T / s)) * s = 3 * T := by field_simp; ring
      rw [this]
      nlinarith [norm_nonneg (t 0 + H)]
  · obtain ⟨hS, hS2, hc1, hc2⟩ := hyp_small h1.le h2
    obtain ⟨hk1, hk2, -⟩ := hk s h1 h2
    obtain ⟨hb, hc⟩ := hq s h1 h2
    obtain ⟨-, hd2, -, hd4⟩ := hyp_differences h1 h2
    obtain ⟨-, hw1, hw2⟩ := hC s h1 h2
    have hT : 0 ≤ ‖t 0‖ := norm_nonneg _
    have hc0 := (Real.cosh_pos s).ne'
    have hS0 : 0 < Real.sinh s := h1.trans_le hS
    have hsech : |(Real.cosh s)⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ hc1
    refine ⟨_, (((Real.hasDerivAt_cosh s).fun_inv hc0).smul (P.ode s h1).2.2).sub
      (((Real.hasDerivAt_sinh s).fun_inv hS0.ne').smul_const (t 0)), ?_, ?_⟩
    · dsimp only
      rw [show (Real.cosh s)⁻¹ • deriv q s - (Real.sinh s)⁻¹ • t 0 =
        (Real.cosh s)⁻¹ • (deriv q s - s⁻¹ • t 0) +
          ((Real.cosh s)⁻¹ / s - (Real.sinh s)⁻¹) • t 0 by
        rw [div_eq_mul_inv, smul_sub, smul_smul, sub_smul]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have : 1 * ‖deriv q s - s⁻¹ • t 0‖ + 2 * ‖t 0‖ ≤ (C + 14 * (C + ‖t 0‖)) * k s := by
        nlinarith
      exact le_trans (add_le_add (mul_le_mul_of_nonneg_right hsech (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hd2 hT)) this
    · rw [show (Real.cosh s)⁻¹ • rootForce e Λ h (q s) +
          (-Real.sinh s / Real.cosh s ^ 2) • deriv q s -
            (-Real.cosh s / Real.sinh s ^ 2) • t 0 =
          (Real.cosh s)⁻¹ • (rootForce e Λ h (q s) + (s ^ 2)⁻¹ • t 0) +
            (-Real.sinh s / Real.cosh s ^ 2) • deriv q s +
            (Real.cosh s / Real.sinh s ^ 2 - (Real.cosh s)⁻¹ / s ^ 2) • t 0 by
        match_scalars <;> ring, hk2]
      refine (norm_add₃_le).trans ?_
      simp only [norm_smul, Real.norm_eq_abs]
      have hq2 : |-Real.sinh s / Real.cosh s ^ 2| ≤ 2 * s := by
        rw [abs_div, abs_neg, abs_of_pos hS0, abs_of_pos (pow_pos (Real.cosh_pos s) 2)]
        exact (div_le_self hS0.le (one_le_pow₀ hc1)).trans (by nlinarith)
      refine le_trans (add_le_add (add_le_add
        (mul_le_mul hsech hw2 (norm_nonneg _) zero_le_one)
        (mul_le_mul hq2 hb (norm_nonneg _) (by positivity)))
        (mul_le_mul_of_nonneg_right hd4 hT)) ?_
      rw [hk2, ← mul_div_assoc (C + 14 * (C + ‖t 0‖)), le_div_iff₀ h1]
      have : (1 * (C * (k s / s)) + 2 * s * ((C + ‖t 0‖) / s) + 10 / s * ‖t 0‖) * s =
          C * k s + 2 * s * (C + ‖t 0‖) + 10 * ‖t 0‖ := by field_simp
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ C + ‖t 0‖ by positivity)]
  · obtain ⟨K, hK, hKb⟩ := (LinearMap.toContinuousLinearMap (Λ a)).bound
    refine ⟨(5 + K * C * 3 * Real.exp (K * C)) * ‖e a‖, fun s h1 h2 => ?_⟩
    obtain ⟨hw0, hw1, -⟩ := hC s h1 h2
    obtain ⟨hk1, hk2, hk3⟩ := hk s h1 h2
    obtain ⟨hd1, -, hd3, -⟩ := hyp_differences h1 h2
    have hS0 : 0 < Real.sinh s := h1.trans_le (hyp_small h1.le h2).1
    set E := Real.exp (-Λ a (w s))
    have hx : |Λ a (w s)| ≤ K * C * √s := (hKb _).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw0 hK.le)
    have hx' : |Λ a (w s)| ≤ K * C := hx.trans (mul_le_of_le_one_right (by positivity) hk3)
    have hE : E ≤ Real.exp (K * C) := Real.exp_le_exp.2 (by linarith [neg_abs_le (Λ a (w s))])
    have hE1 : |E - 1| ≤ K * C * √s * Real.exp (K * C) := by
      refine (abs_exp_sub_one_le_mul _).trans ?_
      rw [abs_neg]
      exact mul_le_mul hx (Real.exp_le_exp.2 hx') (Real.exp_pos _).le (by positivity)
    have hexp : Real.exp (-Λ a (q s)) = E / s := by
      rw [show q s = w s + Real.log s • t 0 by simp [w], map_add, map_smul, P.roots.degree,
        smul_eq_mul, mul_one, neg_add, Real.exp_add, Real.exp_neg (Real.log s), Real.exp_log h1]
      rfl
    have hΛ' : Λ a (deriv q s) = Λ a (w' s) + s⁻¹ := by
      simp [w', P.roots.degree]
    have hw1' : |Λ a (w' s)| ≤ K * C * k s := (hKb _).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw1 hK.le)
    refine ⟨_, (((((LinearMap.toContinuousLinearMap (Λ a)).hasFDerivAt.comp_hasDerivAt s
      (P.ode s h1).2.1.hasDerivAt).neg).exp).sub
        ((Real.hasDerivAt_sinh s).fun_inv hS0.ne')).smul_const (e a), ?_, ?_⟩
    · rw [norm_smul, mul_right_comm, hexp]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, show E / s - (Real.sinh s)⁻¹ =
        (E - 1) / s + (s⁻¹ - (Real.sinh s)⁻¹) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos h1]
      refine (add_le_add (div_le_div_of_nonneg_right hE1 h1.le) hd1).trans ?_
      have e1 : K * C * √s * Real.exp (K * C) / s = K * C * Real.exp (K * C) * k s := by
        simp only [k]; ring
      rw [e1]
      nlinarith [show 0 ≤ K * C * Real.exp (K * C) by positivity]
    · rw [norm_smul, mul_right_comm, hk2]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs]
      show |Real.exp (-Λ a (q s)) * -Λ a (deriv q s) - _| ≤ _
      rw [hexp, hΛ', show E / s * -(Λ a (w' s) + s⁻¹) - -Real.cosh s / Real.sinh s ^ 2 =
        -(E / s * Λ a (w' s)) + (-((E - 1) / s ^ 2)) +
          (Real.cosh s / Real.sinh s ^ 2 - (s ^ 2)⁻¹) by field_simp; ring]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_neg, abs_neg, abs_mul, abs_div, abs_div, abs_of_pos h1,
        abs_of_pos (pow_pos h1 2), abs_of_pos (Real.exp_pos _)]
      refine (add_le_add (add_le_add (mul_le_mul (div_le_div_of_nonneg_right hE h1.le) hw1'
        (abs_nonneg _) (by positivity)) (div_le_div_of_nonneg_right hE1 (by positivity))) hd3).trans
          ?_
      rw [← mul_div_assoc (5 + K * C * 3 * Real.exp (K * C)), le_div_iff₀ h1]
      have : (Real.exp (K * C) / s * (K * C * k s) + K * C * √s * Real.exp (K * C) / s ^ 2 +
          4 / s) * s = 2 * (K * C * Real.exp (K * C)) * k s + 4 := by
        simp only [k]; field_simp; ring
      rw [this]
      nlinarith [show 0 ≤ K * C * Real.exp (K * C) by positivity]

end KapustinWitten.KnotEstimate

end
