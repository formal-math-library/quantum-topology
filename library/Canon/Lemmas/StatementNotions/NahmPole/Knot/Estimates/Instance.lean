/-
The system of a model along a straight knot is one of those of the estimates.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.EdgeProfile
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.ModelKernel
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Rotor
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.System
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Export
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The system of a model

At a model knot solution of a label the linearised equations in the standard coframe are a system
of the estimates: the symmetries come from those of the potential, the bound from the continuity
of the scaled fields on the closed hemisphere, the pole at the edge from the rates of the profile
after turning by the angle about the knot, and the absence of a kernel from the vanishing theorem
in the weight basis.

## Main results

* `KapustinWitten.KnotEstimate.IsModelPotential.exists_edge_frame`: the frame at the edge.
* `KapustinWitten.KnotEstimate.exists_system`: the system of a model.
-/

open Matrix Set Filter NahmPole
open scoped Matrix.Norms.Frobenius Topology RealInnerProductSpace ContDiff

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace KapustinWitten.KnotEstimate

variable {n : Type u} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {inc : V →ₗ[ℝ] Matrix n n ℂ} {proj : Matrix n n ℂ →ₗ[ℝ] V}
  {ι : Type u} [Fintype ι] {e : ι → Matrix n n ℂ}
  {Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ} {m : ι → ℕ} {h : ι → Matrix n n ℂ}
  {Q : Coord → Matrix n n ℂ} {q : ℝ → Matrix n n ℂ}

/-- The term of order zero of fields, on the three coordinates. -/
def modelZero (inc : V →ₗ[ℝ] Matrix n n ℂ) (proj : Matrix n n ℂ →ₗ[ℝ] V)
    (A Φ : Coord → Fin 4 → Matrix n n ℂ) (x : Fin 3 → ℝ) : Blocks V →L[ℝ] Blocks V :=
  fieldTerm inc proj (A (Fin.cons 0 x), fun a => Φ (Fin.cons 0 x) a.castSucc)

/-- The angle about the knot near a point of the edge. -/
def planeAngle (p x : Fin 3 → ℝ) : ℝ :=
  (Complex.log (((x 0 : ℂ) + x 1 * Complex.I) *
    starRingEnd ℂ ((p 0 : ℂ) + p 1 * Complex.I))).im + Complex.arg ((p 0 : ℂ) + p 1 * Complex.I)

/-- The angle is smooth where the point is within a right angle. -/
theorem contDiffAt_planeAngle {p x : Fin 3 → ℝ} (hx : 0 < p 0 * x 0 + p 1 * x 1)
    {k : WithTop ℕ∞} : ContDiffAt ℝ k (planeAngle p) x := by
  have hw : ContDiff ℝ k fun x : Fin 3 → ℝ => ((x 0 : ℂ) + x 1 * Complex.I) *
      starRingEnd ℂ ((p 0 : ℂ) + p 1 * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (0 : Fin 3))).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin 3))).mul
        contDiff_const)).mul contDiff_const
  have hs : ((x 0 : ℂ) + x 1 * Complex.I) * starRingEnd ℂ ((p 0 : ℂ) + p 1 * Complex.I) ∈
      Complex.slitPlane := Or.inl (by simp; linarith)
  exact (Complex.imCLM.contDiff.contDiffAt.comp x
    (((Complex.contDiffAt_log hs).restrict_scalars ℝ).comp x hw.contDiffAt)).add contDiffAt_const

/-- It is the angle of `x¹ + i x²`. -/
theorem planeAngle_spec {p x : Fin 3 → ℝ} (hp : 0 < p 0 ^ 2 + p 1 ^ 2) :
    (x 0 : ℂ) + x 1 * Complex.I =
      (√(x 0 ^ 2 + x 1 ^ 2) : ℂ) * Complex.exp ((planeAngle p x : ℂ) * Complex.I) := by
  set ζ := (x 0 : ℂ) + x 1 * Complex.I
  set ζ₀ := (p 0 : ℂ) + p 1 * Complex.I with hζ₀
  have hn : ‖ζ₀‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hζ₀, Complex.normSq_add_mul_I]
  have hne : (‖ζ₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h0 => by
    rw [h0] at hn; simp at hn; linarith
  have h1 := Complex.norm_mul_exp_arg_mul_I (ζ * starRingEnd ℂ ζ₀)
  rw [norm_mul, Complex.norm_conj, Complex.ofReal_mul] at h1
  have h2 := Complex.norm_mul_exp_arg_mul_I ζ₀
  have h3 : starRingEnd ℂ ζ₀ * ζ₀ = (‖ζ₀‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hr : ‖ζ‖ = √(x 0 ^ 2 + x 1 ^ 2) := by
    rw [Complex.norm_def, show Complex.normSq ζ = x 0 ^ 2 + x 1 ^ 2 from
      Complex.normSq_add_mul_I _ _]
  refine mul_right_cancel₀ (pow_ne_zero 2 hne) ?_
  have he : Complex.exp ((planeAngle p x : ℂ) * Complex.I) =
      Complex.exp (((ζ * starRingEnd ℂ ζ₀).arg : ℂ) * Complex.I) *
        Complex.exp ((ζ₀.arg : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, planeAngle, Complex.log_im]
    congr 1
    push_cast
    ring
  rw [← hr, he]
  calc ζ * (‖ζ₀‖ : ℂ) ^ 2 = (ζ * starRingEnd ℂ ζ₀) * ζ₀ := by rw [mul_assoc, h3]
    _ = ((‖ζ‖ : ℂ) * ‖ζ₀‖ * Complex.exp (((ζ * starRingEnd ℂ ζ₀).arg : ℂ) * Complex.I)) *
        ((‖ζ₀‖ : ℂ) * Complex.exp ((ζ₀.arg : ℂ) * Complex.I)) := by rw [h1, h2]
    _ = _ := by ring

omit [DecidableEq n] in
/-- `y^(-1/2)` as a power. -/
theorem rpow_half_sub_one {y : ℝ} (hy : 0 < y) : y ^ ((1 : ℝ) / 2 - 1) = √y / y := by
  rw [Real.rpow_sub hy, Real.rpow_one, Real.sqrt_eq_rpow]

namespace IsModelPotential

variable (P : IsModelPotential G t H e Λ m h Q q) (hG : Gauge.IsCompactSimpleUnitaryGroup G)
  (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H)

include P hG ht hH

/-- The turned fields off the plane, through the three functions of the angle. -/
theorem turn_fields {p x : Fin 3 → ℝ} (hp : 0 < p 0 ^ 2 + p 1 ^ 2) (hy : 0 < x 2)
    (hr : x 0 ^ 2 + x 1 ^ 2 ≠ 0) :
    let T := turn H (planeAngle p x)
    let σ := edgeAngle x
    let ρ := (√(x 0 ^ 2 + x 1 ^ 2))⁻¹
    let a := t 0 + H - Real.tanh σ • deriv q σ
    let c := ∑ i, (Real.exp (-Λ i (q σ)) - (Real.sinh σ)⁻¹) • e i
    T (knotConnection Q (Fin.cons 0 x) 1) = (x 1 / (x 0 ^ 2 + x 1 ^ 2)) • a ∧
      T (knotConnection Q (Fin.cons 0 x) 2) = -((x 0 / (x 0 ^ 2 + x 1 ^ 2)) • a) ∧
      T (knotHiggs e Λ m Q (Fin.cons 0 x) 0) =
        ρ • ((Real.cosh σ)⁻¹ • deriv q σ - (Real.sinh σ)⁻¹ • t 0) + (x 2)⁻¹ • t 0 ∧
      T (knotHiggs e Λ m Q (Fin.cons 0 x) 1) = skewPart n (ρ • c) + (x 2)⁻¹ • t 1 ∧
      T (knotHiggs e Λ m Q (Fin.cons 0 x) 2) = crossPart n (ρ • c) + (x 2)⁻¹ • t 2 := by
  intro T σ ρ a c
  set z : Coord := Fin.cons 0 x
  have hz : 0 < z 3 := hy
  have hrz : z 1 ^ 2 + z 2 ^ 2 ≠ 0 := hr
  have hs : 0 < x 0 ^ 2 + x 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hr)
  set r := √(x 0 ^ 2 + x 1 ^ 2)
  have hr0 : 0 < r := Real.sqrt_pos.2 hs
  have hσz : knotAngle z = σ := (edgeAngle_tail hz hrz).symm
  have hsinh : Real.sinh σ = x 2 * r⁻¹ := Real.sinh_arsinh _
  have hS0 : Real.sinh σ ≠ 0 := by rw [hsinh]; positivity
  have hR : axisDist z = r * Real.cosh σ := by
    rw [← Real.sqrt_sq (Real.cosh_pos σ).le, Real.cosh_sq, hsinh, ← Real.sqrt_mul hs.le]
    show √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) = _
    congr 1
    have : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt hs.le
    field_simp
    rw [this]; ring
  have hy' : x 2 = r * Real.sinh σ := by rw [hsinh]; field_simp
  have hfix : ∀ X ∈ knotTorus G t, T X = X := fun X hX => by
    have hc : Commute (planeAngle p x • H) X :=
      (Commute.smul_left (show Commute H X from commute_of_commute_first hG ht hH.1
        (mem_knotTorus.1 hX).1 hH.2.1 (mem_knotTorus.1 hX).2) _)
    show turn H _ X = X
    rw [turn_apply, hc.neg_left.exp_left.eq, mul_assoc,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl (planeAngle p x • H)).neg_left,
      neg_add_cancel, NormedSpace.exp_zero, mul_one]
  have hd : ∀ μ, fderiv ℝ Q z (Pi.single μ 1) =
      logRadiusDeriv z μ • (t 0 + H) + knotAngleDeriv z μ • deriv q σ := fun μ => by
    have he : Q =ᶠ[𝓝 z] profilePotential (t 0 + H) q := eventually_of_mem
      (isOpen_offPlane.mem_nhds ⟨hz, hrz⟩) fun w hw => P.profile w hw.1 hw.2
    rw [he.fderiv_eq, ← hσz]
    exact fderiv_profilePotential (fun s hs => (P.ode s hs).2.1.hasDerivAt) hz hrz μ
  have hW : T (rootField e Λ m Q z) =
      r⁻¹ • c + (x 2)⁻¹ • (t 1 - Complex.I • t 2) := by
    have hT : ∀ i, T (e i) =
        Complex.exp (-((m i : ℂ) * ((planeAngle p x : ℂ) * Complex.I))) • e i := fun i => by
      have hh := exp_mul_mul_exp_neg (A := -(planeAngle p x • H)) (e := e i)
        (c := -((m i : ℂ) * ((planeAngle p x : ℂ) * Complex.I))) (by
          rw [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, ← neg_sub', ← smul_sub,
            P.roots.eigen i H hH.1 hH.2.1, P.roots.weight, ← Complex.coe_smul, smul_smul, neg_smul]
          congr 2
          push_cast; ring)
      rw [neg_neg] at hh
      exact (turn_apply H _ _).trans hh
    have hTs : ∀ (b : ℂ) (M : Matrix n n ℂ), T (b • M) = b • T M := fun b M => by
      simp only [T, turn_apply, mul_smul_comm, smul_mul_assoc]
    have hQe : ∀ i, Real.exp (-Λ i (Q z)) = Real.exp (-Λ i (q σ)) / r ^ (m i + 1) := fun i => by
      rw [P.profile z hz hrz, profilePotential, hσz, show z 1 = x 0 from rfl,
        show z 2 = x 1 from rfl, map_add, map_smul, map_add, P.roots.degree, P.roots.weight,
        smul_eq_mul, ← Real.exp_log (pow_pos hr0 (m i + 1)), ← Real.exp_sub, Real.log_pow,
        Real.log_sqrt hs.le]
      congr 1
      push_cast
      ring
    rw [← P.roots.sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, rootField,
      map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hTs, hT, smul_smul, hQe, ← Complex.coe_smul (r⁻¹), ← Complex.coe_smul (x 2)⁻¹,
      ← Complex.coe_smul (Real.exp _ - _), smul_smul, ← add_smul]
    congr 1
    show ((x 0 : ℂ) + x 1 * Complex.I) ^ m i * _ * _ = _
    rw [planeAngle_spec hp, mul_pow, ← Complex.exp_nat_mul, hy', Complex.exp_neg]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
    have hSc : (Real.sinh σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hS0
    have hec := Complex.exp_ne_zero ((m i : ℂ) * ((planeAngle p x : ℂ) * Complex.I))
    push_cast
    rw [← Complex.ofReal_sinh] at *
    field_simp
    ring
  obtain ⟨hp1, hp2⟩ := IsLieCarrier.parts_turn hG hH.1 (planeAngle p x) (rootField e Λ m Q z)
  have hsk := fun a => conjTranspose_eq_neg_of_mem_span hG
    (Submodule.subset_span (ht.1 a) : t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show T (fderiv ℝ Q z (Pi.single 2 1)) = _
    rw [hfix _ (P.fderiv_mem hz _), hd]
    show (x 1 / (x 0 ^ 2 + x 1 ^ 2)) • (t 0 + H) +
      (x 1 / (axisDist z * (x 2 + axisDist z)) - x 1 / (x 0 ^ 2 + x 1 ^ 2)) • deriv q σ = _
    have key : x 1 / (axisDist z * (x 2 + axisDist z)) - x 1 / (x 0 ^ 2 + x 1 ^ 2) =
        -(x 1 / (x 0 ^ 2 + x 1 ^ 2) * Real.tanh σ) := by
      rw [hR, hy', Real.tanh_eq_sinh_div_cosh, ← Real.sq_sqrt hs.le]
      have := Real.cosh_sq_sub_sinh_sq σ
      have hcp := Real.cosh_pos σ
      have hne : Real.sinh σ + Real.cosh σ ≠ 0 := by
        rw [Real.sinh_add_cosh]; exact (Real.exp_pos σ).ne'
      field_simp
      linear_combination -(x 1) * √(x 0 ^ 2 + x 1 ^ 2) ^ 2 * this
    rw [key]
    module
  · show T (-fderiv ℝ Q z (Pi.single 1 1)) = _
    rw [map_neg, hfix _ (P.fderiv_mem hz _), hd]
    show -((x 0 / (x 0 ^ 2 + x 1 ^ 2)) • (t 0 + H) +
      (x 0 / (axisDist z * (x 2 + axisDist z)) - x 0 / (x 0 ^ 2 + x 1 ^ 2)) • deriv q σ) = _
    have key : x 0 / (axisDist z * (x 2 + axisDist z)) - x 0 / (x 0 ^ 2 + x 1 ^ 2) =
        -(x 0 / (x 0 ^ 2 + x 1 ^ 2) * Real.tanh σ) := by
      rw [hR, hy', Real.tanh_eq_sinh_div_cosh, ← Real.sq_sqrt hs.le]
      have := Real.cosh_sq_sub_sinh_sq σ
      have hcp := Real.cosh_pos σ
      have hne : Real.sinh σ + Real.cosh σ ≠ 0 := by
        rw [Real.sinh_add_cosh]; exact (Real.exp_pos σ).ne'
      field_simp
      linear_combination -(x 0) * √(x 0 ^ 2 + x 1 ^ 2) ^ 2 * this
    rw [key]
    module
  · show T (fderiv ℝ Q z (Pi.single 3 1)) = _
    rw [hfix _ (P.fderiv_mem hz _), hd]
    show (0 : ℝ) • (t 0 + H) + (axisDist z)⁻¹ • deriv q σ = _
    rw [zero_smul, zero_add, hR, hy', mul_inv, mul_inv, smul_sub, smul_smul, smul_smul]
    abel
  · show T (skewPart n _) = _
    rw [← hp1]
    show skewPart n (T _) = _
    rw [hW, map_add, map_smul (skewPart n) (x 2)⁻¹, (parts_sub (hsk 1) (hsk 2)).1]
  · show T (crossPart n _) = _
    rw [← hp2]
    show crossPart n (T _) = _
    rw [hW, map_add, map_smul (crossPart n) (x 2)⁻¹, (parts_sub (hsk 1) (hsk 2)).2]

/-- **The frame at the edge.** -/
theorem exists_edge_frame (hV : IsLieCarrier G inc proj) {A Φ : Coord → Fin 4 → Matrix n n ℂ}
    (hf : ∀ z : Coord, 0 < z 3 → A z = knotConnection Q z ∧ Φ z = knotHiggs e Λ m Q z)
    (hmem : ∀ z : Coord, 0 < z 3 → ∀ μ, A z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
      Φ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {p : Fin 3 → ℝ} (hp2 : p 2 = 0) (hp : 0 < p 0 ^ 2 + p 1 ^ 2) :
    ∃ (O : Set (Fin 3 → ℝ)) (Γ Δ : (Fin 3 → ℝ) → Blocks V →L[ℝ] Blocks V) (C : ℝ),
      IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ ∞ Γ O ∧ ContDiffOn ℝ ∞ Δ O ∧
      (∀ x ∈ O, (∀ w, Γ x (Δ x w) = w) ∧ (∀ w, Δ x (Γ x w) = w) ∧
        (∀ v w, ⟪Γ x v, w⟫ = ⟪v, Δ x w⟫) ∧
        (∀ ξ w, Γ x (symbolMap ξ w) = symbolMap ξ (Γ x w)) ∧
        fderiv ℝ Γ x (Pi.single 2 1) = 0) ∧
      ∀ x ∈ O, 0 < x 2 →
        ‖Γ x ∘L modelZero inc proj A Φ x ∘L Δ x -
            (x 2)⁻¹ • poleMap (fun b => carrierAd inc proj (t b))‖ ≤
          C * x 2 ^ ((1 : ℝ) / 2 - 1) ∧
        ∀ j : Fin 2, ‖fderiv ℝ (fun w => Γ w ∘L modelZero inc proj A Φ w ∘L Δ w -
            (w 2)⁻¹ • poleMap (fun b => carrierAd inc proj (t b))) x
              (Pi.single j.castSucc 1)‖ ≤ C * x 2 ^ ((1 : ℝ) / 2 - 1) := by
  -- the neighbourhood
  have hU : ∀ᶠ x in 𝓝 p, 0 < p 0 * x 0 + p 1 * x 1 ∧ edgeAngle x < 1 / 2 := by
    have h0 : edgeAngle p < 1 / 2 := by
      rw [edgeAngle, hp2, zero_mul, Real.arsinh_zero]
      norm_num
    exact ((Continuous.continuousAt (by fun_prop : Continuous fun x : Fin 3 → ℝ =>
      p 0 * x 0 + p 1 * x 1)).eventually_mem (Ioi_mem_nhds (show (0 : ℝ) < _ by nlinarith))).and
      ((contDiffAt_edgeAngle (k := 0) hp.ne').continuousAt.eventually_mem (Iio_mem_nhds h0))
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  have hK : ∀ x ∈ Metric.closedBall p ρ, 0 < p 0 * x 0 + p 1 * x 1 ∧
      x 0 ^ 2 + x 1 ^ 2 ≠ 0 ∧ edgeAngle x ≤ 1 / 2 := fun x hx => by
    refine ⟨(hball hx).1, fun h0 => ?_, (hball hx).2.le⟩
    have h1 : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
    have h2 : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
    have := (hball hx).1
    simp [h1, h2] at this
  have hθ : ∀ x ∈ Metric.ball p ρ, ContDiffAt ℝ ∞ (planeAngle p) x := fun x hx =>
    contDiffAt_planeAngle (hK x (Metric.ball_subset_closedBall hx)).1
  -- the four pieces
  obtain ⟨ha, hb, hc⟩ := P.isEdgeSmall_profiles hG ht
  let L : ((Fin 4 → Matrix n n ℂ) × (Fin 3 → Matrix n n ℂ)) →ₗ[ℝ] Blocks V →L[ℝ] Blocks V :=
    fieldTerm inc proj
  let L₁ : Matrix n n ℂ →L[ℝ] Blocks V →L[ℝ] Blocks V := LinearMap.toContinuousLinearMap
    (L ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ LinearMap.single ℝ (fun _ : Fin 4 => Matrix n n ℂ) 2 ∘ₗ
      (-LinearMap.id))
  let L₂ : Matrix n n ℂ →L[ℝ] Blocks V →L[ℝ] Blocks V := LinearMap.toContinuousLinearMap
    (L ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ LinearMap.single ℝ (fun _ : Fin 4 => Matrix n n ℂ) 1)
  let L₃ : Matrix n n ℂ →L[ℝ] Blocks V →L[ℝ] Blocks V := LinearMap.toContinuousLinearMap
    (L ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ LinearMap.single ℝ (fun _ : Fin 3 => Matrix n n ℂ) 0)
  let L₄ : Matrix n n ℂ →L[ℝ] Blocks V →L[ℝ] Blocks V := LinearMap.toContinuousLinearMap
    (L ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ
      (LinearMap.single ℝ (fun _ : Fin 3 => Matrix n n ℂ) 1 ∘ₗ (skewPart n).toLinearMap +
        LinearMap.single ℝ (fun _ : Fin 3 => Matrix n n ℂ) 2 ∘ₗ (crossPart n).toLinearMap))
  let g₁ : (Fin 3 → ℝ) → ℝ := fun x => x 0 / (x 0 ^ 2 + x 1 ^ 2)
  let g₂ : (Fin 3 → ℝ) → ℝ := fun x => x 1 / (x 0 ^ 2 + x 1 ^ 2)
  let g₃ : (Fin 3 → ℝ) → ℝ := fun x => (√(x 0 ^ 2 + x 1 ^ 2))⁻¹
  have hq : ∀ k : Fin 3, ∀ x : Fin 3 → ℝ, ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => x k) x := fun k _ =>
    (contDiff_apply ℝ ℝ k).contDiffAt
  have hg : ∀ x ∈ Metric.closedBall p ρ,
      ContDiffAt ℝ 1 g₁ x ∧ ContDiffAt ℝ 1 g₂ x ∧ ContDiffAt ℝ 1 g₃ x := fun x hx =>
    ⟨(hq 0 x).div (((hq 0 x).pow 2).add ((hq 1 x).pow 2)) (hK x hx).2.1,
      (hq 1 x).div (((hq 0 x).pow 2).add ((hq 1 x).pow 2)) (hK x hx).2.1,
      ((((hq 0 x).pow 2).add ((hq 1 x).pow 2)).sqrt (hK x hx).2.1).inv
        (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (by positivity) (Ne.symm (hK x hx).2.1)))⟩
  have hKc := isCompact_closedBall p ρ
  have hK0 : ∀ x ∈ Metric.closedBall p ρ, x 0 ^ 2 + x 1 ^ 2 ≠ 0 ∧ edgeAngle x ≤ 1 / 2 :=
    fun x hx => (hK x hx).2
  obtain ⟨C₁, h1⟩ := (ha.map L₁).exists_bound hKc hK0 fun x hx => (hg x hx).1
  obtain ⟨C₂, h2⟩ := (ha.map L₂).exists_bound hKc hK0 fun x hx => (hg x hx).2.1
  obtain ⟨C₃, h3⟩ := (hb.map L₃).exists_bound hKc hK0 fun x hx => (hg x hx).2.2
  obtain ⟨C₄, h4⟩ := (hc.map L₄).exists_bound hKc hK0 fun x hx => (hg x hx).2.2
  refine ⟨Metric.ball p ρ, fun x => blockRotation inc proj H (planeAngle p x),
    fun x => blockRotation inc proj H (-planeAngle p x), C₁ + C₂ + C₃ + C₄, Metric.isOpen_ball,
    Metric.mem_ball_self hρ,
    fun x hx => ((contDiff_blockRotation inc proj H).contDiffAt.comp x (hθ x hx)).contDiffWithinAt,
    fun x hx =>
      ((contDiff_blockRotation inc proj H).contDiffAt.comp x (hθ x hx).neg).contDiffWithinAt,
    fun x hx => ⟨hV.blockRotation_blockRotation hG hH.1 _, fun w => by
      have := hV.blockRotation_blockRotation hG hH.1 (-planeAngle p x) w
      rwa [neg_neg] at this, hV.blockRotation_adjoint hG hH.1 _,
      fun ξ w => blockDiag_symbolMap _ ξ w,
      ?_⟩, ?_⟩
  · -- no dependence on the height
    let Pr : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ :=
      ContinuousLinearMap.pi ![ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 0,
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 1, 0]
    set Γ : (Fin 3 → ℝ) → Blocks V →L[ℝ] Blocks V := fun x =>
      blockRotation inc proj H (planeAngle p x)
    have hfun : Γ = Γ ∘ Pr := by
      funext w; simp [Γ, Pr, planeAngle]
    have hdiff : DifferentiableAt ℝ Γ (Pr x) :=
      ((contDiff_blockRotation inc proj H (k := 1)).contDiffAt.comp (Pr x)
        (contDiffAt_planeAngle (by
        simpa [Pr] using (hK x (Metric.ball_subset_closedBall hx)).1))).differentiableAt one_ne_zero
    rw [hfun, (hdiff.hasFDerivAt.comp x Pr.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
    have : Pr (Pi.single 2 1) = 0 := by
      funext k; fin_cases k <;> simp [Pr]
    rw [this, map_zero]
  · intro x hx hy
    have hxK := Metric.ball_subset_closedBall hx
    let F : (Fin 3 → ℝ) → Blocks V →L[ℝ] Blocks V := fun w =>
      g₁ w • L₁ (t 0 + H - Real.tanh (edgeAngle w) • deriv q (edgeAngle w)) +
        g₂ w • L₂ (t 0 + H - Real.tanh (edgeAngle w) • deriv q (edgeAngle w)) +
        g₃ w • L₃ ((Real.cosh (edgeAngle w))⁻¹ • deriv q (edgeAngle w) -
          (Real.sinh (edgeAngle w))⁻¹ • t 0) +
        g₃ w • L₄ (∑ i, (Real.exp (-Λ i (q (edgeAngle w))) -
          (Real.sinh (edgeAngle w))⁻¹) • e i)
    have hR : ∀ w ∈ Metric.ball p ρ ∩ upperThree,
        blockRotation inc proj H (planeAngle p w) ∘L modelZero inc proj A Φ w ∘L
            blockRotation inc proj H (-planeAngle p w) -
          (w 2)⁻¹ • poleMap (fun b => carrierAd inc proj (t b)) = F w := by
      rintro w ⟨hw, hw2⟩
      have hz : 0 < (Fin.cons 0 w : Coord) 3 := hw2
      obtain ⟨e1, e2, f0, f1, f2⟩ := P.turn_fields hG ht hH hp hw2
        (hK0 w (Metric.ball_subset_closedBall hw)).1
      refine ContinuousLinearMap.ext fun v => ?_
      rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        modelZero, hV.blockRotation_fieldTerm hG hH.1 _ (fun μ => (hmem _ hz μ).1)
          (fun b => (hmem _ hz _).2), hV.blockRotation_blockRotation hG hH.1, _root_.smul_apply,
        ← fieldTerm_pole]
      simp only [(hf _ hz).1, (hf _ hz).2]
      have hF : F w = fieldTerm inc proj
          (LinearMap.inl ℝ _ _ (Pi.single 2 (-(g₁ w • (t 0 + H -
              Real.tanh (edgeAngle w) • deriv q (edgeAngle w)))) +
            Pi.single 1 (g₂ w • (t 0 + H - Real.tanh (edgeAngle w) • deriv q (edgeAngle w)))) +
          LinearMap.inr ℝ _ _ (Pi.single 0 (g₃ w • ((Real.cosh (edgeAngle w))⁻¹ •
              deriv q (edgeAngle w) - (Real.sinh (edgeAngle w))⁻¹ • t 0)) +
            (Pi.single 1 (skewPart n (g₃ w • ∑ i, (Real.exp (-Λ i (q (edgeAngle w))) -
                (Real.sinh (edgeAngle w))⁻¹) • e i)) +
              Pi.single 2 (crossPart n (g₃ w • ∑ i, (Real.exp (-Λ i (q (edgeAngle w))) -
                (Real.sinh (edgeAngle w))⁻¹) • e i))))) := by
        simp only [F, L₁, L₂, L₃, L₄, L, ← map_smul]
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.add_apply,
          LinearMap.neg_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe,
          LinearMap.coe_single, map_add]
        abel
      rw [hF, ← _root_.smul_apply, ← map_smul, ← _root_.sub_apply, ← map_sub]
      congr 2
      refine Prod.ext (funext fun μ => ?_) (funext fun b => ?_)
      · fin_cases μ
        · simp [knotConnection]
        · simpa [g₂] using e1
        · simpa [g₁] using e2
        · simp [knotConnection]
      · fin_cases b
        · simpa [g₃, sub_eq_iff_eq_add] using f0
        · simpa [g₃, sub_eq_iff_eq_add] using f1
        · simpa [g₃, sub_eq_iff_eq_add] using f2
    obtain ⟨d1, b1, D1⟩ := h1 x hxK hy
    obtain ⟨d2, b2, D2⟩ := h2 x hxK hy
    obtain ⟨d3, b3, D3⟩ := h3 x hxK hy
    obtain ⟨d4, b4, D4⟩ := h4 x hxK hy
    rw [rpow_half_sub_one hy, add_mul, add_mul, add_mul]
    refine ⟨(congrArg norm (hR x ⟨hx, hy⟩)).le.trans (norm_add₄_le.trans
      (add_le_add (add_le_add (add_le_add b1 b2) b3) b4)), fun j => ?_⟩
    have he : (fun w => blockRotation inc proj H (planeAngle p w) ∘L modelZero inc proj A Φ w ∘L
          blockRotation inc proj H (-planeAngle p w) -
        (w 2)⁻¹ • poleMap (fun b => carrierAd inc proj (t b))) =ᶠ[𝓝 x] F :=
      eventually_of_mem ((Metric.isOpen_ball.inter isOpen_upperThree).mem_nhds ⟨hx, hy⟩) hR
    rw [he.fderiv_eq]
    have hd : HasFDerivAt F _ x :=
      ((d1.hasFDerivAt.add d2.hasFDerivAt).add d3.hasFDerivAt).add d4.hasFDerivAt
    rw [hd.fderiv]
    exact norm_add₄_le.trans (add_le_add (add_le_add (add_le_add (D1 j) (D2 j)) (D3 j)) (D4 j))

end IsModelPotential

/-- The system of a model on a space that carries the Lie algebra. -/
theorem exists_system_of_carrier (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H)
    {A Φ : Coord → Fin 4 → Matrix n n ℂ} (hM : IsModelKnotSolution G t H A Φ)
    (hV : IsLieCarrier G inc proj) :
    ∃ S : System (Blocks V), (∀ j : Fin 3, S.symbol j = symbolMap (Pi.single j.castSucc 1)) ∧
      ∀ z : Coord, 0 < z 3 → ∀ w,
        S.zero (Fin.tail z) w = remainderMap inc proj (0, A z, Φ z) w := by
  obtain ⟨ι, _, e, Λ, m, h, Q, q, P, hf⟩ := exists_modelPotential hG ht hH hM
  obtain ⟨a, f, ha, hfc, hscaled⟩ := exists_scaled_modelKnotSolution hG ht hH hM
  have hmem := fun z (hz : (0 : ℝ) < z 3) => (hM.2.2.2.1 z hz).1
  have hm : ∀ b, t b ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := fun b =>
    Submodule.subset_span (ht.1 b)
  -- no dependence on the first coordinate, and the degree
  have hmove : ∀ c : ℝ, 0 < c → ∀ z w : Coord, 0 < z 3 → Fin.tail w = c • Fin.tail z →
      A w = c⁻¹ • A z ∧ Φ w = c⁻¹ • Φ z := fun c hc z w hz hw => by
    have hw3 : w 3 = c * z 3 := congrFun hw 2
    have hw0 : 0 < w 3 := by rw [hw3]; positivity
    have hd : axisDist w = c * axisDist z := by
      rw [← Real.sqrt_sq hc.le, axisDist, axisDist, ← Real.sqrt_mul (sq_nonneg c), hw3,
        show w 1 = c * z 1 from congrFun hw 0, show w 2 = c * z 2 from congrFun hw 1]
      congr 1; ring
    have hdir : (axisDist w)⁻¹ • Fin.tail w = (axisDist z)⁻¹ • Fin.tail z := by
      rw [hw, hd, smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
    obtain ⟨a1, f1⟩ := hscaled w hw0
    obtain ⟨a2, f2⟩ := hscaled z hz
    rw [hdir, ← a2] at a1
    rw [hdir, ← f2] at f1
    constructor <;> refine (inv_smul_smul₀ hw0.ne' _).symm.trans ?_ <;>
      rw [‹w 3 • _ = z 3 • _›, smul_smul, hw3, mul_inv, mul_assoc, inv_mul_cancel₀ hz.ne', mul_one]
  have hzero : ∀ z : Coord, 0 < z 3 → modelZero inc proj A Φ (Fin.tail z) =
      zeroTerm (fun μ => carrierAd inc proj (A z μ))
        fun b => carrierAd inc proj (Φ z b.castSucc) := fun z hz => by
    obtain ⟨h1, h2⟩ := hmove 1 one_pos z (Fin.cons 0 (Fin.tail z)) hz (by simp)
    rw [modelZero, h1, h2, inv_one, one_smul, one_smul]
    rfl
  have h03 : ∀ z : Coord, 0 < z 3 →
      carrierAd inc proj (A z 0) = 0 ∧ carrierAd inc proj (A z 3) = 0 := fun z hz => by
    simp [(hf z hz).1, knotConnection]
  have hskA : ∀ z : Coord, 0 < z 3 → ∀ μ v w, ⟪carrierAd inc proj (A z μ) v, w⟫ =
      -⟪v, carrierAd inc proj (A z μ) w⟫ := fun z hz μ =>
    hV.carrierAd_skew hG (hmem z hz μ).1
  have hskΦ : ∀ z : Coord, 0 < z 3 → ∀ (b : Fin 3) v w,
      ⟪carrierAd inc proj (Φ z b.castSucc) v, w⟫ =
        -⟪v, carrierAd inc proj (Φ z b.castSucc) w⟫ := fun z hz b =>
    hV.carrierAd_skew hG (hmem z hz _).2
  have hs3 : ∀ j : Fin 3, (Pi.single j.castSucc 1 : Fin 4 → ℝ) 3 = 0 := fun j =>
    Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne' _
  -- the bound
  have hH2 : IsCompact {w : Fin 3 → ℝ | ∑ c, w c ^ 2 = 1 ∧ 0 ≤ w 2} := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_le continuous_const (continuous_apply 2)))
      ((Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 1)).subset fun w hw => ?_)
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro c
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, ← hw.1]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (w i)) (Finset.mem_univ c)
  obtain ⟨Ma, hMa⟩ := hH2.exists_bound_of_continuousOn ha
  obtain ⟨Mf, hMf⟩ := hH2.exists_bound_of_continuousOn hfc
  obtain ⟨K, hK, hKb⟩ := (LinearMap.toContinuousLinearMap (fieldTerm inc proj)).bound
  refine ⟨{
    symbol := fun j => symbolMap (Pi.single j.castSucc 1)
    zero := modelZero inc proj A Φ
    skew := fun j => symbolMap_skew (hs3 j)
    clifford := fun i j v => (symbolMap_clifford_single (Fin.castSucc_lt_last i).ne
      (Fin.castSucc_lt_last j).ne v).trans (by simp [Fin.castSucc_inj])
    contDiffOn_zero := ?_
    zero_smul := ?_
    symm := ?_
    anticomm := ?_
    radial := ?_
    bound := ⟨K * max |Ma| |Mf|, ?_⟩
    edge := ?_
    noKernel := ?_ }, fun j => rfl, fun z hz w => ?_⟩
  · -- smooth
    have hlift : ContDiff ℝ ∞ fun x : Fin 3 → ℝ => (Fin.cons 0 x : Coord) :=
      contDiff_pi.2 fun μ => by
      refine Fin.cases ?_ (fun c => ?_) μ
      · simpa using contDiff_const
      · simpa using contDiff_apply ℝ ℝ c
    have hmaps : MapsTo (fun x : Fin 3 → ℝ => (Fin.cons 0 x : Coord)) upperThree {z | 0 < z 3} :=
      fun x hx => hx
    exact (LinearMap.toContinuousLinearMap (fieldTerm inc proj)).contDiff.comp_contDiffOn
      ((hM.2.1.comp hlift.contDiffOn hmaps).prodMk (contDiffOn_pi.2 fun b =>
        (contDiffOn_pi.1 (hM.2.2.1.comp hlift.contDiffOn hmaps) b.castSucc)))
  · intro c hc x hx
    obtain ⟨h1, h2⟩ := hmove c hc (Fin.cons 0 x) (Fin.cons 0 (c • x)) hx (by simp)
    rw [modelZero, h1, h2, modelZero, ← map_smul]
    rfl
  · intro x hx v w
    have hz : 0 < (Fin.cons 0 x : Coord) 3 := hx
    exact zeroTerm_symm (hskA _ hz) (hskΦ _ hz) (h03 _ hz).1 (h03 _ hz).2 v w
  · intro x hx v
    exact zeroTerm_anticomm (h03 (Fin.cons 0 x) hx).1 (h03 _ hx).2 v
  · intro x hx v w
    have hz : 0 < (Fin.cons 0 x : Coord) 3 := hx
    refine zeroTerm_radial (hskA _ hz) (hskΦ _ hz) (h03 _ hz).1 (h03 _ hz).2 (y := x 2)
      (x₁ := x 0) (x₂ := x 1) ?_ v w
    rw [(hf _ hz).1, ← map_smul, ← map_smul, ← map_add]
    convert map_zero (carrierAd inc proj)
    have := P.rotation hz
    simp only [knotConnection, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
      smul_neg, ← sub_eq_add_neg]
    exact this
  · intro x hx
    have hz : 0 < (Fin.cons 0 x : Coord) 3 := hx
    obtain ⟨h1, h2⟩ := hscaled _ hz
    set z : Coord := Fin.cons 0 x
    have hw : (axisDist z)⁻¹ • Fin.tail z ∈ {w : Fin 3 → ℝ | ∑ c, w c ^ 2 = 1 ∧ 0 ≤ w 2} := by
      have hd := axisDist_pos hz
      refine ⟨?_, mul_nonneg (inv_nonneg.2 hd.le) hx.le⟩
      simp only [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add, inv_pow]
      show (axisDist z ^ 2)⁻¹ * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) = 1
      rw [← axisDist_sq, inv_mul_cancel₀ (pow_ne_zero 2 hd.ne')]
    rw [le_div_iff₀ hx]
    show ‖fieldTerm inc proj _‖ * _ ≤ _
    rw [mul_comm, ← Real.norm_of_nonneg hx.le, ← norm_smul, ← map_smul]
    refine (hKb _).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · show ‖z 3 • A z‖ ≤ _
      rw [h1]
      exact (hMa _ hw).trans ((le_abs_self _).trans (le_max_left _ _))
    · refine (pi_norm_le_iff_of_nonneg ((abs_nonneg Ma).trans (le_max_left _ _))).2 fun b => ?_
      show ‖(z 3 • Φ z) b.castSucc‖ ≤ _
      rw [h2]
      exact (norm_le_pi_norm _ _).trans
        ((hMf _ hw).trans ((le_abs_self _).trans (le_max_right _ _)))
  · intro p hp2 hp
    obtain ⟨O, Γ, Δ, C, hO, hpO, hΓ, hΔ, hframe, hpole⟩ :=
      P.exists_edge_frame hG ht hH hV hf hmem hp2 hp
    exact ⟨O, poleMap fun b => carrierAd inc proj (t b), Γ, Δ, 1 / 2, C, hO, hpO, by norm_num,
      poleMap_symm fun b => hV.carrierAd_skew hG (hm b), hV.norm_le_poleMap hG ht,
      fun j v => poleMap_symbolMap _ (hs3 j.succ) v, hΓ, hΔ,
      fun x hx => ⟨(hframe x hx).1, (hframe x hx).2.1, (hframe x hx).2.2.1,
        fun j v => (hframe x hx).2.2.2.1 _ v, (hframe x hx).2.2.2.2⟩, hpole⟩
  · intro d hd u hu hhom heq hedge
    refine P.eq_zero_of_homogeneous hG ht hH hV.injective hV.mem
      (cA := fun z μ => carrierAd inc proj (A z μ))
      (cΦ := fun z b => carrierAd inc proj (Φ z b.castSucc))
      (fun z hz μ X => by rw [hV.inc_carrierAd hG (hmem z hz μ).1, (hf z hz).1])
      (fun z hz b X => by rw [hV.inc_carrierAd hG (hmem z hz _).2, (hf z hz).2])
      hd hu hhom (fun z hz => ?_) hedge
    rw [← hzero z hz]
    exact heq (Fin.tail z) (tail_mem_upperThree hz)
  · show modelZero inc proj A Φ (Fin.tail z) w = _
    rw [hzero z hz]
    refine (remainderMap_eq_zeroTerm hV.proj_inc ?_
      (fun μ X => hV.inc_carrierAd hG (hmem z hz μ).1 X)
      (fun b X => hV.inc_carrierAd hG (hmem z hz _).2 X) w).symm
    simp [(hf z hz).2, knotHiggs]

attribute [local instance] Gauge.frobeniusInner in
/-- **The system of a model**: the linearised equations at a model knot solution of a label, on
the eight components in the Lie algebra, are a system of the estimates. -/
theorem exists_system (G : Submonoid (Matrix n n ℂ)) (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (t : Fin 3 → Matrix n n ℂ) (ht : Gauge.IsPrincipalTriple G t) (H : Matrix n n ℂ)
    (hH : IsKnotLabel G t H) (A Φ : Coord → Fin 4 → Matrix n n ℂ)
    (hM : IsModelKnotSolution G t H A Φ)
    (proj : Matrix n n ℂ →ₗ[ℝ] Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X : Submodule.span ℝ (Gauge.lieAlgebra G), proj X = X) :
    ∃ S : System (Blocks (Submodule.span ℝ (Gauge.lieAlgebra G))),
      (∀ j : Fin 3, S.symbol j = symbolMap (Pi.single j.castSucc 1)) ∧
      ∀ z : Coord, 0 < z 3 → ∀ w, S.zero (Fin.tail z) w =
        remainderMap (Submodule.subtype _) proj (0, A z, Φ z) w :=
  exists_system_of_carrier hG ht hH hM
    { mem := fun X => X.2
      proj_inc := hproj
      inc_proj := fun M hM' => congrArg Subtype.val (hproj ⟨M, hM'⟩)
      inner := fun _ _ => rfl }

end KapustinWitten.KnotEstimate

end
