/-
The linearised equation on the modes of a holomorphic curve, at a point.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeEstimate

/-!
# The linearised equation on a mode

With a correction of order zero the modes of a normal field go to the modes of the second type of
the linearised equation of the curve, up to multiples of the vectors `1` and `v` and smaller terms.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_modeCorrection_le`: the size of the correction.
* `SeibergWitten.VortexSurface.exists_pathHessian_mode_apply`: the equation.
-/

open Asymptotics Filter Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ δ C : ℝ} {g : ℂ → ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}

private theorem vortexDecay_le {r : ℝ} (hr : 0 ≤ r) : 0 ≤ vortexDecay δ r ∧
    vortexDecay δ r ≤ Real.exp (-(δ * r)) ∧ r * vortexDecay δ r ≤ Real.exp (-(δ * r)) := by
  have h1 := (Real.exp_pos (-(δ * r))).le
  refine ⟨div_nonneg h1 (by linarith), div_le_self h1 (by linarith), ?_⟩
  rw [vortexDecay, ← mul_div_assoc, div_le_iff₀ (by linarith)]
  nlinarith

/-- The correction of the modes is bounded, and it decays exponentially. -/
theorem exists_norm_modeCorrection_le (hC : HasRadialBounds g C δ)
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : HasBoundedDerivs e v)
    (hσ : IsNormalSection he u v Ω σ P B) :
    ∃ M, 0 ≤ M ∧ ∀ ρ, 1 ≤ ρ → ∀ t y, (t, y) ∈ Ω →
      ‖modeCorrection he u v κ g ρ P σ B t y‖ ≤ M * Real.exp (-(δ * (ρ * ‖σ t y‖))) := by
  let ι := {x : (ℝ × ℍ[ℝ]) × (ℝ × Y) // 1 ≤ x.1.1 ∧ x.2 ∈ Ω}
  let ρ (i : ι) : ℝ := i.1.1.1
  let w (i : ι) : ℍ[ℝ] := i.1.1.2
  let t (i : ι) : ℝ := i.1.2.1
  let y (i : ι) : Y := i.1.2.2
  let r (i : ι) : ℝ := ρ i * ‖σ (t i) (y i)‖
  have hr (i : ι) : 0 ≤ r i := mul_nonneg (zero_le_one.trans i.2.1) (norm_nonneg _)
  have hΩ (i : ι) : (t i, y i) ∈ Ω := i.2.2
  have on : (fun i => imQ (direction he u (y i))) =O[⊤] fun _ => (1 : ℝ) :=
    isBigO_of_le _ fun i => by rw [norm_imQ (hn1 _), norm_one]
  have oσ : (fun i => σ (t i) (y i)) =O[⊤] fun i => ‖σ (t i) (y i)‖ :=
    isBigO_of_le _ fun i => (norm_norm _).ge
  have ow : w =O[⊤] fun i => ‖w i‖ := isBigO_of_le _ fun i => (norm_norm _).ge
  have oB := hσ.hasBoundedDerivs.2.2.isBigO ⊤ t y
  have ov : (fun i => imQ (v (t i) (y i))) =O[⊤] fun _ => (1 : ℝ) :=
    (hv.comp he imQCLM.contDiff).isBigO ⊤ t y
  have m1 := (isBigO_massFactor hC (l := ⊤) hr).2
  have f1 := (isBigO_moveFactor hC (l := ⊤) hr).2
  have t1 := (isBigO_refl r ⊤).mul (isBigO_turnFactor hC (l := ⊤) hr)
  have o1 : (fun i => vortexDecay δ (r i)) =O[⊤] fun i => Real.exp (-(δ * r i)) :=
    isBigO_of_le _ fun i => by
      rw [Real.norm_of_nonneg (vortexDecay_le (hr i)).1, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (vortexDecay_le (hr i)).2.1
  have o2 : (fun i => r i * vortexDecay δ (r i)) =O[⊤] fun i => Real.exp (-(δ * r i)) :=
    isBigO_of_le _ fun i => by
      rw [Real.norm_of_nonneg (mul_nonneg (hr i) (vortexDecay_le (hr i)).1),
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (vortexDecay_le (hr i)).2.2
  -- the terms of order zero, times a function of the radius
  have h1 {f : ι → ℍ[ℝ]} {a : ι → ℝ}
      (ha : (fun i => r i * a i) =O[⊤] fun i => Real.exp (-(δ * r i)))
      (hf : f =O[⊤] fun i => ‖σ (t i) (y i)‖ * ‖w i‖) : (fun i => (ρ i * a i) • f i) =O[⊤]
        fun i => Real.exp (-(δ * r i)) * ‖w i‖ :=
    (((isBigO_refl (fun i => ρ i * a i) ⊤).smul hf).congr_right fun i => by
      simp only [r, smul_eq_mul]; ring).trans (ha.mul (isBigO_refl (fun i => ‖w i‖) ⊤))
  have h2 := h1 (m1.trans o1) ((((isBigO_inner ow (oσ.mul on)).smul
    ((isBigO_star (hσ.isBigO_lineForm ⊤ t y hv)).mul ov)).congr_right
      (g₂ := fun i => ‖σ (t i) (y i)‖ * ‖w i‖) fun i => by rw [smul_eq_mul]; ring).sub
        ((((hσ.isBigO_pathDirac ⊤ hΩ).mul on).mul (isBigO_star ow)).congr_right fun i => by ring))
  have h3 := h1 (t1.trans o2) (((isBigO_inner ow (oσ.mul on)).smul (oB.mul on)).congr_right
      (g₂ := fun i => ‖σ (t i) (y i)‖ * ‖w i‖) fun i => by rw [smul_eq_mul]; ring)
  have h4 := h1 (t1.trans o2) (((isBigO_inner ow oσ).smul oB).congr_right
      (g₂ := fun i => ‖σ (t i) (y i)‖ * ‖w i‖) fun i => by rw [smul_eq_mul]; ring)
  have h5 := h1 (f1.trans o1) (((isBigO_inner ow oσ).smul oB).congr_right
      (g₂ := fun i => ‖σ (t i) (y i)‖ * ‖w i‖) fun i => by rw [smul_eq_mul]; ring)
  have h6 : (fun i => modeCorrection he u v κ g (ρ i) P σ B (t i) (y i) (w i)) =O[⊤]
      fun i => Real.exp (-(δ * r i)) * ‖w i‖ := by
    refine ModePoint.isBigO_pair ((h2.const_smul_left (-√(κ / 2))).congr_left fun i => ?_)
      (((h3.const_smul_left (1 / 2 : ℝ)).sub ((h4.const_smul_left (1 / 2 : ℝ)).add h5)).congr_left
        fun i => ?_)
    all_goals rw [modeCorrection, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk]
    · simp only [WithLp.toLp_fst, Pi.smul_apply, r]
      module
    · simp only [WithLp.toLp_snd, Pi.smul_apply, r]
      module
  obtain ⟨M, hM, h7⟩ := h6.exists_nonneg
  rw [isBigOWith_top] at h7
  refine ⟨M, hM, fun ρ hρ t y hy => ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun w => ?_⟩
  refine (h7 ⟨((ρ, w), (t, y)), hρ, hy⟩).trans_eq ?_
  rw [norm_mul, norm_norm, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hg : IsProfile κ g) (hκ : 0 < κ)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)

include hu hu0 hg hκ hv hvl hv1 hσ

/-- **The linearised equation on a mode**, at a point off the curve. -/
theorem exists_pathHessian_mode_apply : ∃ C c ρ₀ : ℝ, 0 < c ∧ ∀ ρ, ρ₀ ≤ ρ →
    ∃ Z : ℝ → Y → ℍ[ℝ] →L[ℝ] SpinorPair,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] SpinorPair) ∞ (fun p : ℝ × Y => Z p.1 p.2) ∧
    (∀ t y, (t, y) ∈ Ω → ‖Z t y‖ ≤ C * Real.exp (-(c * ρ * ‖σ t y‖))) ∧
    ∀ N : ℝ → Y → ℍ[ℝ], ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => N p.1 p.2) →
    (∀ t y, imQ (v t y) * N t y = N t y * imQ (direction he u y)) → ∀ t y, (t, y) ∈ Ω →
    σ t y ≠ 0 → ∃ (a b : ℝ) (V : SpinorPair),
      pathHessian he u 1 (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
          (fun s z => mode v e κ g ρ σ N s z + Z s z (N s z)) t y =
        comode he u κ g ρ σ (curveOperator he u P B σ N) t y +
          WithLp.toLp 2 (a + b • imQ (v t y), 0) + V ∧
      |a| + |b| + ρ * ‖V‖ ≤ C * ρ * Real.exp (-(c * ρ * ‖σ t y‖)) *
        (‖N t y‖ + ∑ k, ‖pathDeriv e N t y (unit k)‖) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) : direction he u y ⬝ᵥ direction he u y = 1 :=
    dotProduct_direction_self he u (hu0 y)
  have hv' : HasBoundedDerivs e v := ⟨hv, hvl⟩
  obtain ⟨C, δ, hC⟩ := hg.exists_radialBounds hκ
  obtain ⟨M, hM, hZ⟩ := exists_norm_modeCorrection_le (κ := κ) hC hn1 hv' hσ
  obtain ⟨α, β, V, h1, hα, hβ, hV⟩ :=
    ModePoint.exists_isBigO_pathHessian hu hu0 hg hκ hn hn1 hv' hv1 hσ hC ⊤
  obtain ⟨A₁, hA₁, hα⟩ := hα.exists_nonneg
  obtain ⟨A₂, hA₂, hβ⟩ := hβ.exists_nonneg
  obtain ⟨A₃, hA₃, hV⟩ := hV.exists_nonneg
  rw [isBigOWith_top] at hα hβ hV
  obtain ⟨L, -, -, hL⟩ := exists_norm_modeVector_le (he := he) hn hv' hσ.hasBoundedDerivs.2.1
    hσ.hasBoundedDerivs.1
  refine ⟨M + A₁ + A₂ + A₃, δ, 1, hC.pos, fun ρ hρ => ⟨modeCorrection he u v κ g ρ P σ B,
    contMDiff_modeCorrection hg (zero_lt_one.trans_le hρ) hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul
      hσ.contMDiff_spinor fun w => (hL (fun _ _ => w) contMDiff_const).1, fun t y hy => ?_,
        fun N hN hNv t y hy h0 => ?_⟩⟩
  · refine (hZ ρ hρ t y hy).trans ?_
    rw [← mul_assoc δ]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · let i : ModePoint he u v Ω σ := ⟨ρ, hρ, N, hN, hNv, t, y, hy, h0⟩
    refine ⟨α i, β i, V i, ?_, ?_⟩
    · simp only [mode_add_modeCorrection]
      exact h1 i
    · have hρ0 := zero_lt_one.trans_le hρ
      obtain ⟨e1, e2, e3⟩ := vortexDecay_le (δ := δ) (mul_nonneg hρ0.le (norm_nonneg (σ t y)))
      have h2 := hα i
      have h3 := hβ i
      have h4 := hV i
      simp only [ModePoint.decay, ModePoint.size, ModePoint.jet, i, Real.norm_eq_abs, abs_mul,
        abs_of_pos hρ0, abs_of_nonneg e1, abs_norm] at h2 h3 h4
      set J := ‖N t y‖ + ∑ k, ‖pathDeriv e N t y (unit k)‖
      set D := vortexDecay δ (ρ * ‖σ t y‖)
      have hJ : 0 ≤ J := by positivity
      rw [abs_of_nonneg hJ] at h2 h3 h4
      have h5 : D * J ≤ Real.exp (-(δ * (ρ * ‖σ t y‖))) * J := mul_le_mul_of_nonneg_right e2 hJ
      have h6 : ρ * ‖σ t y‖ * D * J ≤ Real.exp (-(δ * (ρ * ‖σ t y‖))) * J :=
        mul_le_mul_of_nonneg_right e3 hJ
      rw [← mul_assoc δ] at h5 h6
      have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hρ0.le) hA₁
      have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hρ0.le) hA₂
      have h9 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 hρ0.le) hA₃
      have h10 := mul_le_mul_of_nonneg_left h4 hρ0.le
      have h11 : 0 ≤ M * (ρ * (Real.exp (-(δ * ρ * ‖σ t y‖)) * J)) := by positivity
      linarith

end SeibergWitten.VortexSurface
