/-
The extended Hessian at a pair after a right multiplication of the spinors.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Rotation
import Canon.Lemmas.SeibergWitten.LargeField.Setting
import Canon.Lemmas.SeibergWitten.VortexLine.Massive

/-!
# The extended Hessian after a right multiplication

The extended Hessian at a pair `(α, φ)` depends on `α` through the term `Σ eₖ ψ (αₖ / 2) n`.  Right
multiplication of the spinors by a function `h` with `∂ₖ h ≈ (αₖ / 2) h n` removes this term.  If
`φ n ≈ r h`, then it makes the term of the spinor a constant mass `r`.

## Main results

* `SeibergWitten.FlowAsymptotics.exists_norm_sliceTerm_zero_le`: the term at the pair zero.
* `SeibergWitten.FlowAsymptotics.norm_systemApply_rightMul_sub_le`: the right multiplication.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer Module
open FarTopology.InstantonClosed FurtherProofs.MonopoleKnot
open SeibergWitten.VortexLine (massTerm massTerm_apply norm_imQ_le norm_massTerm_sq
  norm_sliceSymbol sliceTerm_eq_add)

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.FlowAsymptotics

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The direction of a field is a unit vector. -/
theorem norm_imQ_direction (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {y : Y}
    (hu : u y ≠ 0) : ‖imQ (direction he u y)‖ = 1 :=
  LargeField.norm_imQ (by
    simpa only [dotProduct, Fin.sum_univ_three, ← sq] using direction_sq_add_sq_add_sq he u hu)

/-- The term of order zero of the extended Hessian at the pair zero is bounded in terms of the
structure functions of the frame and the derivatives of the direction. -/
theorem exists_norm_sliceTerm_zero_le (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (y : Y) → TangentSpace (𝓡 3) y) (y : Y),
      (∀ i j k, |structureFunction he i j k y| ≤ K) → ‖imQ (direction he u y)‖ ≤ 1 →
        (∀ k, ‖frameDeriv e k (fun z => imQ (direction he u z)) y‖ ≤ K) → ∀ v,
          ‖sliceTerm u 0 he y v‖ ≤ C * ‖v‖ := by
  refine ⟨‖tripleValue‖ * (18 * |K| * ‖valueTriple‖), by positivity,
    fun {e} he u y hK hn hd v => ?_⟩
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 0 0)
  rw [abs_of_nonneg hK0]
  have h1 : sliceTerm u 0 he y v =
      tripleValue (linearizationSymbol he u y 0 0 (valueTriple v, 0)) := by
    simp [sliceTerm]
    rfl
  have h2 : ‖linearizationSymbol he u y 0 0 (valueTriple v, 0)‖ ≤ 18 * K * ‖valueTriple v‖ := by
    obtain ⟨φ, b, f⟩ := valueTriple v
    have hc (i j k : Fin 3) : |frameLeviCivitaCoeff he i j k y| ≤ 3 / 2 * K := by
      rw [frameLeviCivitaCoeff, abs_div, abs_two, div_le_iff₀ two_pos]
      have := abs_le.1 (hK i j k)
      have := abs_le.1 (hK j k i)
      have := abs_le.1 (hK k i j)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hs (i : Fin 3) : ‖spinCoeff he i y‖ ≤ 3 * K := by
      refine (norm_imQ_le ![frameLeviCivitaCoeff he i 1 2 y, frameLeviCivitaCoeff he i 2 0 y,
        frameLeviCivitaCoeff he i 0 1 y]).trans ?_
      have : ‖![frameLeviCivitaCoeff he i 1 2 y, frameLeviCivitaCoeff he i 2 0 y,
          frameLeviCivitaCoeff he i 0 1 y]‖ ≤ 3 / 2 * K :=
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by fin_cases j <;> exact hc _ _ _
      linarith
    have hD (i : Fin 3) :
        ‖clifford (Pi.single i 1) (spinorDeriv he u y 0 φ (fun _ => 0) i)‖ ≤ 2 * K * ‖φ‖ := by
      have e1 : ‖imQ (Pi.single i 1)‖ = 1 := LargeField.norm_imQ (by simp)
      rw [clifford, norm_mul, e1, one_mul, spinorDeriv, zero_add, Pi.zero_apply, zero_div,
        zero_smul, sub_zero]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg one_half_pos.le]
      have e2 := mul_le_mul_of_nonneg_right (hs i) (norm_nonneg φ)
      have e3 := mul_le_mul_of_nonneg_left (mul_le_mul (hd i) hn (norm_nonneg _) hK0)
        (norm_nonneg φ)
      linarith
    have h3 : ‖dirac he u y 0 φ fun _ => 0‖ ≤ 6 * K * ‖φ‖ := by
      refine (norm_sum_le_of_le _ fun i _ => hD i).trans_eq ?_
      simp
      ring
    have h4 (k : Fin 3) : |linearizationForm he u y 0 φ b (fun _ => 0) (fun _ => 0) k| ≤
        3 * K * ‖b‖ := by
      have e1 : linearizationForm he u y 0 φ b (fun _ => 0) (fun _ => 0) k =
          ∑ m, structureFunction he (k + 1) (k + 2) m y * b m := by
        simp [linearizationForm, quadraticPolar_im, spinorInner, clifford]
      rw [e1]
      refine (norm_sum_le_of_le (E := ℝ) _ fun m _ => (norm_mul_le _ _).trans
        (mul_le_mul (hK _ _ m) (norm_le_pi_norm b m) (norm_nonneg _) hK0)).trans_eq ?_
      simp [mul_assoc]
    have h5 (k : Fin 3) : |frameDivergence he k y| ≤ 3 * K := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ => hK j k j).trans_eq ?_)
      simp
    have h6 : ‖φ‖ ≤ ‖(φ, b, f)‖ := norm_fst_le (φ, b, f)
    have h7 : ‖b‖ ≤ ‖(φ, b, f)‖ := (norm_fst_le (b, f)).trans (norm_snd_le (φ, b, f))
    have h8 : |∑ k, frameDivergence he k y * b k| ≤ 9 * K * ‖b‖ := by
      refine (norm_sum_le_of_le (E := ℝ) _ fun m _ => (norm_mul_le _ _).trans
        (mul_le_mul (h5 m) (norm_le_pi_norm b m) (norm_nonneg _) (by positivity))).trans_eq ?_
      simp
      ring
    have h9 := mul_le_mul_of_nonneg_left h6 hK0
    have h10 := mul_le_mul_of_nonneg_left h7 hK0
    have h11 := mul_nonneg hK0 (norm_nonneg (φ, b, f))
    have h12 : linearizationSpinor he u y 0 0 φ b f (fun _ => 0) = dirac he u y 0 φ fun _ => 0 := by
      simp [linearizationSpinor, spinorSMul, clifford]
    have h13 : linearizationFunction he u y 0 φ b (fun _ => 0) =
        -2 * ∑ k, frameDivergence he k y * b k := by
      simp [linearizationFunction, spinorInner, spinorSMul]
    refine norm_prod_le_iff.2 ⟨(congrArg norm h12).trans_le (by linarith), norm_prod_le_iff.2
      ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (h4 k).trans (by linarith),
        (congrArg norm h13).trans_le ?_⟩⟩
    rw [norm_mul, norm_neg, Real.norm_two, Real.norm_eq_abs]
    linarith
  rw [h1]
  refine (tripleValue.le_opNorm _).trans ?_
  rw [mul_assoc ‖tripleValue‖, mul_assoc (18 * K)]
  refine mul_le_mul_of_nonneg_left (h2.trans ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (valueTriple.le_opNorm v) (by positivity)

/-- Right multiplication of the spinor of a pair. -/
def rightMul (q : ℍ[ℝ]) : SpinorPair →ₗ[ℝ] SpinorPair where
  toFun p := WithLp.toLp 2 (p.fst, p.snd * q)
  map_add' _ _ := (WithLp.ofLp_injective 2) (Prod.ext rfl (add_mul _ _ _))
  map_smul' _ _ := (WithLp.ofLp_injective 2) (Prod.ext rfl (smul_mul_assoc _ _ _))

/-- Right multiplication by unit quaternions keeps the norm. -/
theorem norm_rightMul {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (p : SpinorPair) : ‖rightMul q p‖ = ‖p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  simp [rightMul, hq]

/-- Right multiplication commutes with the symbol. -/
theorem sliceSymbol_rightMul (k : Fin 3) (q : ℍ[ℝ]) (p : SpinorPair) :
    sliceSymbol k (rightMul q p) = rightMul q (sliceSymbol k p) :=
  (WithLp.ofLp_injective 2) (Prod.ext rfl (by
    change -(imQ (Pi.single k 1) * (p.snd * q)) = -(imQ (Pi.single k 1) * p.snd) * q
    rw [neg_mul, mul_assoc]))

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivatives of a section after a right multiplication of the spinors. -/
theorem frameDeriv_rightMul {h : Y → ℍ[ℝ]} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ h)
    {v : Y → SpinorPair} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ v) (k : Fin 3) (y : Y) :
    frameDeriv e k (fun z => rightMul (h z) (v z)) y =
      rightMul (h y) (frameDeriv e k v y) + WithLp.toLp 2 (0, (v y).snd * frameDeriv e k h y) := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hvd := (hv y).mdifferentiableAt h0
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun z => (v z).snd :=
    (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hv
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun z => (v z).snd * h z :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) h1 hh
  let W : ℍ[ℝ] × ℍ[ℝ] →L[ℝ] SpinorPair := (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm
  let L₁ : SpinorPair →L[ℝ] SpinorPair :=
    W ∘L ContinuousLinearMap.inl ℝ ℍ[ℝ] ℍ[ℝ] ∘L WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]
  let L₂ : ℍ[ℝ] →L[ℝ] SpinorPair := W ∘L ContinuousLinearMap.inr ℝ ℍ[ℝ] ℍ[ℝ]
  have h3 : (fun z => rightMul (h z) (v z)) =
      fun z => L₁ (v z) + L₂ ((v z).snd * h z) := funext fun z =>
    (WithLp.ofLp_injective 2) (Prod.ext (add_zero _).symm (zero_add _).symm)
  have h4 : frameDeriv e k (fun z => (v z).snd) y = (frameDeriv e k v y).snd :=
    frameDeriv_clm_apply e k (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]) hvd
  have h5 := frameDeriv_fun_add e k (f := fun z => L₁ (v z)) (g := fun z => L₂ ((v z).snd * h z))
    ((L₁.contMDiff.comp hv y).mdifferentiableAt h0) ((L₂.contMDiff.comp h2 y).mdifferentiableAt h0)
  rw [h3, h5, frameDeriv_clm_apply e k L₁ hvd,
    frameDeriv_clm_apply e k L₂ ((h2 y).mdifferentiableAt h0),
    frameDeriv_fun_mul e k ((h1 y).mdifferentiableAt h0) ((hh y).mdifferentiableAt h0), h4]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · exact rfl
  · exact (zero_add _).trans (add_comm _ _)

/-- **The extended Hessian after a right multiplication.** -/
theorem systemApply_rightMul (x : MonopoleFloer.Field Y) {h : Y → ℍ[ℝ]}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ h) {v : Y → SpinorPair}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ v) (y : Y) :
    systemApply sliceSymbol (sliceTerm u x he) e (fun z => rightMul (h z) (v z)) y =
      rightMul (h y) (∑ k, sliceSymbol k (frameDeriv e k v y)) +
        ∑ k, sliceSymbol k (WithLp.toLp 2 (0, (v y).snd * twistedDeriv e
          (fun y => imQ (direction he u y)) (fun k y => x.1 y k / 2) k h y)) +
        (sliceTerm u 0 he y (rightMul (h y) (v y)) +
          massTerm (x.2 y * imQ (direction he u y)) (rightMul (h y) (v y))) := by
  have h1 : WithLp.toLp 2 (0, (1 / 2 : ℝ) •
        (imQ (x.1 y) * (rightMul (h y) (v y)).snd * imQ (direction he u y))) =
      -∑ k, sliceSymbol k (WithLp.toLp 2 (0, (v y).snd *
        ((x.1 y k / 2) • (h y * imQ (direction he u y))))) := by
    have h3 : imQ (x.1 y) = ∑ k, x.1 y k • imQ (Pi.single k 1) := by
      ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    have h4 (k : Fin 3) : sliceSymbol k (WithLp.toLp 2 (0, (v y).snd *
        ((x.1 y k / 2) • (h y * imQ (direction he u y))))) =
          -WithLp.toLp 2 (0, (x.1 y k / 2) • (imQ (Pi.single k 1) * ((v y).snd * h y) *
            imQ (direction he u y))) :=
      (WithLp.ofLp_injective 2) (Prod.ext (by simp [sliceSymbol_apply]) (by
        simp [sliceSymbol_apply, sliceClifford_apply, mul_assoc]))
    simp only [h4, Finset.sum_neg_distrib, neg_neg, Fin.sum_univ_three]
    refine (WithLp.ofLp_injective 2) (Prod.ext (by simp) ?_)
    simp only [h3, Fin.sum_univ_three]
    simp [rightMul, add_mul, smul_smul, smul_add]
    module
  have h2 (k : Fin 3) : (WithLp.toLp 2 (0, (v y).snd * twistedDeriv e
      (fun y => imQ (direction he u y)) (fun k y => x.1 y k / 2) k h y) : SpinorPair) =
      WithLp.toLp 2 (0, (v y).snd * frameDeriv e k h y) -
        WithLp.toLp 2 (0, (v y).snd * ((x.1 y k / 2) • (h y * imQ (direction he u y)))) :=
    (WithLp.ofLp_injective 2) (Prod.ext (sub_zero _).symm (mul_sub _ _ _))
  have h5 := sliceTerm_eq_add (he := he) (u := u) (x := x) (v := rightMul (h y) (v y)) y
  rw [h1] at h5
  simp only [systemApply, h5, frameDeriv_rightMul hh hv, map_add, map_sum, h2, map_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, sliceSymbol_rightMul]
  abel

/-- **The extended Hessian has a mass** after a right multiplication. -/
theorem norm_systemApply_rightMul_sub_le (x : MonopoleFloer.Field Y) {h : Y → ℍ[ℝ]}
    (hh : h ∈ InstantonFloer.Closed.gaugeGroup Y) {v : Y → SpinorPair}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ v) {y : Y} {C : ℝ}
    (hC : ∀ w, ‖sliceTerm u 0 he y w‖ ≤ C * ‖w‖) (r : ℝ) :
    ‖systemApply sliceSymbol (sliceTerm u x he) e (fun z => rightMul (h z) (v z)) y -
        rightMul (h y) (∑ k, sliceSymbol k (frameDeriv e k v y) + r • massTerm 1 (v y))‖ ≤
      (∑ k, ‖twistedDeriv e (fun y => imQ (direction he u y)) (fun k y => x.1 y k / 2) k h y‖ +
        (C + ‖x.2 y * imQ (direction he u y) - r • h y‖)) * ‖v y‖ := by
  have h1 : rightMul (h y) (massTerm 1 (v y)) = massTerm (h y) (rightMul (h y) (v y)) :=
    (WithLp.ofLp_injective 2) (Prod.ext (by
      simp [massTerm_apply, rightMul, mul_assoc,
        InstantonFloer.Closed.mul_star_of_mem_gaugeGroup hh])
      (by simp [massTerm_apply, rightMul]))
  have h2 (χ : ℍ[ℝ]) (w : SpinorPair) : ‖massTerm χ w‖ = ‖χ‖ * ‖w‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_massTerm_sq, mul_pow]
  have h3 : systemApply sliceSymbol (sliceTerm u x he) e (fun z => rightMul (h z) (v z)) y -
      rightMul (h y) (∑ k, sliceSymbol k (frameDeriv e k v y) + r • massTerm 1 (v y)) =
        ∑ k, sliceSymbol k (WithLp.toLp 2 (0, (v y).snd * twistedDeriv e
          (fun y => imQ (direction he u y)) (fun k y => x.1 y k / 2) k h y)) +
        (sliceTerm u 0 he y (rightMul (h y) (v y)) +
          massTerm (x.2 y * imQ (direction he u y) - r • h y) (rightMul (h y) (v y))) := by
    rw [systemApply_rightMul x hh.1 hv, map_add, map_smul, h1, map_sub, map_smul, _root_.sub_apply,
      _root_.smul_apply]
    abel
  rw [h3, add_mul, add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add (norm_sum_le_of_le _ fun k _ => ?_)
    ((norm_add_le _ _).trans (add_le_add ((hC _).trans_eq ?_) ?_)))
  · rw [norm_sliceSymbol, WithLp.norm_toLp_snd, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ _) (norm_nonneg _)
  · rw [norm_rightMul (hh.2 y)]
  · rw [h2, norm_rightMul (hh.2 y)]

end SeibergWitten.FlowAsymptotics
