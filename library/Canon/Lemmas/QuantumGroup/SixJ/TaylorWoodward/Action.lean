import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.SaddleBranch
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Reflection

/-!
# The critical value and its derivative

The exponential rate of the summand at the saddle, completed by the four triangle coefficients,
has the derivative `i ∑ θ da` along every curve of shapes.
-/

noncomputable section

open Complex Filter Topology

namespace QuantumGroup.SixJAsymptotic

variable {a : Fin 6 → ℝ}

/-- The contribution of the triangle coefficients to the rate. -/
def triangleRate (a : Fin 6 → ℝ) : ℂ :=
  (∑ b : Fin 3, ∑ i, sinPotential ((markKappa a b.castSucc - markTau a i : ℝ) : ℂ) -
    ∑ i, sinPotential (markTau a i : ℂ)) / 2

/-- The critical value. -/
def action (a : Fin 6 → ℝ) : ℂ :=
  Real.pi * I * saddlePoint a - ∑ i, sinPotential (saddlePoint a - markTau a i) -
      ∑ i, sinPotential ((markKappa a i : ℂ) - saddlePoint a) -
    Real.log 2 + triangleRate a

theorem hasDerivAt_markTau {γ : ℝ → Fin 6 → ℝ} {v : Fin 6 → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ v t) (i : Fin 4) : HasDerivAt (fun s => markTau (γ s) i) (markTau v i) t := by
  have h := hasDerivAt_pi.1 hγ
  fin_cases i <;> simp [markTau] <;> exact ((h _).fun_add (h _)).fun_add (h _)

theorem hasDerivAt_markKappa {γ : ℝ → Fin 6 → ℝ} {v : Fin 6 → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ v t) :
    (∀ b : Fin 3, HasDerivAt (fun s => markKappa (γ s) b.castSucc) (markKappa v b.castSucc) t) ∧
      HasDerivAt (fun s => markKappa (γ s) 3) 0 t := by
  have h := hasDerivAt_pi.1 hγ
  refine ⟨fun b => ?_, by simpa [markKappa] using hasDerivAt_const t (1 : ℝ)⟩
  fin_cases b <;> simp [markKappa] <;> exact (((h _).fun_add (h _)).fun_add (h _)).fun_add (h _)

namespace IsShape

theorem sum_mul_edgeLog (h : IsShape a) (v : Fin 6 → ℝ) :
    (∑ e, (v e : ℂ) * edgeLog (a ∘ edgeMove e)) =
      (∑ i, (markTau v i : ℂ) * sinLog (saddlePoint a - markTau a i)) -
      (∑ b : Fin 3, (markKappa v b.castSucc : ℂ) *
        sinLog ((markKappa a b.castSucc : ℂ) - saddlePoint a)) +
      ((∑ b : Fin 3, ∑ i, (markKappa v b.castSucc - markTau v i : ℝ) *
          (Real.log (Real.sin (Real.pi * (markKappa a b.castSucc - markTau a i))) : ℂ)) -
        ∑ i, (markTau v i : ℂ) * (Real.log (Real.sin (Real.pi * markTau a i)) : ℂ)) / 2 := by
  simp only [edgeLog, edgeWeight, h.saddlePoint_comp_edgeMove, ofReal_div, ofReal_sub, ofReal_add,
    ofReal_ofNat, Fin.sum_univ_six, Fin.sum_univ_four, Fin.sum_univ_three]
  simp [markTau, markKappa, edgeMove, edgeCycle, edgeSwap]
  ring_nf

/-- **The derivative of the critical value.** -/
theorem hasDerivAt_action {γ : ℝ → Fin 6 → ℝ} {v : Fin 6 → ℝ} {t : ℝ} (h : IsShape (γ t))
    (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => action (γ s)) ((∑ e, v e * edgeAngle (γ t ∘ edgeMove e) : ℝ) * I) t := by
  have hs : HasDerivAt (fun s => saddlePoint (γ s)) (fderiv ℝ saddlePoint (γ t) v) t :=
    h.differentiableAt_saddlePoint.hasFDerivAt.comp_hasDerivAt t hγ
  set w' := fderiv ℝ saddlePoint (γ t) v
  have hτ := hasDerivAt_markTau hγ
  obtain ⟨hκ, hκ3⟩ := hasDerivAt_markKappa hγ
  have hoff := MarkConfig.offsets_mem h.saddlePoint_mem_domain h.saddlePoint_spec.im_pos
  have hκ' : ∀ i : Fin 4, HasDerivAt (fun s => markKappa (γ s) i)
      (![markKappa v 0, markKappa v 1, markKappa v 2, 0] i) t := fun i => by
    fin_cases i
    exacts [hκ 0, hκ 1, hκ 2, hκ3]
  have hP1 : ∀ i, HasDerivAt (fun s => sinPotential (saddlePoint (γ s) - markTau (γ s) i))
      (sinLog (saddlePoint (γ t) - markTau (γ t) i) * (w' - markTau v i)) t := fun i =>
    HasDerivAt.comp (h := fun s => saddlePoint (γ s) - (markTau (γ s) i : ℂ)) (h₂ := sinPotential) t
      (hasDerivAt_sinPotential (hoff i).1.1 (hoff i).1.2) (hs.fun_sub (hτ i).ofReal_comp)
  have hP2 : ∀ i, HasDerivAt (fun s => sinPotential ((markKappa (γ s) i : ℂ) - saddlePoint (γ s)))
      (sinLog ((markKappa (γ t) i : ℂ) - saddlePoint (γ t)) *
        ((![markKappa v 0, markKappa v 1, markKappa v 2, 0] i : ℝ) - w')) t := fun i =>
    HasDerivAt.comp (h := fun s => (markKappa (γ s) i : ℂ) - saddlePoint (γ s)) (h₂ := sinPotential) t
      (hasDerivAt_sinPotential (hoff i).2.1 (hoff i).2.2) ((hκ' i).ofReal_comp.fun_sub hs)
  have hreal : ∀ (f : ℝ → ℝ) (f' : ℝ), HasDerivAt f f' t → 0 < f t → f t < 1 →
      HasDerivAt (fun s => sinPotential (f s : ℂ))
        ((Real.log (Real.sin (Real.pi * f t)) : ℂ) * f') t := fun f f' hf h0 h1 => by
    rw [← sinLog_ofReal h0 h1]
    exact (hasDerivAt_sinPotential (show |(f t : ℂ).re| < 1 by rw [ofReal_re, abs_of_pos h0]; exact h1)
      (Or.inl (by simpa using h0))).comp t hf.ofReal_comp
  have hP3 : ∀ (b : Fin 3) i,
      HasDerivAt (fun s => sinPotential ((markKappa (γ s) b.castSucc - markTau (γ s) i : ℝ) : ℂ))
        ((Real.log (Real.sin (Real.pi * (markKappa (γ t) b.castSucc - markTau (γ t) i))) : ℂ) *
          (markKappa v b.castSucc - markTau v i : ℝ)) t := fun b i =>
    hreal _ _ ((hκ b).fun_sub (hτ i))
      (sub_pos.2 (show markTau (γ t) i < markKappa (γ t) b.castSucc from h.marks.lt i b.castSucc))
      (sub_lt_iff_lt_add'.2 (show markKappa (γ t) b.castSucc < markTau (γ t) i + 1 from
        h.marks.lt_add_one i b.castSucc))
  have hP4 : ∀ i, HasDerivAt (fun s => sinPotential (markTau (γ s) i : ℂ))
      ((Real.log (Real.sin (Real.pi * markTau (γ t) i)) : ℂ) * markTau v i) t := fun i =>
    hreal _ _ (hτ i) (h.markTau_pos i).1 (h.markTau_pos i).2
  unfold action triangleRate
  refine (((((hs.const_mul ((Real.pi : ℂ) * I)).sub
    (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hP1 i)).sub
    (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hP2 i)).sub_const _).add
    (((HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hP3 b i).sub
      (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hP4 i)).div_const 2)).congr_deriv ?_
  have hdot : ((∑ e, v e * edgeAngle (γ t ∘ edgeMove e) : ℝ) : ℂ) * I =
      ∑ e, (v e : ℂ) * edgeLog (γ t ∘ edgeMove e) := by
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by rw [(h.comp_edgeMove e).edgeLog_eq, mul_assoc]
  have h0 := h.saddlePoint_spec.deriv_eq
  rw [hdot, h.sum_mul_edgeLog v]
  simp only [shapeDeriv, Fin.sum_univ_four] at h0
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one,
    show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl, Matrix.cons_val, ofReal_sub, ofReal_zero]
  linear_combination w' * h0

end IsShape

end QuantumGroup.SixJAsymptotic
