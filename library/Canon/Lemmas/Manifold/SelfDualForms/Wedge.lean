/-
The square of a self-dual two-form is a non-negative top form.
-/
import Canon.Lemmas.Manifold.CechDeRham.WedgeTwo
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.HodgeStarFour
import Canon.Lemmas.Manifold.Integral.Frame
import Canon.Lemmas.Manifold.Integral.Positive
import Canon.Manifold.SelfDual

/-!
# Positivity of the wedge square

In a positive orthonormal basis a self-dual form `β` has `β ∧ β = 2 (β₀₁² + β₀₂² + β₀₃²) vol` and
an anti-self-dual form the negative of this.  So on a closed oriented Riemannian four-manifold
`∫ β ∧ β` is positive for a non-zero self-dual form and negative for a non-zero anti-self-dual
one.

## Main results

* `Manifold.wedgeAt_two_two_apply`: the six terms of the product of two-forms.
* `Manifold.integral_wedgeForms_self_pos`: positivity on self-dual forms.
* `Manifold.integral_wedgeForms_self_neg`: negativity on anti-self-dual forms.
-/

open Equiv Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The six terms of the wedge product of two two-forms. -/
theorem wedgeAt_two_two_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → E) :
    wedgeAt a b v = a ![v 0, v 1] * b ![v 2, v 3] + a ![v 0, v 2] * b ![v 3, v 1] +
      a ![v 0, v 3] * b ![v 1, v 2] + a ![v 1, v 2] * b ![v 0, v 3] +
      a ![v 3, v 1] * b ![v 0, v 2] + a ![v 2, v 3] * b ![v 0, v 1] := by
  have e : ∀ σ : Perm (Fin 4), a (v ∘ ⇑σ ∘ Fin.castAdd 2) * b (v ∘ ⇑σ ∘ Fin.natAdd 2) =
      (fun u : Fin 4 → E => a ![u 0, u 1] * b ![u 2, u 3]) (v ∘ ⇑σ) := fun σ => by
    congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl
  refine (CechDeRham.wedgeAt_apply a b v).trans ?_
  simp only [Nat.reduceAdd, e, CechDeRham.sum_perm_four (fun u => a ![u 0, u 1] * b ![u 2, u 3]) v]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    a.apply_pair_swap (v 0) (v 1), a.apply_pair_swap (v 0) (v 2), a.apply_pair_swap (v 0) (v 3),
    a.apply_pair_swap (v 1) (v 2), a.apply_pair_swap (v 3) (v 1), a.apply_pair_swap (v 2) (v 3),
    b.apply_pair_swap (v 0) (v 1), b.apply_pair_swap (v 0) (v 2), b.apply_pair_swap (v 0) (v 3),
    b.apply_pair_swap (v 1) (v 2), b.apply_pair_swap (v 3) (v 1), b.apply_pair_swap (v 2) (v 3)]
  norm_num [Nat.factorial]
  ring

/-- The wedge product of two-forms is a continuous bilinear map. -/
private theorem exists_bilinear_wedgeAt_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ B : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin (2 + 2)]→L[ℝ] ℝ,
      ∀ a b, B a b = wedgeAt a b := by
  refine ⟨LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ wedgeAt (fun a a' b => ?_) (fun c a b => ?_)
    (fun a b b' => ?_) (fun c a b => ?_)) 6 (fun a b => ?_), fun _ _ => rfl⟩
  · refine ContinuousAlternatingMap.ext fun v => ?_
    refine (wedgeAt_two_two_apply _ _ v).trans (Eq.trans ?_ (congrArg₂ (· + ·)
      (wedgeAt_two_two_apply a b v) (wedgeAt_two_two_apply a' b v)).symm)
    simp only [ContinuousAlternatingMap.add_apply]
    ring
  · refine ContinuousAlternatingMap.ext fun v => ?_
    refine (wedgeAt_two_two_apply _ _ v).trans (Eq.trans ?_ (congrArg (c * ·)
      (wedgeAt_two_two_apply a b v)).symm)
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  · refine ContinuousAlternatingMap.ext fun v => ?_
    refine (wedgeAt_two_two_apply _ _ v).trans (Eq.trans ?_ (congrArg₂ (· + ·)
      (wedgeAt_two_two_apply a b v) (wedgeAt_two_two_apply a b' v)).symm)
    simp only [ContinuousAlternatingMap.add_apply]
    ring
  · refine ContinuousAlternatingMap.ext fun v => ?_
    refine (wedgeAt_two_two_apply _ _ v).trans (Eq.trans ?_ (congrArg (c * ·)
      (wedgeAt_two_two_apply a b v)).symm)
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  · have hn : ∀ (f : E [⋀^Fin 2]→L[ℝ] ℝ) (x y : E), |f ![x, y]| ≤ ‖f‖ * (‖x‖ * ‖y‖) :=
      fun f x y => by simpa [Fin.prod_univ_two] using f.le_opNorm ![x, y]
    have t : ∀ x y z w : E,
        |a ![x, y] * b ![z, w]| ≤ ‖a‖ * ‖b‖ * (‖x‖ * ‖y‖ * ‖z‖ * ‖w‖) := fun x y z w => by
      rw [abs_mul]
      calc _ ≤ (‖a‖ * (‖x‖ * ‖y‖)) * (‖b‖ * (‖z‖ * ‖w‖)) :=
            mul_le_mul (hn a x y) (hn b z w) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    apply ContinuousAlternatingMap.opNorm_le_bound
    · positivity
    · intro v
      change Fin 4 → E at v
      change ‖wedgeAt a b v‖ ≤ 6 * ‖a‖ * ‖b‖ * ∏ i : Fin 4, ‖v i‖
      rw [Fin.prod_univ_four, wedgeAt_two_two_apply a b v, Real.norm_eq_abs, abs_le]
      have t1 := abs_le.1 (t (v 0) (v 1) (v 2) (v 3))
      have t2 := abs_le.1 (t (v 0) (v 2) (v 3) (v 1))
      have t3 := abs_le.1 (t (v 0) (v 3) (v 1) (v 2))
      have t4 := abs_le.1 (t (v 1) (v 2) (v 0) (v 3))
      have t5 := abs_le.1 (t (v 3) (v 1) (v 0) (v 2))
      have t6 := abs_le.1 (t (v 2) (v 3) (v 0) (v 1))
      constructor
      · linarith [t1.1, t2.1, t3.1, t4.1, t5.1, t6.1]
      · linarith [t1.2, t2.2, t3.2, t4.2, t5.2, t6.2]

/-- The wedge product of two-forms is natural. -/
private theorem wedgeAt_two_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a b : F [⋀^Fin 2]→L[ℝ] ℝ) (L : E →L[ℝ] F) :
    (wedgeAt a b).compContinuousLinearMap L =
      wedgeAt (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) := by
  have h : ∀ (f : F [⋀^Fin 2]→L[ℝ] ℝ) (x y : E),
      f.compContinuousLinearMap L ![x, y] = f ![L x, L y] := fun f x y =>
    congrArg f (funext fun i => by fin_cases i <;> rfl)
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (wedgeAt_two_two_apply a b (fun i => L (v i))).trans
    (Eq.trans ?_ (wedgeAt_two_two_apply _ _ v).symm)
  simp only [h]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x))
  (o : Orientation (𝓡 4) M) {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} {c : ℝ}

/-- The wedge square of a smooth two-form is smooth. -/
private theorem isSmoothForm_wedgeForms_self (hs : IsSmoothForm (𝓡 4) β) :
    IsSmoothForm (𝓡 4) (wedgeForms β β) := by
  obtain ⟨B, hB⟩ := exists_bilinear_wedgeAt_two (E := EuclideanSpace ℝ (Fin 4))
  intro x₀
  refine ((B.contDiff.comp_contDiffOn (hs x₀)).clm_apply (hs x₀)).congr fun z _ => ?_
  rw [Function.comp_apply, hB]
  exact wedgeAt_two_comp (E := EuclideanSpace ℝ (Fin 4)) (F := EuclideanSpace ℝ (Fin 4)) _ _ _

/-- A two-form with star `c β`, `c = ±1`, has `c (β ∧ β)` non-negative on positive bases, and
zero at a point on some basis only if it vanishes there. -/
theorem wedgeForms_self_sign (hc : c = 1 ∨ c = -1) (hβ : hodgeStar g o 2 β = c • β) (x : M) :
    ∃ B : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x),
      (∀ v : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (TangentSpace (𝓡 4) x),
        v.orientation = o.toFun x →
          0 ≤ c * wedgeForms β β x fun i => v (Fin.cast finrank_euclideanSpace_fin.symm i)) ∧
      (wedgeForms β β x ⇑B = 0 → β x = 0) := by
  have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  obtain ⟨B, hB, ho⟩ := exists_orthonormal_oriented_basis_four g o h4 x
  obtain ⟨⟨a1, -⟩, ⟨a3, -⟩, ⟨a5, -⟩⟩ := hodgeStar_two_form_four_values g o h4 B hB ho β
  rw [hβ] at a1 a3 a5
  simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at a1 a3 a5
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have b1 : β x ![B 2, B 3] = c * β x ![B 0, B 1] := by
    rw [← a1, ← mul_assoc, hcc, one_mul]
  have b3 : β x ![B 3, B 1] = c * β x ![B 0, B 2] := by
    rw [← a3, ← mul_assoc, hcc, one_mul]
  have b5 : β x ![B 1, B 2] = c * β x ![B 0, B 3] := by
    rw [← a5, ← mul_assoc, hcc, one_mul]
  have hval : c * wedgeForms β β x ⇑B =
      2 * (β x ![B 0, B 1] ^ 2 + β x ![B 0, B 2] ^ 2 + β x ![B 0, B 3] ^ 2) := by
    have h : wedgeForms β β x ⇑B = β x ![B 0, B 1] * β x ![B 2, B 3] +
        β x ![B 0, B 2] * β x ![B 3, B 1] + β x ![B 0, B 3] * β x ![B 1, B 2] +
        β x ![B 1, B 2] * β x ![B 0, B 3] + β x ![B 3, B 1] * β x ![B 0, B 2] +
        β x ![B 2, B 3] * β x ![B 0, B 1] :=
      wedgeAt_two_two_apply (E := EuclideanSpace ℝ (Fin 4)) (β x) (β x) ⇑B
    rw [h, b1, b3, b5]
    calc _ = c * c * (2 * (β x ![B 0, B 1] ^ 2 + β x ![B 0, B 2] ^ 2 + β x ![B 0, B 3] ^ 2)) := by
          ring
      _ = _ := by rw [hcc, one_mul]
  refine ⟨B, fun v hv => ?_, fun h0 => ?_⟩
  · let v' : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x) := v.reindex (finCongr h4)
    have hdet : 0 < B.det ⇑v' := by
      refine (Basis.orientation_eq_iff_det_pos B v').1 ?_
      have e : (B.reindex (finCongr h4.symm)).orientation = v.orientation := ho.trans hv.symm
      have h := congrArg (_root_.Orientation.reindex ℝ _ (finCongr h4)) e
      rw [← Basis.orientation_reindex, ← Basis.orientation_reindex] at h
      rwa [show (B.reindex (finCongr h4.symm)).reindex (finCongr h4) = B from
        Basis.eq_of_apply_eq fun i => by simp] at h
    rw [show (fun i => v (Fin.cast finrank_euclideanSpace_fin.symm i)) = ⇑v' from
      funext fun i => (v.reindex_apply (finCongr h4) i).symm]
    have hdetv : wedgeForms β β x ⇑v' = B.det ⇑v' * wedgeForms β β x ⇑B :=
      alternatingMap_eq_det_smul B (wedgeForms β β x).toAlternatingMap v'
    rw [hdetv, mul_left_comm, hval]
    positivity
  · have hz : β x ![B 0, B 1] ^ 2 + β x ![B 0, B 2] ^ 2 + β x ![B 0, B 3] ^ 2 = 0 := by
      rw [h0, mul_zero] at hval
      linarith
    have z1 : β x ![B 0, B 1] = 0 := by
      nlinarith [sq_nonneg (β x ![B 0, B 2]), sq_nonneg (β x ![B 0, B 3])]
    have z2 : β x ![B 0, B 2] = 0 := by
      nlinarith [sq_nonneg (β x ![B 0, B 1]), sq_nonneg (β x ![B 0, B 3])]
    have z3 : β x ![B 0, B 3] = 0 := by
      nlinarith [sq_nonneg (β x ![B 0, B 2]), sq_nonneg (β x ![B 0, B 1])]
    refine ContinuousAlternatingMap.ext_pair_of_basis B fun i j hij => ?_
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact z1
      | exact z2
      | exact z3
      | (show _ = (0 : ℝ); exact b1.trans (by rw [z1, mul_zero]))
      | (show _ = (0 : ℝ); exact b5.trans (by rw [z3, mul_zero]))
      | (show _ = (0 : ℝ)
         exact ((β x).apply_pair_swap (B 3) (B 1)).trans (by rw [b3, z2, mul_zero, neg_zero]))

variable [T2Space M] [CompactSpace M]

/-- `c ∫ β ∧ β` is positive for a non-zero smooth form with star `c β`, `c = ±1`. -/
theorem mul_integral_wedgeForms_self_pos (hc : c = 1 ∨ c = -1) (hs : IsSmoothForm (𝓡 4) β)
    (hβ : hodgeStar g o 2 β = c • β) (h0 : β ≠ 0) :
    0 < c * integral (𝓡 4) o (wedgeForms β β) := by
  have hw : IsSmoothForm (𝓡 4) (wedgeForms β β) := isSmoothForm_wedgeForms_self hs
  have h4 : (2 + 2 : ℕ) = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := finrank_euclideanSpace_fin.symm
  have hI : integral (𝓡 4) o (c • wedgeForms β β) = c * integral (𝓡 4) o (wedgeForms β β) := by
    rcases hc with rfl | rfl
    · rw [one_smul, one_mul]
    · have hn : (-1 : ℝ) • wedgeForms β β = -wedgeForms β β := neg_one_smul ℝ (wedgeForms β β)
      have hp : ∀ (x : M) (v : Fin (2 + 2) → TangentSpace (𝓡 4) x),
          (-wedgeForms β β) x v = -(wedgeForms β β x v) := fun _ _ => rfl
      rw [hn, neg_one_mul]
      unfold integral
      rw [dif_pos h4, dif_pos h4, ← finsum_neg_distrib]
      refine finsum_congr fun i => ?_
      rw [← MeasureTheory.integral_neg]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      first
        | (simp only [hp, smul_neg]; done)
        | exact smul_neg _ _
  have hpos : ∀ (x : M) (v : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ
      (TangentSpace (𝓡 4) x)), v.orientation = o.toFun x →
        0 ≤ (c • wedgeForms β β) x (fun i => v (Fin.cast h4 i)) := fun x v hv => by
    obtain ⟨B, hB, -⟩ := wedgeForms_self_sign g o hc hβ x
    exact hB v hv
  have hE : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by omega
  rw [← hI]
  refine lt_of_le_of_ne (integral_nonneg_of_nonneg o hE h4 hpos) fun h => h0 ?_
  have hz := eq_zero_of_integral_eq_zero o hE h4 hpos (hw.const_smul c).continuousInCharts h.symm
  funext x
  obtain ⟨B, -, hB⟩ := wedgeForms_self_sign g o hc hβ x
  refine hB ?_
  have h1 := congrArg (fun (f : TangentSpace (𝓡 4) x [⋀^Fin (2 + 2)]→L[ℝ] ℝ) => f ⇑B) (congrFun hz x)
  refine (mul_eq_zero.1 (h1 : c * wedgeForms β β x ⇑B = 0)).resolve_left ?_
  rcases hc with rfl | rfl <;> norm_num

/-- **`∫ β ∧ β` is positive on self-dual forms.** -/
theorem integral_wedgeForms_self_pos (hs : IsSmoothForm (𝓡 4) β) (hβ : IsSelfDual g o β)
    (h0 : β ≠ 0) : 0 < integral (𝓡 4) o (wedgeForms β β) := by
  simpa using mul_integral_wedgeForms_self_pos g o (Or.inl rfl) hs (hβ.trans (one_smul ℝ β).symm) h0

/-- **`∫ β ∧ β` is negative on anti-self-dual forms.** -/
theorem integral_wedgeForms_self_neg (hs : IsSmoothForm (𝓡 4) β) (hβ : IsAntiSelfDual g o β)
    (h0 : β ≠ 0) : integral (𝓡 4) o (wedgeForms β β) < 0 := by
  simpa using mul_integral_wedgeForms_self_pos g o (Or.inr rfl) hs
    (hβ.trans (neg_one_smul ℝ β).symm) h0

end Manifold
