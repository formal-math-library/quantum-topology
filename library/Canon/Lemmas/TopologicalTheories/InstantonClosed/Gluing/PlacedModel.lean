/-
Solution operators of bordered equations put at given times and multiplied by a weight.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WeightedFredholm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedModel

/-!
# Placed solution operators

A bounded exponential factor of the time carries solution operators to those of the term less
the rate of the exponent.  Two bordered equations put at the times `a₀` and `a₁` glue, for a long
neck, to a solution operator bounded by the pieces.

## Main results

* `FarTopology.InstantonClosed.exists_expMul`: the multiplication.
* `FarTopology.InstantonClosed.IsSolutionOperator.expSmul`: the weighted equation.
* `FarTopology.InstantonClosed.exists_gluedOperator_at`: pieces at given times.
* `FarTopology.InstantonClosed.IsSolutionOperator.exists_near`: nearby terms and vectors.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {S H P P' Y Y' : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y']
  [NormedSpace ℝ Y']

/-- Multiplication by the exponential of a bounded function of the time. -/
theorem exists_expMul {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ t, |φ t| ≤ C) :
    ∃ E : (ℝ →ᵇ H) ≃L[ℝ] (ℝ →ᵇ H),
      ∀ v t, E v t = Real.exp (φ t) • v t ∧ E.symm v t = Real.exp (-φ t) • v t := by
  let m : ∀ ψ : ℝ → ℝ, Continuous ψ → (∀ t, |ψ t| ≤ C) → ℝ →ᵇ (H →L[ℝ] H) := fun ψ h hb =>
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t => Real.exp (ψ t) • ContinuousLinearMap.id ℝ H)
      (h.rexp.smul continuous_const) (Real.exp C) fun t => by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_of_le_one_right (Real.exp_pos _).le ContinuousLinearMap.norm_id_le).trans
          (Real.exp_le_exp.2 ((le_abs_self _).trans (hb t)))
  refine ⟨ContinuousLinearEquiv.equivOfInverse (mulOp (m φ hφ hC))
    (mulOp (m (fun t => -φ t) hφ.neg fun t => (abs_neg (φ t)).le.trans (hC t)))
    (fun v => ?_) (fun v => ?_), fun v t => ⟨rfl, rfl⟩⟩ <;>
    refine BoundedContinuousFunction.ext fun t => ?_ <;>
    simp [m, smul_smul, ← Real.exp_add]

variable {i : S →ₗ[ℝ] H} {A A₀ A₁ : ℝ → S →ₗ[ℝ] H} {Ψ : P →L[ℝ] (ℝ →ᵇ H)} {Q : (ℝ →ᵇ H) →L[ℝ] Y} {M : P →L[ℝ] Y}
  {R : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × P}

/-- **The weighted equation.**  Multiplied by `exp φ` the solutions solve with the term less the
rate of `φ`. -/
theorem IsSolutionOperator.expSmul {B B' : ℝ → H →L[ℝ] H}
    (h : IsSolutionOperator i A B Ψ Q M R) {φ r : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (r t) t)
    (hB : ∀ t, B' t = B t - r t • ContinuousLinearMap.id ℝ H)
    {E : (ℝ →ᵇ H) ≃L[ℝ] (ℝ →ᵇ H)}
    (hE : ∀ v t, E v t = Real.exp (φ t) • v t ∧ E.symm v t = Real.exp (-φ t) • v t) :
    ∃ R', IsSolutionOperator i A B' ((E : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)).comp Ψ)
      (Q.comp (E.symm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H))) M R' := by
  refine ⟨((E : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)).prodMap (ContinuousLinearMap.id ℝ P)).comp
    (R.comp ((E.symm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)).prodMap (ContinuousLinearMap.id ℝ Y))), ?_⟩
  obtain rfl : B' = fun t => B t - r t • ContinuousLinearMap.id ℝ H := funext hB
  rintro ⟨f, y⟩ ⟨v, p⟩
  have h' := h (E.symm f, y) (E.symm v, p)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.coe_prodMap', Prod.map_apply, ContinuousLinearMap.coe_id', id_eq,
    Prod.ext_iff, Prod.map_fst, Prod.map_snd] at h' ⊢
  have hf : (fun t => Real.exp (φ t) • (E.symm f - Ψ p : ℝ →ᵇ H) t) = ⇑(f - E (Ψ p)) := by
    funext t
    simp [(hE _ t).1, (hE _ t).2, smul_sub, smul_smul, ← Real.exp_add]
  have hv : (fun t => Real.exp (φ t) • E.symm v t) = ⇑v := by
    funext t
    simp [(hE _ t).2, smul_smul, ← Real.exp_add]
  have hw : IsWeakPath i A (fun t => B t - r t • ContinuousLinearMap.id ℝ H) ⇑(f - E (Ψ p)) v ↔
      IsWeakPath i A B ⇑(E.symm f - Ψ p) (E.symm v) := by
    rw [← hf]
    conv_lhs => rw [← hv]
    exact ⟨fun hh => IsWeakPath.of_expSmul hφ hh, fun hh => hh.expSmul hφ⟩
  rw [hw, h', ContinuousLinearEquiv.symm_apply_eq]

/-- Multiplied by `exp φ` there is a solution operator exactly when there was one. -/
theorem exists_isSolutionOperator_expSmul_iff {B B' : ℝ → H →L[ℝ] H} {φ r : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (r t) t) (hB : ∀ t, B' t = B t - r t • ContinuousLinearMap.id ℝ H)
    {E : (ℝ →ᵇ H) ≃L[ℝ] (ℝ →ᵇ H)}
    (hE : ∀ v t, E v t = Real.exp (φ t) • v t ∧ E.symm v t = Real.exp (-φ t) • v t) :
    (∃ R, IsSolutionOperator i A B Ψ Q M R) ↔
      ∃ R, IsSolutionOperator i A B' ((E : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)).comp Ψ)
        (Q.comp (E.symm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H))) M R := by
  refine ⟨fun ⟨R, hR⟩ => hR.expSmul hφ hB hE, fun ⟨R, hR⟩ => ?_⟩
  obtain ⟨R', hR'⟩ := hR.expSmul (B' := B) (φ := -φ) (E := E.symm) (fun t => (hφ t).neg)
    (fun t => by rw [hB t, neg_smul]; abel) fun v t => by simpa using (hE v t).symm
  have h1 : E.symm.toContinuousLinearMap.comp (E.toContinuousLinearMap.comp Ψ) = Ψ :=
    ContinuousLinearMap.ext fun p => E.symm_apply_apply _
  have h2 : (Q.comp E.symm.toContinuousLinearMap).comp E.symm.symm.toContinuousLinearMap = Q :=
    ContinuousLinearMap.ext fun v => congrArg Q (E.symm_apply_apply v)
  rw [h1, h2] at hR'
  exact ⟨R', hR'⟩

/-- **Nearby equations.**  With a nearby term and nearby vectors there is still a solution
operator, near the first and at most twice its norm. -/
theorem IsSolutionOperator.exists_near [CompleteSpace H] [CompleteSpace P]
    {B B' : ℝ →ᵇ (H →L[ℝ] H)} {Ψ' : P →L[ℝ] (ℝ →ᵇ H)} (h : IsSolutionOperator i A B Ψ Q M R)
    (hs : ‖R‖ * (‖B' - B‖ + ‖Ψ' - Ψ‖) ≤ 1 / 2) :
    ∃ R', IsSolutionOperator i A B' Ψ' Q M R' ∧ ‖R'‖ ≤ 2 * ‖R‖ ∧
      ‖R' - R‖ ≤ 2 * ‖R‖ ^ 2 * (‖B' - B‖ + ‖Ψ' - Ψ‖) := by
  set d := ‖B' - B‖ + ‖Ψ' - Ψ‖
  set K : (ℝ →ᵇ H) × P →L[ℝ] (ℝ →ᵇ H) × P := R.comp
    (((mulOp (B' - B)).coprod (Ψ' - Ψ)).prod 0)
  have hKx : ∀ x, K x = R (mulOp (B' - B) x.1 + (Ψ' - Ψ) x.2, 0) := fun x => rfl
  have hKle : ∀ x, ‖K x‖ ≤ ‖R‖ * d * ‖x‖ := fun x => by
    rw [hKx, mul_assoc]
    refine (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg R))
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (ContinuousLinearMap.le_of_opNorm_le_of_le _ (norm_mulOp_le _) (norm_fst_le x))
      (ContinuousLinearMap.le_of_opNorm_le_of_le _ le_rfl (norm_snd_le x)))
  have hlt : ‖-K‖ < 1 := by
    rw [ContinuousLinearMap.opNorm_neg]
    exact (K.opNorm_le_bound (by positivity) hKle).trans_lt (by linarith)
  set U := Units.oneSub (-K) hlt
  set R' : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × P :=
    (↑U⁻¹ : (ℝ →ᵇ H) × P →L[ℝ] (ℝ →ᵇ H) × P) ∘L R
  have hU : ∀ z, (U : (ℝ →ᵇ H) × P →L[ℝ] (ℝ →ᵇ H) × P) z = z + K z := fun z => by simp [U]
  have hfix : ∀ w x, x + K x = R w ↔ x = R' w := fun w x => by
    rw [← hU]
    constructor
    · intro e
      rw [show R' w = (↑U⁻¹ : (ℝ →ᵇ H) × P →L[ℝ] (ℝ →ᵇ H) × P) (R w) from rfl, ← e,
        ← mul_apply_eq_comp, U.inv_mul, one_apply_eq_self]
    · rintro rfl
      show (U * ↑U⁻¹ : (ℝ →ᵇ H) × P →L[ℝ] (ℝ →ᵇ H) × P) (R w) = R w
      rw [U.mul_inv, one_apply_eq_self]
  have hb : ∀ w, ‖R' w‖ ≤ 2 * (‖R‖ * ‖w‖) := fun w => by
    have h1 : ‖R' w‖ ≤ ‖R w‖ + ‖K (R' w)‖ := by
      conv_lhs => rw [eq_sub_of_add_eq ((hfix w _).2 rfl)]
      exact norm_sub_le _ _
    nlinarith [R.le_opNorm w, hKle (R' w), norm_nonneg (R' w)]
  refine ⟨R', fun w x => ?_, R'.opNorm_le_bound (by positivity) fun w => (hb w).trans_eq
    (mul_assoc _ _ _).symm, ?_⟩
  · rw [← hfix, hKx]
    refine Iff.trans ?_ (eq_sub_iff_add_eq (a := x) (b := R w))
    rw [← map_sub, ← h]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
    refine and_congr_left fun _ => ⟨fun e => ?_, fun e => ?_⟩
    · convert e.change ⇑B using 1
      funext t
      simp
      abel
    · convert e.change ⇑B' using 1
      funext t
      simp
      abel
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [sub_apply, ← (hfix w _).2 rfl, sub_add_cancel_left, norm_neg]
    refine (hKle _).trans ((mul_le_mul_of_nonneg_left (hb w) (by positivity)).trans_eq ?_)
    ring

variable [CompleteSpace H] [CompleteSpace P] [CompleteSpace P'] [CompleteSpace Y]
  [CompleteSpace Y']

/-- **Pieces at given times.**  Two pieces at the times `a₀` and `a₁` with a long neck between,
near the term on their sides, have a glued solution operator. -/
theorem exists_gluedOperator_at {c : ℝ} (hc : 0 ≤ c) :
    ∃ L ε η : ℝ, 0 < L ∧ 0 < ε ∧ 0 < η ∧
      ∀ (A A₀ A₁ : ℝ → S →ₗ[ℝ] H) (B B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H))
      (Ψ : P →L[ℝ] (ℝ →ᵇ H)) (Ψ' : P' →L[ℝ] (ℝ →ᵇ H)) (Q : (ℝ →ᵇ H) →L[ℝ] Y)
      (Q' : (ℝ →ᵇ H) →L[ℝ] Y') (M : P →L[ℝ] Y) (M' : P' →L[ℝ] Y') R₀ R₁ a₀ a₁,
      IsSolutionOperator i A₀ B₀ Ψ Q M R₀ → IsSolutionOperator i A₁ B₁ Ψ' Q' M' R₁ →
      ‖R₀‖ ≤ c → ‖R₁‖ ≤ c →
      (∀ φ, Continuous fun t => A t φ) →
      (∀ t, t ≤ (a₀ + a₁) / 2 + L → A t = A₀ (t - a₀)) →
      (∀ t, (a₀ + a₁) / 2 - L ≤ t → A t = A₁ (t - a₁)) →
      (∀ t, t ≤ (a₀ + a₁) / 2 + L → ‖B t - B₀ (t - a₀)‖ ≤ ε) →
      (∀ t, (a₀ + a₁) / 2 - L ≤ t → ‖B t - B₁ (t - a₁)‖ ≤ ε) →
      (∀ p t, (a₁ - a₀) / 2 - L ≤ t → ‖Ψ p t‖ ≤ η * ‖p‖) →
      (∀ p t, t ≤ L - (a₁ - a₀) / 2 → ‖Ψ' p t‖ ≤ η * ‖p‖) →
      (∀ v w : ℝ →ᵇ H, (∀ t, t ≤ (a₁ - a₀) / 2 - L → v t = w t) → Q v = Q w) →
      (∀ v w : ℝ →ᵇ H, (∀ t, L - (a₁ - a₀) / 2 ≤ t → v t = w t) → Q' v = Q' w) →
      ∃ R, IsSolutionOperator i A B
        (((shiftPath (-a₀)).comp Ψ).coprod ((shiftPath (-a₁)).comp Ψ'))
        ((Q.comp (shiftPath a₀)).prod (Q'.comp (shiftPath a₁))) (M.prodMap M') R ∧
        ‖R‖ ≤ 24 * c := by
  obtain ⟨L, ε, η, hL, hε, hη, h⟩ := exists_gluedOperator (i := i) (S := S) (P := P) (P' := P')
    (Y := Y) (Y' := Y') hc
  refine ⟨L, ε, η, hL, hε, hη,
    fun A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' M M' R₀ R₁ a₀ a₁ h₀ h₁ hR₀ hR₁ hA hAl hAr hl hr hs hs'
      hQ hQ' => ?_⟩
  set Bc := B.compContinuous (ContinuousMap.addRight a₁)
  obtain ⟨R, hR, hn⟩ := h (fun t => A (t + a₁)) A₀ A₁ Bc B₀ B₁ Ψ Ψ' Q Q' M M' R₀ R₁ (a₁ - a₀) h₀ h₁
    (fun φ => (hA φ).comp (continuous_id.add continuous_const)) hR₀ hR₁
    ⟨fun t ht => by
      have h' := hAl (t + a₀) (by linarith)
      rwa [add_sub_cancel_right, show t + a₀ = t - (a₁ - a₀) + a₁ by ring] at h',
    fun t ht => by
      have h' := hAr (t + a₁) (by linarith)
      rwa [add_sub_cancel_right] at h',
    fun t ht => by
      have h' := hl (t + a₀) (by linarith)
      rwa [add_sub_cancel_right, show t + a₀ = t - (a₁ - a₀) + a₁ by ring] at h',
    fun t ht => by
      have h' := hr (t + a₁) (by linarith)
      rwa [add_sub_cancel_right] at h', hs, hs', hQ, hQ'⟩
  obtain ⟨R', hR', hn', -⟩ := hR.translate (-a₁)
  refine ⟨R', ?_, hn'.trans hn⟩
  convert hR' using 1
  · funext t
    simp
  · funext t
    simp [Bc]
  · refine ContinuousLinearMap.ext fun p => BoundedContinuousFunction.ext fun t => ?_
    simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply, shiftPath_apply,
      BoundedContinuousFunction.coe_add, Pi.add_apply]
    rw [show t + -a₁ + (a₁ - a₀) = t + -a₀ by ring]
  · refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_ <;>
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, neg_neg]
    rw [shiftPath_shiftPath, show -(a₁ - a₀) + a₁ = a₀ by ring]

end FarTopology.InstantonClosed

end
