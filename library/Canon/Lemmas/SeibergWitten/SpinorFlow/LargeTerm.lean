import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.Core

/-!
# Large terms which anticommute with the Clifford operators

Let a smooth field of symmetric operators anticommute with the Clifford operators on a closed framed
three-manifold and have a bounded inverse.  Then the operator of Dirac type plus a large multiple of
the field has no kernel, also after the addition of a bounded operator.

## Main result

* `SeibergWitten.SpinorFlow.exists_forall_mul_norm_le`
-/

open Set Filter MeasureTheory Manifold ContinuousLinearMap
open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open FarTopology.InstantonClosed

noncomputable section

namespace SeibergWitten.SpinorFlow

section Abstract

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗] {j D : X →L[ℝ] 𝓗} {T S : 𝓗 →L[ℝ] 𝓗}

/-- Let two symmetric operators anticommute on a core up to a bounded term.  Then their product is
of order zero. -/
theorem two_mul_inner_eq [CompleteSpace 𝓗] (hD : ∀ a b, ⟪D a, j b⟫ = ⟪j a, D b⟫) {C : Type*}
    {c : C → X} (hc : HasCore j D c) (hT : T ∈ symmOps 𝓗)
    (h : ∀ i, ∃ b, j b = T (j (c i)) ∧ D b = S (j (c i)) - T (D (c i))) (a : X) :
    2 * ⟪D a, T (j a)⟫ = ⟪S (j a), j a⟫ := by
  obtain ⟨b, hb, hb'⟩ := hc (T (j a)) (adjoint S (j a) - T (D a)) fun i => by
    obtain ⟨b, hb, hb'⟩ := h i
    have h1 := hD a b
    rw [hb, hb', inner_sub_right] at h1
    rw [inner_sub_left, adjoint_inner_left, hT, hT, h1]
    abel
  have h1 := hD a b
  rw [hb, hb', inner_sub_right, adjoint_inner_right, ← hT, real_inner_comm] at h1
  rw [← hT, real_inner_comm (j a)]
  linarith

/-- If the product of the operator with a symmetric invertible term is of order zero, then large
multiples of the term have no kernel. -/
theorem exists_forall_mul_norm_le_of_inner_eq
    (h : ∀ a, 2 * ⟪D a, T (j a)⟫ = ⟪S (j a), j a⟫) {c : ℝ} (hc : 0 < c)
    (hn : ∀ v, c * ‖v‖ ≤ ‖T v‖) (C : ℝ) : ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ K : 𝓗 →L[ℝ] 𝓗, ‖K‖ ≤ C → ∀ a,
      c * t / 2 * ‖j a‖ ≤ ‖perturbed j D (t • T + K) a‖ := by
  refine ⟨max 1 (4 * (‖S‖ + c * C + C ^ 2) / (3 * c ^ 2)), fun t ht K hK a => ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht2 : 4 * (‖S‖ + c * C + C ^ 2) ≤ t * (3 * c ^ 2) :=
    (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans ht)
  have hC : 0 ≤ C := (norm_nonneg K).trans hK
  have h1 : ((c * t / 2 + C) * ‖j a‖) ^ 2 ≤ ‖D a + t • T (j a)‖ ^ 2 := by
    have h2 : -(‖S‖ * ‖j a‖ ^ 2) ≤ 2 * ⟪D a, T (j a)⟫ := by
      rw [h, neg_le, ← inner_neg_left]
      refine (real_inner_le_norm _ _).trans ?_
      rw [norm_neg, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (S.le_opNorm _) (norm_nonneg _)
    have h3 : (c * ‖j a‖) ^ 2 ≤ ‖T (j a)‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hn _) 2
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_of_nonneg (by linarith)]
    have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ t)
    have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
    have h6 := mul_le_mul_of_nonneg_right ht2 (by positivity : 0 ≤ t * ‖j a‖ ^ 2)
    have h7 : C ^ 2 * ‖j a‖ ^ 2 ≤ C ^ 2 * t * ‖j a‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith [sq_nonneg C]
    nlinarith [sq_nonneg ‖D a‖]
  have h2 := (abs_le_of_sq_le_sq' h1 (norm_nonneg _)).2
  have h3 : ‖D a + t • T (j a)‖ ≤ ‖perturbed j D (t • T + K) a‖ + C * ‖j a‖ := by
    refine (congrArg norm ?_).trans_le ((norm_sub_le _ (K (j a))).trans
      (add_le_add_right (K.le_of_opNorm_le hK _) _))
    simp [perturbed_apply, ← add_assoc]
  linarith

end Abstract

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {σ : Fin 3 → F →L[ℝ] F}
  {B : M → F →L[ℝ] F} {T : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)}

omit [FiniteDimensional ℝ F] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The operator of Dirac type anticommutes with the field up to a term of order zero. -/
theorem diracFun_apply_field (hB : ContMDiff (𝓡 3) 𝓘(ℝ, F →L[ℝ] F) ∞ B)
    (ha : ∀ x k v, B x (σ k v) = -σ k (B x v)) {φ : M → F} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ φ)
    (x : M) : diracFun he σ (fun _ => 1) (fun y => B y (φ y)) x =
      (∑ k, σ k ∘L frameDeriv e k B x) (φ x) - B x (diracFun he σ (fun _ => 1) φ x) := by
  simp only [diracFun, diracAt_apply, frameDeriv_field_apply e _ hB hφ]
  simp [halfDivergence, ha, Matrix.one_apply, Finset.sum_add_distrib]
  abel

omit [FiniteDimensional ℝ F] [T2Space M] [CompactSpace M] in
/-- A field of symmetric operators acts symmetrically. -/
theorem mem_symmOps_of_forall_ae_eq (hs : ∀ x v w, ⟪B x v, w⟫ = ⟪v, B x w⟫)
    (hT : ∀ f, T f =ᵐ[frameVolume e] fun x => B x (f x)) :
    T ∈ symmOps (Lp F 2 (frameVolume e)) := fun f g => by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hT f, hT g] with x h1 h2
  rw [h1, h2, hs]

/-- The product of the operator of Dirac type with the field is of order zero. -/
theorem exists_forall_two_mul_inner_eq (hσ : IsCliffordSystem σ)
    (hB : ContMDiff (𝓡 3) 𝓘(ℝ, F →L[ℝ] F) ∞ B) (hs : ∀ x v w, ⟪B x v, w⟫ = ⟪v, B x w⟫)
    (ha : ∀ x k v, B x (σ k v) = -σ k (B x v))
    (hT : ∀ f, T f =ᵐ[frameVolume e] fun x => B x (f x)) :
    ∃ S : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e),
      (∀ f, S f =ᵐ[frameVolume e] fun x => (∑ k, σ k ∘L frameDeriv e k B x) (f x)) ∧ ∀ a,
        2 * ⟪diracL he σ _ isFrameChange_one a, T (jetValue he F a)⟫ =
          ⟪S (jetValue he F a), jetValue he F a⟫ := by
  have := isFiniteMeasure_frameVolume he
  have := secondCountableTopology_of_compact he
  let S := fieldOp (V := F) (W := F) (frameVolume e)
    ⟨fun x => ∑ k, σ k ∘L frameDeriv e k B x, continuous_finsetSum Finset.univ fun k _ =>
      continuous_const.clm_comp (continuous_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn he k).continuous hB (by simp))⟩
  refine ⟨S, coeFn_fieldOp _ _, two_mul_inner_eq (inner_diracL hσ he isFrameChange_one)
    (hasCore_smoothJet hσ he isFrameChange_one) (mem_symmOps_of_forall_ae_eq hs hT) fun φ => ?_⟩
  let ψ : SmoothFun F (𝓡 3) M := ⟨fun x => B x (φ.1 x), hB.clm_apply φ.2⟩
  refine ⟨smoothJet he ψ, Lp.ext ?_, Lp.ext ?_⟩
  · filter_upwards [coeFn_smoothJet he ψ, coeFn_smoothJet he φ,
      hT (jetValue he F (smoothJet he φ))] with x h1 h2 h3
    rw [h1, h3, h2]
  · filter_upwards [coeFn_diracL_smoothJet (σ := σ) he isFrameChange_one ψ,
      coeFn_diracL_smoothJet (σ := σ) he isFrameChange_one φ, coeFn_smoothJet he φ,
      Lp.coeFn_sub (S (jetValue he F (smoothJet he φ)))
        (T (diracL he σ _ isFrameChange_one (smoothJet he φ))),
      coeFn_fieldOp (V := F) (W := F) (frameVolume e) _ (jetValue he F (smoothJet he φ)),
      hT (diracL he σ _ isFrameChange_one (smoothJet he φ))] with x h1 h2 h3 h4 h5 h6
    rw [h1, h4, Pi.sub_apply, h5, h6, h2, h3]
    exact diracFun_apply_field he hB ha φ.2 x

/-- **Large terms** make the operator of Dirac type invertible, also up to bounded operators. -/
theorem exists_forall_mul_norm_le (hσ : IsCliffordSystem σ)
    (hB : ContMDiff (𝓡 3) 𝓘(ℝ, F →L[ℝ] F) ∞ B) (hs : ∀ x v w, ⟪B x v, w⟫ = ⟪v, B x w⟫)
    (ha : ∀ x k v, B x (σ k v) = -σ k (B x v)) {c : ℝ} (hc : 0 < c)
    (hn : ∀ x v, c * ‖v‖ ≤ ‖B x v‖) (hT : ∀ f, T f =ᵐ[frameVolume e] fun x => B x (f x)) (C : ℝ) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ K : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e), ‖K‖ ≤ C → ∀ a,
      c * t / 2 * ‖jetValue he F a‖ ≤
        ‖perturbed (jetValue he F) (diracL he σ _ isFrameChange_one) (t • T + K) a‖ := by
  obtain ⟨S, -, hS⟩ := exists_forall_two_mul_inner_eq he hσ hB hs ha hT
  exact exists_forall_mul_norm_le_of_inner_eq hS hc (fun f => (le_inv_mul_iff₀ hc).1
    (Lp.norm_le_mul_norm_of_ae_le_mul <| by
      filter_upwards [hT f] with x hx
      exact (le_inv_mul_iff₀ hc).2 (hx ▸ hn x _))) C

end SeibergWitten.SpinorFlow
