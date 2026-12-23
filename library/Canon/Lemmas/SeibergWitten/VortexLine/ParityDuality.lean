/-
Small solutions of quadratic equations near vortex lines.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.ParityOperator

/-!
# Small solutions of quadratic equations near vortex lines

The square of an odd field is even, and the operator is large on even fields. So small solutions
`V` of `L V = s - V² / 2` are bounded by `s`, although `V²` is not small compared with `L V`: the
operator is symmetric and onto, so `V = L U`, and `‖V‖²` is the product of `U` with `s - V² / 2`.

## Main results

* `SeibergWitten.VortexLine.exists_norm_le_of_isParityOperator`: the estimate for right hand sides
  that behave like squares.
* `SeibergWitten.VortexLine.exists_norm_le_of_pairTerm`: the estimate for squares.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ} {K : ℝ}

omit [T2Space Y] in
/-- The pairing with a field, cut into parts. -/
theorem inner_eq_add_smulField {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (U q : FrameFields he SpinorPair) : ⟪U, q⟫ = ⟪U, q - smulField hf q⟫ +
      ⟪U, smulField hf q - evenField (smulField hf q)⟫ + ⟪evenField (smulField hf U), q⟫ := by
  have h1 : ⟪U, evenField (smulField hf q)⟫ = ⟪evenField (smulField hf U), q⟫ := by
    rw [FrameFields.inner_def, FrameFields.inner_def]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show ⟪U y, evenPart (f y • q y)⟫ = ⟪evenPart (f y • U y), q y⟫
    rw [← inner_evenPart, inner_smul_right, map_smul, inner_smul_left]
    rfl
  rw [← h1]
  simp only [inner_sub_right]
  ring

/-- The inequalities between the norms in `exists_norm_le_of_isParityOperator`. -/
theorem le_of_norm_bounds {K C δ ρ v σ u x₁ x₂ x₃ r₁ r₂ q I J₁ J₂ J₃ : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hδ : 0 ≤ δ) (hv : 0 ≤ v) (hσ : 0 ≤ σ) (hu : 0 ≤ u) (hx : 0 ≤ x₃)
    (hδ1 : δ * (2 * K * K * (3 * K + 2) + K * C + C * (K + 1)) ≤ 1 / 2) (a1 : u ≤ K * v)
    (a2 : ρ * x₃ ≤ C * (u + v)) (a3 : ρ * x₂ ≤ C * (v + σ))
    (a4 : ρ * x₁ ≤ 2 * K * (3 * K * v + 2 * σ)) (a5 : r₁ ≤ δ * ρ * x₁) (a6 : r₂ ≤ δ * ρ * x₂)
    (a7 : q ≤ δ * ρ * v) (a8 : v ^ 2 = I - (J₁ + J₂ + J₃)) (b1 : I ≤ u * σ) (b2 : -(u * r₁) ≤ J₁)
    (b3 : -(u * r₂) ≤ J₂) (b4 : -(x₃ * q) ≤ J₃) : v ≤ (2 * K + 1) * σ := by
  have hKv := mul_nonneg hK hv
  have c1 : r₁ ≤ δ * (2 * K * (3 * K * v + 2 * σ)) :=
    a5.trans ((mul_assoc δ ρ x₁).trans_le (mul_le_mul_of_nonneg_left a4 hδ))
  have c2 : r₂ ≤ δ * (C * (v + σ)) :=
    a6.trans ((mul_assoc δ ρ x₂).trans_le (mul_le_mul_of_nonneg_left a3 hδ))
  have c3 : x₃ * q ≤ δ * (C * (K + 1) * v) * v := by
    have e1 : C * (u + v) ≤ C * (K + 1) * v := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hC
    refine (mul_le_mul_of_nonneg_left a7 hx).trans ?_
    calc x₃ * (δ * ρ * v) = δ * (ρ * x₃) * v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (a2.trans e1) hδ) hv
  have c4 : u * r₁ ≤ K * v * (δ * (2 * K * (3 * K * v + 2 * σ))) :=
    (mul_le_mul_of_nonneg_left c1 hu).trans (mul_le_mul_of_nonneg_right a1 (by positivity))
  have c5 : u * r₂ ≤ K * v * (δ * (C * (v + σ))) :=
    (mul_le_mul_of_nonneg_left c2 hu).trans (mul_le_mul_of_nonneg_right a1 (by positivity))
  have c6 : u * σ ≤ K * v * σ := mul_le_mul_of_nonneg_right a1 hσ
  have c7 := mul_le_mul_of_nonneg_right hδ1 (show 0 ≤ v * (v + σ) by positivity)
  have c8 : K * v * (δ * (2 * K * (3 * K * v + 2 * σ))) + K * v * (δ * (C * (v + σ))) +
      δ * (C * (K + 1) * v) * v ≤
        δ * (2 * K * K * (3 * K + 2) + K * C + C * (K + 1)) * (v * (v + σ)) := by
    have e1 : 0 ≤ δ * K * K * K * v * σ := by positivity
    have e2 : 0 ≤ δ * K * K * v * v := by positivity
    have e3 : 0 ≤ δ * C * (K + 1) * v * σ := by positivity
    linarith
  rcases hv.eq_or_lt with h | h
  · rw [← h]
    positivity
  · refine le_of_mul_le_mul_right ?_ h
    linarith

/-- **Small solutions of a quadratic equation** are bounded by its right hand side, if the square is
even on odd fields. -/
theorem exists_norm_le_of_isParityOperator (hK : 0 ≤ K)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) :
    ∃ C ε ρ₀ : ℝ, 0 < ε ∧ ∀ ρ χ W T (L : Module.End ℝ (FrameFields he SpinorPair)), ρ₀ ≤ ρ →
      IsParityOperator K ρ χ W T L → L.IsSymmetric → Function.Surjective L →
      (∀ F, ‖F‖ ≤ K * ‖L F‖) → ∀ V s q : FrameFields he SpinorPair, L V = s - q →
      (∀ y, ‖q y‖ ≤ ε * ρ * ‖V y‖) →
      (∀ y, χ y ≠ 0 → ‖q y - evenPart (q y)‖ ≤ ε * ρ * ‖evenPart (V y)‖ ∧
        ‖frameDeriv e 0 q y‖ ≤ ε * ρ * ‖frameDeriv e 0 V y‖) → ‖V‖ ≤ C * ‖s‖ := by
  obtain ⟨C, ε, ρ₀, hC, hε, hρ₀, h1⟩ := exists_mul_norm_evenField_le hK he
  set c : ℝ := 2 * K * K * (3 * K + 2) + K * C + C * (K + 1) with hc
  refine ⟨2 * K + 1, min ε (1 / (2 * (K + c) + 1)), ρ₀, lt_min hε (by positivity),
    fun ρ χ W T L hρ h hs ho hL V s q hV hq hq' => ?_⟩
  set δ := min ε (1 / (2 * (K + c) + 1)) with hδ
  have hδ0 : 0 < δ := lt_min hε (by positivity)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ1 : δ * (2 * (K + c) + 1) ≤ 1 := by
    have := min_le_right ε (1 / (2 * (K + c) + 1))
    rwa [le_div_iff₀ (by positivity)] at this
  have hρ0 : 0 < ρ := by linarith
  have m1 : ∀ x : ℝ, 0 ≤ x → δ * ρ * x ≤ ε * ρ * x := fun x hx =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδε hρ0.le) hx
  obtain ⟨U, rfl⟩ := ho V
  have a1 := hL U
  have a2 := h1 ρ χ W T L hρ h U (L U) 0 (sub_zero _).symm (fun y => by
    rw [FrameFields.coe_zero, Pi.zero_apply, norm_zero]
    positivity) fun y _ => by
      have e1 : frameDeriv e 0 (⇑(0 : FrameFields he SpinorPair)) y = 0 :=
        DFunLike.congr_fun (map_zero (derivField (he := he) 0)) y
      rw [e1, FrameFields.coe_zero, Pi.zero_apply, map_zero, sub_zero, norm_zero]
      exact ⟨by positivity, by positivity⟩
  have a3 := h1 ρ χ W T L hρ h (L U) s q hV (fun y => (hq y).trans (m1 _ (norm_nonneg _)))
    fun y hy => ⟨(hq' y hy).1.trans (m1 _ (norm_nonneg _)),
      (hq' y hy).2.trans (m1 _ (norm_nonneg _))⟩
  have a4 := h.mul_norm_sub_smulField_le hK hV hρ0.le hδ0.le (by
    nlinarith [mul_nonneg hδ0.le (show 0 ≤ c by positivity)]) hq
  have a5 := norm_sub_smulField_le h.contMDiff_cutoff (fun y => (h.cutoff_mem y).2)
    (by positivity) hq
  have a6 := norm_smulField_sub_evenField_le h.contMDiff_cutoff (by positivity)
    fun y hy => (hq' y hy).1
  have a7 := norm_le_mul_norm_of_forall (by positivity) hq
  have a8 : ‖L U‖ ^ 2 = ⟪U, s⟫ - ⟪U, q⟫ := by
    rw [← real_inner_self_eq_norm_sq, hs U (L U), hV, inner_sub_right]
  have a9 := inner_eq_add_smulField h.contMDiff_cutoff U q
  have b1 := real_inner_le_norm U s
  have b2 := (abs_le.1 (abs_real_inner_le_norm U (q - smulField h.contMDiff_cutoff q))).1
  have b3 := (abs_le.1 (abs_real_inner_le_norm U (smulField h.contMDiff_cutoff q -
    evenField (smulField h.contMDiff_cutoff q)))).1
  have b4 := (abs_le.1 (abs_real_inner_le_norm (evenField (smulField h.contMDiff_cutoff U)) q)).1
  exact le_of_norm_bounds hK hC hδ0.le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (by linarith [mul_nonneg hδ0.le hK]) a1 a2 a3 a4 a5 a6 a7
    (a8.trans (by rw [a9])) b1 b2 b3 b4

/-- **Small solutions of the equation with the square of a pair** are bounded by its right hand
side. -/
theorem exists_norm_le_of_pairTerm (hK : 0 ≤ K)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) :
    ∃ C ε ρ₀ : ℝ, 0 < ε ∧ ∀ ρ χ W T (L : Module.End ℝ (FrameFields he SpinorPair)), ρ₀ ≤ ρ →
      IsParityOperator K ρ χ W T L → L.IsSymmetric → Function.Surjective L →
      (∀ F, ‖F‖ ≤ K * ‖L F‖) → ∀ V s q : FrameFields he SpinorPair, L V = s - q →
      (∀ y, ‖V y‖ ≤ ε * ρ ∧ ‖q y‖ ≤ ‖V y‖ ^ 2 ∧
        (χ y ≠ 0 → q y = (1 / 2 : ℝ) • pairTerm (V y) (V y))) → ‖V‖ ≤ C * ‖s‖ := by
  obtain ⟨C, ε, ρ₀, hε, h1⟩ := exists_norm_le_of_isParityOperator hK he
  refine ⟨C, ε / 2, ρ₀, by positivity, fun ρ χ W T L hρ h hs ho hL V s q hV hq =>
    h1 ρ χ W T L hρ h hs ho hL V s q hV (fun y => ?_) fun y hy => ⟨?_, ?_⟩⟩
  · obtain ⟨h2, h3, -⟩ := hq y
    nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (V y)), norm_nonneg (V y)]
  · obtain ⟨h2, -, h4⟩ := hq y
    rw [h4 hy, map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h5 := norm_pairTerm_self_sub_le (V y)
    have h6 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (evenPart (V y)))
    linarith
  · have h2 := (hq y).1
    have h3 : ⇑q =ᶠ[𝓝 y] fun y => (1 / 2 : ℝ) • pairTerm (V y) (V y) :=
      Filter.mem_of_superset ((h.contMDiff_cutoff.continuous.isOpen_preimage _
        isOpen_ne).mem_nhds hy) fun z hz => (hq z).2.2 hz
    have h4 : frameDeriv e 0 q y = (1 / 2 : ℝ) • (pairTerm (frameDeriv e 0 V y) (V y) +
        pairTerm (V y) (frameDeriv e 0 V y)) := by
      have h5 := V.contMDiff.mdifferentiableAt (x := y) (by simp)
      rw [← frameDeriv_fun_bilin e 0 pairTerm h5 h5]
      refine Eq.trans ?_ (frameDeriv_const_smul 0 _ ((contMDiff_bilin pairTerm V.contMDiff
        V.contMDiff).mdifferentiableAt (by simp)))
      unfold frameDeriv
      rw [h3.mfderiv_eq]
      rfl
    rw [h4, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h5 := norm_pairTerm_le (frameDeriv e 0 V y) (V y)
    have h6 := norm_pairTerm_le (V y) (frameDeriv e 0 V y)
    have h7 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (frameDeriv e 0 V y))
    linarith [norm_add_le (pairTerm (frameDeriv e 0 V y) (V y))
      (pairTerm (V y) (frameDeriv e 0 V y))]

end SeibergWitten.VortexLine
