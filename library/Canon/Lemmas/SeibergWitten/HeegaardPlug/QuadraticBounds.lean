/-
Functions and one-forms that vanish at the zeros of an aligned field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledNeck

/-!
# Bounds by the square of an aligned field

In a handle the field grows at least like the distance from the plane. So functions that vanish in
the planes of the handles to the second order are bounded by the square of an aligned field.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_abs_le`
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Near its zero the field of a handle grows like the distance from the plane. -/
theorem Handle.eventually_sq_le {w d : ℝ} (H : Handle w d) :
    ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), p 2 ^ 2 ≤ H.field p ⬝ᵥ H.field p := by
  have h0 : H.speed 0 = 0 := by
    have h0 := H.isRayProfile.odd 0
    rw [neg_zero] at h0
    linarith
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => H.speed (p 0) :=
    H.isRayProfile.contDiff_length.continuous.comp (by fun_prop)
  filter_upwards [ball_mem_nhds 0 one_pos,
    h1.continuousAt.eventually_lt_const (by simp [h0] : H.speed ((0 : EuclideanSpace ℝ (Fin 3)) 0) <
      1)] with p hp hp1
  obtain ⟨q, rfl⟩ := exists_spacePoint p
  have h2 : ‖q.1‖ ^ 2 + q.2 ^ 2 < 1 := by
    rw [← norm_spacePoint_sq]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hp) two_ne_zero
  have h3 : H.rate q.1.re = 1 := H.isRayProfile.rate_eq_one _ (by simpa [spacePoint] using hp1)
  have h4 : H.field (spacePoint q) 2 = -spacePoint q 2 := by
    rw [H.isFlatRay.field_apply q (.inl h2), h3]
    simp [spacePoint]
  rw [dotProduct, Fin.sum_univ_three, h4]
  linarith [mul_self_nonneg (H.field (spacePoint q) 0), mul_self_nonneg (H.field (spacePoint q) 1)]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {f : M → ℝ} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **Bounds by the square of the field** for functions and one-forms that vanish in the planes of
the handles to the second order. -/
theorem AlignedField.exists_abs_le [CompactSpace M] (N : AlignedField F A H P ν ε δ μ B)
    (hμ : 0 < μ) (hB : H.core < B) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hα : IsSmoothForm (𝓡 3) α)
    {C r : ℝ} (hr : r ∈ Ioo 0 B)
    (hfC : ∀ j, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) r,
      |f (N.handle j p)| ≤ C * p 2 ^ 2)
    (hαC : ∀ j, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) r, ∀ v : EuclideanSpace ℝ (Fin 3),
      |α (N.handle j p) (fun _ => mfderiv (𝓡 3) (𝓡 3) (N.handle j) p v)| ≤
        C * (H.field p ⬝ᵥ H.field p) * ‖v‖) :
    ∃ C' : ℝ, ∀ x, |f x| ≤ C' * (N.field x ⬝ᵥ N.field x) ∧
      ∀ k, |α x fun _ => N.frame k x| ≤ C' * (N.field x ⬝ᵥ N.field x) := by
  have h0 (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hα' (k : Fin 3) : Continuous fun x => α x fun _ => N.frame k x := by
    refine (hα.contMDiff_apply_vectorField (contMDiffOn_univ.1
      (N.isFrame.contMDiffOn k))).continuous.congr fun x => congrArg (α x) (funext fun i => ?_)
    fin_cases i
    rfl
  have hN : Continuous fun x => N.field x ⬝ᵥ N.field x := by
    have h1 := N.contMDiff.continuous
    fun_prop
  have hpt (x : M) : ∃ C', ∀ᶠ y in 𝓝 x, |f y| ≤ C' * (N.field y ⬝ᵥ N.field y) ∧
      ∀ k, |α y fun _ => N.frame k y| ≤ C' * (N.field y ⬝ᵥ N.field y) := by
    by_cases hx : N.field x = 0
    · obtain ⟨j, hj⟩ : ∃ j, x ∈ N.handle j '' closedBall 0 H.core := by
        by_contra! h
        have h1 := N.dotProduct_self x h
        simp [hx] at h1
      obtain ⟨p, hp, rfl⟩ := hj
      have hs := N.isScaled j
      have hσ : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
      obtain rfl : p = 0 := H.eq_zero (by
        have h1 := (hs.field_apply p (closedBall_subset_ball hB hp)).symm.trans hx
        exact (smul_eq_zero.1 h1).resolve_left fun h2 => by simp [h2] at hσ)
      let V (k : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := H.frame k p
      have hV (k : Fin 3) : Continuous (V k) := (contMDiff_vectorSpace_iff_contDiff.1
        (contMDiffOn_univ.1 (H.isFrame.contMDiffOn k))).continuous
      obtain ⟨K, hK⟩ := Finite.exists_le fun k => ‖V k 0‖
      have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
      refine ⟨|C| * (1 + (K + 1) / μ), ((N.handle j).eventually_nhds _
        (hs.source_eq ▸ mem_ball_self (hr.1.trans hr.2))).2 ?_⟩
      filter_upwards [closedBall_mem_nhds 0 hr.1, ball_mem_nhds 0 (hr.1.trans hr.2),
        H.eventually_sq_le, eventually_all.2 fun k => (hV k).norm.continuousAt.eventually_lt_const
          ((hK k).trans_lt (lt_add_one K))] with p hp hpB hp2 hpK
      have h2 : N.field (N.handle j p) ⬝ᵥ N.field (N.handle j p) = H.field p ⬝ᵥ H.field p := by
        rw [hs.field_apply p hpB, smul_dotProduct, dotProduct_smul, smul_smul, hσ, one_smul]
      have h3 := h0 (H.field p)
      rw [h2]
      refine ⟨(hfC j p hp).trans ?_, fun k => ?_⟩
      · calc C * p 2 ^ 2 ≤ |C| * (H.field p ⬝ᵥ H.field p) :=
              mul_le_mul (le_abs_self C) hp2 (sq_nonneg _) (abs_nonneg C)
          _ ≤ |C| * (1 + (K + 1) / μ) * (H.field p ⬝ᵥ H.field p) := by
              gcongr
              exact le_mul_of_one_le_right (abs_nonneg C) (le_add_of_nonneg_right (by positivity))
      · have h4 := hαC j p hp (V k p)
        have h5 : α (N.handle j p) (fun _ => μ • N.frame k (N.handle j p)) =
            μ * α (N.handle j p) fun _ => N.frame k (N.handle j p) := by
          simpa using (α (N.handle j p)).map_smul_univ (fun _ => μ)
            fun _ => N.frame k (N.handle j p)
        rw [hs.mfderiv_frame p hpB k, h5, abs_mul, abs_of_pos hμ] at h4
        have h6 := (le_div_iff₀' hμ).2 (h4.trans (mul_le_mul (mul_le_mul_of_nonneg_right
          (le_abs_self C) h3) (hpK k).le (norm_nonneg _) (by positivity)))
        have h7 : |C| * (1 + (K + 1) / μ) * (H.field p ⬝ᵥ H.field p) =
            |C| * (H.field p ⬝ᵥ H.field p) + |C| * (H.field p ⬝ᵥ H.field p) * (K + 1) / μ := by ring
        linarith [mul_nonneg (abs_nonneg C) h3]
    · have h1 : 0 < N.field x ⬝ᵥ N.field x :=
        (h0 _).lt_of_ne fun h => hx (dotProduct_self_eq_zero.1 h.symm)
      have h2 : Continuous fun y => |f y| + ∑ k, |α y fun _ => N.frame k y| :=
        hf.continuous.abs.add (continuous_finsetSum _ fun k _ => (hα' k).abs)
      set D := (|f x| + (∑ k, |α x fun _ => N.frame k x|) + 1) / (N.field x ⬝ᵥ N.field x) with hD
      refine ⟨D, ?_⟩
      have h3 : Continuous fun y => D * (N.field y ⬝ᵥ N.field y) := continuous_const.mul hN
      filter_upwards [h2.continuousAt.eventually_lt h3.continuousAt (by
        rw [hD, div_mul_cancel₀ _ h1.ne']
        exact lt_add_one _)] with y hy
      have h3 : 0 ≤ ∑ k, |α y fun _ => N.frame k y| := Finset.sum_nonneg fun k _ => abs_nonneg _
      refine ⟨by linarith, fun k => ?_⟩
      linarith [abs_nonneg (f y), Finset.single_le_sum (f := fun k => |α y fun _ => N.frame k y|)
        (fun k _ => abs_nonneg _) (Finset.mem_univ k)]
  choose C' hC' using hpt
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun x _ => hC' x
  refine ⟨∑ x ∈ t, |C' x|, fun y => ?_⟩
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  have h1 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
    (f := fun x => |C' x|) (fun _ _ => abs_nonneg _) hx)) (h0 (N.field y))
  exact ⟨hy.1.trans h1, fun k => (hy.2 k).trans h1⟩

end SeibergWitten.HeegaardPlug
