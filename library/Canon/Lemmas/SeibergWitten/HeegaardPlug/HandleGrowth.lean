/-
A function that grows along an aligned field in its handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Current
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckRise

/-!
# A function that grows along an aligned field

A handle has a function that increases along its field. These functions make one on the manifold.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.exists_gradient_pos`: a function that grows along an
  aligned field in the handles.
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A function that increases along the field of a linear zero is stationary at the zero. -/
private theorem fderiv_eq_zero {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ ∞ u)
    (h : ∀ p, p ≠ 0 → 0 < fderiv ℝ u p !₂[p 0, p 1, -2 * p 2]) : fderiv ℝ u 0 = 0 := by
  ext v
  let p : EuclideanSpace ℝ (Fin 3) := !₂[v 0, v 1, -(v 2 / 2)]
  have hpv : !₂[p 0, p 1, -2 * p 2] = v := by
    ext k
    fin_cases k <;> simp [p]
    ring
  by_cases hp : p = 0
  · have h1 : v = 0 := by
      rw [← hpv, hp]
      ext k
      fin_cases k <;> simp
    rw [h1, map_zero, map_zero]
  · have h1 (t : ℝ) (ht : t ≠ 0) : 0 < t * fderiv ℝ u (t • p) v := by
      have h2 := h (t • p) (smul_ne_zero ht hp)
      have h3 : !₂[(t • p) 0, (t • p) 1, -2 * (t • p) 2] = t • v := by
        rw [← hpv]
        ext k
        fin_cases k <;> simp
        ring
      rwa [h3, map_smul, smul_eq_mul] at h2
    have h2 : Continuous fun t : ℝ => fderiv ℝ u (t • p) v :=
      ((hu.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)).clm_apply
        continuous_const
    have h3 : fderiv ℝ u ((0 : ℝ) • p) v = 0 := by
      refine le_antisymm (le_of_tendsto (x := 𝓝[<] 0) ((h2.tendsto 0).mono_left nhdsWithin_le_nhds)
        ?_) (ge_of_tendsto (x := 𝓝[>] 0) ((h2.tendsto 0).mono_left nhdsWithin_le_nhds) ?_)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact ((neg_iff_neg_of_mul_pos (h1 t (ne_of_lt ht))).1 ht).le
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact ((pos_iff_pos_of_mul_pos (h1 t (ne_of_gt ht))).1 ht).le
    simpa using h3

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **A function that grows along an aligned field** in the handles. -/
theorem AlignedField.exists_gradient_pos (N : AlignedField F A H P ν ε δ μ B) (_hw : 0 < w)
    (hμ : 0 < μ) (hB : H.core < B) {Q : Set M} (hQ : IsCompact Q)
    (hQN : Q ⊆ ⋃ j, N.handle j '' ball 0 B) :
    ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, N.field x = 0 → N.gradient f x = 0) ∧
      ∀ x ∈ Q, N.field x ≠ 0 → 0 < N.gradient f x ⬝ᵥ N.field x := by
  obtain ⟨u, hu, -, -, hu1, -⟩ := H.exists_rise_shell (lt_add_one H.core) 0
  have hu0 := fderiv_eq_zero hu fun p hp => (hu1 p hp).2
  have hs (j) : (N.handle j).source = ball 0 B := (N.isScaled j).source_eq
  have hσ (j : Fin g ⊕ Fin g) : (zeroSign j : ℝ) * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  -- the compact set is in smaller balls
  obtain ⟨⟨r, hr, hrB⟩, hQr⟩ : ∃ r : Ioo H.core B, Q ⊆ ⋃ j, N.handle j '' ball 0 r := by
    have : Nonempty (Ioo H.core B) := (nonempty_Ioo.2 hB).to_subtype
    refine hQ.elim_directed_cover _ (fun r => isOpen_iUnion fun j =>
      (N.handle j).isOpen_image_of_subset_source isOpen_ball
        ((hs j).symm ▸ ball_subset_ball r.2.2.le)) (fun x hx => ?_)
      (Monotone.directed_le fun r r' h => iUnion_mono fun j => image_mono (ball_subset_ball h))
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 (hQN hx)
    obtain ⟨r, hr, hrB⟩ := exists_between (max_lt (mem_ball_zero_iff.1 hp) hB)
    exact mem_iUnion.2 ⟨⟨r, (le_max_right _ _).trans_lt hr, hrB⟩, mem_iUnion.2 ⟨j, p,
      mem_ball_zero_iff.2 ((le_max_left _ _).trans_lt hr), rfl⟩⟩
  have hr0 : 0 < r := H.core_pos.trans hr
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨r, (r + B) / 2, hr0, by linarith⟩
  let φ (j : Fin g ⊕ Fin g) (p : EuclideanSpace ℝ (Fin 3)) : ℝ := zeroSign j * (χ p * u p)
  have hφ (j) : ContDiff ℝ ∞ (φ j) := contDiff_const.mul (χ.contDiff.mul hu)
  let f (x : M) : ℝ := ∑ j, (N.handle j).target.indicator (φ j ∘ (N.handle j).symm) x
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := contMDiff_finsetSum fun j _ =>
    (N.isScaled j).isSmoothChart.contMDiff_indicator (hφ j).contDiffOn
      (isCompact_closedBall 0 ((r + B) / 2)) ((hs j).symm ▸ closedBall_subset_ball (by linarith))
        fun p _ hp => by
          have h1 : χ p = 0 := χ.zero_of_le_dist (not_le.1 hp).le
          simp [φ, h1]
  have h1 (j) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 r) :
      f (N.handle j p) = zeroSign j * u p := by
    have hp' := (hs j).ge (ball_subset_ball hrB.le hp)
    have h1 := (N.handle j).map_source hp'
    refine (Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hij =>
      indicator_of_notMem (fun h2 => ?_) _).trans ?_
    · exact disjoint_left.1 (N.disjoint hij) (.inl h2) (.inl h1)
    · rw [indicator_of_mem h1, Function.comp_apply, (N.handle j).left_inv hp']
      simp [φ, χ.one_of_mem_closedBall (ball_subset_closedBall hp)]
  -- the gradient in the coordinates of a handle
  have h2 (j) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 r) (k : Fin 3) :
      N.gradient f (N.handle j p) k = μ⁻¹ * (zeroSign j * fderiv ℝ u p (H.frame k p)) := by
    have hp' := ball_subset_ball hrB.le hp
    have h3 := (hf.mdifferentiable (by simp) (N.handle j p)).hasMFDerivAt.comp p
      ((N.isScaled j).isSmoothChart.mdifferentiable.mdifferentiableAt ((hs j).ge hp')).hasMFDerivAt
    have h4 : f ∘ N.handle j =ᶠ[𝓝 p] fun q => zeroSign j * u q := by
      filter_upwards [isOpen_ball.mem_nhds hp] with q hq using h1 j hq
    have h5 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (N.handle j p) (μ • N.frame k (N.handle j p)) =
        zeroSign j * fderiv ℝ u p (H.frame k p) := by
      rw [← (N.isScaled j).mfderiv_frame p hp' k]
      refine (congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => A (H.frame k p))
        (h3.mfderiv.symm.trans h4.mfderiv_eq)).trans ?_
      rw [mfderiv_eq_fderiv, fderiv_const_mul (hu.differentiable (by simp) p)]
      rfl
    rw [← h5, map_smul]
    exact (inv_mul_cancel_left₀ hμ.ne' _).symm
  refine ⟨f, hf, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have h3 : ∃ j, x ∈ N.handle j '' closedBall 0 H.core := by
      by_contra! h3
      simpa [hx] using N.dotProduct_self x h3
    obtain ⟨j, p, hp, rfl⟩ := h3
    have hp' : p ∈ ball 0 r := closedBall_subset_ball hr hp
    rw [(N.isScaled j).field_apply p (ball_subset_ball hrB.le hp')] at hx
    have h4 : p = 0 := H.eq_zero ((smul_eq_zero.1 hx).resolve_left
      (left_ne_zero_of_mul_eq_one (hσ j)))
    funext k
    rw [h2 j hp' k, h4, hu0]
    change μ⁻¹ * (zeroSign j * (0 : ℝ)) = 0
    rw [mul_zero, mul_zero]
  · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 (hQr hx)
    have h3 := (N.isScaled j).field_apply p (ball_subset_ball hrB.le hp)
    have h4 : p ≠ 0 := by
      rintro rfl
      rw [h3, H.field_zero, smul_zero] at h0
      exact h0 rfl
    have h5 : N.gradient f (N.handle j p) ⬝ᵥ N.field (N.handle j p) =
        μ⁻¹ * fderiv ℝ u p (H.vector (H.field p) p) := by
      have h6 : fderiv ℝ u p (H.vector (H.field p) p) =
          ∑ k, H.field p k * fderiv ℝ u p (H.frame k p) := by
        refine (map_sum (fderiv ℝ u p) _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
        exact map_smul (fderiv ℝ u p) _ _
      rw [h3, h6, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h2 j hp k, Pi.smul_apply, smul_eq_mul]
      linear_combination μ⁻¹ * H.field p k * fderiv ℝ u p (H.frame k p) * hσ j
    rw [h5]
    exact mul_pos (inv_pos.2 hμ) (hu1 p h4).1

end SeibergWitten.HeegaardPlug
