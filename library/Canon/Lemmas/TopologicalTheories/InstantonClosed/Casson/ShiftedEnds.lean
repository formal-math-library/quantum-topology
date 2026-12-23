/-
Lemmas only: small shifts of a solvable operator at a point with a known kernel.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.PartialInverse

/-!
# Small shifts at an end

For a solvable operator and the orthogonal projection on its kernel, the operator has a gap and a
solution operator off the kernel, and all small non-zero shifts of it are bijective.  These are the
inputs of the signs of bordered operators at the ends of a path.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_gap_shiftedSolution`: with a kernel.
* `FarTopology.InstantonClosed.Casson.exists_gap_shiftedSolution_of_injective`: without one, for
  all small shifts.
-/

open Module Filter Topology SpectralFlow
open scoped RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

/-- A bijective shift has a linear solution operator. -/
theorem exists_linearSolution {δ : ℝ} (hi : Function.Injective (fun u => T u - δ • u))
    (hs : ∀ f, ∃ u, T u - δ • u = f) : ∃ G : S →ₗ[ℝ] S, ∀ f, T (G f) - δ • G f = f := by
  let e := LinearEquiv.ofBijective (T - δ • LinearMap.id : End ℝ S)
    ⟨fun u v h => hi (by simpa using h),
      fun f => (hs f).imp fun u hu => by simpa using hu⟩
  exact ⟨e.symm.toLinearMap, fun f => by
    have h := e.apply_symm_apply f
    exact h⟩

/-- **A gap, solutions off the kernel, and small non-zero shifts**, for the orthogonal projection
`π` on the kernel. -/
theorem exists_gap_shiftedSolution (hT : SolvableOperator T) {π : End ℝ S}
    (hTπ : ∀ u, T (π u) = 0) (hπ : ∀ u, T u = 0 → π u = u)
    (hπs : ∀ u v, ⟪π u, v⟫ = ⟪u, π v⟫) :
    (∃ C, ∀ u, π u = 0 → ‖u‖ ≤ C * ‖T u‖) ∧
      (∃ G₀ : S →ₗ[ℝ] S, ∀ f, T (G₀ f) = f - π f ∧ π (G₀ f) = 0) ∧
      ∃ G : ℝ → S →ₗ[ℝ] S, ∀ᶠ δ in 𝓝[≠] (0 : ℝ),
        Function.Injective (fun u => T u - δ • u) ∧ ∀ f, T (G δ f) - δ • G δ f = f := by
  obtain ⟨R, hR, hTR, -, -⟩ := hT.exists_partialInverse
  obtain ⟨m, hm, hb⟩ := hT.toRegularOperator.exists_pos_le_norm_sub_orthogonal 0
  have hππ : ∀ u, π (π u) = π u := fun u => hπ _ (hTπ u)
  have hperp : ∀ u, π u = 0 ↔ ∀ z, T z = 0 → ⟪u, z⟫ = 0 := fun u =>
    ⟨fun hu z hz => by rw [← hπ z hz, ← hπs, hu, inner_zero_left],
      fun hu => by rw [← inner_self_eq_zero (𝕜 := ℝ), hπs, hππ]; exact hu _ (hTπ u)⟩
  have hgap : ∀ u, π u = 0 → ‖u‖ ≤ m⁻¹ * ‖T u‖ := fun u hu => by
    have h := hb u ((Submodule.mem_orthogonal' _ _).2 fun z hz =>
      (hperp u).1 hu z (by simpa using hz))
    rw [zero_smul, sub_zero] at h
    rw [← div_eq_inv_mul, le_div_iff₀ hm, mul_comm]
    exact h
  refine ⟨⟨_, hgap⟩, ⟨R ∘ₗ (LinearMap.id - π), fun f => ⟨hTR _ fun z hz => ?_, ?_⟩⟩, ?_⟩
  · refine (hperp _).1 ?_ z hz
    simp [hππ]
  · exact (hperp _).2 (hR _)
  · have hsmall : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), m⁻¹ * |δ| < 1 :=
      nhdsWithin_le_nhds (((continuous_const.mul continuous_abs).tendsto' 0 0
        (by simp)).eventually (gt_mem_nhds one_pos))
    have hkey : ∀ δ : ℝ, δ ≠ 0 → m⁻¹ * |δ| < 1 → ∀ u, T u = δ • u → u = 0 := fun δ h0 hδ u hu => by
      have hTu : π (T u) = 0 := (hperp _).2 fun z hz => by
        rw [hT.isSymmetric u z, hz, inner_zero_right]
      have hu0 : π u = 0 := by
        rw [hu, map_smul] at hTu
        exact (smul_eq_zero.1 hTu).resolve_left h0
      have h := hgap u hu0
      rw [hu, norm_smul, Real.norm_eq_abs, ← mul_assoc] at h
      exact norm_le_zero_iff.1 (not_lt.1 fun hp => h.not_gt (mul_lt_of_lt_one_left hp hδ))
    have hev : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), Function.Injective (fun u => T u - δ • u) ∧
        ∃ G : S →ₗ[ℝ] S, ∀ f, T (G f) - δ • G f = f := by
      filter_upwards [hsmall, self_mem_nhdsWithin] with δ hδ h0
      have hi : Function.Injective (fun u => T u - δ • u) := fun u v h =>
        sub_eq_zero.1 (hkey δ h0 hδ _ (by
          simp only [map_sub, smul_sub] at h ⊢
          rw [sub_eq_sub_iff_sub_eq_sub]
          exact h))
      refine ⟨hi, exists_linearSolution hi fun f => ?_⟩
      obtain ⟨u, hu, -⟩ := hT.exists_apply_sub_eq δ (f := f) fun z hz => by
        rw [hkey δ h0 hδ z hz, inner_zero_right]
      exact ⟨u, hu⟩
    classical
    refine ⟨fun δ => if h : ∃ G : S →ₗ[ℝ] S, ∀ f, T (G f) - δ • G f = f then h.choose else 0,
      hev.mono fun δ hδ => ⟨hδ.1, fun f => ?_⟩⟩
    simp only [dif_pos hδ.2]
    exact hδ.2.choose_spec f

/-- **Without a kernel**: a gap, an inverse, and all small shifts are bijective. -/
theorem exists_gap_shiftedSolution_of_injective (hT : SolvableOperator T)
    (hinj : Function.Injective T) :
    (∃ C, ∀ u, ‖u‖ ≤ C * ‖T u‖) ∧ (∃ G₀ : S →ₗ[ℝ] S, ∀ f, T (G₀ f) = f) ∧
      ∃ G : ℝ → S →ₗ[ℝ] S, ∀ᶠ δ in 𝓝 (0 : ℝ),
        Function.Injective (fun u => T u - δ • u) ∧ ∀ f, T (G δ f) - δ • G δ f = f := by
  obtain ⟨⟨C, hC⟩, ⟨G₀, hG₀⟩, G, hG⟩ := exists_gap_shiftedSolution hT (π := 0) (fun u => map_zero T)
    (fun u hu => (hinj (hu.trans (map_zero T).symm)).symm) fun u v => by simp
  have h0 : ∀ f, T (G₀ f) = f := fun f => by simpa using (hG₀ f).1
  refine ⟨⟨C, fun u => hC u rfl⟩, ⟨G₀, h0⟩, Function.update G 0 G₀, ?_⟩
  rw [eventually_nhdsWithin_iff] at hG
  filter_upwards [hG] with δ hδ
  rcases eq_or_ne δ 0 with rfl | h
  · exact ⟨fun u v huv => hinj (by simpa using huv), fun f => by simp [h0]⟩
  · rw [Function.update_of_ne h]
    exact hδ h

end FarTopology.InstantonClosed.Casson

end
