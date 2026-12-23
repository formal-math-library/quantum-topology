/-
The inverse of a solvable operator off its kernel, bounded from each order to the next.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Completion

/-!
# The inverse off the kernel

A solvable operator has a linear inverse on the orthogonal complement of its kernel in the space
of smooth sections, extended by zero on the kernel; it raises the order of the scale by one.

## Main results

* `SpectralFlow.SolvableOperator.exists_partialInverse`: the inverse and its bounds.
-/

open Module
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.SolvableOperator

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T)

include hT

/-- **The inverse of the operator off its kernel gains one order.** -/
theorem exists_partialInverse : ∃ R : S →ₗ[ℝ] S, (∀ u, ∀ z, T z = 0 → ⟪R u, z⟫ = 0) ∧
    (∀ u, (∀ z, T z = 0 → ⟪u, z⟫ = 0) → T (R u) = u) ∧
    (∀ z, T z = 0 → R z = 0) ∧ ∀ m, hT.IsScaleBounded m (m + 1) R := by
  have hker : LinearMap.ker (T - (0 : ℝ) • LinearMap.id) = LinearMap.ker T := by
    rw [zero_smul, sub_zero]
  have hK : FiniteDimensional ℝ (LinearMap.ker T) :=
    hker ▸ hT.toRegularOperator.finiteDimensional_ker_sub 0
  set K := LinearMap.ker T with hKdef
  obtain ⟨c, hc, hb⟩ := hT.toRegularOperator.exists_pos_le_norm_sub_orthogonal 0
  rw [hker] at hb
  -- the operator is bijective on the orthogonal complement
  have hmem : ∀ {u : S}, u ∈ Kᗮ ↔ ∀ z, T z = 0 → ⟪u, z⟫ = 0 := fun {u} =>
    ⟨fun hu z hz => Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_ker.mpr hz) hu,
      fun h => (Submodule.mem_orthogonal' _ _).mpr fun z hz => h z (LinearMap.mem_ker.mp hz)⟩
  have hmaps : ∀ u ∈ Kᗮ, T u ∈ Kᗮ := fun u _ => hmem.mpr fun z hz => by
    rw [hT.isSymmetric u z, hz, inner_zero_right]
  have hbij : Function.Bijective (T.restrict hmaps) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun u hu => ?_, fun f => ?_⟩
    · have h0 : T u.1 = 0 := congrArg Subtype.val hu
      have := hb _ u.2
      rw [h0, zero_smul, sub_zero, norm_zero] at this
      exact Subtype.ext (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right this hc))
    · obtain ⟨u, hu, huz⟩ := hT.exists_apply_sub_eq (μ := 0) (f := f.1) fun z hz =>
        hmem.mp f.2 z (by simpa using hz)
      refine ⟨⟨u, hmem.mpr fun z hz => huz z (by simpa using hz)⟩, Subtype.ext ?_⟩
      simpa using hu
  set e := LinearEquiv.ofBijective _ hbij
  set R : S →ₗ[ℝ] S :=
    Kᗮ.subtype ∘ₗ e.symm.toLinearMap ∘ₗ Kᗮ.orthogonalProjectionOnto.toLinearMap with hR
  have hperp : ∀ u, R u ∈ Kᗮ := fun u => (e.symm (Kᗮ.orthogonalProjectionOnto u)).2
  have hval : ∀ u, T (R u) = (Kᗮ.orthogonalProjectionOnto u : S) := fun u =>
    congrArg Subtype.val (e.apply_symm_apply (Kᗮ.orthogonalProjectionOnto u))
  refine ⟨R, fun u => hmem.mp (hperp u), fun u hu => ?_, fun z hz => ?_, fun m => ?_⟩
  · exact (hval u).trans (Submodule.starProjection_eq_self_iff.mpr (hmem.mpr hu))
  · have : Kᗮ.orthogonalProjectionOnto z = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
        (Submodule.le_orthogonal_orthogonal K (LinearMap.mem_ker.mpr hz))
    simp [hR, this]
  -- the order rises by one
  have hproj : ∀ n, hT.IsScaleBounded n n (K.subtype ∘ₗ K.orthogonalProjectionOnto.toLinearMap) := by
    intro n
    refine ⟨|(-hT.shiftConst) ^ n| * (hT.exists_norm_pow_le (Nat.zero_le n)).choose, fun u => ?_⟩
    have hspec := (hT.exists_norm_pow_le (Nat.zero_le n)).choose_spec
    show ‖(hT.shiftEquiv ^ n) (K.orthogonalProjectionOnto u : S)‖ ≤ _
    rw [hT.shiftEquiv_pow_of_apply_eq_zero n
      (LinearMap.mem_ker.mp (K.orthogonalProjectionOnto u).2), norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((K.orthogonalProjectionOnto.le_of_opNorm_le
      K.orthogonalProjectionOnto_norm_le u).trans ((one_mul _).le.trans (hspec.2 u))) (abs_nonneg _)
  have hstep : ∀ n u, (hT.shiftEquiv ^ (n + 1)) (R u) = (hT.shiftEquiv ^ n) u -
      (hT.shiftEquiv ^ n) (K.orthogonalProjectionOnto u : S) -
      hT.shiftConst • (hT.shiftEquiv ^ n) (R u) := by
    intro n u
    rw [pow_succ, LinearEquiv.mul_apply, shiftEquiv_apply, map_sub, map_smul, hval,
      ← map_sub (hT.shiftEquiv ^ n) u]
    congr 2
    exact eq_sub_of_add_eq' (K.starProjection_add_starProjection_orthogonal u)
  induction m with
  | zero =>
    obtain ⟨D, hD⟩ := hproj 0
    refine ⟨1 + D + |hT.shiftConst| * (c⁻¹ * (1 + D)), fun u => ?_⟩
    have hD' : ‖(K.orthogonalProjectionOnto u : S)‖ ≤ D * ‖u‖ := by simpa using hD u
    have h1 : ‖R u‖ ≤ c⁻¹ * (1 + D) * ‖u‖ := by
      have h := hb _ (hperp u)
      rw [zero_smul, sub_zero, hval] at h
      rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
      refine h.trans ?_
      rw [show (Kᗮ.orthogonalProjectionOnto u : S) = u - (K.orthogonalProjectionOnto u : S) from
        eq_sub_of_add_eq' (K.starProjection_add_starProjection_orthogonal u)]
      linarith [norm_sub_le u (K.orthogonalProjectionOnto u : S)]
    rw [hstep, pow_zero]
    refine (norm_sub_le_of_le (norm_sub_le _ _) le_rfl).trans ?_
    simp only [LinearEquiv.coe_one, id, norm_smul, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg hT.shiftConst)]
  | succ m ih =>
    obtain ⟨D, hD⟩ := hproj (m + 1)
    obtain ⟨C, hC⟩ := ih
    obtain ⟨B, hB0, hB⟩ := hT.exists_norm_pow_le m.le_succ
    refine ⟨1 + D + |hT.shiftConst| * (max C 0 * B), fun u => ?_⟩
    have h1 : ‖(hT.shiftEquiv ^ (m + 1)) (R u)‖ ≤
        max C 0 * B * ‖(hT.shiftEquiv ^ (m + 1)) u‖ :=
      (hC u).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left (hB u) (le_max_right C 0)).trans_eq (mul_assoc _ _ _).symm))
    have h2 : ‖(hT.shiftEquiv ^ (m + 1)) (K.orthogonalProjectionOnto u : S)‖ ≤
        D * ‖(hT.shiftEquiv ^ (m + 1)) u‖ := hD u
    rw [hstep]
    refine (norm_sub_le_of_le (norm_sub_le _ _) le_rfl).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg hT.shiftConst)]

end SpectralFlow.SolvableOperator
