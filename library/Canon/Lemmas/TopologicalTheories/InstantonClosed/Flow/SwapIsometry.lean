/-
The exchange of square integrable functions between two manifolds.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.PieceTransport

/-!
# The exchange through an identified piece

For cut-off functions with `χ² + ψ² = 1` which correspond on the piece identified by `τ` the map
`(v, w) ↦ (ψ v + χ w ∘ τ, χ' v ∘ τ⁻¹ - ψ' w)` is an isometric involution of the square integrable
functions of the two manifolds.

## Main results

* `FarTopology.InstantonClosed.exists_swapIsometry`: the isometry.
-/

open Set Filter MeasureTheory Manifold Module ContinuousLinearMap
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [CompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {e : Fin 3 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace I y}
  {τ : OpenPartialHomeomorph M N} {χ ψ : M → ℝ} {χ' ψ' : N → ℝ}

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I N] [T2Space N]
  [CompactSpace N] in
/-- The support of the multiple of a constant operator. -/
theorem tsupport_smul_id_subset (c : M → ℝ) :
    tsupport (fun x => c x • ContinuousLinearMap.id ℝ F) ⊆ tsupport c :=
  tsupport_smul_subset_left c fun _ => ContinuousLinearMap.id ℝ F

omit [T2Space M] [T2Space N] in
/-- **The exchange is an isometric involution.** -/
theorem exists_swapIsometry (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn I E ∞ f univ) (hτ : IsFrameIdentification e f τ)
    (hp : IsExchangePair I τ χ ψ χ' ψ') :
    ∃ U : WithLp 2 (Lp F 2 (frameVolume e) × Lp F 2 (frameVolume f)) ≃ₗᵢ[ℝ]
        WithLp 2 (Lp F 2 (frameVolume e) × Lp F 2 (frameVolume f)),
      (∀ z, U (U z) = z) ∧
      (∀ z, (U z).ofLp.1 =ᵐ[frameVolume e] fun x =>
        ψ x • z.ofLp.1 x + χ x • z.ofLp.2 (τ x)) ∧
      ∀ z, (U z).ofLp.2 =ᵐ[frameVolume f] fun y =>
        χ' y • z.ofLp.1 (τ.symm y) - ψ' y • z.ofLp.2 y := by
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have := SeibergWitten.isFiniteMeasure_frameVolume hf
  have := SeibergWitten.secondCountableTopology_of_compact he
  have := SeibergWitten.secondCountableTopology_of_compact hf
  set P := fieldOp (V := F) (W := F) (frameVolume e)
    ⟨fun x => ψ x • ContinuousLinearMap.id ℝ F, hp.smooth_compl.continuous.smul continuous_const⟩
  set P' := fieldOp (V := F) (W := F) (frameVolume f)
    ⟨fun y => ψ' y • ContinuousLinearMap.id ℝ F, hp.smooth_compl'.continuous.smul continuous_const⟩
  have hP : ∀ v, P v =ᵐ[frameVolume e] fun x => ψ x • v x := fun v => by
    filter_upwards [coeFn_fieldOp (V := F) (W := F) (frameVolume e)
      ⟨fun x => ψ x • ContinuousLinearMap.id ℝ F,
        hp.smooth_compl.continuous.smul continuous_const⟩ v] with x hx
    rw [hx]
    rfl
  have hP' : ∀ w, P' w =ᵐ[frameVolume f] fun y => ψ' y • w y := fun w => by
    filter_upwards [coeFn_fieldOp (V := F) (W := F) (frameVolume f)
      ⟨fun y => ψ' y • ContinuousLinearMap.id ℝ F,
        hp.smooth_compl'.continuous.smul continuous_const⟩ w] with y hy
    rw [hy]
    rfl
  obtain ⟨T, hT₀⟩ := exists_pieceOp hτ (C := fun x => χ x • ContinuousLinearMap.id ℝ F)
    (hp.smooth.continuous.smul continuous_const)
    ((tsupport_smul_id_subset χ).trans hp.tsupport_subset)
  obtain ⟨T', hT₀'⟩ := exists_pieceOp hτ.symm (C := fun y => χ' y • ContinuousLinearMap.id ℝ F)
    (hp.smooth'.continuous.smul continuous_const)
    ((tsupport_smul_id_subset χ').trans hp.tsupport_subset')
  have hT : ∀ w, T w =ᵐ[frameVolume e] fun x => χ x • w (τ x) := hT₀
  have hT' : ∀ v, T' v =ᵐ[frameVolume f] fun y => χ' y • v (τ.symm y) := hT₀'
  -- the adjoint
  have hadj : ∀ v w, ⟪T w, v⟫ = ⟪w, T' v⟫ := fun v w => by
    set g : N → ℝ := fun y => χ' y * ⟪w y, v (τ.symm y)⟫ with hg
    have hgae : (fun y => ⟪w y, T' v y⟫) =ᵐ[frameVolume f] g := by
      filter_upwards [hT' v] with y hy
      rw [hg, hy, real_inner_smul_right]
    have hgi : Integrable g (frameVolume f) := (L2.integrable_inner w (T' v)).congr hgae
    rw [L2.inner_def, L2.inner_def, integral_congr_ae hgae,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := τ.target) fun y hy => by
        rw [hg]
        simp [image_eq_zero_of_notMem_tsupport fun h => hy (hp.tsupport_subset' h)],
      ← (hτ.integral_indicator_comp hgi).2]
    refine integral_congr_ae ?_
    filter_upwards [hT w] with x hx
    rw [hx]
    by_cases hs : x ∈ τ.source
    · rw [indicator_of_mem hs, Function.comp_apply, hg]
      simp only [hp.apply_eq x hs, τ.left_inv hs, real_inner_smul_left]
    · rw [indicator_of_notMem hs, image_eq_zero_of_notMem_tsupport fun h =>
        hs (hp.tsupport_subset h), zero_smul, inner_zero_left]
  have hP_symm : ∀ v v', ⟪P v, v'⟫ = ⟪v, P v'⟫ := fun v v' => by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hP v, hP v'] with x h1 h2
    rw [h1, h2, real_inner_smul_left, real_inner_smul_right]
  have hP'_symm : ∀ w w', ⟪P' w, w'⟫ = ⟪w, P' w'⟫ := fun w w' => by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hP' w, hP' w'] with y h1 h2
    rw [h1, h2, real_inner_smul_left, real_inner_smul_right]
  -- the relations
  have h11 : ∀ v, P (P v) + T (T' v) = v := fun v => Lp.ext <| by
    filter_upwards [Lp.coeFn_add (P (P v)) (T (T' v)), hP (P v), hP v, hT (T' v),
      hτ.ae_eq_comp (hT' v)] with x a1 a2 a3 a4 a5
    rw [a1, Pi.add_apply, a2, a3, a4]
    by_cases hs : x ∈ τ.source
    · rw [a5 hs, hp.apply_eq x hs, τ.left_inv hs, smul_smul, smul_smul, ← add_smul,
        show ψ x * ψ x + χ x * χ x = 1 by linear_combination hp.sum_sq x, one_smul]
    · have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hs (hp.tsupport_subset h)
      have h1 : ψ x * ψ x = 1 := by linear_combination hp.sum_sq x - h0 * χ x
      rw [h0, zero_smul, add_zero, smul_smul, h1, one_smul]
  have h22 : ∀ w, P' (P' w) + T' (T w) = w := fun w => Lp.ext <| by
    filter_upwards [Lp.coeFn_add (P' (P' w)) (T' (T w)), hP' (P' w), hP' w, hT' (T w),
      hτ.symm.ae_eq_comp (hT w)] with y a1 a2 a3 a4 a5
    rw [a1, Pi.add_apply, a2, a3, a4]
    by_cases hs : y ∈ τ.target
    · have hc : χ (τ.symm y) = χ' y := by
        rw [← hp.apply_eq _ (τ.map_target hs), τ.right_inv hs]
      rw [a5 hs, hc, τ.right_inv hs, smul_smul, smul_smul, ← add_smul,
        show ψ' y * ψ' y + χ' y * χ' y = 1 by linear_combination hp.sum_sq' y, one_smul]
    · have h0 : χ' y = 0 := image_eq_zero_of_notMem_tsupport fun h => hs (hp.tsupport_subset' h)
      have h1 : ψ' y * ψ' y = 1 := by linear_combination hp.sum_sq' y - h0 * χ' y
      rw [h0, zero_smul, add_zero, smul_smul, h1, one_smul]
  have h12 : ∀ w, P (T w) = T (P' w) := fun w => Lp.ext <| by
    filter_upwards [hP (T w), hT w, hT (P' w), hτ.ae_eq_comp (hP' w)] with x a1 a2 a3 a4
    rw [a1, a2, a3]
    by_cases hs : x ∈ τ.source
    · rw [a4 hs, hp.apply_compl_eq x hs, smul_comm]
    · simp [image_eq_zero_of_notMem_tsupport fun h => hs (hp.tsupport_subset h)]
  have h21 : ∀ v, T' (P v) = P' (T' v) := fun v => Lp.ext <| by
    filter_upwards [hT' (P v), hP' (T' v), hT' v, hτ.symm.ae_eq_comp (hP v)] with y a1 a2 a3 a4
    rw [a1, a2, a3]
    by_cases hs : y ∈ τ.target
    · have hc : ψ (τ.symm y) = ψ' y := by
        rw [← hp.apply_compl_eq _ (τ.map_target hs), τ.right_inv hs]
      rw [a4 hs, hc, smul_comm]
    · simp [image_eq_zero_of_notMem_tsupport fun h => hs (hp.tsupport_subset' h)]
  -- the isometry
  set U₀ : WithLp 2 (Lp F 2 (frameVolume e) × Lp F 2 (frameVolume f)) →ₗ[ℝ]
      WithLp 2 (Lp F 2 (frameVolume e) × Lp F 2 (frameVolume f)) :=
    { toFun := fun z => WithLp.toLp 2 (P z.ofLp.1 + T z.ofLp.2, T' z.ofLp.1 - P' z.ofLp.2)
      map_add' := fun z z' => (WithLp.ofLp_injective 2) (by simp; constructor <;> abel)
      map_smul' := fun c z => (WithLp.ofLp_injective 2) (by simp [smul_add, smul_sub]) } with hU₀
  have hinv : ∀ z, U₀ (U₀ z) = z := fun z => (WithLp.ofLp_injective 2) <| by
    simp only [hU₀, LinearMap.coe_mk, AddHom.coe_mk]
    refine Prod.ext ?_ ?_ <;> simp only [map_add, map_sub]
    · rw [h12, show P (P z.ofLp.1) + T (P' z.ofLp.2) + (T (T' z.ofLp.1) - T (P' z.ofLp.2)) =
        P (P z.ofLp.1) + T (T' z.ofLp.1) by abel, h11]
    · rw [h21, show P' (T' z.ofLp.1) + T' (T z.ofLp.2) - (P' (T' z.ofLp.1) - P' (P' z.ofLp.2)) =
        P' (P' z.ofLp.2) + T' (T z.ofLp.2) by abel, h22]
  have hsymm : ∀ z z', ⟪U₀ z, z'⟫ = ⟪z, U₀ z'⟫ := fun z z' => by
    have e1 : ⟪T' z.ofLp.1, z'.ofLp.2⟫ = ⟪z.ofLp.1, T z'.ofLp.2⟫ := by
      rw [real_inner_comm, ← hadj, real_inner_comm]
    simp only [hU₀, LinearMap.coe_mk, AddHom.coe_mk, WithLp.prod_inner_apply, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right, hP_symm, hP'_symm, hadj, e1]
    abel
  have hnorm : ∀ z, ‖U₀ z‖ = ‖z‖ := fun z => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hsymm, hinv]
  refine ⟨⟨LinearEquiv.ofLinearMap U₀ U₀ (LinearMap.ext hinv) (LinearMap.ext hinv), hnorm⟩, hinv,
    fun z => ?_, fun z => ?_⟩
  · filter_upwards [Lp.coeFn_add (P z.ofLp.1) (T z.ofLp.2), hP z.ofLp.1, hT z.ofLp.2]
      with x a1 a2 a3
    show (P z.ofLp.1 + T z.ofLp.2 : Lp F 2 (frameVolume e)) x = _
    rw [a1, Pi.add_apply, a2, a3]
  · filter_upwards [Lp.coeFn_sub (T' z.ofLp.1) (P' z.ofLp.2), hP' z.ofLp.2, hT' z.ofLp.1]
      with y a1 a2 a3
    show (T' z.ofLp.1 - P' z.ofLp.2 : Lp F 2 (frameVolume f)) y = _
    rw [a1, Pi.sub_apply, a2, a3]

end FarTopology.InstantonClosed
