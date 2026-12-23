/-
A gauge fixed window as a constrained system.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.BlockEquation
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.ConstrainedSystem
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.Scaled

/-!
# The constrained system of a gauge fixed window

In a gauge fixed window the blocks of the fields less the pole have the bounds of the scaling and
solve a constrained system: the pole is symmetric and bounded below by one, the symbols along the
boundary anticommute with it and are skew, and the constraint says that its values have no entry
in the row of the gauge condition.

## Main results

* `KapustinWitten.StatementNotions.IsFixedWindow.isConstrainedSystem`: the system.
-/

open Set Filter Topology NahmPole
open scoped ContDiff Matrix RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.StatementNotions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Submonoid 𝔸} {t : Fin 3 → 𝔸} {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
  {cl : Fin 3 → V →ₗ[ℝ] V} {ε : ℝ} {Ω : Set Coord} {e : Coord → Matrix (Fin 4) (Fin 4) ℝ}
  {A Φ : Coord → Fin 4 → 𝔸}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ 𝔸] in
/-- A one-form moved to the coframe is bounded by the coefficients and the one-form. -/
theorem exists_norm_pullOne_inv_le (h : IsPoleWindow G t ε Ω e A Φ) {K : Set Coord}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, ∀ (p : Fin 4 → 𝔸) (B : ℝ),
      0 ≤ B → (∀ μ, ‖p μ‖ ≤ B) → ‖pullOne ((e z)⁻¹)ᵀ p‖ ≤ M * B := by
  have hei : ∀ a μ, ∃ M, ∀ z ∈ K, ‖((e z)⁻¹)ᵀ a μ‖ ≤ M := fun a μ =>
    hK.exists_bound_of_continuousOn ((contDiffOn_inv_apply h.coframe
      (fun z hz => (h.det_pos z hz).ne') μ a).continuousOn.mono hKΩ)
  choose M hM using hei
  have hM0 : 0 ≤ ∑ a, ∑ μ, |M a μ| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun μ _ => abs_nonneg _
  refine ⟨∑ a, ∑ μ, |M a μ|, hM0, fun z hz p B hB hp =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg hM0 hB)).2 fun a => ?_⟩
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => (norm_smul_le _ _).trans
    (mul_le_mul ((hM a μ z hz).trans (le_abs_self _)) (hp μ) (norm_nonneg _)
      (abs_nonneg _)))).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun a => ∑ μ, |M a μ|)
    (fun c _ => Finset.sum_nonneg fun d _ => abs_nonneg _) (Finset.mem_univ a)) hB

omit [FiniteDimensional ℝ V] in
/-- The blocks of the fields less the pole are bounded like the fields. -/
theorem IsPoleWindow.exists_norm_windowBlocks_le (h : IsPoleWindow G t ε Ω e A Φ)
    (proj : 𝔸 →ₗ[ℝ] V) {K : Set Coord} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, ∀ z ∈ K ∩ upperPart,
      ‖windowBlocks t e proj A Φ z‖ ≤ C * z 3 ^ (min ε 1 - 1) := by
  obtain ⟨C, hC⟩ := h.bound K hK hKΩ
  obtain ⟨M, hM0, hM⟩ := exists_norm_pullOne_inv_le h hK hKΩ
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_apply (3 : Fin 4)).continuousOn
  set L := LinearMap.toContinuousLinearMap (reblock proj)
  refine ⟨‖L‖ * (M * (|C| * |B| ^ (ε - min ε 1))), fun z hz => ?_⟩
  have hy : 0 < z 3 := hz.2
  set b := |C| * |B| ^ (ε - min ε 1) * z 3 ^ (min ε 1 - 1)
  have hb : ∀ μ, ‖A z μ‖ ≤ b ∧ ‖Φ z μ - poleForm t e z μ‖ ≤ b := fun μ => by
    have hp : C * z 3 ^ (ε - 1) ≤ b := by
      show C * z 3 ^ (ε - 1) ≤ |C| * |B| ^ (ε - min ε 1) * z 3 ^ (min ε 1 - 1)
      rw [mul_assoc, show z 3 ^ (ε - 1) = z 3 ^ (ε - min ε 1) * z 3 ^ (min ε 1 - 1) by
        rw [← Real.rpow_add hy]; ring_nf]
      exact mul_le_mul (le_abs_self C) (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hy.le (((le_abs_self _).trans (hB z hz.1)).trans (le_abs_self _))
          (sub_nonneg.2 (min_le_left _ _))) (Real.rpow_nonneg hy.le _))
        (by positivity) (abs_nonneg _)
    exact ⟨(hC z hz μ).1.trans hp, (hC z hz μ).2.trans hp⟩
  have hb0 : 0 ≤ b := by positivity
  have h2 : ‖(pullOne ((e z)⁻¹)ᵀ (A z),
      pullOne ((e z)⁻¹)ᵀ fun μ => Φ z μ - poleForm t e z μ)‖ ≤ M * b :=
    max_le (hM z hz.1 _ b hb0 fun μ => (hb μ).1) (hM z hz.1 _ b hb0 fun μ => (hb μ).2)
  calc ‖windowBlocks t e proj A Φ z‖ ≤ ‖L‖ * (M * b) :=
        (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    _ = _ := by simp only [b]; ring

omit [FiniteDimensional ℝ V] in
/-- The blocks of the fields less the pole in a gauge fixed window have the bounds of the
scaling. -/
theorem IsFixedWindow.isScaled_windowBlocks (h : IsFixedWindow G t ε Ω e A Φ)
    (proj : 𝔸 →ₗ[ℝ] V) : IsScaled (-1) Ω (windowBlocks t e proj A Φ) := by
  have hw := h.window
  have hΩ := hw.isOpen
  have hei := fun a μ => contDiffOn_inv_apply hw.coframe (fun z hz => (hw.det_pos z hz).ne') μ a
  have hpi : ∀ {f : Coord → Fin 4 → 𝔸}, (∀ μ, IsScaled (-1) Ω fun z => f z μ) →
      IsScaled (-1) Ω f := fun {f} hf =>
    (IsScaled.sum hΩ Finset.univ fun μ _ =>
      (hf μ).clm hΩ (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => 𝔸) μ)).congr hΩ
      fun z _ => (Finset.univ_sum_single (f z)).symm
  have hpull : ∀ {f : Coord → Fin 4 → 𝔸}, (∀ μ, IsScaled (-1) Ω fun z => f z μ) →
      IsScaled (-1) Ω fun z => pullOne ((e z)⁻¹)ᵀ (f z) := fun hf =>
    hpi fun a => IsScaled.sum hΩ Finset.univ fun μ _ => (hf μ).smul hΩ (hei a μ)
  have hpole : ∀ μ, IsScaled (-1) Ω fun z => Φ z μ - poleForm t e z μ := fun μ => by
    refine ((h.scaled_higgs μ).add hΩ (IsScaled.sum hΩ Finset.univ fun (a : Fin 3) _ =>
      ((isScaled_inv_height Ω).smul hΩ (hw.coframe a.castSucc μ)).clm hΩ
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (-t a)))).congr hΩ fun z _ => ?_
    simp [poleForm, Finset.smul_sum, sub_eq_add_neg, smul_smul, mul_comm]
  have hpair := ((hpull h.scaled_connection).clm hΩ
    (ContinuousLinearMap.inl ℝ (Fin 4 → 𝔸) (Fin 4 → 𝔸))).add hΩ
    ((hpull hpole).clm hΩ (ContinuousLinearMap.inr ℝ (Fin 4 → 𝔸) (Fin 4 → 𝔸)))
  exact (hpair.clm hΩ (LinearMap.toContinuousLinearMap (reblock proj))).congr hΩ fun z _ => by
    simp [windowBlocks, fieldInv, formChange_id]

/-- **The constrained system of a gauge fixed window.** -/
theorem IsFixedWindow.isConstrainedSystem (h : IsFixedWindow G t ε Ω e A Φ)
    (hm : IsPoleModel G t inc proj cl) :
    IsConstrainedSystem Ω (min ε 1) (poleMap cl) gaugeFree
      (fun j z => frameSymbol e j.castSucc z) (windowLinear Ω e inc proj) (quadraticMap inc proj)
      (fun z => windowLinear Ω e inc proj z (poleBlock proj t))
      (windowBlocks t e proj A Φ) where
  isOpen := h.window.isOpen
  exponent := lt_min h.window.exponent one_pos
  exponent_le := min_le_right _ _
  pole_symm := poleMap_symm hm.skew
  pole_le := norm_le_poleMap hm.skew hm.isTriple hm.casimir_le
  proj_symm := inner_gaugeFree
  symbol j := h.window.contDiffOn_frameSymbol j.castSucc
  symbol_symm j z hz p q := by
    have hξ : (e z)⁻¹ j.castSucc 3 = 0 := (h.window.inverse_coframe hz).2 j
    show ⟪poleMap cl (symbolMap ((e z)⁻¹ j.castSucc) p), q⟫ =
      ⟪p, poleMap cl (symbolMap ((e z)⁻¹ j.castSucc) q)⟫
    rw [poleMap_symm hm.skew, symbolMap_skew hξ, poleMap_symbolMap cl hξ, inner_neg_right]
  linear := h.window.contDiffOn_windowLinear
  source := h.window.contDiffOn_windowLinear.clm_apply contDiffOn_const
  scaled := h.isScaled_windowBlocks proj
  bound := fun K hK hKΩ => h.window.exists_norm_windowBlocks_le proj hK hKΩ
  equation := fun z hz => h.window.blockEquation hm hz
  constraint := fun z hz => h.gaugeFree_poleMap hm hz

end KapustinWitten.StatementNotions

end
