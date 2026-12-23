/-
A Hilbert basis of smooth eigenvectors of a solvable operator.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Solve
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Eigenbases of solvable operators

The spectral subspaces of the windows of a regular operator exhaust the completion: off the window
of radius `N` the operator is bounded below by `N`.  So the eigenvectors in the space of smooth
sections form a Hilbert basis of the completion, with finitely many eigenvalues in bounded sets.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_eigenBasis`: the basis.
-/

open Module Set Filter Topology UniformSpace
open SpectralFlow
open scoped RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

/-- **An eigenbasis.** -/
theorem exists_eigenBasis (hT : RegularOperator T) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (Completion S)) (e : ι → S) (lam : ι → ℝ),
      (∀ k, (e k : Completion S) = b k) ∧ (∀ k, T (e k) = lam k • e k) ∧
        ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k| := by
  have hfin : ∀ μ, FiniteDimensional ℝ (End.eigenspace T μ) := fun μ => by
    have := hT.finiteDimensional_ker_sub μ
    exact Submodule.finiteDimensional_of_le (S₂ := LinearMap.ker (T - μ • LinearMap.id))
      fun v hv => mem_ker_sub_smul_iff.2 (End.mem_eigenspace_iff.1 hv)
  set ι := Σ μ : ℝ, Fin (finrank ℝ (End.eigenspace T μ))
  set e : ι → S := fun k => ((stdOrthonormalBasis ℝ (End.eigenspace T k.1)) k.2 :
    End.eigenspace T k.1) with he
  have hon : Orthonormal ℝ e :=
    hT.isSymmetric.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      fun μ => (stdOrthonormalBasis ℝ (End.eigenspace T μ)).orthonormal
  have heig : ∀ k, T (e k) = k.1 • e k := fun k =>
    End.mem_eigenspace_iff.1 ((stdOrthonormalBasis ℝ (End.eigenspace T k.1)) k.2).2
  have hwin : ∀ N, spectralSubspace (T.toPMap ⊤) (Icc (0 - N) (0 + N)) ≤
      Submodule.span ℝ (range e) := fun N => iSup₂_le fun μ _ v hv => by
    have hv' : v ∈ End.eigenspace T μ :=
      End.mem_eigenspace_iff.2 (mem_eigenspace_toPMap_iff.1 hv)
    rw [show v = ((⟨v, hv'⟩ : End.eigenspace T μ) : S) from rfl,
      ← (stdOrthonormalBasis ℝ (End.eigenspace T μ)).sum_repr ⟨v, hv'⟩, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Submodule.coe_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨μ, j⟩, rfl⟩)
  set ψ : ι → Completion S := fun k => (e k : Completion S) with hψ
  have honψ : Orthonormal ℝ ψ :=
    hon.comp_linearIsometry (Completion.toComplₗᵢ (𝕜 := ℝ) (E := S))
  have hbot : (Submodule.span ℝ (range ψ))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    refine Completion.denseRange_coe.eq_zero_of_inner_left ℝ fun v => ?_
    have hbound : ∀ N, 0 < N → |⟪x, (v : Completion S)⟫| ≤ ‖x‖ * ‖T v‖ / N := fun N hN => by
      obtain ⟨m, hm, -, hb⟩ := hT.exists_lt_norm_sub_of_orthogonal 0 N
      set W := spectralSubspace (T.toPMap ⊤) (Icc (0 - N) (0 + N))
      have : FiniteDimensional ℝ W := hT.finiteDimensional_spectralSubspace _ _
      obtain ⟨w, hw, q, hq, rfl⟩ := W.exists_add_mem_mem_orthogonal v
      have hTw : T w ∈ W := apply_mem_spectralSubspace hw
      have hTq : ⟪T w, T q⟫ = 0 := by
        rw [← hT.isSymmetric]
        exact Submodule.inner_right_of_mem_orthogonal (apply_mem_spectralSubspace hTw) hq
      have hle : ‖T q‖ ≤ ‖T (w + q)‖ := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
        rw [map_add, norm_add_sq_real, hTq]
        nlinarith [sq_nonneg ‖T w‖]
      have hqb := hb q hq
      rw [zero_smul, sub_zero] at hqb
      have hperp : ⟪x, (w : Completion S)⟫ = 0 := by
        have : (w : Completion S) ∈ Submodule.span ℝ (range ψ) := by
          have h := Submodule.apply_mem_span_image_of_mem_span
            (Completion.toComplₗᵢ (𝕜 := ℝ) (E := S)).toLinearMap (hwin N hw)
          rwa [← range_comp] at h
        exact Submodule.inner_left_of_mem_orthogonal this hx
      rw [Completion.coe_add, inner_add_right, hperp, zero_add]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [mul_div_assoc, Completion.norm_coe]
      refine mul_le_mul_of_nonneg_left ((le_div_iff₀ hN).2 ?_) (norm_nonneg x)
      nlinarith [norm_nonneg q]
    refine abs_nonpos_iff.1 (ge_of_tendsto (x := atTop) ?_
      (eventually_gt_atTop (0 : ℝ) |>.mono fun N hN => hbound N hN))
    exact tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨ι, HilbertBasis.mkOfOrthogonalEqBot honψ hbot, e, fun k => k.1, fun k => ?_, heig,
    fun N => ?_⟩
  · rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  set W := spectralSubspace (T.toPMap ⊤) (Icc (-N) N)
  have : FiniteDimensional ℝ W := hT.finiteDimensional_spectralSubspace _ _
  let eW : {k : ι // k.1 ∈ Icc (-N) N} → W := fun k =>
    ⟨e k.1, eigenspace_le_spectralSubspace _ k.2 (mem_eigenspace_toPMap_iff.2 (heig k.1))⟩
  have hli : LinearIndependent ℝ eW := LinearIndependent.of_comp W.subtype
    (hon.linearIndependent.comp _ Subtype.val_injective)
  have hfinset : {k : ι | k.1 ∈ Icc (-N) N}.Finite := Set.finite_coe_iff.1 hli.finite
  refine ⟨hfinset.toFinset, fun k hk => ?_⟩
  rw [Set.Finite.mem_toFinset, mem_ofPred_eq, mem_Icc, not_and_or, not_le, not_le] at hk
  rcases hk with h | h
  · exact le_abs.2 (.inr (by linarith))
  · exact le_abs.2 (.inl h.le)

end FarTopology.InstantonClosed.Cylinder
