import Canon.Subfactor.Extremal
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Irreducible subfactors and irreducible bimodules

## Main results

* `Subfactor.isIrreducible_iff_forall_isClosed`: a subfactor `N` of `M` is irreducible if and only
  if `L²(M)` is irreducible as a bimodule over `N` and `M`.
-/

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- A self-adjoint operator is a scalar if the kernels of its continuous functions are trivial. -/
private theorem exists_eq_smul_one_of_isSelfAdjoint {a : H →L[ℂ] H} (ha : IsSelfAdjoint a)
    (h : ∀ f : ℝ → ℝ, (cfc f a).ker = ⊥ ∨ (cfc f a).ker = ⊤) : ∃ c : ℂ, a = c • 1 := by
  by_cases hs : (spectrum ℝ a).Subsingleton
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, spectrum ℝ a ⊆ {c} := by
      obtain hs | ⟨c, hs⟩ := hs.eq_empty_or_singleton
      exacts [⟨0, by simp [hs]⟩, ⟨c, hs.subset⟩]
    refine ⟨c, (CFC.eq_algebraMap_of_spectrum_subset_singleton a c hc).trans ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  obtain ⟨s, hs, t, ht, hst⟩ := (Set.not_subsingleton_iff.1 hs).exists_lt
  have hne {f : ℝ → ℝ} (hf : Continuous f) {r : ℝ} (hr : r ∈ spectrum ℝ a) (h0 : f r ≠ 0) :
      cfc f a ≠ 0 := fun h => by
    have := h ▸ cfc_map_spectrum f a ha hf.continuousOn ▸ Set.mem_image_of_mem f hr
    rw [spectrum.mem_iff, sub_zero] at this
    exact this ((IsUnit.mk0 _ h0).map (algebraMap ℝ (H →L[ℂ] H)))
  let f (u : ℝ) := max ((s + t) / 2 - u) 0
  let g (u : ℝ) := max (u - (s + t) / 2) 0
  have hf : Continuous f := by fun_prop
  have hg : Continuous g := by fun_prop
  have hgf : cfc g a * cfc f a = 0 := by
    rw [← cfc_mul g f a hg.continuousOn hf.continuousOn, ← cfc_zero ℝ a]
    congr 1
    funext u
    rcases le_total u ((s + t) / 2) with hu | hu <;> simp [f, g, hu]
  rcases h g with h | h
  · refine absurd (ContinuousLinearMap.ext fun y => ?_) (hne hf hs (by simp [f]; linarith))
    exact LinearMap.ker_eq_bot'.1 h _ (DFunLike.congr_fun hgf y)
  · refine absurd (ContinuousLinearMap.ext fun y => ?_) (hne hg ht (by simp [g]; linarith))
    exact LinearMap.mem_ker.1 (h.ge Submodule.mem_top)

/-- **A subfactor `N` of `M` is irreducible** if and only if the Hilbert space is irreducible under
the left action of `N` and the operators that commute with `M`.  On the space `L²(M)` of a trace
these are the right action of `M`, so that `L²(M)` is irreducible as a bimodule over `N` and `M`. -/
theorem isIrreducible_iff_forall_isClosed : IsIrreducible N M ↔ N ≤ M ∧ ∀ K : Submodule ℂ H,
    IsClosed (K : Set H) → (∀ a ∈ N, ∀ x ∈ K, a x ∈ K) → (∀ a ∈ M.commutant, ∀ x ∈ K, a x ∈ K) →
      K = ⊥ ∨ K = ⊤ := by
  refine and_congr_right fun hNM => ⟨fun h K hK hN hM => ?_, fun h x hx hx' => ?_⟩
  · have := hK.completeSpace_coe
    have hP := isStarProjection_starProjection (U := K)
    obtain ⟨c, hc⟩ := h K.starProjection
      ((VonNeumannAlgebra.IsStarProjection.mem_iff hP M).2 fun y hy =>
        K.range_starProjection.symm ▸ hM y hy)
      ((VonNeumannAlgebra.IsStarProjection.mem_iff hP N.commutant).2 fun y hy =>
        K.range_starProjection.symm ▸ hN y (N.commutant_commutant ▸ hy))
    refine or_iff_not_imp_left.2 fun h0 => ?_
    obtain ⟨x, hx, hx0⟩ := K.ne_bot_iff.1 h0
    have h1 : c • x = x := by simpa [hc] using K.starProjection_eq_self_iff.2 hx
    obtain rfl : c = 1 := smul_left_injective ℂ hx0 (h1.trans (one_smul ℂ x).symm)
    exact K.eq_top_iff'.2 fun y => K.starProjection_eq_self_iff.1 (by rw [hc, one_smul]; rfl)
  · have hker {u b : H →L[ℂ] H} (h : Commute u b) : ∀ x ∈ u.ker, b x ∈ u.ker := fun x hx =>
      (DFunLike.congr_fun h.eq x).trans ((congrArg b (LinearMap.mem_ker.1 hx)).trans (map_zero b))
    have key (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) (h1 : a ∈ M) (h2 : a ∈ N.commutant) :
        ∃ c : ℂ, a = c • 1 := exists_eq_smul_one_of_isSelfAdjoint ha fun f =>
      h _ (cfc f a).isClosed_ker
        (fun b hb => hker (ha.commute_cfc (VonNeumannAlgebra.mem_commutant_iff.1 h2 b hb).symm f))
        fun b hb => hker (ha.commute_cfc (VonNeumannAlgebra.mem_commutant_iff.1 hb a h1) f)
    obtain ⟨c, hc⟩ := key (x + star x) (.add_star_self x) (add_mem hx (star_mem hx))
      (add_mem hx' (star_mem hx'))
    obtain ⟨d, hd⟩ := key (Complex.I • (x - star x)) (by simp [isSelfAdjoint_iff, ← smul_neg])
      (M.smul_mem (sub_mem hx (star_mem hx)) _)
      (N.commutant.smul_mem (sub_mem hx' (star_mem hx')) _)
    refine ⟨(c - Complex.I * d) / 2, ?_⟩
    calc x = (2⁻¹ : ℂ) • (x + star x - Complex.I • Complex.I • (x - star x)) := by
          rw [smul_smul Complex.I, Complex.I_mul_I]
          module
      _ = _ := by
          rw [hc, hd]
          module

end Subfactor
