/-
Smooth embeddings of a closed interval in a vector space.
-/
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Smooth embeddings of a closed interval

A curve in a vector space is a smooth embedding of a closed interval exactly if it is smooth and
injective there and its one-sided derivatives are not zero.

## Main results

* `Manifold.isSmoothEmbedding_Icc_iff`: the criterion.
-/

open Set
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {a b : ℝ}
  [Fact (a < b)] {c : ℝ → E}

omit [FiniteDimensional ℝ E] in
/-- The differential of a curve on a closed interval is its derivative, one-sided at the ends. -/
theorem mfderiv_Icc_one (s : Icc a b) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, E) (fun s : Icc a b => c s) s 1 = derivWithin c (Icc a b) s := by
  rw [← mfderivWithin_comp_projIcc_one, ← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin]
  have h : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) ((fun s : Icc a b => c s) ∘ projIcc a b (Fact.out : a < b).le)
      (Icc a b) s = mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) c (Icc a b) s :=
    mfderivWithin_congr_of_mem (fun z hz => by rw [Function.comp_apply, projIcc_of_mem _ hz]) s.2
  exact DFunLike.congr_fun h (1 : ℝ)

/-- **Smooth embeddings of a closed interval** in a vector space are the curves that are smooth and
injective on the interval and whose derivative, one-sided at the ends, is nowhere zero. -/
theorem isSmoothEmbedding_Icc_iff :
    IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, E) ∞ (fun s : Icc a b => c s) ↔
      ContDiffOn ℝ ∞ c (Icc a b) ∧ InjOn c (Icc a b) ∧
        ∀ s ∈ Icc a b, derivWithin c (Icc a b) s ≠ 0 := by
  have hs : ContMDiff (𝓡∂ 1) 𝓘(ℝ, E) ∞ (fun s : Icc a b => c s) ↔ ContDiffOn ℝ ∞ c (Icc a b) := by
    rw [← contMDiffOn_comp_projIcc_iff, contMDiffOn_iff_contDiffOn]
    exact contDiffOn_congr fun z hz => by rw [Function.comp_apply, projIcc_of_mem _ hz]
  have h0 (s : Icc a b) : (1 : TangentSpace (𝓡∂ 1) s) ≠ 0 := fun h => one_ne_zero (α := ℝ)
    ((mfderiv_subtypeVal_Icc_one s).symm.trans ((congrArg _ h).trans (map_zero _)))
  constructor
  · rintro ⟨⟨F, _, _, h⟩, h'⟩
    refine ⟨hs.1 (IsImmersionOfComplement.contMDiff h), injOn_iff_injective.2 h'.injective,
      fun s hs h1 => h0 ⟨s, hs⟩ ((h ⟨s, hs⟩).mfderiv_injective (by simp)
        (((mfderiv_Icc_one ⟨s, hs⟩).trans h1).trans (map_zero _).symm))⟩
  · rintro ⟨h1, h2, h3⟩
    refine HalfSpace.isSmoothEmbedding_of_injective_mfderiv ?_ (hs.2 h1) (injOn_iff_injective.1 h2)
      fun s => (injective_iff_map_eq_zero _).2 fun v hv => ?_
    · have : Nontrivial E := ⟨_, 0, h3 a (left_mem_Icc.2 (Fact.out : a < b).le)⟩
      exact Module.finrank_pos
    · obtain ⟨r, hr⟩ : ∃ r : ℝ, r • (1 : TangentSpace (𝓡∂ 1) s) = v :=
        exists_smul_eq_of_finrank_eq_one (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))
          (h0 s) v
      have h4 := (map_smul (mfderiv (𝓡∂ 1) 𝓘(ℝ, E) (fun s : Icc a b => c s) s) r 1).symm.trans
        ((congrArg _ hr).trans hv)
      have h5 : r = 0 := (smul_eq_zero.1 h4).resolve_right fun h =>
        h3 s s.2 ((mfderiv_Icc_one s).symm.trans h)
      rw [← hr, h5]
      exact zero_smul ℝ _

end Manifold
