/-
Minus the identity keeps the pairing of residual fields, but not their classes.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.SubbundleComplement

/-!
# Minus the identity of residual fields

Minus the identity makes a space of residual fields a BV subbundle of itself, with complement zero,
and commutes with the differentials.  It keeps the classes of closed fields only if these vanish.
So an embedding of residual fields has to be asked to keep the classes.

## Main results

* `QuantisationTheory.BVBFV.isResidualReduction_neg_iff`
-/

open scoped Manifold ContDiff
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W : ResidualSpace P} {ι : Type} [Fintype ι]

open Classical in
/-- **Minus the identity is no embedding of residual fields.**  It makes `W` a BV subbundle of
itself, as the odd symplectic product of the image and zero, and commutes with the differentials;
but it exhibits `W` inside itself only if there are no nonzero classes. -/
theorem isResidualReduction_neg_iff :
    IsBVSubbundle (residualForm W ι) (residualForm W ι) (fun _ => -LinearMap.id) ∧
    IsSymplecticProduct (residualForm W ι)
      (fun g => LinearMap.range (-LinearMap.id : residualPart W ι g →ₗ[ℝ] residualPart W ι g))
      (fun _ => ⊥) ∧
    (∀ g x, fieldDifferential W ι g (-x) = -fieldDifferential W ι g x) ∧
    (IsResidualReduction W W (fun _ t r => if t = r then -1 else 0) ↔
      ∀ q (x : P.cohomologyA q), x = 0) := by
  refine ⟨isBVSubbundle_of_apply_eq isOddSymplectic_residualForm (π := fun _ => -LinearMap.id)
    (fun _ _ _ _ => by simp) fun _ _ _ _ => by simp, ⟨fun g => ?_, fun g h u _ c hc => ?_⟩,
    fun _ _ => map_neg _ _, fun hM q x => ?_, fun h => ?_⟩
  · beta_reduce
    rw [LinearMap.range_neg, LinearMap.range_id]
    exact isCompl_top_bot
  · rw [(Submodule.mem_bot ℝ).1 hc, map_zero]
  · obtain ⟨α, rfl⟩ := classA_surjective P _ x
    obtain ⟨a, ha, -, β, hβ, hval⟩ := W.exists_cycle q α
    have h := hM.2.2.2.2.1 q a β (-β) ha fun x w => ⟨hval x w, ?_⟩
    · rw [map_neg, neg_eq_iff_add_eq_zero, ← two_smul ℝ] at h
      exact hβ ▸ (smul_eq_zero.1 h).resolve_left two_ne_zero
    · have hneg : (-β).1.1 x w = -β.1.1 x w := rfl
      rw [hneg, hval x w, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ => by simp
  · have h1 (q : ℕ) (α β : P.closedA q) : P.classA q α = P.classA q β := (h q _).trans (h q _).symm
    have hdeg (t r : W.Res) (hr : W.deg r ≠ W.deg t) : (if t = r then (-1 : ℝ) else 0) = 0 :=
      if_neg fun e => hr (congrArg W.deg e.symm)
    have hpair (t t' : W.Res) : ∑ r, (if t = r then (-1 : ℝ) else 0) * (if t' = r then -1 else 0) =
        if t = t' then 1 else 0 := by
      rw [Finset.sum_eq_single t (fun r _ hr => by rw [if_neg hr.symm, zero_mul]) (by simp),
        if_pos rfl]
      by_cases h : t = t'
      · simp [h]
      · simp [h, Ne.symm h]
    have hA (t s : W.Res) : ∑ r, (if t = r then (-1 : ℝ) else 0) * W.differential r s =
        ∑ u, W.differential t u * (if u = s then -1 else 0) := by simp
    refine ⟨fun _ => hdeg, hpair, hA, fun u s => by simp, fun q _ _ _ _ _ => h1 q _ _,
      fun q a β' β _ hβ => ?_⟩
    exact classB_eq_of_classA_eq (W := W) (W' := W) (fun _ t r => if t = r then -1 else 0) hdeg
      hpair hA (fun q _ _ _ _ _ => h1 q _ _) q a β' β hβ

end QuantisationTheory.BVBFV
