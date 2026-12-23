/-
Bounded cocycles vanish on cycles that a self-map doubles.
-/
import Canon.Lemmas.SingularHomology.Bounded.Cochain
import Mathlib.Tactic.Positivity

/-!
# Bounded cocycles and doubling self-maps

If a self-map of a space doubles every cycle up to a boundary, bounded cocycles take the value zero
on the cycles: the value on `2 ^ m` times a cycle is bounded independently of `m`.  The same holds
for cycles of a larger space carried by such a subspace and for cochains that are cocycles there.

## Main results

* `SingularSubdivision.linearCombination_eq_zero_of_doubling`: on the space itself.
* `SingularSubdivision.linearCombination_eq_zero_of_doubling_subset`: in a subspace.
-/

noncomputable section

open Finsupp Set

namespace SingularSubdivision

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- Bounded cocycles vanish on cycles if a self-map doubles the cycles up to boundaries. -/
theorem linearCombination_eq_zero_of_doubling (h : C(X, X))
    (hdouble : ∀ z : SChain X (n + 1), sbdry X n z = 0 →
      ∃ u, sbdry X (n + 1) u = push h (n + 1) z - (2 : ℤ) • z)
    {g : C(Splx (n + 1), X) → ℝ} (hg : ∃ B, ∀ τ, |g τ| ≤ B)
    (hcyc : ∀ σ, cobdry X (n + 1) g σ = 0) {z : SChain X (n + 1)} (hz : sbdry X n z = 0) :
    linearCombination ℤ g z = 0 := by
  obtain ⟨B, hB⟩ := hg
  set D : ℝ := ∑ τ ∈ z.support, |((z τ : ℤ) : ℝ)| * B with hD
  -- the iterates of the self-map
  have hiter : ∀ m : ℕ, ∃ f : C(X, X), sbdry X n (push f (n + 1) z) = 0 ∧
      linearCombination ℤ g (push f (n + 1) z) = 2 ^ m * linearCombination ℤ g z := by
    intro m
    induction m with
    | zero =>
      exact ⟨ContinuousMap.id X, by rw [push_id, hz], by rw [push_id, pow_zero, one_mul]⟩
    | succ m ih =>
      obtain ⟨f, hf, hval⟩ := ih
      have hcomp : push (h.comp f) (n + 1) z = push h (n + 1) (push f (n + 1) z) := by
        simp only [push, lmapDomain_apply]
        exact mapDomain_comp (v := z) (f := fun σ : C(Splx (n + 1), X) => f.comp σ)
          (g := fun σ : C(Splx (n + 1), X) => h.comp σ)
      obtain ⟨u, hu⟩ := hdouble _ hf
      have h0 : linearCombination ℤ g (sbdry X (n + 1) u) = 0 := by
        rw [← linearCombination_cobdry, linearCombination_apply]
        exact Finset.sum_eq_zero fun σ _ => by simp only [hcyc, smul_zero]
      rw [hu, map_sub, map_zsmul, sub_eq_zero] at h0
      refine ⟨h.comp f, by rw [hcomp, ← push_sbdry, hf, map_zero], ?_⟩
      rw [hcomp, h0, hval, pow_succ, zsmul_eq_mul]
      push_cast
      ring
  by_contra hne
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (D / |linearCombination ℤ g z|)
    (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨f, -, hval⟩ := hiter m
  rw [div_lt_iff₀ (abs_pos.2 hne)] at hm
  refine lt_irrefl D (hm.trans_le ?_)
  have hle : |linearCombination ℤ g (push f (n + 1) z)| ≤ D := by
    rw [push, lmapDomain_apply, linearCombination_mapDomain, linearCombination_apply,
      Finsupp.sum, hD]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
    rw [zsmul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  rwa [hval, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m)] at hle

/-- A cochain that is a bounded cocycle on the simplices in a subset with a doubling self-map
vanishes on the cycles carried by the subset. -/
theorem linearCombination_eq_zero_of_doubling_subset {A : Set X} (h : C(↥A, ↥A))
    (hdouble : ∀ z : SChain ↥A (n + 1), sbdry ↥A n z = 0 →
      ∃ u, sbdry ↥A (n + 1) u = push h (n + 1) z - (2 : ℤ) • z)
    {g : C(Splx (n + 1), X) → ℝ} (hg : ∃ B, ∀ τ, |g τ| ≤ B)
    (hcyc : ∀ σ : C(Splx (n + 1 + 1), X), range σ ⊆ A → cobdry X (n + 1) g σ = 0)
    {z : SChain X (n + 1)} (hzA : ∀ τ ∈ z.support, range τ ⊆ A) (hz : sbdry X n z = 0) :
    linearCombination ℤ g z = 0 := by
  let incl : C(↥A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hinj : ∀ m, Function.Injective fun τ : C(Splx m, ↥A) => incl.comp τ := fun m τ τ' he =>
    ContinuousMap.ext fun t => Subtype.ext (DFunLike.congr_fun he t)
  obtain ⟨z', hz'⟩ : ∃ z', push incl (n + 1) z' = z := by
    refine ⟨z.comapDomain _ (hinj (n + 1)).injOn, ?_⟩
    rw [push, lmapDomain_apply]
    refine mapDomain_comapDomain _ (hinj (n + 1)) z fun τ hτ => ?_
    exact ⟨⟨fun t => ⟨τ t, hzA τ hτ ⟨t, rfl⟩⟩, τ.continuous.subtype_mk _⟩, rfl⟩
  have hcycle : sbdry ↥A n z' = 0 := by
    have h0 : push incl n (sbdry ↥A n z') = 0 := by rw [push_sbdry, hz', hz]
    rw [push, lmapDomain_apply] at h0
    exact mapDomain_injective (hinj n) (by rw [h0, mapDomain_zero])
  have h0 := linearCombination_eq_zero_of_doubling h hdouble
    (g := fun τ => g (incl.comp τ)) ⟨hg.choose, fun τ => hg.choose_spec _⟩ (fun σ => ?_) hcycle
  · rw [← hz', push, lmapDomain_apply, linearCombination_mapDomain]
    exact h0
  · refine Eq.trans ?_ (hcyc (incl.comp σ) (by rintro _ ⟨t, rfl⟩; exact (σ t).2))
    exact Finset.sum_congr rfl fun i _ => by rw [ContinuousMap.comp_assoc]

end SingularSubdivision
