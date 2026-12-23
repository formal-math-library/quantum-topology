/-
The braid relation of two exchanges from a dimension: the linear algebra.
-/
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

/-!
# The exchanges of three parallels from a dimension

Let `V` be the homology of a cable with parallels `a`, `a'` of one direction and `b` of the other.
Write `s` for the exchange of `a` and `a'` and `C`, `P` for the birth and the death of the pair `a`,
`b`.  The map `(1 - s) C` embeds the homology of the cable without the pair in the part of `V` on
which `s` is `-1`.  If this part is no bigger, the exchange `1 - C P` of `a` and `b` satisfies the
braid relation with `s`.

## Main results

* `StatementNotions.finrank_le_finrank_of_exchange`: the embedding.
* `StatementNotions.exchange_braid_of_finrank`: the braid relation.
-/

open Module

namespace StatementNotions

variable {k V V₂ : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup V₂] [Module k V₂] {s : End k V} {C : V₂ →ₗ[k] V} {P : V →ₗ[k] V₂}
  (hs : ∀ v, s (s v) = v) (hPC : ∀ u, P (C u) = u + u) (hPsC : ∀ u, P (s (C u)) = u)

include hs hPC hPsC

omit [FiniteDimensional k V] in
/-- **The homology without the pair embeds** in the part on which the exchange is `-1`. -/
theorem exists_injective_of_exchange : ∃ f : V₂ →ₗ[k] End.eigenspace s (-1),
    (∀ u, (f u : V) = C u - s (C u)) ∧ ∀ u, P (f u) = u := by
  refine ⟨((1 - s) ∘ₗ C).codRestrict _ fun u => End.mem_eigenspace_iff.2 ?_, fun u => rfl,
    fun u => ?_⟩
  · simp [hs]
  · show P (C u - s (C u)) = u
    rw [map_sub, hPC, hPsC, add_sub_cancel_right]

/-- So it is no bigger. -/
theorem finrank_le_finrank_of_exchange : finrank k V₂ ≤ finrank k (End.eigenspace s (-1)) := by
  obtain ⟨f, -, hf⟩ := exists_injective_of_exchange hs hPC hPsC
  exact f.finrank_le_finrank_of_injective fun u v e => by rw [← hf u, e, hf]

/-- **The braid relation of the exchanges** holds if it is no smaller either. -/
theorem exchange_braid_of_finrank (h : finrank k (End.eigenspace s (-1)) ≤ finrank k V₂) :
    s * (1 - C ∘ₗ P) * s = (1 - C ∘ₗ P) * s * (1 - C ∘ₗ P) := by
  obtain ⟨f, hf, hfP⟩ := exists_injective_of_exchange hs hPC hPsC
  have hinj : Function.Injective f := fun u v e => by rw [← hfP u, e, hfP]
  have : FiniteDimensional k V₂ := Module.Finite.of_injective f hinj
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (f.finrank_le_finrank_of_injective hinj) h)).1 hinj
  have key : ∀ v, v - C (P v) - s (C (P (s v))) - s (v - C (P v) - s (C (P (s v)))) = 0 := by
    intro v
    set w := v - C (P v) - s (C (P (s v))) with hw
    obtain ⟨u, hu⟩ := hsur ⟨w - s w, End.mem_eigenspace_iff.2 (by simp [hs])⟩
    have hu' : (f u : V) = w - s w := congrArg Subtype.val hu
    have h0 : P (w - s w) = 0 := by
      simp only [hw, map_sub, hs, hPC, hPsC]
      abel
    rw [← hu', show u = 0 by rw [← hfP u, hu', h0], map_zero]
    rfl
  refine LinearMap.ext fun v => ?_
  have h := key v
  simp only [map_sub, hs] at h
  simp only [End.mul_apply, LinearMap.sub_apply, End.one_apply, map_sub, hs,
    LinearMap.comp_apply, hPsC]
  rw [← sub_eq_zero, ← h]
  abel

omit hs hPC hPsC [FiniteDimensional k V] in
/-- **An isomorphism that carries one map to another** keeps the dimensions of the eigenspaces. -/
theorem finrank_eigenspace_eq {V' : Type*} [AddCommGroup V'] [Module k V'] (e : V ≃ₗ[k] V')
    {g : End k V'} (h : ∀ v, e (s v) = g (e v)) (μ : k) :
    finrank k (End.eigenspace s μ) = finrank k (End.eigenspace g μ) := by
  have key : (End.eigenspace s μ).map e.toLinearMap = End.eigenspace g μ := by
    ext v
    obtain ⟨v, rfl⟩ := e.surjective v
    rw [End.mem_eigenspace_iff, ← h, ← map_smul, e.injective.eq_iff, ← End.mem_eigenspace_iff]
    exact e.injective.mem_set_image
  rw [← key]
  exact (e.submoduleMap _).finrank_eq

end StatementNotions
