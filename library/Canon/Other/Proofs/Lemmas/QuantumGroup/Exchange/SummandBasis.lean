import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Summands
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.StdBasis

/-!
# Bases adapted to summands and weights

A weight representation that is a sum of summands has a basis of weight vectors of the summands.
Its index depends on the dimensions of the weight spaces of the summands only, so two such
representations with equal dimensions have bases indexed and labelled alike.

## Main results

* `Canon.WeightRepresentation.Summands.exists_adapted_basis`
-/

noncomputable section

open Module

namespace Canon.WeightRepresentation.Summands

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}
  {Z : WeightRepresentation D.weightLattice q} {R : Type} [Fintype R] (S : Summands Z R)
  (horth : ∀ r s, r ≠ s → ∀ x, (S.proj r).toLinearMap ((S.incl s).toLinearMap x) = 0)
  (hsum : ∀ z, ∑ r, (S.incl r).toLinearMap ((S.proj r).toLinearMap z) = z)
  {d : R → (I → ℤ) → ℕ} (hd : ∀ r μ, finrank k ((S.rep r).weightSpace μ) = d r μ)
  {s : R → Finset (I → ℤ)} (hs : ∀ r, ∀ μ ∉ s r, d r μ = 0)

include horth hsum hd hs

/-- A basis of weight vectors of the summands, indexed by the dimensions. -/
theorem exists_adapted_basis :
    ∃ b : Basis (Σ r, Σ μ : s r, Fin (d r μ)) k Z.space, ∀ a : R × (I → ℤ),
      ((S.rep a.1).weightSpace a.2).map (S.incl a.1).toLinearMap =
        Submodule.span k (b '' ((fun x => (x.1, x.2.1.1)) ⁻¹' {a})) := by
  classical
  have hbot : ∀ r, ∀ μ ∉ s r, (S.rep r).weightSpace μ = ⊥ := fun r μ hμ =>
    Submodule.finrank_eq_zero.1 ((hd r μ).trans (hs r μ hμ))
  have hint : ∀ r, DirectSum.IsInternal fun μ : s r => (S.rep r).weightSpace μ := fun r => by
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨(S.rep r).weightSpace_indep.comp Subtype.val_injective, eq_top_iff.2 ?_⟩
    rw [← (S.rep r).iSup_weightSpace]
    refine iSup_le fun μ => ?_
    by_cases hμ : μ ∈ s r
    · exact le_iSup (fun μ : s r => (S.rep r).weightSpace μ) ⟨μ, hμ⟩
    · rw [hbot r μ hμ]
      exact bot_le
  let w : ∀ r (μ : s r), Basis (Fin (d r μ)) k ((S.rep r).weightSpace μ) :=
    fun r μ => Module.finBasisOfFinrankEq k _ (hd r μ)
  let c : ∀ r, Basis (Σ μ : s r, Fin (d r μ)) k (S.rep r).space :=
    fun r => (hint r).collectedBasis (w r)
  let e : Z.space ≃ₗ[k] ∀ r, (S.rep r).space :=
    { LinearMap.pi fun r => (S.proj r).toLinearMap with
      invFun := fun x => ∑ r, (S.incl r).toLinearMap (x r)
      left_inv := fun z => hsum z
      right_inv := fun x => funext fun r => by
        change (S.proj r).toLinearMap (∑ t, (S.incl t).toLinearMap (x t)) = x r
        rw [map_sum, Finset.sum_eq_single r (fun t _ ht => horth r t ht.symm _)
          (fun h => absurd (Finset.mem_univ r) h), S.proj_incl] }
  let b := (Pi.basis c).map e.symm
  have hb : ∀ r μ i, b ⟨r, μ, i⟩ = (S.incl r).toLinearMap (w r μ i) := fun r μ i => by
    rw [Basis.map_apply, Pi.basis_apply]
    change ∑ t, (S.incl t).toLinearMap (Pi.single (M := fun j => (S.rep j).space) r
      (c r ⟨μ, i⟩) t) = _
    rw [Finset.sum_eq_single r (fun t _ ht => by simp [Pi.single_eq_of_ne ht])
      (fun h => absurd (Finset.mem_univ r) h), Pi.single_eq_same]
    exact congrArg _ (congrFun ((hint r).collectedBasis_coe (w r)) ⟨μ, i⟩)
  refine ⟨b, fun a => le_antisymm ?_ (Submodule.span_le.2 ?_)⟩
  · by_cases hμ : a.2 ∈ s a.1
    · rw [← (Submodule.range_subtype ((S.rep a.1).weightSpace a.2)), ← Submodule.map_top,
        ← (w a.1 ⟨a.2, hμ⟩).span_eq, Submodule.map_span, Submodule.map_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
      exact ⟨⟨a.1, ⟨a.2, hμ⟩, i⟩, rfl, hb _ _ _⟩
    · rw [hbot _ _ hμ, Submodule.map_bot]
      exact bot_le
  · rintro _ ⟨⟨r, μ, i⟩, rfl, rfl⟩
    exact ⟨w r μ i, (w r μ i).2, (hb r μ i).symm⟩

end Canon.WeightRepresentation.Summands

end
