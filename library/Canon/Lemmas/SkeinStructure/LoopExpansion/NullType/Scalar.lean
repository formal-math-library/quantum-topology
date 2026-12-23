/-
Alternating sums of values that carry a scalar.
-/
import Canon.Lemmas.ChordDiagram.OrderCount
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.Resolution.Bijective
import Canon.Lemmas.Kontsevich.Nu
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullMove.EulerDegree

/-!
# The scalar in front of alternating sums

A series is computed up to a scalar that may depend on the subset.  In degree zero the alternating
sums over nonempty subsets vanish, as the empty diagram has Euler degree zero.  So the scalar does
not depend on the subset, and cancels when it is not zero.

## Main results

* `SkeinStructure.NullType.eq_zero_of_smul_one_mem_eulerFiltration`.
* `SkeinStructure.NullType.alternating_mem_eulerFiltration_of_scalar`.
-/

noncomputable section

namespace SkeinStructure.NullType

open Jacobi Jacobi.TangleSpace LoopExpansion Finset

variable {k : Type*} [Field k] [Invertible (2 : k)]

/-- No multiple of the empty diagram but zero has positive Euler degree. -/
theorem eq_zero_of_smul_one_mem_eulerFiltration {c : k} {p : ℕ} (hp : 0 < p)
    (h : c • (1 : ClosedSpace k) ∈ eulerFiltration k (fun _ : Unit => SiteKind.circle) p) :
    c = 0 := by
  have h0 : degreeComponent k (fun _ : Unit => SiteKind.circle) 0 (c • (1 : ClosedSpace k)) = 0 :=
    LinearMap.mem_ker.mp (Submodule.span_le.mpr (by
      rintro _ ⟨D, hD, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, degreeComponent_of, if_neg]
      obtain ⟨m, hm⟩ := TangleDiagram.even_card_halfEdge D
      unfold TangleDiagram.degree
      omega) h)
  have h1 : (1 : ClosedSpace k) ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) 0 :=
    Submodule.subset_span ⟨TangleDiagram.empty Unit, rfl, ClosedSpace.one_def k⟩
  rw [map_smul, degreeComponent_of_mem _ _ h1] at h0
  refine (smul_eq_zero.mp h0).resolve_right fun h => ?_
  have := ofChordSpace_injective k
    ((ofChordSpace_one (k := k)).trans (h.trans (map_zero (ofChordSpace k)).symm))
  rw [ChordDiagram.Space.one_eq_of] at this
  exact ChordDiagram.Space.of_ne_zero k _ this

variable {ι : Type*}

/-- **The scalar cancels.**  If the alternating sums of `c J` times the empty diagram and of
`c J • b J` over the subsets `J` of every `U` have Euler degree at least `#U`, and `c ∅ ≠ 0`, then
so do those of `b J`. -/
theorem alternating_mem_eulerFiltration_of_scalar {c : Finset ι → k}
    {b : Finset ι → ClosedSpace k} (hc : c ∅ ≠ 0)
    (h0 : ∀ U : Finset ι, ∑ J ∈ U.powerset, (-1 : ℤ) ^ J.card • c J • (1 : ClosedSpace k) ∈
      eulerFiltration k (fun _ : Unit => SiteKind.circle) U.card)
    (hb : ∀ U : Finset ι, ∑ J ∈ U.powerset, (-1 : ℤ) ^ J.card • c J • b J ∈
      eulerFiltration k (fun _ : Unit => SiteKind.circle) U.card) (U : Finset ι) :
    ∑ J ∈ U.powerset, (-1 : ℤ) ^ J.card • b J ∈
      eulerFiltration k (fun _ : Unit => SiteKind.circle) U.card := by
  classical
  have hconst : ∀ V, c V = c ∅ := by
    intro V
    induction V using Finset.strongInduction with
    | _ V ih =>
      rcases V.eq_empty_or_nonempty with rfl | hne
      · rfl
      have hz : ∑ J ∈ V.powerset, (-1 : ℤ) ^ J.card • c J = 0 := by
        refine eq_zero_of_smul_one_mem_eulerFiltration (Finset.card_pos.2 hne) ?_
        simpa only [Finset.sum_smul, smul_assoc] using h0 V
      have hz' : ∑ J ∈ V.powerset, (-1 : ℤ) ^ J.card • c ∅ = 0 := by
        rw [← Finset.sum_smul, Finset.sum_powerset_neg_one_pow_card_of_nonempty hne, zero_smul]
      have hd : ∑ J ∈ V.powerset, (-1 : ℤ) ^ J.card • (c J - c ∅) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, hz, hz', sub_self]
      rw [Finset.sum_eq_single_of_mem V (Finset.mem_powerset_self V) fun J hJ hne' => by
        rw [ih J ((Finset.mem_powerset.1 hJ).ssubset_of_ne hne'), sub_self, smul_zero]] at hd
      rcases neg_one_pow_eq_or ℤ V.card with e | e <;> rw [e] at hd <;>
        simpa [sub_eq_zero, eq_comm] using hd
  have h := (eulerFiltration k (fun _ : Unit => SiteKind.circle) U.card).smul_mem (c ∅)⁻¹ (hb U)
  rwa [Finset.smul_sum, Finset.sum_congr rfl fun J _ => by
    rw [smul_comm, hconst J, inv_smul_smul₀ hc]] at h

end SkeinStructure.NullType

end
