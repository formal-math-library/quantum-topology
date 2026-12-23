/-
Blocks whose rectangles that do not separate leave one prism.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Exists

/-!
# Blocks left as one prism

The case left out by the spanning theorem: as many kept rectangles as pairs more than blocks and
one more, not separating the manifold.  Merging along the other pairs ends with one block whose
arcs are all kept.  So the blocks make up the manifold and the kept rectangles span it with a
single prism left.

## Main results

* `SkeinStructure.Guts.Blocks.eq_univ_and_spans_of_card`: the manifold with one prism.
* `SkeinStructure.Guts.Blocks.exists_spans_or_prism`: the spanning family in all cases.
-/

open Set Topology Metric TopManifold Manifold3
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X}

/-- **One prism.**  Kept rectangles which do not separate, one more than the pairs exceed the
blocks, leave one prism, and the blocks are the whole manifold. -/
theorem eq_univ_and_spans_of_card [T2Space X] [DecidableEq (Set X)] (hW : IsPreconnected W) :
    ∀ {b k : ℕ} (B : Blocks P W b k) (keep : Finset (Fin k)), B.Admissible keep →
      (∃ r, (B.marked r).Nonempty) →
      IsPreconnected (⋃₀ (B.rectangle '' (keep : Set (Fin k))))ᶜ →
      (k : ℤ) - b = keep.card - 1 → W = univ ∧ Spans P W (keep.image B.rectangle) := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro k B keep ha hm hsep hcard
    by_cases hself : ∀ i ∉ keep, B.owner (i, false) = B.owner (i, true)
    · -- some block has kept arcs alone, so it is the only one
      obtain ⟨r, hr⟩ : ∃ r, ∀ i ∉ keep, B.owner (i, false) ≠ r := by
        by_contra! hno
        choose f hf hfo using hno
        have h : b ≤ (Finset.univ \ keep).card := by
          simpa using Finset.card_le_card_of_injOn f (s := (Finset.univ : Finset (Fin b)))
            (t := Finset.univ \ keep) (fun r _ => by simp [hf r])
            (fun r _ r' _ he => (hfo r).symm.trans (by rw [he, hfo r']))
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin] at h
        have := Finset.card_le_univ keep
        rw [Fintype.card_fin] at this
        omega
      have hkeep : ∀ j, B.owner j = r → j.1 ∈ keep := by
        rintro ⟨i, o⟩ hj
        by_contra hi
        refine hr i hi ?_
        cases o
        · exact hj
        · exact (hself i hi).trans hj
      have hmr : (B.marked r).Nonempty := by
        obtain ⟨r₀, hr₀⟩ := hm
        by_cases h : r₀ = r
        · exact h ▸ hr₀
        · obtain ⟨i, hi, o, hio⟩ := B.exists_keep_owner hW hself h
          exact ⟨_, hio ▸ ha.ends i hi o 0 (Or.inl rfl)⟩
      obtain ⟨hall, honly⟩ := B.compl_subset_range_of_keep_only ha.ends hmr hkeep hsep
      refine ⟨eq_univ_of_forall fun x => ?_,
        B.spans_of_residual keep ha.ends ha.essential hself fun δ hδ q => Or.inl
          ⟨B.residualMap keep δ q, ?_, rfl, fun p => B.mem_iff _ _⟩⟩
      · by_cases hx : x ∈ ⋃₀ (B.rectangle '' (keep : Set (Fin k)))
        · obtain ⟨_, ⟨e, -, rfl⟩, hxe⟩ := hx
          exact B.rectangle_subset e hxe
        · obtain ⟨p, rfl⟩ := hall hx
          exact B.block_mem r p
      · refine (Continuous.isClosedEmbedding B.continuous_residualMap fun p p' he => ?_).isEmbedding
        rcases B.eq_of_block_eq _ _ _ _ he with ⟨-, hp⟩ | ⟨j, t, hj, hp, -, -, -⟩
        · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hp
          exact Prod.ext (B.injective_shrink h1) h2
        · exact absurd (hkeep j (hj.symm.trans (honly q)))
            (B.notMem_of_shrink_eq_arc hδ hj.symm hp)
    · simp only [not_forall, exists_prop] at hself
      obtain ⟨e, he, hoe⟩ := hself
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun h => (h ▸ B.owner (e, false)).elim0
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun h => (h ▸ e).elim0
      obtain ⟨C, M, hC, -⟩ := B.exists_merge e hoe
      obtain ⟨r, z, hz⟩ := hm
      obtain ⟨h1, h2⟩ := ih b (Nat.lt_succ_self b) C
        (Finset.univ.filter fun i => e.succAbove i ∈ keep) (hC.admissible_coarse ha)
        ⟨_, _, (hC.marked_iff r z).1 hz⟩ (hC.image_rectangle he ▸ hsep)
        (by rw [card_filter_succAbove he]; push_cast at hcard ⊢; omega)
      refine ⟨h1, ?_⟩
      convert h2 using 1
      exact Finset.coe_injective
        (by simpa only [Finset.coe_image] using (hC.image_rectangle he).symm)

/-- **Spanning in all cases.**  Through kept rectangles that do not separate there are as many
discs as pairs more than blocks that span the union, or the union is the manifold and the kept
rectangles alone span it. -/
theorem exists_spans_or_prism [T2Space X] [DecidableEq (Set X)] {b k : ℕ}
    (hX : IsTopologicalManifold 3 X) (hP : P ⊆ boundary 3 X) (B : Blocks P W b k)
    (hW : IsPreconnected W)
    (hinj : ∀ γ : C(Circle, ↥W),
      (∃ x, ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, X)).comp γ).Homotopic
        (ContinuousMap.const Circle x)) → ∃ w, γ.Homotopic (ContinuousMap.const Circle w))
    (hm : ∃ r, (B.marked r).Nonempty) (keep : Finset (Fin k))
    (hend : ∀ e ∈ keep, ∀ o, ∀ t : I, (t = 0 ∨ t = 1) →
      B.arc (e, o) t ∈ B.marked (B.owner (e, o)))
    (hess : ∀ e ∈ keep, IsEssentialProductDisc P (B.rectangle e))
    (hsep : IsPreconnected (⋃ e ∈ keep, B.rectangle e)ᶜ) :
    (∃ E : Finset (Set X), Spans P W E ∧ (∀ e ∈ keep, B.rectangle e ∈ E) ∧
      (E.card : ℤ) = k - b) ∨
      (W = univ ∧ Spans P univ (keep.image B.rectangle) ∧ (k : ℤ) - b = keep.card - 1) := by
  by_cases h : (k : ℤ) - b = keep.card - 1
  · obtain ⟨h1, h2⟩ := eq_univ_and_spans_of_card hW B keep ⟨hend, hess⟩ hm
      (by simpa [sUnion_image] using hsep) h
    exact Or.inr ⟨h1, h1 ▸ h2, h⟩
  · exact Or.inl (B.exists_spans hX hP hW hinj hm keep hend hess hsep (Or.inr h))

end Blocks

end SkeinStructure.Guts

end
