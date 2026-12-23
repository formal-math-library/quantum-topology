import Canon.Lemmas.Tangle.Higher.Juxtapose
import Canon.Tangle.Higher.Empty

/-!
# Finite unions of framed tangles

Finitely many families of framed tangles with the same intervals and pairwise disjoint manifolds
have exactly one union: the family whose manifold is the union of theirs, framed on each part as
that part was.

## Main definitions

* `TangleGeneral.finUnion`: the union.

## Main results

* `TangleGeneral.existsUnique_finUnion`: it exists and is unique.
-/

open HigherBord HigherTangle Set Function

noncomputable section

namespace TangleGeneral

variable {r e n l : ℕ} {k : Fin (e + n) → ℕ} {ι : Type*}

/-- A family is the union of the members of a finite set. -/
def IsTangUnion (I : ∀ i, IntSimplex (k i) l) (s : Finset ι) (f : ι → TangSimplex r e n k l)
    (ρ : TangSimplex r e n k l) : Prop :=
  ρ.I = I ∧ ρ.M = ⋃ i ∈ s, (f i).M ∧ ∀ i ∈ s, ∀ t v (hv : v ∈ fibre (f i).M t)
    (hv' : v ∈ fibre ρ.M t) u,
      (ρ.framing t).toFun ⟨v, hv'⟩ u = ((f i).framing t).toFun ⟨v, hv⟩ u

variable {I : ∀ i, IntSimplex (k i) l} {s : Finset ι} {f : ι → TangSimplex r e n k l}

/-- Two unions of the same members are equal. -/
theorem IsTangUnion.eq {ρ ρ' : TangSimplex r e n k l} (h : IsTangUnion I s f ρ)
    (h' : IsTangUnion I s f ρ') : ρ = ρ' := by
  refine TangSimplex.ext_framing (PBordSimplex.ext (h.1.trans h'.1.symm) (h.2.1.trans h'.2.1.symm))
    fun t v hv hv' u ↦ ?_
  have hmem : v ∈ fibre (⋃ i ∈ s, (f i).M) t := h.2.1 ▸ hv
  obtain ⟨i, hi, hvi⟩ := mem_iUnion₂.1 hmem
  rw [h.2.2 i hi t v hvi hv u, h'.2.2 i hi t v hvi hv' u]

/-- **Finitely many disjoint families have exactly one union.** -/
theorem existsUnique_finUnion (hI : ∀ i ∈ s, (f i).I = I)
    (hd : (s : Set ι).PairwiseDisjoint fun i ↦ (f i).M) : ∃! ρ, IsTangUnion I s f ρ := by
  suffices h : ∃ ρ, IsTangUnion I s f ρ from h.imp fun ρ hρ ↦ ⟨hρ, fun ρ' hρ' ↦ hρ'.eq hρ⟩
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨TangSimplex.empty r I, rfl, by simp [TangSimplex.empty],
      fun i hi ↦ absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha ih =>
    obtain ⟨ρ, hρ₁, hρ₂, hρ₃⟩ := ih (fun i hi ↦ hI i (Finset.mem_insert_of_mem hi))
      (hd.subset (Finset.coe_subset.2 (Finset.subset_insert a s)))
    have hIa : (f a).I = I := hI a (Finset.mem_insert_self a s)
    have hdisj : Disjoint (f a).M ρ.M := hρ₂ ▸ disjoint_iUnion₂_right.2 fun i hi ↦
      hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) fun e ↦ ha (e ▸ hi)
    refine ⟨(f a).union ρ (hρ₁.trans hIa.symm) hdisj, hIa, ?_, fun i hi t v hv hv' u ↦ ?_⟩
    · rw [Finset.set_biUnion_insert, ← hρ₂]
      rfl
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact TangSimplex.union_toFun_left _ _ _ _ t v hv hv' u
      · have hvρ : v ∈ fibre ρ.M t := hρ₂ ▸ mem_iUnion₂.2 ⟨i, hi, hv⟩
        rw [TangSimplex.union_toFun_right _ _ _ _ t v hvρ hv' u, hρ₃ i hi t v hv hvρ u]

/-- **The union of finitely many disjoint families.** -/
def finUnion (hI : ∀ i ∈ s, (f i).I = I) (hd : (s : Set ι).PairwiseDisjoint fun i ↦ (f i).M) :
    TangSimplex r e n k l :=
  (existsUnique_finUnion hI hd).choose

/-- The union is the union. -/
theorem isTangUnion_finUnion (hI : ∀ i ∈ s, (f i).I = I)
    (hd : (s : Set ι).PairwiseDisjoint fun i ↦ (f i).M) :
    IsTangUnion I s f (finUnion hI hd) :=
  (existsUnique_finUnion hI hd).choose_spec.1

end TangleGeneral
