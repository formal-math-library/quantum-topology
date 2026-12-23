/-
The cone lemma: a state sum does not change under a cone move.
-/
import Canon.Lemmas.MarkedSurface.Moves.ConeArc
import Canon.Lemmas.MarkedSurface.Moves.ConeIsotopy
import Canon.Lemmas.MarkedSurface.DiskTangle.Sweep
import Canon.Lemmas.MarkedSurface.DiskTangle.Union
import Canon.Lemmas.MarkedSurface.Numbering.Product

/-!
# The cone lemma

Let `K` and `L` be simple diagrams in general position on a marked surface, and let the simple
diagram `L'`, again in general position with `K`, come from `L` by a cone move at the marked
point `m` relative to `K`.  Then a state sum takes the same value on `K ∪ L` and on `K ∪ L'`.

The proof is by induction on the number of common points of `K` and `L'`.  If `K` meets `L'`
exactly where it meets `L`, the two unions are ambient isotopic
(`MarkedSurface.IsConeMove.ambientIsotopic_union`).  Otherwise an arc `β` of `L'` from `m`,
through at least one common point with `K`, to a point `b` off `K`, and an arc `α` from `m` to
`b` which meets `K ∪ L'` in `m` and `b` only, bound a lens that contains nothing else of `L'`
(`MarkedSurface.IsConeMove.exists_isArc_inter_eq`); the arc `β` is swept onto `α`
(`MarkedSurface.IsStateSum.sweep`), the rest of the diagram being `K ∪ (L' \ β) ∪ {m, b}`, and
the common points on `β` other than `m` disappear.

## Main results

* `MarkedSurface.IsStateSum.union_diff_union_eq`: the sweep of an arc `β` of the second diagram
  onto an arc `α` off both diagrams.
* `MarkedSurface.IsStateSum.union_eq_of_isConeMove`: the cone lemma.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S} {N : Set S → StateModule M}

/-- **The sweep of an arc of the second diagram.**  Let `K` be closed and in general position
with the simple diagram `L`, let `β` be an arc of `L` from the marked point `m` to a point `b`
off `K`, and `α` an arc from `m` to `b` which meets `K ∪ L` in `m` and `b` only, the two
bounding a lens `B` whose only marked point is `m` and which contains nothing else of `L`.  If
`K ∪ (L \ β ∪ α)` is a curve diagram, a state sum takes the same value on it and on `K ∪ L`:
the rest of the diagram is `K ∪ (L \ β) ∪ {m, b}`, which crosses `β` where `K` does and enters
the lens at `b` nowhere, and `β` is swept onto `α`. -/
theorem IsStateSum.union_diff_union_eq (hN : IsStateSum M N) (hM : M.Finite)
    {K L α β B : Set S} {m b : S} (hK : IsClosed K) (hL : IsSimpleDiagram M L)
    (hKL : InGeneralPosition M K L) (hm : m ∈ M) (hβ : Jordan.IsArc β m b) (hβL : β ⊆ L)
    (hbK : b ∉ K) (hα : Jordan.IsArc α m b) (hαKL : α ∩ (K ∪ L) = {m, b})
    (hB : IsDisk B (α ∪ β)) (hBo : IsOpen (B \ (α ∪ β))) (hBM : B ∩ M = {m})
    (hBL : B ∩ L = β) (hd : IsCurveDiagram M (K ∪ (L \ β ∪ α))) :
    N (K ∪ (L \ β ∪ α)) = N (K ∪ L) := by
  have hβB : β ⊆ B := fun y hy => (hBL.superset hy).1
  have hmb : ∀ y ∈ ({m, b} : Set S), y ∈ α ∧ y ∈ β := by
    rintro y (rfl | rfl)
    · exact ⟨hα.left_mem, hβ.left_mem⟩
    · exact ⟨hα.right_mem, hβ.right_mem⟩
  have hTc : IsClosed (L \ β ∪ {m, b}) :=
    hL.isClosed_diff_arc hβ hβL fun y hy => Or.inl (hBM.subset ⟨hβB hy.1, hy.2⟩)
  have hLT : L = L \ β ∪ {m, b} ∪ β := by
    ext y
    constructor
    · intro hy
      by_cases hyβ : y ∈ β
      · exact Or.inr hyβ
      · exact Or.inl (Or.inl ⟨hy, hyβ⟩)
    · rintro ((hy | hy) | hy)
      · exact hy.1
      · exact hβL (hmb y hy).2
      · exact hβL hy
  have hleft : K ∪ (L \ β ∪ {m, b}) ∪ α = K ∪ (L \ β ∪ α) := by
    ext y
    constructor
    · rintro ((hy | hy | hy) | hy)
      · exact Or.inl hy
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr (hmb y hy).1)
      · exact Or.inr (Or.inr hy)
    · rintro (hy | hy | hy)
      · exact Or.inl (Or.inl hy)
      · exact Or.inl (Or.inr (Or.inl hy))
      · exact Or.inr hy
  have hright : K ∪ (L \ β ∪ {m, b}) ∪ β = K ∪ L := by rw [union_assoc, ← hLT]
  have hsw : IsSweep M B (K ∪ (L \ β ∪ {m, b})) α β m b :=
    { disk := hB
      isOpen := hBo
      marked := hBM.subset.trans (singleton_subset_iff.2 (mem_insert m {b}))
      left := hα
      right := hβ
      inter := by
        refine Subset.antisymm (fun y hy => ?_) fun y hy => hmb y hy
        exact hαKL.subset ⟨hy.1, Or.inr (hβL hy.2)⟩
      closed := hK.union hTc
      crosses := by
        rintro x ⟨hxK₀, hxαβ⟩ hxm hxb
        have hxmb : x ∉ ({m, b} : Set S) := fun h => h.elim hxm hxb
        have hxα : x ∉ α := fun hxα =>
          hxmb (hαKL.subset ⟨hxα, hxK₀.imp id fun h => (h.resolve_right hxmb).1⟩)
        have hxβ : x ∈ β := hxαβ.resolve_left hxα
        have hxT : x ∉ L \ β ∪ {m, b} := fun h => (h.resolve_right hxmb).2 hxβ
        have hxM : x ∉ M := fun h => hxm (hBM.subset ⟨hβB hxβ, h⟩)
        refine (crossesAt_union_of_transverse hKL.1 hLT hTc (hxK₀.resolve_right hxT) hxβ hxT
          hxM).of_inter_eq hα.isCompact.isClosed.isOpen_compl hxα rfl ?_
        ext y
        simp only [mem_inter_iff, mem_union, mem_compl_iff]
        tauto
      diagram_left := hleft ▸ hd
      diagram_right := hright ▸ hKL.2 }
  rw [← hleft, ← hright]
  refine hN.sweep hM hsw (fun h => absurd hm h) fun _ => ?_
  refine ⟨Kᶜ ∩ {m}ᶜ, (hK.isOpen_compl.inter isClosed_singleton.isOpen_compl).mem_nhds
    ⟨hbK, hβ.ne.symm⟩, ?_⟩
  rintro y ⟨⟨hyK₀, hyB⟩, hyK, hym⟩
  rcases hyK₀ with hy | ⟨hyL, hyβ⟩ | rfl | rfl
  · exact absurd hy hyK
  · exact absurd (hBL.subset ⟨hyB, hyL⟩) hyβ
  · exact absurd rfl hym
  · rfl

/-- **The cone lemma.**  A state sum does not change under a cone move of the second of two
simple diagrams in general position: if the simple diagram `L'`, in general position with `K`,
comes from `L` by a cone move at the marked point `m` relative to `K`, a state sum takes the
same value on `K ∪ L` and on `K ∪ L'`.

Induction on the number of common points of `K` and `L'`: the sweep of the arc `β` of the lens
onto its arc `α` removes the common points on `β`, and the new diagram `L' \ β ∪ α` is again a
cone move of `L`; a cone move that creates no common point is an ambient isotopy. -/
theorem IsStateSum.union_eq_of_isConeMove (hM : M.Finite) (hN : IsStateSum M N)
    {K L L' : Set S} {m : S} (hK : IsSimpleDiagram M K) (hL' : IsSimpleDiagram M L')
    (hmove : IsConeMove M K L L' m) (hKL : InGeneralPosition M K L)
    (hKL' : InGeneralPosition M K L') : N (K ∪ L) = N (K ∪ L') := by
  have key : ∀ (n : ℕ) (L' : Set S), (K ∩ L').ncard = n → IsSimpleDiagram M L' →
      IsConeMove M K L L' m → InGeneralPosition M K L' → N (K ∪ L) = N (K ∪ L') := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro L' hn hL' hmove hKL'
      by_cases heq : K ∩ L' = K ∩ L
      · exact hN.isotopy _ _ hKL.2 hKL'.2 (hmove.ambientIsotopic_union hL'.1 heq)
      · obtain ⟨α, β, B, b, hβ, hβL, hbK, ⟨z, hzK, hzβ, hzm⟩, hα, hαKL, hB, hBo, hBM, hBL,
          hL'', hKL'', hmove''⟩ := hmove.exists_isArc_inter_eq hK hL' hKL' heq
        have hKα : ∀ y ∈ K, y ∈ α → y = m := fun y hyK hyα =>
          (hαKL.subset ⟨hyα, Or.inl hyK⟩).resolve_right fun h => hbK (h ▸ hyK)
        have hlt : (K ∩ (L' \ β ∪ α)).ncard < n := by
          rw [← hn]
          refine ncard_lt_ncard ⟨?_, fun hsub => ?_⟩
            (hKL'.1.finite_inter hK.1.isCompact hL'.1.isCompact.isClosed)
          · rintro y ⟨hyK, hy | hy⟩
            · exact ⟨hyK, hy.1⟩
            · exact ⟨hyK, hβL (hKα y hyK hy ▸ hβ.left_mem)⟩
          · rcases (hsub ⟨hzK, hβL hzβ⟩).2 with h | h
            · exact h.2 hzβ
            · exact hzm (hKα z hzK h)
        rw [ih _ hlt (L' \ β ∪ α) rfl hL'' hmove'' hKL'']
        exact hN.union_diff_union_eq hM hK.1.isCompact.isClosed hL' hKL' hmove.1 hβ hβL hbK hα
          hαKL hB hBo hBM hBL hKL''.2
  exact key _ L' rfl hL' hmove hKL'

end MarkedSurface
