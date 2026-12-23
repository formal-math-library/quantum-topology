/-
The reduced mapping cone of a map of compact Hausdorff pointed spaces.
-/
import Canon.Lemmas.Topology.CollapseSuspend
import Canon.Lemmas.Topology.CompactQuotient
import Canon.Lemmas.Topology.MappingCone

/-!
# Mapping cones of compact Hausdorff spaces

The reduced mapping cone of a pointed map between compact Hausdorff spaces is compact and
Hausdorff.

## Main results

* `StatementNotions.KhovanovFlow.t2Space_mappingCone`,
  `StatementNotions.KhovanovFlow.compactSpace_mappingCone`.
-/

universe u

open Set Topology unitInterval

namespace StatementNotions.KhovanovFlow

open Topology.MappingCone

section Points

variable {X Y : Type u} {g : X → Y} {x₀ : X} {y₀ : Y}

/-- Two points of the pieces of a mapping cone that give the same point are equal, or they both
give the same point of the target. -/
theorem mk_eq_mk_iff (a b : (X × I) ⊕ Y) :
    (Quot.mk (MappingConeRel g x₀ y₀) a) = Quot.mk (MappingConeRel g x₀ y₀) b ↔
      a = b ∨ ∃ y, Quot.mk (MappingConeRel g x₀ y₀) a = incl g x₀ y₀ y ∧
        Quot.mk (MappingConeRel g x₀ y₀) b = incl g x₀ y₀ y := by
  constructor
  · intro h
    rcases a with p | y
    · rcases b with q | y'
      · rcases eq_or_mem_boundary_of_cell_eq_cell (g := g) (y₀ := y₀) h with e | ⟨hp, -⟩
        · exact Or.inl (congrArg Sum.inl e)
        · obtain ⟨y, hy⟩ := exists_cell_eq_incl (g := g) (y₀ := y₀) hp
          exact Or.inr ⟨y, hy, h.symm.trans hy⟩
      · exact Or.inr ⟨y', h, rfl⟩
    · exact Or.inr ⟨y, rfl, h.symm⟩
  · rintro (rfl | ⟨y, h, h'⟩)
    · rfl
    · exact h.trans h'.symm

end Points

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {g : X → Y} {x₀ : X} {y₀ : Y}

/-- The reduced mapping cone of a map between compact spaces is compact. -/
theorem compactSpace_mappingCone [CompactSpace X] [CompactSpace Y] :
    CompactSpace (MappingCone g x₀ y₀) :=
  inferInstanceAs (CompactSpace (Quot (MappingConeRel g x₀ y₀)))

/-- The pairs of a point of the pieces and the point of the target that it is identified with
form a closed set. -/
theorem isClosed_setOf_mk_eq_incl [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    (hgc : Continuous g) (hg : g x₀ = y₀) :
    IsClosed {p : ((X × I) ⊕ Y) × Y |
      Quot.mk (MappingConeRel g x₀ y₀) p.1 = incl g x₀ y₀ p.2} := by
  have e : {p : ((X × I) ⊕ Y) × Y |
      Quot.mk (MappingConeRel g x₀ y₀) p.1 = incl g x₀ y₀ p.2} =
      (range (fun x : X => ((Sum.inl (x, (0 : I)) : (X × I) ⊕ Y), g x)) ∪
        range (fun x : X => ((Sum.inl (x, (1 : I)) : (X × I) ⊕ Y), y₀))) ∪
      (range (fun t : I => ((Sum.inl (x₀, t) : (X × I) ⊕ Y), y₀)) ∪
        range (fun y : Y => ((Sum.inr y : (X × I) ⊕ Y), y))) := by
    ext ⟨a, y⟩
    constructor
    · intro h
      rcases a with ⟨x, t⟩ | y'
      · rcases (cell_eq_incl_iff hg (x, t) y).1 h with ⟨ht, hx⟩ | ⟨ht | hx, hy⟩
        · exact Or.inl (Or.inl ⟨x, Prod.ext (congrArg (fun s => Sum.inl (x, s)) ht.symm) hx⟩)
        · exact Or.inl (Or.inr ⟨x, Prod.ext (congrArg (fun s => Sum.inl (x, s)) ht.symm) hy.symm⟩)
        · exact Or.inr (Or.inl ⟨t, Prod.ext (congrArg (fun s => Sum.inl (s, t)) hx.symm) hy.symm⟩)
      · exact Or.inr (Or.inr ⟨y', by rw [incl_injective hg h]⟩)
    · rintro ((⟨x, hx⟩ | ⟨x, hx⟩) | (⟨t, hx⟩ | ⟨y', hx⟩))
      · cases hx
        exact cell_zero x
      · cases hx
        exact cell_one x
      · cases hx
        exact cell_pt t
      · cases hx
        rfl
  rw [e]
  refine ((isCompact_range ?_).isClosed.union (isCompact_range ?_).isClosed).union
    ((isCompact_range ?_).isClosed.union (isCompact_range ?_).isClosed)
  · exact (continuous_inl.comp (continuous_id.prodMk continuous_const)).prodMk hgc
  · exact (continuous_inl.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const
  · exact (continuous_inl.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const
  · exact continuous_inr.prodMk continuous_id

/-- The reduced mapping cone of a pointed map between compact Hausdorff spaces is a Hausdorff
space. -/
theorem t2Space_mappingCone [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    (hgc : Continuous g) (hg : g x₀ = y₀) : T2Space (MappingCone g x₀ y₀) := by
  refine (isQuotientMap_quot_mk (r := MappingConeRel g x₀ y₀)).t2Space_of_isClosed_ker ?_
  have h := isClosed_setOf_mk_eq_incl hgc hg
  have e : {p : ((X × I) ⊕ Y) × ((X × I) ⊕ Y) |
      Quot.mk (MappingConeRel g x₀ y₀) p.1 = Quot.mk (MappingConeRel g x₀ y₀) p.2} =
      {p | p.1 = p.2} ∪ (Prod.fst : (((X × I) ⊕ Y) × ((X × I) ⊕ Y)) × Y → _) ''
        {p | Quot.mk (MappingConeRel g x₀ y₀) p.1.1 = incl g x₀ y₀ p.2 ∧
          Quot.mk (MappingConeRel g x₀ y₀) p.1.2 = incl g x₀ y₀ p.2} := by
    ext ⟨a, b⟩
    refine (mk_eq_mk_iff a b).trans (or_congr Iff.rfl ⟨?_, ?_⟩)
    · rintro ⟨y, h⟩
      exact ⟨((a, b), y), h, rfl⟩
    · rintro ⟨⟨⟨a', b'⟩, y⟩, h, e⟩
      cases e
      exact ⟨y, h⟩
  rw [e]
  refine (isClosed_eq continuous_fst continuous_snd).union
    (isClosedMap_fst_of_compactSpace _ (IsClosed.inter ?_ ?_))
  · exact h.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  · exact h.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd)

end StatementNotions.KhovanovFlow
