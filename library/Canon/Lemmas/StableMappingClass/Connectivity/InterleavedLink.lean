/-
The complex of interleaved loops lying before a given loop.
-/
import Canon.Lemmas.StableMappingClass.Connectivity.Interleaved

/-!
# Interleaved loops before a given one

The systems of pairwise interleaved loops at a gap that can be extended by a given loop as their
last member form an ordered complex over one cell of that loop, so they are acyclic up to
`⌊(g - 4) / 2⌋`.
-/

namespace StableMappingClass.Connectivity

open Finset
open scoped Classical

universe u

namespace ArcModel

open ArcData

variable {M : ArcModel.{u}} {ρ : Finset M.Arc} {c : M.Gap} {v : M.Arc}

/-- The interleaved systems extended by `v` as last member are an ordered complex of the cell
before `v`. -/
theorem interleavedBefore_eq (hv : {v} ∈ M.noSeqSystems ρ c) :
    Ordered.orderedComplex (M.noSeqSystems ρ c) M.LowBefore M.HighBefore {v} {(∅, ∅)} =
      {τ | v ∉ τ ∧ insert v τ ∈ M.noSeqSystems ρ c ∧
        (∀ u ∈ insert v τ, ∀ w ∈ insert v τ, Ordered.InOrder M.LowBefore M.HighBefore u w) ∧
        ∀ u ∈ τ, M.LowBefore u v} := by
  have h₀ := isOrderedBy_end (M.noSeqSystems ρ c) (lowEnd_injective (M := M))
  have h₁ := isOrderedBy_end (M.noSeqSystems ρ c) (highEnd_injective (M := M))
  ext τ
  simp only [Ordered.orderedComplex, Set.mem_ofPred_eq, mem_singleton,
    disjoint_singleton_right, Ordered.cellOf, Prod.mk.injEq]
  constructor
  · rintro ⟨hT, hvτ, hcell, hord⟩
    rw [union_comm, ← insert_eq] at hT
    have hlt : ∀ u ∈ τ, M.LowBefore u v ∧ M.HighBefore u v := fun u hu => by
      have hne : u ≠ v := fun e => hvτ (e ▸ hu)
      have key : ∀ {f : M.Arc → M.Dart}, Function.Injective f →
          Ordered.below (fun a b => f a < f b) {v} u = ∅ → f u < f v := fun {f} hf h => by
        refine (lt_or_gt_of_ne (hf.ne hne)).resolve_right fun hgt => ?_
        exact notMem_empty v (h ▸ Ordered.mem_below.2 ⟨mem_singleton_self v, hgt⟩)
      exact ⟨key lowEnd_injective (hcell u hu).1, key highEnd_injective (hcell u hu).2⟩
    refine ⟨hvτ, hT, fun u hu w hw => ?_, fun u hu => (hlt u hu).1⟩
    have hord' : ∀ x ∈ τ, Ordered.InOrder M.LowBefore M.HighBefore x v := fun x hx =>
      ⟨iff_of_true (hlt x hx).1 (hlt x hx).2,
        iff_of_false (lt_asymm (hlt x hx).1) (lt_asymm (hlt x hx).2)⟩
    rcases mem_insert.1 hu with hu' | hu' <;> rcases mem_insert.1 hw with hw' | hw'
    · rw [hu', hw']; exact Ordered.inOrder_self h₀ h₁ v
    · rw [hu']; exact (hord' w hw').symm
    · rw [hw']; exact hord' u hu'
    · exact hord u hu' w hw'
  · rintro ⟨hvτ, hT, hord, hlt⟩
    refine ⟨by rwa [union_comm, ← insert_eq], hvτ, fun u hu => ?_,
      fun u hu w hw => hord u (mem_insert_of_mem hu) w (mem_insert_of_mem hw)⟩
    have hlow := hlt u hu
    have hhigh := (hord u (mem_insert_of_mem hu) v (mem_insert_self v τ)).1.1 hlow
    constructor <;> refine eq_empty_of_forall_notMem fun w hw => ?_ <;>
      obtain ⟨hwv, hlt'⟩ := Ordered.mem_below.1 hw <;> rw [mem_singleton] at hwv <;> subst hwv
    exacts [lt_asymm hlow hlt', lt_asymm hhigh hlt']

/-- Pairwise interleaved loops before a given one are acyclic up to `⌊(g - 4) / 2⌋`. -/
theorem acyclic_interleavedBefore (hloop : M.LoopsAcyclic AcyclicUpTo)
    (hpairs : M.PairsAcyclicOrSlide) (hρ : M.IsSystem ρ) (hc : M.IsGap ρ c)
    (hv : {v} ∈ M.noSeqSystems ρ c) :
    Acyclic {τ | v ∉ τ ∧ insert v τ ∈ M.noSeqSystems ρ c ∧
        (∀ u ∈ insert v τ, ∀ w ∈ insert v τ, Ordered.InOrder M.LowBefore M.HighBefore u w) ∧
        ∀ u ∈ τ, M.LowBefore u v} (M.genus ρ (M.region ρ c) / 2) := by
  rw [← interleavedBefore_eq hv]
  have hC : Ordered.IsAdmissible M.LowBefore M.HighBefore {v}
      ({(∅, ∅)} : Finset (Finset M.Arc × Finset M.Arc)) := by
    constructor <;> simp [Ordered.IsInitial]
  refine Acyclic.mono (Ordered.acyclic_orderedComplex (isComplex_noSeqSystems hρ).isLowerSet
    (isOrderedBy_end _ lowEnd_injective) (isOrderedBy_end _ highEnd_injective)
    (g := M.genus ρ (M.region ρ c)) (fun σ hσ A h₀ h₁ => ?_) {v} hv _ (singleton_nonempty _) hC) ?_
  · refine Acyclic.mono (acyclic_cellComplex hloop hpairs hc hσ h₀ h₁) ?_
    simp only [bound]
    omega
  · simp only [card_singleton]
    omega

end ArcModel

end StableMappingClass.Connectivity
