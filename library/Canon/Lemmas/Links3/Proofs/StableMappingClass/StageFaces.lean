/-
The complexes of chains of loops in the tower of mapping class groups.
-/
import Canon.Lemmas.Links3.Proofs.StableMappingClass.ListComplex
import Canon.Lemmas.StableMappingClass.Tower.ChainSteps
import Canon.Published3.HomologicalStability.Tower

/-!
# Standard simplices of the complexes of chains of loops

The proof of homological stability for mapping class groups lets the group of each stage act on the
translates of the last loops of a chain.  These translates are the simplices of a complex of ordered
simplices, and the last loops of the chain are standard simplices of this complex
(`Published3.Links.StageFaces.isStandardFamily_stageFaces`).
-/

noncomputable section

namespace Published3.Links.StageFaces

open StableMappingClass.Tower StableMappingClass.GroupStability

/-- The translates of the last loops of the chain as a complex of ordered simplices. -/
def stageOrdered (p N : ℕ) :
    OrderedComplex (stageGroup p N) (FreeGroup (Fin (stageGenus p N) ⊕ Fin (stageGenus p N))) :=
  ListComplexes.orderedEquiv (stageComplex hasChainSteps p N)

/-- The last `k` loops of the chain of the stage `N`. -/
def lastLoops (p N k : ℕ) (l : Fin k) : FreeGroup (Fin (stageGenus p N) ⊕ Fin (stageGenus p N)) :=
  chainAt (stageGenus p N) (2 * p + N - k + l)

/-- **The faces of a stage** are the simplices of a complex of ordered simplices, for which the last
loops of the chain are standard simplices in the official sense. -/
theorem isStandardFamily_stageFaces (p N : ℕ) :
    (∀ k, List.ofFn '' (stageOrdered p N).simplices k = stageFaces p N k) ∧
      IsStandardFamily (stageOrdered p N) N fun k _ => lastLoops p N k := by
  let T := stabilityTower hasChainSteps p
  have h : ∀ (k : ℕ) (g : stageGroup p N) (σ : Fin k → _), g • lastLoops p N k = σ ↔
      (standardList (stageGenus p N) (2 * p + N) k).map (g • ·) = List.ofFn σ := fun k g σ => by
    rw [← List.ofFn_injective.eq_iff, ListComplexes.ofFn_smul]
    rfl
  refine ⟨fun k => congrArg (fun C => C.faces k)
    (ListComplexes.orderedEquiv.symm_apply_apply (stageComplex hasChainSteps p N)),
    fun hk => standardList_mem hk, ?_, ?_⟩
  · rintro k - τ ⟨-, θ, hθ⟩
    exact ⟨θ, (h k θ τ).2 hθ⟩
  · intro k hk i
    obtain ⟨c, hc, hi⟩ := T.face_eq N k hk i
    refine ⟨c, (h k c _).2
      ((congrArg Subtype.val hi).trans (ListComplexes.ofFn_removeNth i _).symm), fun g hg => ?_⟩
    obtain ⟨α, rfl⟩ := T.mem_range N (k + 1) hk g (Subtype.ext ((h (k + 1) g _).1 hg))
    exact hc α

end Published3.Links.StageFaces
