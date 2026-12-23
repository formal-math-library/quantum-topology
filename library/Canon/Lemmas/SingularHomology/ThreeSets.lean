import Canon.Lemmas.SingularHomology.DoubleMayerVietoris

/-!
# The second homology of a union of three open sets

If three open sets and their intersections in pairs have no first homology and the sets themselves
no second one, the second homology of their union consists of the classes of degree zero of the
triple intersection that die in each of the intersections in pairs.

## Main results

* `SingularHomology.subsingleton_two_union_iff`: when the union has no second homology.
-/

universe w v t

open CategoryTheory AlgebraicTopology

namespace SingularHomology

variable {X : Type w} [TopologicalSpace X] {R : Type v} [CommRing R] (M : ModuleCat.{max w t} R)

/-- The union of three open sets whose intersections in pairs have no first homology, and which
have no first and second homology themselves, has no second homology exactly when a class of degree
zero of the triple intersection that dies in all three intersections in pairs is zero. -/
theorem subsingleton_two_union_iff {A B C AB AC BC Q S : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hC : IsOpen C) (hAB : A ∩ B = AB) (hAC : A ∩ C = AC) (hBC : B ∩ C = BC)
    (hQ : A ∩ B ∩ C = Q) (hS : A ∪ B ∪ C = S) (iAB : Q ⊆ AB) (iAC : Q ⊆ AC) (iBC : Q ⊆ BC)
    [Subsingleton (subspaceHomology M A 1)] [Subsingleton (subspaceHomology M A 2)]
    [Subsingleton (subspaceHomology M B 1)] [Subsingleton (subspaceHomology M B 2)]
    [Subsingleton (subspaceHomology M C 1)] [Subsingleton (subspaceHomology M C 2)]
    [Subsingleton (subspaceHomology M AB 1)] [Subsingleton (subspaceHomology M AC 1)]
    [Subsingleton (subspaceHomology M BC 1)] :
    Subsingleton (subspaceHomology M S 2) ↔ ∀ z : subspaceHomology M Q 0,
      subspaceHomologyIncl M iAB 0 z = 0 → subspaceHomologyIncl M iAC 0 z = 0 →
        subspaceHomologyIncl M iBC 0 z = 0 → z = 0 := by
  subst hAB hAC hBC hQ hS
  have h₁ : IsCoverSquare ((A ∪ B) ∩ C) (A ∪ B) C (A ∪ B ∪ C) := ⟨hA.union hB, hC, rfl, rfl⟩
  have h₂ : IsCoverSquare (A ∩ B ∩ C) (A ∩ C) (B ∩ C) ((A ∪ B) ∩ C) :=
    ⟨hA.inter hC, hB.inter hC, (Set.inter_inter_distrib_right A B C).symm,
      (Set.union_inter_distrib_right A B C).symm⟩
  have h₃ : IsCoverSquare (A ∩ B) A B (A ∪ B) := ⟨hA, hB, rfl, rfl⟩
  have hAB : Subsingleton (subspaceHomology M (A ∪ B) 2) := h₃.subsingleton_succ M 1
  have hb₁ := h₁.bd_injective M 1
  have hb₂ := h₂.bd_injective M 0
  have hb₃ := h₃.bd_injective M 0
  have hnat (y : subspaceHomology M ((A ∪ B) ∩ C) 1) :
      h₃.bd M 0 (subspaceHomologyIncl M h₁.subset_left 1 y) =
        subspaceHomologyIncl M (Set.inter_subset_left : A ∩ B ∩ C ⊆ A ∩ B) 0 (h₂.bd M 0 y) :=
    h₂.bd_map M h₃ (ContinuousMap.id X) (fun _ h => h.1) (fun _ h => h.1) 0 y
  refine ⟨fun h z hz₁ hz₂ hz₃ => ?_, fun h => ⟨fun x x' => sub_eq_zero.1 ?_⟩⟩
  · obtain ⟨y, rfl⟩ := (h₂.exists_bd_eq_iff M 0 z).2 ⟨hz₂, hz₃⟩
    have hy : subspaceHomologyIncl M h₁.subset_left 1 y = 0 :=
      hb₃ (by rw [hnat, hz₁, map_zero])
    obtain ⟨x, rfl⟩ := (h₁.exists_bd_eq_iff M 1 y).2 ⟨hy, Subsingleton.elim _ _⟩
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  · refine hb₁ (hb₂ ?_)
    rw [map_zero, map_zero]
    refine h _ ?_ (h₂.incl_left_bd M 0 _) (h₂.incl_right_bd M 0 _)
    rw [← hnat, h₁.incl_left_bd, map_zero]

end SingularHomology
