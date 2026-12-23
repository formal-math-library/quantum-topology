import Canon.Lemmas.SingularHomology.DoubleMayerVietoris

/-!
# The second homology of a union of three open sets

Let `U`, `V` and `W` be open sets without first homology, with union `S`.  Its second homology is
then made of the components of the triple intersection: the connecting maps identify it with the
classes of points there that die in all three double intersections.  This file states what this
means for its vanishing.  The sets are given by three squares: of `A = U ∪ V`, of the part
`B = A ∩ W = P₁ ∪ P₂` and of `S = A ∪ W`.

## Main results

* `SingularHomology.eq_zero_of_threeCover`: if the union has no second homology, no class dies.
* `SingularHomology.subsingleton_of_threeCover`: the converse.
-/

universe w v t

namespace SingularHomology

variable {X : Type w} [TopologicalSpace X] {R : Type v} [CommRing R] (M : ModuleCat.{max w t} R)
  {U V W P P₁ P₂ Q A B S : Set X} (s : IsCoverSquare P U V A) (s' : IsCoverSquare Q P₁ P₂ B)
  (s'' : IsCoverSquare B A W S) (h₁ : P₁ ⊆ U) (h₂ : P₂ ⊆ V)

include s s' s'' h₁ h₂

/-- If three open sets without first homology cover a set without second homology, a class of points
of the triple intersection that dies in all double intersections is zero. -/
theorem eq_zero_of_threeCover [Subsingleton (subspaceHomology M U 1)]
    [Subsingleton (subspaceHomology M V 1)] [Subsingleton (subspaceHomology M W 1)]
    [Subsingleton (subspaceHomology M S 2)] {z : subspaceHomology M Q 0} (hQ : Q ⊆ P)
    (h : subspaceHomologyIncl M hQ 0 z = 0) (h' : subspaceHomologyIncl M s'.subset_left 0 z = 0)
    (h'' : subspaceHomologyIncl M s'.subset_right 0 z = 0) : z = 0 := by
  obtain ⟨y, rfl⟩ := (s'.exists_bd_eq_iff M 0 z).2 ⟨h', h''⟩
  have hy : subspaceHomologyIncl M s''.subset_left 1 y = 0 := s.bd_injective M 0 (by
    rw [map_zero]
    exact (s'.bd_map M s (ContinuousMap.id X) h₁ h₂ 0 y).trans h)
  obtain ⟨x, rfl⟩ := (s''.exists_bd_eq_iff M 1 y).2 ⟨hy, Subsingleton.elim _ _⟩
  rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- If three open sets have no second homology and their double intersections no first, and no class
of points of the triple intersection except zero dies in all double ones, their union has no second
homology. -/
theorem subsingleton_of_threeCover [Subsingleton (subspaceHomology M U 2)]
    [Subsingleton (subspaceHomology M V 2)] [Subsingleton (subspaceHomology M W 2)]
    [Subsingleton (subspaceHomology M P 1)] [Subsingleton (subspaceHomology M P₁ 1)]
    [Subsingleton (subspaceHomology M P₂ 1)] (hQ : Q ⊆ P)
    (h : ∀ z : subspaceHomology M Q 0, subspaceHomologyIncl M hQ 0 z = 0 →
      subspaceHomologyIncl M s'.subset_left 0 z = 0 →
        subspaceHomologyIncl M s'.subset_right 0 z = 0 → z = 0) :
    Subsingleton (subspaceHomology M S 2) := by
  have := s.subsingleton_succ M 1
  refine subsingleton_of_forall_eq 0 fun x => s''.bd_injective M 1 (s'.bd_injective M 0 ?_)
  rw [map_zero, map_zero]
  refine h _ ?_ (s'.incl_left_bd M 0 _) (s'.incl_right_bd M 0 _)
  refine (s'.bd_map M s (ContinuousMap.id X) h₁ h₂ 0 _).symm.trans ?_
  exact (congrArg (s.bd M 0) (s''.incl_left_bd M 1 x)).trans (map_zero _)

end SingularHomology
