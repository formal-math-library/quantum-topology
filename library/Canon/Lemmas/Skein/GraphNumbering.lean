/-
Graphs with two vertices and `n` parallel edges whose numbers at the second vertex are permuted:
constructions over `Canon.Lemmas.Skein.GraphSum` used in the examples for the graph algebra.
-/
import Canon.Lemmas.Skein.GraphSum

universe u

open unitInterval

namespace Skein

open SikoraGraph

/-- The graph with two vertices and `n` edges, each running from the first vertex to the second,
in which the edge `i` has the number `i + 1` at its beginning and the number `τ i + 1` at its
end. -/
def SikoraGraph.thetaPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) : SikoraGraph where
  V := Bool
  E := Fin n
  L := Empty
  src _ := false
  tgt _ := true
  incidenceIndex h := bif h.2 then τ h.1 + 1 else h.1 + 1
  incidenceIndex_bijOn v := by
    have hS : {h : Fin n × Bool | (bif h.2 then true else false) = v} =
        (fun e : Fin n ↦ (e, v)) '' Set.univ := by
      ext ⟨e, b⟩
      cases b <;> cases v <;> simp
    rw [hS, Set.ncard_image_of_injective _ (Prod.mk_left_injective v), Set.ncard_univ,
      Nat.card_fin]
    cases v
    · refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨e, -, rfl⟩
        exact ⟨Nat.le_add_left 1 _, e.isLt⟩
      · rintro _ ⟨e, -, rfl⟩ _ ⟨e', -, rfl⟩ h
        have h' : e = e' := Fin.ext (Nat.add_right_cancel h)
        rw [h']
      · intro k hk
        exact ⟨(⟨k - 1, by have := hk.1; have := hk.2; omega⟩, false), ⟨_, trivial, rfl⟩,
          Nat.sub_add_cancel hk.1⟩
    · refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨e, -, rfl⟩
        exact ⟨Nat.le_add_left 1 _, (τ e).isLt⟩
      · rintro _ ⟨e, -, rfl⟩ _ ⟨e', -, rfl⟩ h
        have h' : e = e' := τ.injective (Fin.ext (Nat.add_right_cancel h))
        rw [h']
      · intro k hk
        refine ⟨(τ.symm ⟨k - 1, by have := hk.1; have := hk.2; omega⟩, true), ⟨_, trivial, rfl⟩,
          ?_⟩
        show ((τ (τ.symm ⟨k - 1, _⟩) : Fin n) : ℕ) + 1 = k
        rw [Equiv.apply_symm_apply]
        exact Nat.sub_add_cancel hk.1

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- The graph in `X` with two vertices and `n` edges from the first to the second, numbered at the
second vertex by the permutation `τ`, all of it mapped to the point `x₀`. -/
def GraphRep.thetaPerm (τ : Equiv.Perm (Fin n)) (x₀ : X) : GraphRep X n where
  graph := SikoraGraph.thetaPerm τ
  isGn v := by
    cases v
    · exact Or.inl ⟨by simp [SikoraGraph.thetaPerm, Set.ncard_univ],
        fun _ h ↦ Bool.noConfusion h⟩
    · exact Or.inr ⟨by simp [SikoraGraph.thetaPerm, Set.ncard_univ],
        fun _ h ↦ Bool.noConfusion h⟩
  map := liftCells (D := SikoraGraph.thetaPerm τ) ⟨fun _ ↦ x₀, continuous_const⟩ fun _ _ _ ↦ rfl

/-- For the identity permutation this is the graph whose edges have the same number at both
ends. -/
theorem GraphRep.thetaPerm_one (x₀ : X) :
    (Quot.mk _ (GraphRep.thetaPerm 1 x₀) : GraphIn X n) = Quot.mk _ (GraphRep.theta n x₀) := by
  let φ : Iso (SikoraGraph.thetaPerm (1 : Equiv.Perm (Fin n))) (SikoraGraph.theta n) :=
    ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl, fun h ↦ by
      rcases h with ⟨e, b⟩
      cases b <;> rfl⟩
  refine Quot.sound ⟨φ, ?_⟩
  have h : (GraphRep.theta n x₀).map.comp φ.realize = (GraphRep.thetaPerm 1 x₀).map := by
    ext x
    induction x using Quot.ind with
    | mk c => rfl
  exact ⟨(ContinuousMap.Homotopy.refl _).cast h.symm rfl⟩

end Skein
