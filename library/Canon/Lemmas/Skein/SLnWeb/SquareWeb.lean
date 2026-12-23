import Canon.Skein.Graph.TensorEvaluation
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Sign

/-!
# A square graph and the contraction of integer matrices

The graph with two sources, two sinks and an edge from each source to each sink, with the vertices
at a base point, and a form of the contraction of integer matrices along a graph that can be
computed by enumeration.
-/

universe u

open unitInterval

noncomputable section

namespace Skein.SquareWeb

open SikoraGraph

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ}

/-- The sign factor at a vertex, as a finite computation. -/
def signAt {E : Type} [Fintype E] [DecidableEq E] {V : Type} [DecidableEq V]
    (at' : E × Bool → V) (idx : E × Bool → ℕ) (n : ℕ) (v : V) (f : E × Bool → Fin n) : ℤ :=
  ∏ b : Bool, if ∃ e, at' (e, b) = v then ∑ s : Equiv.Perm (Fin n),
    if ∀ e, at' (e, b) = v → ∃ k : Fin n, idx (e, b) = k + 1 ∧ f (e, b) = s k
    then (Equiv.Perm.sign s : ℤ) else 0 else 1

/-- The contraction of integer matrices on the edges, as a finite computation. -/
def contraction {E : Type} [Fintype E] [DecidableEq E] {V : Type} [Fintype V] [DecidableEq V]
    (at' : E × Bool → V) (idx : E × Bool → ℕ) (n : ℕ) (M : E → Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  ∑ f : E × Bool → Fin n, (∏ e, M e (f (e, false)) (f (e, true))) * ∏ v, signAt at' idx n v f

/-- The tensor at a vertex over the integers is the sign factor computed by enumeration. -/
theorem vertexTensor_eq_signAt (D : SikoraGraph) [Fintype D.E] [DecidableEq D.E]
    [DecidableEq D.V] (v : D.V) (f : D.E × Bool → Fin n) :
    D.vertexTensor ℤ n v f = signAt D.vertexOf D.incidenceIndex n v f := by
  unfold SikoraGraph.vertexTensor signAt
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  refine ite_congr rfl (fun _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_) fun _ ↦ rfl
  split_ifs <;> simp

/-- The graph with sources `(i, false)`, sinks `(j, true)` and an edge `(i, j)` from each source
to each sink, numbered `j + 1` at its source and `i + 1` at its sink. -/
def square : SikoraGraph where
  V := Fin 2 × Bool
  E := Fin 2 × Fin 2
  L := Empty
  src e := (e.1, false)
  tgt e := (e.2, true)
  incidenceIndex h := bif h.2 then h.1.1 + 1 else h.1.2 + 1
  incidenceIndex_bijOn := by
    rintro ⟨w, s⟩
    have hS : {h : (Fin 2 × Fin 2) × Bool |
        (bif h.2 then ((h.1.2, true) : Fin 2 × Bool) else (h.1.1, false)) = (w, s)} =
        (fun j : Fin 2 ↦ ((bif s then (j, w) else (w, j)), s)) '' Set.univ := by
      ext ⟨⟨i, j⟩, b⟩
      cases b <;> cases s <;> simp [eq_comm]
    rw [hS, Set.ncard_image_of_injective _ (fun j k h ↦ by cases s <;> simpa using h),
      Set.ncard_univ, Nat.card_fin]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨j, -, rfl⟩
      cases s <;> fin_cases j <;> simp
    · rintro _ ⟨j, -, rfl⟩ _ ⟨k, -, rfl⟩ h
      cases s <;> simp only [cond_true, cond_false, Nat.add_right_cancel_iff] at h <;>
        rw [Fin.ext h]
    · rintro k ⟨h1, h2⟩
      refine ⟨_, ⟨⟨k - 1, by omega⟩, trivial, rfl⟩, ?_⟩
      cases s <;> exact Nat.sub_add_cancel h1

/-- The square with its vertices at `x₀` and its edges along given loops. -/
def squarePaths (p : Fin 2 × Fin 2 → Path x₀ x₀) : GraphRep X 2 where
  graph := square
  isGn v := by
    rcases v with ⟨w, _ | _⟩
    · refine Or.inl ⟨?_, fun e h ↦ Bool.noConfusion (congrArg Prod.snd h)⟩
      have : {e : Fin 2 × Fin 2 | ((e.1, false) : Fin 2 × Bool) = (w, false)} =
          (fun j ↦ (w, j)) '' Set.univ := by
        ext ⟨i, j⟩
        simp [eq_comm]
      exact (congrArg Set.ncard this).trans (by
        rw [Set.ncard_image_of_injective _ (Prod.mk_right_injective w), Set.ncard_univ,
          Nat.card_fin])
    · refine Or.inr ⟨?_, fun e h ↦ Bool.noConfusion (congrArg Prod.snd h)⟩
      have : {e : Fin 2 × Fin 2 | ((e.2, true) : Fin 2 × Bool) = (w, true)} =
          (fun i ↦ (i, w)) '' Set.univ := by
        ext ⟨i, j⟩
        simp [eq_comm]
      exact (congrArg Set.ncard this).trans (by
        rw [Set.ncard_image_of_injective _ (Prod.mk_left_injective w), Set.ncard_univ,
          Nat.card_fin])
  map := liftCells (D := square)
    ⟨Sum.elim (fun _ ↦ x₀) (Sum.elim (fun a ↦ p a.1 a.2) fun a ↦ a.1.elim),
      continuous_of_discreteTopology.sumElim (Continuous.sumElim
        (continuous_prod_of_discrete_left.2 fun e ↦ (p e).continuous)
        (continuous_of_discreteTopology.comp continuous_fst))⟩
    fun _ _ h ↦ by
      cases h with
      | src e => exact (p e).source
      | tgt e => exact (p e).target
      | loop l => exact l.elim

end Skein.SquareWeb

end
