/-
The space of smooth solutions of a semilinear equation.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Semilinear

/-!
# The space of smooth solutions

The smooth solutions of a semilinear equation carry one topology: convergence in order four is
convergence in every order.  With it they are the zeros of the map from order four to order three.

## Main definitions and results

* `SpectralFlow.SemilinearEquation.IsSolution`: the smooth solutions.
* `SpectralFlow.SemilinearEquation.tendsto_embed`: convergence in order four is in every order.
* `SpectralFlow.SemilinearEquation.solution`: the smooth solution at a zero in order four.
-/

open Filter Topology UniformSpace

noncomputable section

namespace SpectralFlow.SemilinearEquation

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : Module.End ℝ S}
  {hT : SolvableOperator T} (D : SemilinearEquation hT)

/-- The smooth solutions among the unknowns. -/
def IsSolution (p : S) : Prop :=
  D.P p = p ∧ T p + D.B p p + D.src = 0

/-- The point of order four of a smooth solution. -/
def solutionPoint {p : S} (hp : D.IsSolution p) : {x : D.dom 3 // D.eqMap le_rfl x = 0} :=
  ⟨⟨hT.embed 4 p, SolvableOperator.embed_mem_part _ hp.1⟩,
    Subtype.ext ((D.coe_eqMap_embed le_rfl p hp.1).trans (by rw [hp.2, map_zero]; rfl))⟩

/-- The smooth solution at a zero in order four. -/
def solution (x : {x : D.dom 3 // D.eqMap le_rfl x = 0}) : S :=
  (D.exists_embed_of_eqMap_eq_zero le_rfl x.2).choose

/-- It is a solution with that point. -/
theorem solution_spec (x : {x : D.dom 3 // D.eqMap le_rfl x = 0}) :
    D.IsSolution (D.solution x) ∧ hT.embed 4 (D.solution x) = (x.1 : Completion S) :=
  have h := (D.exists_embed_of_eqMap_eq_zero le_rfl x.2).choose_spec
  ⟨⟨h.1, h.2.2⟩, h.2.1⟩

/-- It is the only one. -/
theorem eq_solution {x : {x : D.dom 3 // D.eqMap le_rfl x = 0}} {p : S}
    (hp : hT.embed 4 p = (x.1 : Completion S)) : p = D.solution x :=
  hT.embed_injective 4 (hp.trans (D.solution_spec x).2.symm)

/-- A solution comes back from its point. -/
theorem solution_solutionPoint {p : S} (hp : D.IsSolution p) :
    D.solution (D.solutionPoint hp) = p :=
  (D.eq_solution rfl).symm

/-- **Solutions that converge in order four converge in every order.** -/
theorem tendsto_embed {α : Type*} {l : Filter α} {u : α → S} {p : S}
    (hu : ∀ n, D.IsSolution (u n)) (hp : D.IsSolution p)
    (h : Tendsto (fun n => hT.embed 4 (u n)) l (𝓝 (hT.embed 4 p))) (k : ℕ) :
    Tendsto (fun n => hT.embed k (u n)) l (𝓝 (hT.embed k p)) := by
  have hup : ∀ j, Tendsto (fun n => hT.embed (4 + j) (u n)) l (𝓝 (hT.embed (4 + j) p)) :=
      fun j => by
    induction j with
    | zero => exact h
    | succ j ih => exact D.tendsto_embed_succ (Nat.le_add_right 4 j) (fun n => (hu n).2) hp.2 ih
  have e : ∀ q : S, hT.embed k q = (hT.inclusion ^ 4) (hT.embed (k + 4) q) := fun q =>
    (hT.inclusion_pow_embed k 4 q).symm
  simp only [e]
  refine ((hT.inclusion ^ 4).continuous.tendsto _).comp ?_
  rw [Nat.add_comm k 4]
  exact hup k

/-- Zeros that converge in order four give solutions that converge in every order. -/
theorem tendsto_embed_solution {α : Type*} {l : Filter α}
    {x : α → {x : D.dom 3 // D.eqMap le_rfl x = 0}} {x₀ : {x : D.dom 3 // D.eqMap le_rfl x = 0}}
    (h : Tendsto x l (𝓝 x₀)) (k : ℕ) :
    Tendsto (fun n => hT.embed k (D.solution (x n))) l (𝓝 (hT.embed k (D.solution x₀))) := by
  refine D.tendsto_embed (fun n => (D.solution_spec _).1) (D.solution_spec x₀).1 ?_ k
  simp only [(D.solution_spec _).2]
  exact ((continuous_subtype_val.comp continuous_subtype_val).tendsto x₀).comp h

end SpectralFlow.SemilinearEquation
