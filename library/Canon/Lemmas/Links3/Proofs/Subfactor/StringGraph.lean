/-
String graphs with the edges of a pointed graph.
-/
import Canon.Lemmas.Links3.Proofs.Subfactor.AsaedaHaagerup

/-!
# The string graph of a pointed graph

A string graph carries, besides its edges, a class of initial vertices and a positive eigenvector
with its eigenvalue.  For a connected graph with a base vertex all this is determined by the edges:
the base vertex is initial, the eigenvalue is the norm, and the eigenvector is unique up to scale.

## Main definitions

* `Published3.Links.IsStringGraphOf G K e`: the string graph `K` has, along the bijection `e` of
  vertices, the edges of the pointed graph `G`, and its base vertex is initial.

## Main results

* `Published3.Links.IsStringGraphOf.graphNorm_eq`: the eigenvalue is the norm of `G`.
* `Published3.Links.IsStringGraphOf.unique`: two connected string graphs of `G` have the same
  initial vertices, the same eigenvalue and proportional weights.
-/

namespace Published3.Links

open Subfactor

variable {V : Type} {G : PointedGraph V} {K L : StringGraph} {e : K.V ≃ V} {f : L.V ≃ V}

/-- The string graph `K` is that of the pointed graph `G`, its vertices being identified by `e`:
adjacent vertices are joined by one edge of `G`, others by none, and the base vertex is initial. -/
structure IsStringGraphOf (G : PointedGraph V) (K : StringGraph) (e : K.V ≃ V) : Prop where
  /-- The edges. -/
  adj_eq : ∀ a b, G.adj (e a) (e b) = if K.adj a b then 1 else 0
  /-- The base vertex is initial. -/
  start_base : K.start (e.symm G.base)

namespace IsStringGraphOf

/-- **The eigenvalue** of the string graph is the norm of the pointed graph. -/
theorem graphNorm_eq (h : IsStringGraphOf G K e) : G.graphNorm = ENNReal.ofReal K.β := by
  have : Fintype V := Fintype.ofEquiv _ e
  have : Nonempty V := ⟨G.base⟩
  refine FinsuppOpNorm.eq_ofReal_of_pos_eigenvector (fun w v => (G.adj w v : ℝ)) _ rfl
    (fun _ _ => Nat.cast_nonneg _) (fun v w => by rw [G.adj_comm]) (fun v => K.μ (e.symm v))
    (fun v => K.μ_pos _) fun v => ?_
  rw [← K.sum_μ, ← e.sum_comp]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw := h.adj_eq (e.symm v) w
  rw [e.apply_symm_apply] at hw
  rw [hw, e.symm_apply_apply]
  split_ifs <;> simp

/-- **The string graph is determined by the pointed graph**, up to the scale of the weight. -/
theorem unique (h : IsStringGraphOf G K e) (h' : IsStringGraphOf G L f) (hL : L.IsConnected) :
    (∀ a, K.start a ↔ L.start (f.symm (e a))) ∧ K.β = L.β ∧
      ∀ a, L.μ (f.symm G.base) * K.μ a = K.μ (e.symm G.base) * L.μ (f.symm (e a)) := by
  have hiff : ∀ a b, K.adj a b ↔ L.adj (f.symm (e a)) (f.symm (e b)) := fun a b => by
    have h₀ := h'.adj_eq (f.symm (e a)) (f.symm (e b))
    rw [f.apply_symm_apply, f.apply_symm_apply, h.adj_eq] at h₀
    by_cases h₁ : K.adj a b <;> by_cases h₂ : L.adj (f.symm (e a)) (f.symm (e b)) <;> simp_all
  have hconn : ∀ a b, Relation.ReflTransGen K.adj a b := fun a b => by
    have hab : Relation.ReflTransGen K.adj (e.symm (f (f.symm (e a))))
        (e.symm (f (f.symm (e b)))) :=
      Relation.ReflTransGen.lift (r := L.adj) (p := K.adj) (fun x => e.symm (f x))
        (fun x y hxy => by simpa [Function.onFun, hiff] using hxy) _ _
        (hL (f.symm (e a)) (f.symm (e b)))
    simpa using hab
  obtain ⟨h₁, h₂⟩ := AsaedaHaagerup.eigenvector_unique (μ := fun a => L.μ (f.symm (e a)))
    (ν := K.μ) (β := L.β) (γ := K.β) (adj := K.adj) (fun _ _ => K.adj_symm) hconn
    (fun a => L.μ_pos _) K.μ_pos (fun a => by
      rw [← L.sum_μ, ← (e.trans f.symm).sum_comp]
      exact Finset.sum_congr rfl fun b _ => if_congr (hiff a b) rfl rfl)
    K.sum_μ (e.symm G.base)
  refine ⟨fun a => ?_, h₁.symm, fun a => ?_⟩
  · induction hconn (e.symm G.base) a with
    | refl =>
      rw [e.apply_symm_apply]
      exact iff_of_true h.start_base h'.start_base
    | tail _ hbc ih =>
      have e₁ := K.start_iff_not hbc
      have e₂ := L.start_iff_not ((hiff _ _).1 hbc)
      tauto
  · have h := h₂ a
    rwa [e.apply_symm_apply] at h

end IsStringGraphOf

end Published3.Links
