/-
Cycle counts in connected finite graphs.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs

/-!
# Cycles of a connected graph

A finite graph is given by a map of half-edges to nodes and an involution without fixed points
of the half-edges; a cycle is an antisymmetric function on half-edges whose sum at every node
vanishes.  In a connected graph with independent cycles `z v` and one more cycle outside their
span, the nodes and the `z` together are no more than the edges.
-/

open Finset

namespace TuraevViro.RegionGraph

variable {H P V : Type*} [Fintype H] [Fintype P] [Fintype V] [DecidableEq P]

/-- The sum of a function on half-edges at every node, as a linear map. -/
noncomputable def nodeSum (node : H → P) : (H → ℚ) →ₗ[ℚ] (P → ℚ) where
  toFun g p := ∑ x with node x = p, g x
  map_add' _ _ := funext fun _ => sum_add_distrib
  map_smul' _ _ := funext fun _ => by simp [mul_sum]

/-- Twice the nodes and twice the independent cycles are no more than the half-edges when some
cycle is outside the span of the independent ones. -/
theorem two_mul_card_add_le (node : H → P) (flip : H → H) (hflip : Function.Involutive flip)
    (hne : ∀ x, flip x ≠ x)
    (hconn : ∀ p q : P, Relation.EqvGen (fun a b => ∃ x, node x = a ∧ node (flip x) = b) p q)
    (z : V → H → ℚ) (f : H → ℚ) (hzflip : ∀ v x, z v (flip x) = -z v x)
    (hznode : ∀ v, nodeSum node (z v) = 0) (hzind : LinearIndependent ℚ z)
    (hfflip : ∀ x, f (flip x) = -f x) (hfnode : nodeSum node f = 0)
    (hf : f ∉ Submodule.span ℚ (Set.range z)) :
    2 * Fintype.card P + 2 * Fintype.card V ≤ Fintype.card H := by
  classical
  let W : Submodule ℚ (H → ℚ) :=
    { carrier := {g | ∀ x, g (flip x) = -g x}
      zero_mem' := fun _ => by simp
      add_mem' := fun ha hb x => by simp [ha x, hb x, add_comm]
      smul_mem' := fun c _ ha x => by simp [ha x] }
  -- one half of every edge
  obtain ⟨num⟩ : Nonempty (H ↪ ℕ) := ⟨(Fintype.equivFin H).toEmbedding.trans Fin.valEmbedding⟩
  let E := {x : H // num x < num (flip x)}
  have hE : 2 * Fintype.card E = Fintype.card H := by
    have e : {x : H // ¬num x < num (flip x)} ≃ E :=
      (hflip.toPerm flip).subtypeEquiv fun x => by
        rw [Function.Involutive.coe_toPerm, hflip x]
        have : num x ≠ num (flip x) := fun h => hne x (num.injective h).symm
        omega
    have := Fintype.card_congr (Equiv.sumCompl fun x : H => num x < num (flip x))
    rw [Fintype.card_sum, Fintype.card_congr e] at this
    change Fintype.card E + Fintype.card E = _ at this
    omega
  let r : W →ₗ[ℚ] (E → ℚ) :=
    { toFun := fun g x => g.1 x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hr : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    refine Subtype.ext (funext fun x => ?_)
    by_cases hx : num x < num (flip x)
    · exact congrFun hg ⟨x, hx⟩
    · have : num x ≠ num (flip x) := fun h => hne x (num.injective h).symm
      have h := congrFun hg ⟨flip x, by rw [hflip x]; omega⟩
      simp only [r, LinearMap.coe_mk, AddHom.coe_mk, g.2 x, Pi.zero_apply, neg_eq_zero] at h
      simpa using h
  have hW : Module.finrank ℚ W ≤ Fintype.card E := by
    refine (LinearMap.finrank_le_finrank_of_injective hr).trans ?_
    rw [Module.finrank_pi]
  let d : W →ₗ[ℚ] (P → ℚ) := (nodeSum node).comp W.subtype
  -- differences of point masses are node sums of single edges
  have hrange : ∀ p q, (Pi.single p 1 - Pi.single q 1 : P → ℚ) ∈ LinearMap.range d := by
    intro p q
    induction hconn p q with
    | rel a b h =>
      obtain ⟨x, rfl, rfl⟩ := h
      refine ⟨⟨Pi.single x 1 - Pi.single (flip x) 1, fun y => ?_⟩, ?_⟩
      · simp only [Pi.sub_apply, Pi.single_apply, hflip.eq_iff]
        rw [hflip x]
        ring
      · funext a
        simp [d, nodeSum, sum_sub_distrib, Pi.single_apply, eq_comm]
    | refl => simp
    | symm a b _ ih => simpa using neg_mem ih
    | trans a b c _ _ ih ih' => simpa using add_mem ih ih'
  have hP : Fintype.card P ≤ Module.finrank ℚ (LinearMap.range d) + 1 := by
    rcases isEmpty_or_nonempty P with hP | ⟨⟨p₀⟩⟩
    · simp
    have htop : LinearMap.range d ⊔ (ℚ ∙ (Pi.single p₀ 1 : P → ℚ)) = ⊤ := by
      rw [eq_top_iff]
      intro g _
      rw [pi_eq_sum_univ g]
      refine sum_mem fun p _ => Submodule.smul_mem _ _ ?_
      have : (fun q => if p = q then (1 : ℚ) else 0) =
          (Pi.single p 1 - Pi.single p₀ 1) + Pi.single p₀ 1 := by
        funext q
        simp [Pi.single_apply, eq_comm]
      rw [this]
      exact Submodule.add_mem_sup (hrange p p₀) (Submodule.mem_span_singleton_self _)
    have h := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range d)
      (ℚ ∙ (Pi.single p₀ 1 : P → ℚ))
    rw [htop, finrank_top, Module.finrank_pi,
      finrank_span_singleton (by simp : (Pi.single p₀ 1 : P → ℚ) ≠ 0)] at h
    exact h
  have hV : Fintype.card V + 1 ≤ Module.finrank ℚ (LinearMap.ker d) := by
    let y : Option V → LinearMap.ker d := fun o =>
      o.elim ⟨⟨f, hfflip⟩, hfnode⟩ fun v => ⟨⟨z v, hzflip v⟩, hznode v⟩
    have hy : LinearIndependent ℚ y := by
      refine LinearIndependent.of_comp (W.subtype.comp (LinearMap.ker d).subtype) ?_
      exact linearIndependent_option.2 ⟨hzind, hf⟩
    simpa using hy.fintype_card_le_finrank
  have := LinearMap.finrank_range_add_finrank_ker d
  omega

end TuraevViro.RegionGraph
