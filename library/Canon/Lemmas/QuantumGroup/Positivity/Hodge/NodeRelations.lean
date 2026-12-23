/-
Relations of nodes from power sums of closed forms.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Presentation.Chain
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Classes

/-!
# Relations of nodes modulo exact forms

If a map of the generators to closed two-forms sends the root of every node to the negative of the
class of a line, the relation of a node goes to an exact form as soon as the power sums of the
lines of the chain of `low` and those of the chain of the node with fewer extra lines than the
rank differ by exact forms.

* `HodgeRiemann.Configuration.map_nodeRelation_mem_of_sum_pow_sub_mem`: for any ideal.
* `HodgeRiemann.ChartAtlas.classMap_nodeRelation_mem_exactIdeal`: for exact forms.
-/

open Finset

noncomputable section

namespace HodgeRiemann

variable {Z V : Type} [Fintype Z] [DecidableEq Z] [DecidableEq V]

theorem Configuration.map_nodeRelation_mem_of_sum_pow_sub_mem (c : Configuration Z V) {R : Type*}
    [CommRing R] [Algebra ℝ R] (I : Ideal R) (φ : MvPolynomial c.Gen ℝ →+* R)
    (L : Fin c.numNodes → R) (hL : ∀ a, φ (c.nodeRoot a) = -L a) (r : Fin c.numNodes) {κ : Type*}
    {s : Finset κ} (y : κ → R) (hs : #(s) < c.nodeRank r)
    (h : ∀ n, 0 < n → ∑ a ∈ c.optChain (c.low r), L a ^ n -
      (∑ a ∈ c.chain r, L a ^ n + ∑ b ∈ s, y b ^ n) ∈ I) :
    φ (c.nodeRelation r) ∈ I := by
  let π := Ideal.Quotient.mk I
  refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
  refine c.map_nodeRelation_eq_zero_of_sum_pow_eq (π.comp φ) r (fun b => π (-y b)) hs
    fun n hn => ?_
  have hroot : ∀ a, (π.comp φ) (c.nodeRoot a) ^ n = (-1) ^ n * π (L a ^ n) := fun a => by
    rw [RingHom.comp_apply, hL a, map_neg, neg_pow, map_pow]
  have hy : ∀ b, π (-y b) ^ n = (-1) ^ n * π (y b ^ n) := fun b => by
    rw [map_neg, neg_pow, map_pow]
  simp only [hroot, hy, ← mul_sum, ← mul_add, ← map_sum, ← map_add]
  exact congrArg _ (Ideal.Quotient.eq.2 (h n hn))

namespace ChartAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {c : Configuration Z V}

/-- **The relation of a node is exact** if the power sums of the lines are equal up to exact
forms. -/
theorem classMap_nodeRelation_mem_exactIdeal {w : c.Gen → ι → (Fin d → ℂ) → Form d}
    {hw : ∀ g, w g ∈ X.closedTwoForms} (L : Fin c.numNodes → X.classForms)
    (hL : ∀ a, classMap w hw (c.nodeRoot a) = -L a) (r : Fin c.numNodes) {κ : Type*}
    {s : Finset κ} (y : κ → X.classForms) (hs : #(s) < c.nodeRank r)
    (h : ∀ n, 0 < n → ∑ a ∈ c.optChain (c.low r), L a ^ n -
      (∑ a ∈ c.chain r, L a ^ n + ∑ b ∈ s, y b ^ n) ∈ X.exactIdeal) :
    classMap w hw (c.nodeRelation r) ∈ X.exactIdeal :=
  c.map_nodeRelation_mem_of_sum_pow_sub_mem X.exactIdeal (classMap w hw).toRingHom L hL r y hs h

end ChartAtlas

end HodgeRiemann
