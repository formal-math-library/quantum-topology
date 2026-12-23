import Canon.WFoam.Expansion
import Canon.Lemmas.WFoam.ArrowCoproductJuxt
import Canon.Lemmas.WFoam.ArrowCoproductRel

/-!
# The coproduct of arrow diagrams descends to the space of arrow diagrams

The part of the coproduct of arrow diagrams with `p` arrows in the first factor
(`WFoamB.ArrowSpace.split`), extended linearly to formal combinations of arrow diagrams and
read in the tensor square of the space of arrow diagrams, vanishes on every combination that is
zero in the space of arrow diagrams (`WFoamB.ArrowSpace.sum_split_eq_zero_of_mem_ideal`). Hence
it takes the same value on any two combinations with the same class
(`WFoamB.ArrowSpace.sum_split_eq_of_mk_eq`): the coproduct of an element of the space of arrow
diagrams does not depend on the combination of diagrams that represents it.

The combinations on which every part of the coproduct vanishes contain the relations
(`WFoamB.ArrowSpace.splitLin_rel`) and form a stable subspace
(`WFoamB.ArrowSpace.stable_iInf_ker_splitLin`), so they contain the subspace that is divided
out.
-/

namespace WFoamB

open Diagram TensorProduct

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- Every part of the coproduct vanishes on the combinations of arrow diagrams that are zero in
the space of arrow diagrams. -/
theorem splitLin_eq_zero_of_mem_ideal (p : ℕ) {x : Diagram Unit →₀ K} (hx : x ∈ ideal K o) :
    splitLin K o p x = 0 := by
  have h : ideal K o ≤ ⨅ p, LinearMap.ker (splitLin K o p) :=
    sInf_le ⟨fun r hr => by
      rw [SetLike.mem_coe, Submodule.mem_iInf]
      exact fun p => LinearMap.mem_ker.2 (splitLin_rel K o p hr), stable_iInf_ker_splitLin K o⟩
  exact LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 (h hx) p)

/-- On a combination of valid diagrams, the part of the coproduct with `p` arrows in the first
factor is the sum of the coproducts of its diagrams. -/
theorem splitLin_eq_sum_split (p : ℕ) {x : Diagram Unit →₀ K} (hx : ∀ d ∈ x.support, d.Valid) :
    splitLin K o p x = x.sum fun d c => c • split K o p d := by
  unfold splitLin
  rw [Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun d hd => ?_
  rw [if_pos (hx d hd)]
  rfl

/-- The part of the coproduct with `p` arrows in the first factor, summed over a combination of
arrow diagrams that is zero in the space of arrow diagrams, vanishes in the tensor square of
the space of arrow diagrams. -/
theorem sum_split_eq_zero_of_mem_ideal (p : ℕ) {x : Diagram Unit →₀ K} (hx : x ∈ ideal K o) :
    (x.sum fun d c => c • split K o p d) = 0 := by
  rw [← splitLin_eq_sum_split K o p (ArrowFlow.mem_validSpan.1 (ArrowFlow.ideal_le_validSpan o hx))]
  exact splitLin_eq_zero_of_mem_ideal K o p hx

/-- Two combinations of arrow diagrams with the same class in the space of arrow diagrams have
the same coproduct: the part with `p` arrows in the first factor does not depend on the
combination that represents an element. -/
theorem sum_split_eq_of_mk_eq (p : ℕ) {x y : Diagram Unit →₀ K} (h : mk K o x = mk K o y) :
    (x.sum fun d c => c • split K o p d) = y.sum fun d c => c • split K o p d := by
  have h0 := sum_split_eq_zero_of_mem_ideal K o p ((Submodule.Quotient.eq _).1 h)
  rw [← Finsupp.linearCombination_apply K (v := split K o p), map_sub, sub_eq_zero] at h0
  rw [← Finsupp.linearCombination_apply K (v := split K o p), h0,
    Finsupp.linearCombination_apply]

end ArrowSpace

end WFoamB
