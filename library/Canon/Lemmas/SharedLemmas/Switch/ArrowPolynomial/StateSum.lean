import Canon.Lemmas.SharedLemmas.Switch.ArrowPolynomial.PartialStates
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Virtual.Arrow.DiagramLoops

/-!
# The arrow polynomial as a sum over partial states

The states of a virtual diagram are the partial states that leave alone its virtual crossings and
no others. On a diagram with a component the arrow polynomial, times the value `d` of a circle, is
the sum of their terms, and each term is read off from the loops.

## Main definitions

* `partialStates`: the partial states that leave given crossings alone.
* `stateTerm`: the term of a partial state.

## Main results

* `C_delta_mul_arrowBracket`: the arrow polynomial as a sum.
* `arrowBracket_eq_C_mul`: the comparison of two arrow polynomials.
-/

open Diagram Finset LaurentPolynomial Virtual Virtual.Arrow

namespace SharedLemmas.ArrowPolynomial

/-- The product over the loops of `d K_n`, from the numbers `2 n` of the loops in both
directions. -/
noncomputable def loopWeight (m : Multiset ℕ) : MvPolynomial ℕ+ ℤ[T;T⁻¹] :=
  loopProduct (fun n => MvPolynomial.C delta * Virtual.loopValue (n / 2)) m

/-- Circles without cusps. -/
theorem loopWeight_add_replicate (m : Multiset ℕ) (k : ℕ) :
    loopWeight (m + Multiset.replicate (2 * k) 0) = MvPolynomial.C delta ^ k * loopWeight m := by
  rw [loopWeight, loopProduct_add_replicate]
  simp [loopWeight, Virtual.loopValue]

section PartialStates

variable {D D' : PD}

/-- The power of `A` that a splice contributes. -/
def spliceExponent (κ : Option Bool) : ℤ := κ.elim 0 fun b => if b then -1 else 1

/-- The term of a partial state: `A` to the number of `A`-smoothings less that of `B`-smoothings,
times `d K_n` for each loop. -/
noncomputable def stateTerm (o : D.Orientation) (t : D.Crossing → Option Bool) :
    MvPolynomial ℕ+ ℤ[T;T⁻¹] :=
  MvPolynomial.C (T (∑ c, spliceExponent (t c))) * loopWeight (loopNumbers o t)

/-- The partial states that leave alone the crossings marked by `v` and no others. -/
def partialStates (v : D.Crossing → Bool) : Finset (D.Crossing → Option Bool) :=
  univ.filter fun t => ∀ c, (t c).isNone = v c

/-- A partial state has no loop exactly if the diagram has no component. -/
theorem loopNumbers_eq_zero_iff (o : D.Orientation) (t : D.Crossing → Option Bool) :
    loopNumbers o t = 0 ↔ D.numComponentsB = 0 := by
  have h : IsEmpty D.Dart ↔ D.numCrossings = 0 := by
    rw [← Fintype.card_eq_zero_iff, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    omega
  rw [D.numComponents_eq_zero_iff, loopNumbers, loopSums, add_eq_zero, cycleSums,
    Multiset.map_eq_zero, Finset.val_eq_zero, Finset.image_eq_empty, Finset.univ_eq_empty_iff, h,
    ← Multiset.card_eq_zero, Multiset.card_replicate, mul_eq_zero, or_iff_right two_ne_zero]

end PartialStates

variable (X : OrientedDiagram)

/-- A state smooths the classical crossings and leaves the virtual ones alone. -/
def partialState (s : X.State) (c : X.code.Crossing) : Option Bool :=
  if h : X.isVirtual c = false then some (s ⟨c, h⟩) else none

/-- The splices of a state. -/
theorem splice_partialState (s : X.State) : splice (partialState X s) = X.smoothPerm s := by
  ext1 d
  show (partialState X s d.1).elim _ _ = X.smooth s d
  unfold partialState LinkDiagram.smooth
  split <;> rfl

/-- The term of a state, read off from its loops. -/
theorem C_pow_mul_stateValue (s : X.State) :
    MvPolynomial.C (delta ^ X.numCircles s) * X.stateValue s =
      loopWeight (loopNumbers X.orientation (partialState X s)) := by
  rw [X.C_pow_numCircles_mul_stateValue, loopNumbers, loopWeight_add_replicate, splice_partialState]
  rfl

/-- Every state of a diagram with a component has a loop. -/
theorem one_le_numCircles (hX : 0 < X.code.numComponentsB) (s : X.State) :
    1 ≤ X.numCircles s := by
  have h := congrArg Multiset.card (X.loopSums_eq_arrowNumbers s)
  rw [loopSums, card_cycleSums, Multiset.card_add, Multiset.card_map] at h
  by_contra hs
  refine hX.ne' ((loopNumbers_eq_zero_iff X.orientation (partialState X s)).1 ?_)
  have hs' : numCycles (X.smoothPerm s * X.code.edgePerm) / 2 + X.code.loops = 0 :=
    Nat.lt_one_iff.1 (not_le.1 hs)
  rw [loopNumbers, loopSums, ← Multiset.card_eq_zero, Multiset.card_add, card_cycleSums,
    Multiset.card_replicate, splice_partialState]
  omega

/-- The arrow polynomial of a diagram with a component, times `d`, is the sum of the terms of the
states. -/
theorem C_delta_mul_arrowBracket (hX : 0 < X.code.numComponentsB) :
    MvPolynomial.C delta * X.arrowBracket =
      ∑ t ∈ partialStates X.isVirtual, stateTerm X.orientation t := by
  rw [OrientedDiagram.arrowBracket, mul_sum]
  refine sum_bij (fun s _ => partialState X s) (fun s _ => ?_) (fun s _ s' _ h => ?_)
    (fun t ht => ?_) fun s _ => ?_
  · refine mem_filter.2 ⟨mem_univ _, fun c => ?_⟩
    unfold partialState
    split <;> simp_all
  · funext c
    have hc := congrFun h c.1
    rw [partialState, partialState, dif_pos c.2, dif_pos c.2] at hc
    exact Option.some.inj hc
  · have ht' := (mem_filter.1 ht).2
    refine ⟨fun c => (t c.1).getD false, mem_univ _, funext fun c => ?_⟩
    have hc := ht' c
    unfold partialState
    split <;> cases h : t c <;> simp_all
  · have hexp : X.stateExponent s = ∑ c, spliceExponent (partialState X s c) := by
      have h₁ : ∀ c : X.ClassicalCrossing, partialState X s c = some (s c) := fun c => dif_pos c.2
      have h₂ : ∀ c : {c // ¬X.isVirtual c = false}, partialState X s c = none :=
        fun c => dif_neg c.2
      rw [← Fintype.sum_subtype_add_sum_subtype fun c => X.isVirtual c = false]
      simp only [h₁, h₂, spliceExponent, Option.elim, sum_const_zero, add_zero, sum_ite, sum_const,
        nsmul_eq_mul, mul_neg, mul_one, Bool.not_eq_true]
      rw [LinkDiagram.stateExponent, neg_add_eq_sub]
    rw [stateTerm, ← hexp, ← C_pow_mul_stateValue,
      ← Nat.sub_add_cancel (one_le_numCircles X hX s), Nat.add_sub_cancel, pow_succ, map_mul,
      map_mul]
    ring

variable {X} in
/-- Two arrow polynomials are compared by their sums over states. -/
theorem arrowBracket_eq_C_mul {Y : OrientedDiagram} (hX : 0 < X.code.numComponentsB)
    (hY : 0 < Y.code.numComponentsB) {k : ℤ[T;T⁻¹]}
    (h : ∑ t ∈ partialStates Y.isVirtual, stateTerm Y.orientation t =
      MvPolynomial.C k * ∑ t ∈ partialStates X.isVirtual, stateTerm X.orientation t) :
    Y.arrowBracket = MvPolynomial.C k * X.arrowBracket := by
  have hδ : delta ≠ 0 := fun h => by
    simpa [delta] using congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 2) h
  refine mul_left_cancel₀ ((map_ne_zero_iff _ (MvPolynomial.C_injective ℕ+ _)).2 hδ) ?_
  rw [C_delta_mul_arrowBracket Y hY, h, ← C_delta_mul_arrowBracket X hX, mul_left_comm]

end SharedLemmas.ArrowPolynomial
