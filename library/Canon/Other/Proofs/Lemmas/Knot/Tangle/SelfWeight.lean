import Canon.Other.Proofs.Knot.Tangle.SlicedMove
import Canon.Other.Proofs.Lemmas.Knot.Tangle.EdgeLabellings
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.WordWrithe
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Weights of the crossings of a colour with itself

With a weight for each label, a word of slices has the product over the crossings of two strands
of one label of the weight to the sign. The Turaev moves keep this product, a curl changes it by
one factor, and on a numbered diagram it is the product of the weights to the framing numbers.

## Main results

* `Canon.SlicedTangle.Move.selfWeight_eq`
* `Canon.SlicedTangle.IsNumberedDiagram.selfWeight_eq`
-/

noncomputable section

namespace Canon.SlicedTangle

universe u v

variable {κ : Type u} {G : Type v} [CommGroup G] (θ : κ → G)

open Classical in
/-- The weight to the sign at a crossing of a label with itself, one elsewhere. -/
def Slice.selfFactor (x : Slice κ (NoCoupon κ)) : G :=
  match x.gen with
  | .crossing a b o => if a.1 = b.1 then θ a.1 ^ (if crossingIsPositive a b o then (1 : ℤ) else -1)
      else 1
  | _ => 1

/-- The product of the weights to the signs over the crossings of a label with itself. -/
def selfWeight (w : List (Slice κ (NoCoupon κ))) : G := (w.map (Slice.selfFactor θ)).prod

/-- Concatenation multiplies the weights. -/
@[simp]
theorem selfWeight_append (w w' : List (Slice κ (NoCoupon κ))) :
    selfWeight θ (w ++ w') = selfWeight θ w * selfWeight θ w' := by
  simp [selfWeight]

/-- Vertical strands do not change the weight. -/
@[simp]
theorem selfWeight_whisker (w : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) :
    selfWeight θ (w.map (Slice.whisker · l r)) = selfWeight θ w := by
  rw [selfWeight, List.map_map]; rfl

/-- The weight of a product of weights. -/
theorem selfWeight_mul (θ θ' : κ → G) : ∀ w : List (Slice κ (NoCoupon κ)),
    selfWeight (θ * θ') w = selfWeight θ w * selfWeight θ' w
  | [] => (one_mul _).symm
  | x :: w => by
    simp only [selfWeight, List.map_cons, List.prod_cons]
    rw [← selfWeight, ← selfWeight, ← selfWeight, selfWeight_mul θ θ' w, mul_mul_mul_comm]
    refine congrArg (· * _) ?_
    obtain ⟨l, gen, r⟩ := x
    cases gen with
    | crossing a b o =>
      by_cases h : a.1 = b.1 <;> cases hp : crossingIsPositive a b o <;>
        simp [Slice.selfFactor, h, hp, mul_comm]
    | coupon box => exact nomatch box
    | _ => simp [Slice.selfFactor]

/-- The Turaev moves keep the weight. -/
theorem Move.selfWeight_eq {w w' : List (Slice κ (NoCoupon κ))} (m : Move w w') :
    selfWeight θ w = selfWeight θ w' := by
  classical
  cases m with
  | interchange g h k =>
    simp only [selfWeight, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Slice.selfFactor, mul_one]
    exact mul_comm _ _
  | curl a o =>
    obtain ⟨_, d⟩ := a
    cases d <;> cases o <;>
      simp [selfWeight, Slice.selfFactor, crossingIsPositive, TangleEnd.flip]
  | crossingPair a b o =>
    obtain ⟨x, d⟩ := a
    obtain ⟨y, d'⟩ := b
    by_cases h : x = y
    · subst h
      cases d <;> cases d' <;> cases o <;> simp [selfWeight, Slice.selfFactor, crossingIsPositive]
    · simp [selfWeight, Slice.selfFactor, h, Ne.symm h]
  | slideCup x a o | slideCap x a o =>
    obtain ⟨u, d⟩ := a
    obtain ⟨v, d'⟩ := x
    by_cases h : u = v
    · subst h
      cases d <;> cases d' <;> cases o <;>
        simp [selfWeight, Slice.selfFactor, crossingIsPositive, TangleEnd.flip]
    · simp [selfWeight, Slice.selfFactor, Ne.symm h, TangleEnd.flip]
  | triangle a b c =>
    simp only [selfWeight, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Slice.selfFactor]
    ac_rfl
  | zigzagLeft a | zigzagRight a => simp [selfWeight, Slice.selfFactor]

/-- For one label the weight is the power to the writhe. -/
theorem selfWeight_unit (g : G) : ∀ w : List (Slice Unit (NoCoupon Unit)),
    selfWeight (fun _ => g) w = g ^ wordWrithe w
  | [] => by simp [selfWeight, wordWrithe]
  | x :: w => by
    rw [selfWeight, List.map_cons, List.prod_cons, ← selfWeight, selfWeight_unit g w,
      wordWrithe, wordWrithe, List.map_cons, List.sum_cons, zpow_add]
    obtain ⟨l, gen, r⟩ := x
    cases gen with
    | coupon box => exact nomatch box
    | _ => simp [Slice.selfFactor, Slice.crossingSign]

open Classical in
/-- The factor of a pair of labels and a sign. -/
def labelFactor (p : Option (κ × κ)) (s : Bool) : G :=
  match p with
  | some (a, b) => if a = b then θ a ^ (if s then (1 : ℤ) else -1) else 1
  | none => 1

/-- Adding a word to a code multiplies the factors of its crossings by the weight of the word. -/
theorem prod_labelFactor_addWord {s : List (TangleEnd κ)} : ∀ {t u : List (TangleEnd κ)}
    (w : List (Slice κ (NoCoupon κ))) (h : IsPath t w u) (p : PartialCode s t)
    (P : List (κ × κ)), P.length = p.1 →
    (∏ i : Fin (p.addWord w h).1,
        labelFactor θ ((P ++ w.filterMap Slice.crossingLabels)[i.1]?) ((p.addWord w h).2.1 i)) =
      (∏ i : Fin p.1, labelFactor θ (P[i.1]?) (p.2.1 i)) * selfWeight θ w
  | _, _, [], h, p, P, hP => by
    subst h
    simp [selfWeight, PartialCode.addWord]
    rfl
  | _, _, x :: w, h, p, P, hP => by
    classical
    obtain ⟨l, g, r⟩ := x
    obtain ⟨rfl, h'⟩ := h
    have hlen := PartialCode.fst_addSlice ⟨l, g, r⟩ p
    have ih := prod_labelFactor_addWord w h' (PartialCode.addSlice ⟨l, g, r⟩ p)
      (P ++ [(⟨l, g, r⟩ : Slice κ (NoCoupon κ))].filterMap Slice.crossingLabels)
      (by rw [List.length_append, hP, hlen])
    rw [List.append_assoc, ← List.filterMap_append, List.singleton_append] at ih
    refine ih.trans ?_
    rw [selfWeight, selfWeight, List.map_cons, List.prod_cons, ← mul_assoc]
    refine congrArg (· * _) ?_
    obtain ⟨c, sign, n, σ⟩ := p
    cases g with
    | coupon box => exact nomatch box
    | crossing a b o =>
      refine (Fin.prod_univ_castSucc (n := c) _).trans ?_
      simp only [PartialCode.addSlice, PartialCode.addCrossing, Slice.crossingLabels,
        Slice.selfFactor, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
        List.filterMap_cons, List.filterMap_nil]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [List.getElem?_append_left (lt_of_lt_of_eq i.2 hP.symm)]
      · rw [List.getElem?_append_right (le_of_eq hP)]
        obtain rfl : c = P.length := hP.symm
        cases o <;> simp only [Nat.sub_self, List.getElem?_cons_zero, labelFactor, if_true,
          Bool.false_eq_true, if_false] <;> split_ifs <;> simp_all
    | cup a | cap a =>
      refine Eq.trans ?_ (mul_one _).symm
      exact Finset.prod_congr rfl fun i _ =>
        congrArg (fun Q : List (κ × κ) => labelFactor θ (Q[i.1]?) _) (List.append_nil P)

/-- On a numbered diagram the weight is the product of the weights to the framing numbers. -/
theorem IsNumberedDiagram.selfWeight_eq {F : SpatialFramedLink}
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (h : d.IsNumberedDiagram) (θ : Fin F.numComponents → G) :
    selfWeight θ d.slices = ∏ j, θ j ^ F.framingNumber j := by
  classical
  have key := prod_labelFactor_addWord θ d.slices d.isPath (PartialCode.initial []) [] rfl
  rw [show (∏ i : Fin (PartialCode.initial ([] : List (TangleEnd (Fin F.numComponents)))).1,
      labelFactor θ ([][i.1]?) ((PartialCode.initial []).2.1 i)) = 1 from Fin.prod_univ_zero _,
    one_mul] at key
  refine key.symm.trans ?_
  change ∏ c : Fin d.linkDiagram.numCrossings,
    labelFactor θ (d.crossingLabels[c.1]?) (d.linkDiagram.isPositive c) = _
  simp only [h.framingNumber_eq]
  have hz : ∀ (x : G) (g : Fin d.linkDiagram.numCrossings → ℤ),
      x ^ ∑ i, g i = ∏ i, x ^ g i := fun x g =>
    map_prod (zpowersHom G x) (fun i => Multiplicative.ofAdd (g i)) Finset.univ
  simp only [hz]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun c _ => ?_
  obtain ⟨p, hp⟩ : ∃ p, d.crossingLabels[c.1]? = some p :=
    ⟨_, List.getElem?_eq_getElem (by rw [length_crossingLabels]; exact c.2)⟩
  obtain ⟨a, b⟩ := p
  rw [hp, labelFactor]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, Finset.prod_eq_single a (fun j _ hj => by simp [Ne.symm hj])
      (fun hj => absurd (Finset.mem_univ a) hj)]
    simp [LinkDiagram.sign]
  · rw [if_neg hab, Finset.prod_eq_one]
    intro j _
    rw [if_neg fun e => hab ?_, zpow_zero]
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ Option.some.inj e
    rfl

end Canon.SlicedTangle
