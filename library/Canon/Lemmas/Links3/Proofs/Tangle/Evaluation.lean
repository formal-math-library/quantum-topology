/-
The two evaluations of sliced diagrams in a ribbon category agree.
-/
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.Links3.Proofs.Tangle.SlicedTangle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationCalculus
import Canon.Published3.Tangle.Evaluation

/-!
# The evaluation of sliced diagrams

The strands of a sliced diagram are coloured by objects and its coupons by morphisms of a ribbon
category.  The evaluations `Canon.SlicedTangle.eval` and `Published3.SlicedTangle.evaluation` give
it the same value, a morphism from the object of its lower row of ends to the object of its upper
row, and the objects of the rows are the same.

## Main results

* `Published3.Links.Evaluation.endObject_eq`: the object of an end.
* `Published3.Links.Evaluation.endsObject_eq`: the object of a row of ends.
* `Published3.Links.Evaluation.eval_eq`: the value of a diagram.
-/

universe u v w w'

open CategoryTheory MonoidalCategory

namespace Published3.Links.Evaluation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {I : Type w}
  (F : I → C)

/-- The objects of an end agree. -/
theorem endObject_eq (a : TangleEnd I) : Canon.endObject F a = a.toObject F := by
  obtain ⟨i, _ | _⟩ := a <;> rfl

/-- The objects of a row of ends agree. -/
theorem endsObject_eq : ∀ s : List (TangleEnd I), Canon.endsObject F s = endsObject F s
  | [] => rfl
  | a :: s => congrArg₂ (· ⊗ ·) (endObject_eq F a) (endsObject_eq s)

section Objects

variable {C : Type u} [Category.{v} C]

private theorem comp_heq {X Y Z X' Y' Z' : C} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst hX hY hZ
  rw [eq_of_heq hf, eq_of_heq hg]

private theorem eqToHom_comp_heq' {X Y Z X' Y' Z' : C} (hX : X = X') (hZ : Z = Z') (h : X = Y)
    (h' : X' = Y') {g : Y ⟶ Z} {g' : Y' ⟶ Z'} (hg : HEq g g') :
    HEq (eqToHom h ≫ g) (eqToHom h' ≫ g') := by
  subst hX hZ h h'
  rw [eq_of_heq hg]

variable [MonoidalCategory C]

private theorem leftUnitor_heq {X X' : C} (h : X = X') : HEq (λ_ X).symm (λ_ X').symm := by
  rw [h]

private theorem associator_heq {X X' A A' B B' P P' : C} (hX : X = X') (hA : A = A') (hB : B = B')
    (hP : P = P') {i : P ≅ A ⊗ B} {i' : P' ≅ A' ⊗ B'} (h : HEq i i') :
    HEq (whiskerLeftIso X i ≪≫ (α_ X A B).symm) (whiskerLeftIso X' i' ≪≫ (α_ X' A' B').symm) := by
  subst hX hA hB hP
  rw [eq_of_heq h]

private theorem whisker_heq {P P' S S' T T' Q Q' PS PS' PT PT' PSQ PSQ' PTQ PTQ' : C} (hP : P = P')
    (hS : S = S') (hT : T = T') (hQ : Q = Q') (hPS : PS = PS') (hPT : PT = PT') (hPSQ : PSQ = PSQ')
    (hPTQ : PTQ = PTQ') {i : PSQ ≅ PS ⊗ Q} {i' : PSQ' ≅ PS' ⊗ Q'} (hi : HEq i i')
    {j : PS ≅ P ⊗ S} {j' : PS' ≅ P' ⊗ S'} (hj : HEq j j') {f : S ⟶ T} {f' : S' ⟶ T'}
    (hf : HEq f f') {k : PT ≅ P ⊗ T} {k' : PT' ≅ P' ⊗ T'} (hk : HEq k k')
    {l : PTQ ≅ PT ⊗ Q} {l' : PTQ' ≅ PT' ⊗ Q'} (hl : HEq l l') :
    HEq (i.hom ≫ (j.hom ≫ P ◁ f ≫ k.inv) ▷ Q ≫ l.inv)
      (i'.hom ≫ (j'.hom ≫ P' ◁ f' ≫ k'.inv) ▷ Q' ≫ l'.inv) := by
  subst hP hS hT hQ hPS hPT hPSQ hPTQ
  rw [eq_of_heq hi, eq_of_heq hj, eq_of_heq hf, eq_of_heq hk, eq_of_heq hl]

end Objects

/-- The rebracketings of two rows side by side agree. -/
private theorem append_heq : ∀ s t : List (TangleEnd I),
    HEq (Canon.tensorListAppendIso (Canon.endObject F) s t) (endsObjectAppend F s t)
  | [], t => leftUnitor_heq (endsObject_eq F t)
  | a :: s, t => associator_heq (endObject_eq F a) (endsObject_eq F s) (endsObject_eq F t)
      (endsObject_eq F (s ++ t)) (append_heq s t)

/-- The morphisms with identities on both sides agree. -/
private theorem padEnds_heq (p q : List (TangleEnd I)) {s t s' t' : List (TangleEnd I)}
    (hs : s = s') (ht : t = t') {f : Canon.endsObject F s ⟶ Canon.endsObject F t}
    {f' : endsObject F s' ⟶ endsObject F t'} (h : HEq f f') :
    HEq (Canon.padEnds F p q f) (endsWhisker F p q f') := by
  subst hs ht
  refine (Canon.endsHom_heq F (List.append_assoc p s q) (List.append_assoc p t q)
    (Canon.padRight_padLeft F p f q)).symm.trans ?_
  exact whisker_heq (endsObject_eq F _) (endsObject_eq F _) (endsObject_eq F _)
    (endsObject_eq F _) (endsObject_eq F _) (endsObject_eq F _) (endsObject_eq F _)
    (endsObject_eq F _) (append_heq F _ _) (append_heq F _ _) h (append_heq F _ _)
    (append_heq F _ _)

variable [BraidedCategory C] [Canon.RibbonCategory C]
  {Coupon : List (TangleEnd I) → List (TangleEnd I) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd I)⦄, Coupon s t →
    (Canon.endsObject F s ⟶ Canon.endsObject F t))
  (G' : ∀ k : CouponName Coupon, endsObject F k.1 ⟶ endsObject F k.2.1)

/-- The values of the elementary tangles agree. -/
private theorem elementary_heq (hG : ∀ k : CouponName Coupon, HEq (G k.2.2) (G' k))
    (g : Canon.SlicedTangle.Generator I Coupon) :
    HEq (g.eval F G) ((elementaryEquiv g).evaluation (TensorCat.otherTwist C) F G') := by
  obtain ⟨⟨i, _ | _⟩, ⟨j, _ | _⟩, _ | _⟩ | ⟨i, _ | _⟩ | ⟨i, _ | _⟩ | box := g
  case coupon => exact hG ⟨_, _, box⟩
  all_goals rfl

/-- The values of the words of simple tangles agree. -/
private theorem path_heq (hG : ∀ k : CouponName Coupon, HEq (G k.2.2) (G' k))
    {t : List (TangleEnd I)} : ∀ (w : List (Canon.SlicedTangle.Slice I Coupon))
      {s s' : List (TangleEnd I)} (_ : s = s') (h : Canon.SlicedTangle.IsPath s w t)
      (h' : Diagram.Layered.IsPath TangleEnd.flip (fun k : CouponName Coupon => k.1)
        (fun k => k.2.1) s' (w.map simpleEquiv) t),
      HEq (Canon.SlicedTangle.evalPath F G w h)
        (wordEvaluation (TensorCat.otherTwist C) F G' (w.map simpleEquiv) h')
  | [], s, _, rfl, h, h' => by
    obtain rfl : s = t := h
    change HEq (𝟙 (Canon.endsObject F s)) (𝟙 (endsObject F s))
    rw [endsObject_eq]
  | x :: w, s, _, rfl, h, h' => by
    refine eqToHom_comp_heq' (endsObject_eq F s) (endsObject_eq F t) _ _ (comp_heq ?_ ?_
      (endsObject_eq F t) ?_ ?_)
    · exact (endsObject_eq F _).trans (congrArg (endsObject F) (bottom_simpleEquiv x).symm)
    · exact (endsObject_eq F _).trans (congrArg (endsObject F) (top_simpleEquiv x).symm)
    · exact padEnds_heq F x.left x.right (bottom_elementaryEquiv x.gen).symm
        (top_elementaryEquiv x.gen).symm (elementary_heq F G G' hG x.gen)
    · exact path_heq hG w (top_simpleEquiv x).symm h.2 h'.2

/-- **The values of a sliced diagram agree.**  The value of a diagram coloured in a ribbon category
is the official one for the twist of this category, the objects of the rows of ends being equal. -/
theorem eval_eq {s t : List (TangleEnd I)} (T : Canon.SlicedTangle I Coupon s t) :
    T.eval F G = eqToHom (endsObject_eq F s) ≫
      (slicedTangleEquiv T).evaluation (TensorCat.otherTwist C) F
        (fun k : CouponName Coupon => eqToHom (endsObject_eq F k.1).symm ≫ G k.2.2 ≫
          eqToHom (endsObject_eq F k.2.1)) ≫ eqToHom (endsObject_eq F t).symm := by
  refine eq_of_heq ((heq_eqToHom_comp_iff _ _ _).2 ((heq_comp_eqToHom_iff _ _ _).2 ?_))
  exact path_heq F G _ (fun k => (heq_eqToHom_comp_iff _ _ _).2 ((heq_comp_eqToHom_iff _ _ _).2
    HEq.rfl)) T.slices rfl T.isPath _

end Published3.Links.Evaluation
