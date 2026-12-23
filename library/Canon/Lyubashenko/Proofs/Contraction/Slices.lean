import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationBraiding

/-!
# Families of functionals on lines of objects and words of slices

A line is a list of signed objects of a ribbon category.  A family that gives each line a morphism
to the unit is pulled back along a word of slices; words with the same value pull back alike.
Coupons are arbitrary morphisms between lines, so that duality, naturality and the distant
commutation of events are instances of the moves of sliced diagrams.

## Main definitions

* `Lyubashenko.Contraction.pullW`: a family pulled back along a word of slices.

## Main results

* `Lyubashenko.Contraction.pullW_eq_of_evalEq`: words with the same value pull back alike.
* `Lyubashenko.Contraction.evalEq_arrow_crossingLeft`,
  `Lyubashenko.Contraction.evalEq_arrow_cap`, `Lyubashenko.Contraction.evalEq_arrow_cup`:
  a morphism on one strand passes crossings, maxima and minima.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory

noncomputable section

namespace Lyubashenko.Contraction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- The object of a line of signed objects. -/
abbrev lineObj (L : List (TangleEnd C)) : C := endsObject (id : C → C) L

/-- Coupons are the morphisms between lines. -/
abbrev Box (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (s t : List (TangleEnd C)) : Type v :=
  endsObject (id : C → C) s ⟶ endsObject (id : C → C) t

/-- A coupon stands for itself. -/
def boxMap : ∀ ⦃s t : List (TangleEnd C)⦄, Box C s t → (lineObj s ⟶ lineObj t) :=
  fun _ _ f => f

/-- A slice whose coupons are morphisms between lines. -/
abbrev Sl (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :=
  Slice C (Box C)

/-- A family of morphisms to the unit, one for each line. -/
abbrev Val (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :=
  ∀ L : List (TangleEnd C), lineObj L ⟶ 𝟙_ C

/-- Two words of slices have the same value. -/
abbrev Same (w w' : List (Sl C)) : Prop := EvalEq (id : C → C) boxMap w w'

variable [HasZeroMorphisms C]

open Classical in
/-- A family pulled back along one slice; zero on the lines on which the slice does not start. -/
def pre (x : Sl C) (K : Val C) : Val C := fun L =>
  if h : x.src = L then eqToHom (congrArg lineObj h.symm) ≫ x.eval id boxMap ≫ K x.tgt else 0

/-- A family pulled back along a word of slices, the lowest first. -/
def pullW : List (Sl C) → Val C → Val C
  | [], K => K
  | x :: w, K => pre x (pullW w K)

@[simp]
theorem pullW_nil (K : Val C) : pullW [] K = K := rfl

@[simp]
theorem pullW_cons (x : Sl C) (w : List (Sl C)) (K : Val C) :
    pullW (x :: w) K = pre x (pullW w K) := rfl

theorem pullW_append : ∀ (a b : List (Sl C)) (K : Val C), pullW (a ++ b) K = pullW a (pullW b K)
  | [], _, _ => rfl
  | x :: a, b, K => congrArg (pre x) (pullW_append a b K)

/-- On the line where a word starts the pullback is the composite with the value of the word. -/
theorem pullW_of_isPath : ∀ {s t : List (TangleEnd C)} {w : List (Sl C)} (h : IsPath s w t)
    (K : Val C), pullW w K s = evalPath id boxMap w h ≫ K t
  | s, _, [], h, K => by obtain rfl := h; simp [evalPath]
  | s, t, x :: w, h, K => by
    obtain ⟨rfl, h2⟩ := h
    simp [pre, pullW_of_isPath h2 K, evalPath]

/-- Families that agree where a word ends have pullbacks that agree where it starts. -/
theorem pullW_congr {s t : List (TangleEnd C)} {w : List (Sl C)} (h : IsPath s w t) {K K' : Val C}
    (hK : K t = K' t) : pullW w K s = pullW w K' s := by
  rw [pullW_of_isPath h, pullW_of_isPath h, hK]

/-- Two words with the same value, between the same strands, pull back alike. -/
theorem pullW_eq_of_evalEq {w w' : List (Sl C)} (e : Same w w') (l r : List (TangleEnd C))
    {L t t' : List (TangleEnd C)} (h : IsPath L (w.map (Slice.whisker · l r)) t)
    (h' : IsPath L (w'.map (Slice.whisker · l r)) t') (K : Val C) :
    pullW (w.map (Slice.whisker · l r)) K L = pullW (w'.map (Slice.whisker · l r)) K L := by
  obtain ⟨rfl, he⟩ := evalEq_step id boxMap e l r h h'
  rw [pullW_of_isPath h, pullW_of_isPath h', ← he]
  simp

/-- A morphism between two signed objects as a coupon. -/
def arrow {a b : TangleEnd C} (f : endObject id a ⟶ endObject id b) : Box C [a] [b] :=
  f ▷ 𝟙_ C

/-- The slice of a morphism on one strand. -/
def arrowS (l r : List (TangleEnd C)) {a b : TangleEnd C}
    (f : endObject id a ⟶ endObject id b) : Sl C :=
  ⟨l, .coupon (arrow f), r⟩

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
@[simp]
theorem src_arrowS (l r : List (TangleEnd C)) {a b : TangleEnd C}
    (f : endObject id a ⟶ endObject id b) : (arrowS l r f).src = l ++ a :: r := rfl

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
@[simp]
theorem tgt_arrowS (l r : List (TangleEnd C)) {a b : TangleEnd C}
    (f : endObject id a ⟶ endObject id b) : (arrowS l r f).tgt = l ++ b :: r := rfl

/-- The slice of a morphism on a strand that points up. -/
def upS (l r : List (TangleEnd C)) {A B : C} (g : A ⟶ B) : Sl C :=
  arrowS l r (a := (A, true)) (b := (B, true)) g

/-- The slice of the mate of a morphism on a strand that points down. -/
def downS (l r : List (TangleEnd C)) {A B : C} (g : A ⟶ B) : Sl C :=
  arrowS l r (a := (B, false)) (b := (A, false)) (rightAdjointMate g)

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
@[simp]
theorem src_upS (l r : List (TangleEnd C)) {A B : C} (g : A ⟶ B) :
    (upS l r g).src = l ++ (A, true) :: r := rfl

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
@[simp]
theorem tgt_upS (l r : List (TangleEnd C)) {A B : C} (g : A ⟶ B) :
    (upS l r g).tgt = l ++ (B, true) :: r := rfl

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
@[simp]
theorem src_downS (l r : List (TangleEnd C)) {A B : C} (g : A ⟶ B) :
    (downS l r g).src = l ++ (B, false) :: r := rfl

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
@[simp]
theorem tgt_downS (l r : List (TangleEnd C)) {A B : C} (g : A ⟶ B) :
    (downS l r g).tgt = l ++ (A, false) :: r := rfl

omit [HasZeroMorphisms C] in
/-- A morphism on the left strand passes through a crossing. -/
theorem evalEq_arrow_crossingLeft {a a' : TangleEnd C} (f : endObject id a ⟶ endObject id a')
    (b : TangleEnd C) (o : Bool) :
    Same [arrowS [] [b] f, ⟨[], .crossing a' b o, []⟩]
      [⟨[], .crossing a b o, []⟩, arrowS [b] [] f] := by
  refine ⟨[a, b], [b, a'], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  change 𝟙 (endsObject id [a, b]) ≫ Slice.eval id boxMap (arrowS [] [b] f) ≫
      𝟙 (endsObject id [a', b]) ≫ Slice.eval id boxMap ⟨[], .crossing a' b o, []⟩ ≫
      𝟙 (endsObject id [b, a']) =
    𝟙 (endsObject id [a, b]) ≫ Slice.eval id boxMap ⟨[], .crossing a b o, []⟩ ≫
      𝟙 (endsObject id [b, a]) ≫ Slice.eval id boxMap (arrowS [b] [] f) ≫
      𝟙 (endsObject id [b, a'])
  simp only [arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, crossingMap,
    Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
    tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  cases o
  · calc
      _ = 𝟙 _ ⊗≫ (f ▷ endObject id b ≫
            (β_ (endObject id b) (endObject id a')).inv) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [BraidedCategory.braiding_inv_naturality_left]; monoidal
  · calc
      _ = 𝟙 _ ⊗≫ (f ▷ endObject id b ≫
            (β_ (endObject id a') (endObject id b)).hom) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [BraidedCategory.braiding_naturality_left]; monoidal

omit [HasZeroMorphisms C] in
/-- A morphism on the right strand passes through a crossing. -/
theorem evalEq_arrow_crossingRight {b b' : TangleEnd C} (f : endObject id b ⟶ endObject id b')
    (a : TangleEnd C) (o : Bool) :
    Same [arrowS [a] [] f, ⟨[], .crossing a b' o, []⟩]
      [⟨[], .crossing a b o, []⟩, arrowS [] [a] f] := by
  simpa [passRight, arrowS, Slice.whisker] using evalEq_slide id boxMap (arrow f) a o

omit [HasZeroMorphisms C] in
/-- A morphism on one end of a maximum passes to the other end as its mate. -/
theorem evalEq_arrow_cap (d : Bool) {A B : C} (g : A ⟶ B) :
    Same
      [(bif d then upS [] [(B, false)] g
        else downS [] [(A, true)] g),
        ⟨[], .cap (bif d then (B, true) else (A, false)), []⟩]
      [(bif d then downS [(A, true)] [] g
        else upS [(B, false)] [] g),
        ⟨[], .cap (bif d then (A, true) else (B, false)), []⟩] := by
  cases d
  · refine ⟨[(B, false), (A, true)], [], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    change 𝟙 (endsObject id [(B, false), (A, true)]) ≫
        Slice.eval id boxMap (downS [] [(A, true)] g) ≫
        𝟙 (endsObject id [(A, false), (A, true)]) ≫
        Slice.eval id boxMap ⟨[], .cap (A, false), []⟩ ≫ 𝟙 (endsObject id []) =
      𝟙 (endsObject id [(B, false), (A, true)]) ≫
        Slice.eval id boxMap (upS [(B, false)] [] g) ≫
        𝟙 (endsObject id [(B, false), (B, true)]) ≫
        Slice.eval id boxMap ⟨[], .cap (B, false), []⟩ ≫ 𝟙 (endsObject id [])
    simp only [upS, downS, arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, capMap, 
      Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
      tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [endObject, TangleEnd.flip]
    calc
      _ = 𝟙 _ ⊗≫ (gᘁ ▷ A ≫ ε_ A Aᘁ) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [rightAdjointMate_comp_evaluation]; monoidal
  · refine ⟨[(A, true), (B, false)], [], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    change 𝟙 (endsObject id [(A, true), (B, false)]) ≫
        Slice.eval id boxMap (upS [] [(B, false)] g) ≫
        𝟙 (endsObject id [(B, true), (B, false)]) ≫
        Slice.eval id boxMap ⟨[], .cap (B, true), []⟩ ≫ 𝟙 (endsObject id []) =
      𝟙 (endsObject id [(A, true), (B, false)]) ≫
        Slice.eval id boxMap (downS [(A, true)] [] g) ≫
        𝟙 (endsObject id [(A, true), (A, false)]) ≫
        Slice.eval id boxMap ⟨[], .cap (A, true), []⟩ ≫ 𝟙 (endsObject id [])
    simp only [upS, downS, arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, capMap, 
      Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
      tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [endObject, TangleEnd.flip]
    calc
      _ = 𝟙 _ ⊗≫ (g ▷ (Bᘁ : C) ≫ leftEvaluation B) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [leftEvaluation_naturality]; monoidal

omit [HasZeroMorphisms C] in
/-- A morphism on one end of a minimum passes to the other end as its mate. -/
theorem evalEq_arrow_cup (d : Bool) {A B : C} (g : A ⟶ B) :
    Same
      [⟨[], .cup (bif d then (A, true) else (B, false)), []⟩,
        (bif d then upS [] [(A, false)] g
        else downS [] [(B, true)] g)]
      [⟨[], .cup (bif d then (B, true) else (A, false)), []⟩,
        (bif d then downS [(B, true)] [] g
        else upS [(A, false)] [] g)] := by
  cases d
  · refine ⟨[], [(A, false), (B, true)], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    change 𝟙 (endsObject id []) ≫ Slice.eval id boxMap ⟨[], .cup (B, false), []⟩ ≫
        𝟙 (endsObject id [(B, false), (B, true)]) ≫
        Slice.eval id boxMap (downS [] [(B, true)] g) ≫
        𝟙 (endsObject id [(A, false), (B, true)]) =
      𝟙 (endsObject id []) ≫ Slice.eval id boxMap ⟨[], .cup (A, false), []⟩ ≫
        𝟙 (endsObject id [(A, false), (A, true)]) ≫
        Slice.eval id boxMap (upS [(A, false)] [] g) ≫
        𝟙 (endsObject id [(A, false), (B, true)])
    simp only [upS, downS, arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, cupMap, 
      Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
      tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [endObject, TangleEnd.flip]
    calc
      _ = 𝟙 _ ⊗≫ (leftCoevaluation B ≫ gᘁ ▷ B) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← leftCoevaluation_naturality]; monoidal
  · refine ⟨[], [(B, true), (A, false)], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    change 𝟙 (endsObject id []) ≫ Slice.eval id boxMap ⟨[], .cup (A, true), []⟩ ≫
        𝟙 (endsObject id [(A, true), (A, false)]) ≫
        Slice.eval id boxMap (upS [] [(A, false)] g) ≫
        𝟙 (endsObject id [(B, true), (A, false)]) =
      𝟙 (endsObject id []) ≫ Slice.eval id boxMap ⟨[], .cup (B, true), []⟩ ≫
        𝟙 (endsObject id [(B, true), (B, false)]) ≫
        Slice.eval id boxMap (downS [(B, true)] [] g) ≫
        𝟙 (endsObject id [(B, true), (A, false)])
    simp only [upS, downS, arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, cupMap, 
      Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
      tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [endObject, TangleEnd.flip]
    calc
      _ = 𝟙 _ ⊗≫ (η_ A Aᘁ ≫ g ▷ (Aᘁ : C)) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← coevaluation_comp_rightAdjointMate]; monoidal

end Lyubashenko.Contraction
