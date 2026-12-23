/-
The value of a cutting whose cut diagram is a diagram without coupons above a cup at the feet
of a mark.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutValue
import Canon.Lemmas.RibbonGraph.EvalLaws.Mark
import Canon.Lemmas.RibbonGraph.EvalLaws.PlugSplit
import Canon.Lemmas.RibbonGraph.EvalLaws.ValFree
import Canon.Lemmas.Tangle.Coloured.ValueCup
import Canon.Lemmas.Tangle.Coloured.ValueSlab

/-!
# The plug of a mark is a cup

Let `V` be a ribbon category. A mark of a `V`-coloured ribbon diagram is a coupon coloured by an
identity with one ribbon on each base; its plug is the coevaluation of the pairing of the colour
of the two ribbons, which is the value of a cup. So if the diagram that is left when a diagram is
cut along tails is, as a class of tangles, a diagram `E` without coupons above a cup between the
two feet of a mark, then the value of the cutting is the value of `E` with the plugs of the
other coupons put in.

* `TangleB.FramedHom.cval_of_heq_slabClass_cup`: the value of a cup between vertical strands.
* `RibbonGraphB.wordPairing_singleton`: the pairing of a word with one letter.
* `RibbonGraphB.Diagram.IsMark.plug_eq`: the plug of a mark is the value of a cup.
* `RibbonGraphB.Diagram.Cutting.val_eq_of_isComp_cup`: the value of a cutting whose cut diagram
  is a diagram above a cup at the feet of a mark.
* `RibbonGraphB.Diagram.Cutting.val_eq_freeVal_of_isComp_cup`: the case of a diagram whose only
  coupon is the mark.
-/

open CategoryTheory MonoidalCategory Set Autonomous Autonomous.WordCat

universe v u

noncomputable section

namespace TangleB.FramedHom

open RibbonCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- A class that is the class of a cup between vertical strands admits the colours of the
strands on its two lines, with one more colour twice in between on the upper line. -/
theorem admits_of_heq_slabClass_cup {v w : List Bool} {f : FramedHom v w} {L R : List Bool}
    {s : Bool} (e₁ : v = L ++ R) (e₂ : w = L ++ s :: (!s) :: R)
    (hf : HEq f (FramedHom.stacking.slabClass ⟨L, Gen.cup s, R⟩)) (X : C)
    (Lc Rc : List (C × Bool)) (hl : Lc.map Prod.snd = L) (hr : Rc.map Prod.snd = R) :
    f.Admits ((Lc ++ Rc).map Prod.fst) ((Lc ++ (X, s) :: (X, !s) :: Rc).map Prod.fst) := by
  subst e₁ e₂
  obtain rfl := eq_of_heq hf
  have : Nonempty C := ⟨𝟙_ C⟩
  refine (admits_slabClass_iff FramedHom.stacking _).2
    ⟨Lc.map Prod.fst, [], [X, X], Rc.map Prod.fst, ?_, ?_, ?_, ?_, X, rfl, rfl⟩
  · rw [List.map_append]
    rfl
  · rw [List.map_append]
    rfl
  · rw [← hl, List.length_map, List.length_map]
  · rw [← hr, List.length_map, List.length_map]

/-- **The value of a cup between vertical strands.** The value of a class without closed
components that is the class of a cup of sign `s` between vertical strands, with the cup
coloured by `X`, is the value of the cup put in between the colours of the strands on its left
and those of the strands on its right. -/
theorem cval_of_heq_slabClass_cup (hθ : TensorCat.IsRibbon θ) {v w : List Bool}
    {f : FramedHom v w} {L R : List Bool} {s : Bool} (e₁ : v = L ++ R)
    (e₂ : w = L ++ s :: (!s) :: R)
    (hf : HEq f (FramedHom.stacking.slabClass ⟨L, Gen.cup s, R⟩)) (hc : f.NoCircles) (X : C)
    (Lc Rc : List (C × Bool)) (hl : Lc.map Prod.snd = L) (hr : Rc.map Prod.snd = R)
    {vb vt : List (C × Bool)} (hvb : vb = Lc ++ Rc)
    (hvt : vt = Lc ++ (X, s) :: (X, !s) :: Rc) :
    f.cval hθ vb vt =
      (castIso signedObj hvb).hom ≫
        listWhiskerLeft signedObj Lc
          (insertMap signedObj ((valuation θ X).gen (.cup s)) Rc) ≫
            (castIso signedObj
              (show Lc ++ ([(X, s), (X, !s)] ++ Rc) = vt from hvt.symm)).hom := by
  subst e₁ e₂ hvb hvt
  obtain rfl := eq_of_heq hf
  have h : (genClass (Gen.cup s)).cval hθ [] [(X, s), (X, !s)] =
      (valuation θ X).gen (.cup s) := cval_cup hθ s X
  refine (cval_slabClass hθ ⟨L, Gen.cup s, R⟩ hc Lc [] [(X, s), (X, !s)] Rc hl hr rfl rfl
    ((admits_genClass_iff _).2 ⟨X, rfl, rfl⟩)).trans ?_
  rw [h]
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  rfl

end TangleB.FramedHom

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] in
/-- The coevaluation of a tensor product of two exact pairings, with the associators written
out. -/
private theorem coevaluation_tensor_eq {X₁ X₂ Y₁ Y₂ : V} [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] :
    η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = η_ X₁ Y₁ ≫ (ρ_ X₁).inv ▷ Y₁ ≫ (X₁ ◁ η_ X₂ Y₂) ▷ Y₁ ≫
      (α_ X₁ X₂ Y₂).inv ▷ Y₁ ≫ (α_ (X₁ ⊗ X₂) Y₂ Y₁).hom := by
  change η_ X₁ Y₁ ⊗≫ (X₁ ◁ η_ X₂ Y₂) ▷ Y₁ ⊗≫ 𝟙 _ = _
  monoidal

omit [Preadditive V] [MonoidalPreadditive V] in
/-- **The pairing of a word with one letter**: its coevaluation is the coevaluation of the
pairing of the letter, between the unitors of the products of the two one-letter words. -/
theorem wordPairing_singleton (θ : 𝟭 V ≅ 𝟭 V) (x : V × Bool) :
    (wordPairing θ [x]).coevaluation' =
      (letterPairing θ x).coevaluation' ≫
        ((ρ_ (signedObj x)).inv ⊗ₘ (ρ_ (signedObj (x.1, !x.2))).inv) := by
  let _ := letterPairing θ x
  change η_ (𝟙_ V ⊗ signedObj x) (signedObj (x.1, !x.2) ⊗ 𝟙_ V) ≫
    (listObjReverseCons x []).inv ▷ (signedObj (x.1, !x.2) ⊗ 𝟙_ V) = _
  have h₁ : (listObjReverseCons x ([] : List (V × Bool))).inv =
      𝟙_ V ◁ (ρ_ (signedObj x)).inv ≫ (λ_ (signedObj x ⊗ 𝟙_ V)).hom := by
    change (𝟙_ V ◁ (ρ_ (signedObj x)).inv ≫ (λ_ (signedObj x ⊗ 𝟙_ V)).hom) ≫ 𝟙 _ = _
    rw [Category.comp_id]
  have h₂ : η_ (𝟙_ V) (𝟙_ V) = (ρ_ (𝟙_ V)).inv := rfl
  rw [coevaluation_tensor_eq, h₁, h₂]
  monoidal

namespace Diagram

variable {A B : Boundary V}

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **The words of a mark**: the words of its two bases have one letter each, with the same
colour and opposite directions. -/
theorem IsMark.exists_baseWord_eq {W : Diagram A B} {c : Fin W.graph.coupons} {x₀ x₁ : ℝ}
    (hm : W.IsMark c x₀ x₁) :
    ∃ (X : V) (s : Bool), W.baseWord c false = [(X, s)] ∧ W.baseWord c true = [(X, !s)] := by
  obtain ⟨b, t, hb, ht, -, -, hcol, hup⟩ := hm.exists_legs
  refine ⟨W.colouring.ribbon b.1, W.graph.upward b false, ?_, ?_⟩
  · rw [baseWord, hb]
    rfl
  · have h : W.graph.upward t false = !W.graph.upward b false := by
      rw [← hup]
      unfold upward
      cases b.2 == W.graph.dir b.1 <;> rfl
    rw [baseWord, ht, List.map_singleton, ← hcol, h]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The word of the feet of a mark has two letters, with the same colour and opposite
directions. -/
theorem IsMark.exists_footWord_eq {W : Diagram A B} {c : Fin W.graph.coupons} {x₀ x₁ : ℝ}
    (hm : W.IsMark c x₀ x₁) : ∃ (X : V) (s : Bool), W.footWord c = [(X, s), (X, !s)] := by
  obtain ⟨X, s, h₀, h₁⟩ := hm.exists_baseWord_eq
  exact ⟨X, s, by rw [footWord, h₀, h₁]; rfl⟩

omit [Preadditive V] [MonoidalPreadditive V] in
/-- The plug of a coupon coloured by an identity whose bases have words of one letter each, with
the same colour and opposite directions, is the value of a cup. -/
private theorem plug_eq_gen_cup_aux (θ : 𝟭 V ≅ 𝟭 V) (X : V) (s : Bool)
    {w₀ w₁ : List (V × Bool)} (h₀ : w₀ = [(X, s)]) (h₁ : w₁ = [(X, !s)]) {S T : V}
    (hS : tensorList ((flipWord w₀).map signedObj) = S) (g : S ⟶ T)
    (hT : T = tensorList (w₁.map signedObj)) (hg : ∃ Z : V, Arrow.mk g = Arrow.mk (𝟙 Z))
    (e : [(X, s), (X, !s)] = w₀.reverse ++ w₁) :
    (wordPairing θ w₀).coevaluation' ≫
        listObj signedObj w₀.reverse ◁ ((tensorListIso signedObj (flipWord w₀)).inv ≫
          eqToHom hS ≫ g ≫ eqToHom hT ≫ (tensorListIso signedObj w₁).hom) ≫
          (appIso signedObj w₀.reverse w₁).inv =
      (valuation θ X).gen (.cup s) ≫ (castIso signedObj e).hom := by
  subst h₀ h₁ hS hT
  obtain ⟨Z, hZ⟩ := hg
  have hg' : g = 𝟙 (signedObj (X, !s)) := by
    obtain rfl : signedObj (X, !s) = Z := congrArg Comma.left hZ
    exact (Arrow.mk_inj _ _).1 hZ
  subst hg'
  have h₃ : (tensorListIso signedObj (flipWord [(X, s)])).inv ≫
      eqToHom (rfl : tensorList ((flipWord [(X, s)]).map signedObj) = _) ≫
        𝟙 (signedObj (X, !s)) ≫ eqToHom (rfl : _ = tensorList ([(X, !s)].map signedObj)) ≫
          (tensorListIso signedObj [(X, !s)]).hom = 𝟙 (listObj signedObj [(X, !s)]) := by
    change (tensorListIso signedObj [(X, !s)]).inv ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
      (tensorListIso signedObj [(X, !s)]).hom = 𝟙 _
    rw [Category.id_comp, Category.id_comp, Category.id_comp, Iso.inv_hom_id]
  refine (congrArg (fun m => (wordPairing θ [(X, s)]).coevaluation' ≫
    listObj signedObj [(X, s)].reverse ◁ m ≫
      (appIso signedObj [(X, s)].reverse [(X, !s)]).inv) h₃).trans ?_
  rw [wordPairing_singleton]
  change ((letterPairing θ (X, s)).coevaluation' ≫
      ((ρ_ (signedObj (X, s))).inv ⊗ₘ (ρ_ (signedObj (X, !s))).inv)) ≫
      (signedObj (X, s) ⊗ 𝟙_ V) ◁ 𝟙 (signedObj (X, !s) ⊗ 𝟙_ V) ≫
        (α_ (signedObj (X, s)) (𝟙_ V) (signedObj (X, !s) ⊗ 𝟙_ V)).hom ≫
          signedObj (X, s) ◁ (λ_ (signedObj (X, !s) ⊗ 𝟙_ V)).hom =
    ((letterPairing θ (X, s)).coevaluation' ≫
      signedObj (X, s) ◁ (ρ_ (signedObj (X, !s))).inv) ≫ 𝟙 _
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc]
  congr 1
  monoidal

omit [Preadditive V] [MonoidalPreadditive V] in
/-- **The plug of a mark is the value of a cup**: the coevaluation of the pairing of the colour
of its two ribbons, with the direction of the ribbon on its bottom base as sign. -/
theorem IsMark.plug_eq {W : Diagram A B} {c : Fin W.graph.coupons} {x₀ x₁ : ℝ}
    (hm : W.IsMark c x₀ x₁) (θ : 𝟭 V ≅ 𝟭 V) {X : V} {s : Bool}
    (e : [(X, s), (X, !s)] = W.footWord c) :
    W.plug θ c = (valuation θ X).gen (.cup s) ≫ (castIso signedObj e).hom := by
  obtain ⟨X', s', h₀, h₁⟩ := hm.exists_baseWord_eq
  have e' := e
  rw [footWord, h₀, h₁] at e'
  obtain ⟨rfl, rfl⟩ : X = X' ∧ s = s' := by
    have h := List.head_eq_of_cons_eq e'
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  exact plug_eq_gen_cup_aux θ X s h₀ h₁
    (congrArg tensorList (W.map_signedObj_flipWord_baseWord c)) (W.colouring.coupon c)
    (congrArg tensorList (W.map_signedObj_baseWord_true c).symm) hm.identity e

namespace Cutting

variable {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The value of a cutting whose cut diagram is a diagram above a cup at the feet of a mark.**
Let `X` be a cutting of the diagram `W`, let `c₀` be a mark of `W`, and let `σ₁` and `σ₂` be the
lists of the coupons before and after `c₀` in the order of the feet. Let `E` be a diagram
without coupons and without annular ribbons whose bottom reads as the bottom of `W` followed by
the feet of the coupons of `σ₁` and `σ₂`. If the class of the cut diagram of `X`, put on top of
the class of a cup between vertical strands that stands where the two feet of `c₀` are, is the
class of `E`, then the value of the cutting with the plugs of the coupons is the value of `E`
with the plugs of the coupons other than `c₀` put in. -/
theorem val_eq_of_isComp_cup {W : Diagram A B} (X : W.Cutting) {c₀ : Fin W.graph.coupons}
    {x₀ x₁ : ℝ} (hm : W.IsMark c₀ x₀ x₁) {σ₁ σ₂ : List (Fin W.graph.coupons)}
    (hσ : X.order = σ₁ ++ c₀ :: σ₂) {A'' : Boundary V}
    (hw : A''.colWord = A.colWord ++ W.footWords (σ₁ ++ σ₂)) (E : Diagram A'' B)
    (h0 : E.graph.coupons = 0) (hann : ∀ r, E.graph.annular r = false) (hA : A.IsCentred)
    (hA'' : A''.IsCentred) (hB : B.IsCentred) {L R : List Bool} {s : Bool}
    (hL : L.length = (A.colWord ++ W.footWords σ₁).length) (e₁ : A''.signs = L ++ R)
    (e₂ : X.bottom.signs = L ++ s :: (!s) :: R)
    (f : TangleB.FramedHom A''.signs X.bottom.signs)
    (hf : HEq f (TangleB.FramedHom.stacking.slabClass ⟨L, Gen.cup s, R⟩))
    (hcomp : f.IsComp
      (X.diagram.tangleClass X.isCut.coupons_eq_zero (X.isCut.isCentred hA) hB)
      (E.tangleClass h0 hA'' hB)) :
    X.val hθ (W.plug θ) hA hB =
      W.plugInsert (W.plug θ) (σ₁ ++ σ₂) hw ≫ E.freeVal hθ h0 hA'' hB := by
  obtain ⟨Y, t, hY⟩ := hm.exists_footWord_eq
  -- the words of the two bottoms
  have hb : X.bottom.colWord =
      (A.colWord ++ W.footWords σ₁) ++ (Y, t) :: (Y, !t) :: W.footWords σ₂ := by
    rw [X.colWord_bottom, hσ, footWords_append_cons, hY, List.append_assoc]
    rfl
  have ha : A''.colWord = (A.colWord ++ W.footWords σ₁) ++ W.footWords σ₂ := by
    rw [hw, footWords_append, List.append_assoc]
  have hb' : (A.colWord ++ W.footWords σ₁) ++ (W.footWord c₀ ++ W.footWords σ₂) =
      X.bottom.colWord := by
    rw [hb, hY]
    rfl
  -- the signs of the cup and of the strands
  have hs₂ := (X.isCut.isCentred hA).signs_eq
  rw [e₂, hb, List.map_append] at hs₂
  obtain ⟨hl, hr'⟩ := List.append_inj hs₂ (by rw [hL, List.length_map])
  obtain rfl : s = t := List.head_eq_of_cons_eq hr'
  have hr : (W.footWords σ₂).map Prod.snd = R :=
    (List.tail_eq_of_cons_eq (List.tail_eq_of_cons_eq hr')).symm
  -- the classes
  have hcE := E.noCircles_tangleClass h0 hA'' hB hann
  have hE := (TangleB.FramedHom.stacking.isComp_iff _ _ _).1 hcomp
  have hcf : f.NoCircles := (TangleB.FramedHom.stacking.noCircles_comp (hE ▸ hcE)).1
  have hAf : f.Admits (A''.colWord.map Prod.fst) (X.bottom.colWord.map Prod.fst) := by
    rw [ha, hb]
    exact TangleB.FramedHom.admits_of_heq_slabClass_cup e₁ e₂ hf Y _ _ hl.symm hr
  have key := TangleB.FramedHom.cval_of_isComp hθ hcomp hcE hAf
    (X.diagram.admits_tangleClass X.isCut.coupons_eq_zero (X.isCut.isCentred hA) hB)
    hA''.signs_eq.symm (X.isCut.isCentred hA).signs_eq.symm hB.signs_eq.symm
  have hv := TangleB.FramedHom.cval_of_heq_slabClass_cup hθ e₁ e₂ hf hcf Y _ _ hl.symm hr ha hb
  have hp := hm.plug_eq θ hY.symm
  -- the plug of the mark, put in, is the value of the cup
  have hins : ∀ {a a' Z : List (V × Bool)} (q : 𝟙_ V ⟶ listObj signedObj a) (e : a = a')
      (Lc Rc : List (V × Bool)) (e' : Lc ++ (a' ++ Rc) = Z) (e'' : Lc ++ (a ++ Rc) = Z),
      listWhiskerLeft signedObj Lc
          (insertMap signedObj (q ≫ (castIso signedObj e).hom) Rc) ≫
            (castIso signedObj e').hom =
        listWhiskerLeft signedObj Lc (insertMap signedObj q Rc) ≫
          (castIso signedObj e'').hom := by
    intro a a' Z q e Lc Rc e' e''
    subst e e'
    simp
  have hq : listWhiskerLeft signedObj (A.colWord ++ W.footWords σ₁)
        (insertMap signedObj (W.plug θ c₀) (W.footWords σ₂)) ≫ (castIso signedObj hb').hom =
      listWhiskerLeft signedObj (A.colWord ++ W.footWords σ₁)
        (insertMap signedObj ((valuation θ Y).gen (.cup s)) (W.footWords σ₂)) ≫
          (castIso signedObj (show (A.colWord ++ W.footWords σ₁) ++
            ([(Y, s), (Y, !s)] ++ W.footWords σ₂) = X.bottom.colWord from hb.symm)).hom := by
    rw [hp]
    exact hins _ hY.symm _ _ hb' _
  have hX : ∀ (σ : List (Fin W.graph.coupons)) (h : σ = σ₁ ++ c₀ :: σ₂)
      (hw' : X.bottom.colWord = A.colWord ++ W.footWords σ),
      W.plugInsert (W.plug θ) σ hw' = W.plugInsert (W.plug θ) (σ₁ ++ c₀ :: σ₂) (h ▸ hw') := by
    intro σ h hw'
    subst h
    rfl
  rw [Cutting.val_eq, hX _ hσ, W.plugInsert_append_cons (W.plug θ) σ₁ c₀ σ₂ hw _ ha hb',
    freeVal_eq, freeVal_eq, key, hv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hq]

/-- **The value of a cutting of a diagram whose only coupon is a mark.** If the class of the cut
diagram, put on top of the class of a cup between vertical strands that stands where the two
feet of the mark are, is the class of a diagram `E` without coupons and without annular ribbons
between the same boundaries, then the value of the cutting with the plug of the mark is the
value of `E`. -/
theorem val_eq_freeVal_of_isComp_cup {W : Diagram A B} (X : W.Cutting)
    {c₀ : Fin W.graph.coupons} {x₀ x₁ : ℝ} (hm : W.IsMark c₀ x₀ x₁) (hσ : X.order = [c₀])
    (E : Diagram A B) (h0 : E.graph.coupons = 0) (hann : ∀ r, E.graph.annular r = false)
    (hA : A.IsCentred) (hB : B.IsCentred) {L R : List Bool} {s : Bool}
    (hL : L.length = A.colWord.length) (e₁ : A.signs = L ++ R)
    (e₂ : X.bottom.signs = L ++ s :: (!s) :: R)
    (f : TangleB.FramedHom A.signs X.bottom.signs)
    (hf : HEq f (TangleB.FramedHom.stacking.slabClass ⟨L, Gen.cup s, R⟩))
    (hcomp : f.IsComp
      (X.diagram.tangleClass X.isCut.coupons_eq_zero (X.isCut.isCentred hA) hB)
      (E.tangleClass h0 hA hB)) :
    X.val hθ (W.plug θ) hA hB = E.freeVal hθ h0 hA hB := by
  have hw : A.colWord = A.colWord ++ W.footWords ([] ++ []) := (List.append_nil _).symm
  have h := X.val_eq_of_isComp_cup hθ hm (σ₁ := []) (σ₂ := []) hσ hw E h0 hann hA hA hB
    (by rw [hL]; exact congrArg List.length (List.append_nil _).symm) e₁ e₂ f hf hcomp
  rw [h]
  exact (congrArg (· ≫ E.freeVal hθ h0 hA hB) (W.plugInsert_nil (W.plug θ) hw)).trans
    (Category.id_comp _)

end Cutting

end Diagram

end RibbonGraphB

end
