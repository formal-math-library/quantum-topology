import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowStrand
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossResolution
import Canon.Lemmas.FurtherTheorems.AnnularNets.OneStrand
import Canon.Lemmas.TensorCat.CenterOfBraided

/-!
# A crossing by a half-braiding as a morphism of the tube category

The colour of the vertex at which a strand crosses another one by a half-braiding, with its first
two ends bent, is the inverse of the half-braiding with the opposite letter.

## Main results

* `RefinedNotions.StringNet.crossWord_comp_mate`: a half-braiding and its mate.
* `RefinedNotions.StringNet.crossWord_comp_bend`: the crossing with two ends bent.
* `RefinedNotions.StringNet.cutClass_letterCrossing`: the crossing on the tube.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

universe w v u

section Word

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C} {l : ι}
  (c : HalfBraiding (o l))

/-- The empty word is crossed by the identity. -/
theorem crossWord_nil : crossWord c [] = 𝟙 _ := by
  change (c.β (𝟙_ C)).hom ≫ 𝟙_ C ◁ (ρ_ (o l)).inv ≫ (λ_ _).hom = 𝟙 (o l ⊗ 𝟙_ C)
  rw [halfBraiding_unit_hom]
  monoidal

/-- **A half-braiding and its mate.** A word is crossed, and its dual, which was created beside it,
is crossed as well: together the two crossings can be pulled off. -/
theorem crossWord_comp_mate {flip : ι → ι} (P : LetterPairing o flip) (X : List ι) {L M : List ι}
    (h : X ++ [l] = (X ++ [l]) ++ ([] ++ [])) (h' : L = (X ++ [l]) ++ ((revFlip flip X ++ X) ++ []))
    (k : L = X ++ ((l :: revFlip flip X) ++ X)) (k' : M = X ++ ((revFlip flip X ++ [l]) ++ X))
    (m : M = [] ++ ((X ++ revFlip flip X) ++ (l :: X))) (m' : l :: X = [] ++ ([] ++ (l :: X))) :
    crossWord c X ≫ inWord (X ++ [l]) [] h h' (P.cup X) ≫
      inWord X X k k' (crossWord c (revFlip flip X)) ≫ inWord [] (l :: X) m m' (P.cap X) = 𝟙 _ := by
  -- the cup comes first
  have e₁ : crossWord c X ≫ inWord (X ++ [l]) [] h h' (P.cup X) =
      inWord (L' := (l :: X) ++ (revFlip flip X ++ X)) (l :: X) [] (by simp) (by simp) (P.cup X) ≫
        inWord [] (revFlip flip X ++ X) (by simp) (by simp [h']) (crossWord c X) := by
    have := inWord_swap (U := []) (W := []) (X := l :: X) (Y := X ++ [l]) (W₁ := []) [] (by simp)
      (by simp) (L := l :: X) (by simp) (L₁ := X ++ [l]) (by simp) h h' (crossWord c X) (P.cup X)
    rw [inWord_whole, castIso_refl, castIso_refl, Iso.refl_hom, Category.id_comp, Iso.refl_hom,
      Category.comp_id] at this
    refine this.trans (inWord_comp_congr _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _) <;> simp
  -- the two crossings are one
  have e₂ : inWord [] (revFlip flip X ++ X) (by simp) (by simp [h']) (crossWord c X) ≫
      inWord X X k k' (crossWord c (revFlip flip X)) =
        inWord (L := (l :: X) ++ (revFlip flip X ++ X)) [] X (by simp) (by simp [k'])
          (crossWord c (X ++ revFlip flip X)) := by
    have := congrArg (inWord (L := (l :: X) ++ (revFlip flip X ++ X)) (L' := M) [] X (by simp)
        (by simp [k']))
      (crossWord_append c X (revFlip flip X) (L := l :: (X ++ revFlip flip X))
        (M := X ++ (l :: revFlip flip X)) (by simp) (by simp) (by simp) (by simp) rfl)
    rw [castIso_refl, Iso.refl_hom, Category.id_comp, inWord_of_comp, inWord_nest,
      inWord_nest] at this
    refine Eq.trans (inWord_comp_congr _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _) this <;> simp [k]
  -- the cap passes the crossing
  have e₃ : inWord (L := (l :: X) ++ (revFlip flip X ++ X)) [] X (by simp) (by simp [k'])
      (crossWord c (X ++ revFlip flip X)) ≫ inWord [] (l :: X) m m' (P.cap X) =
        inWord (L := (l :: X) ++ (revFlip flip X ++ X)) [l] X (by simp) (by simp) (P.cap X) := by
    have := congrArg (inWord (L := (l :: X) ++ (revFlip flip X ++ X)) (L' := l :: X) [] X (by simp)
      (by simp)) (inWord_comp_crossWord c (P.cap X) (by simp) (by simp) rfl rfl)
    rw [crossWord_nil] at this
    erw [Category.comp_id] at this
    rw [inWord_of_comp, inWord_nest, inWord_nest] at this
    refine Eq.trans (inWord_comp_congr _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _)
      (this.symm.trans ?_)
    all_goals simp [k']
  rw [reassoc_of% e₁, reassoc_of% e₂, e₃]
  refine (inWord_lift [l] [] (P.zig_word X (L := X ++ ((revFlip flip X ++ X) ++ [])) (by simp) rfl
    (by simp) (by simp)) (by simp) (by simp) (by simp) (by simp) _ _ _ _).trans ?_
  simp

/-- The half-braiding before a crossing with two ends bent, where the crossing is given by a cup
and the half-braiding with the opposite letter. -/
theorem crossWord_comp_bend_of_eq {flip : ι → ι} (P : LetterPairing o flip) (b : ι)
    (v : listObj o [] ⟶ listObj o [flip l, flip b, l, b])
    (hv : P.bend [l] (V := [flip b, l, b]) rfl v =
      inWord (L' := [l, flip b, b]) [l] [] rfl rfl (P.cup [b]) ≫
        inWord (L' := [flip b, l, b]) [] [b] rfl rfl (crossWord c [flip b])) :
    crossWord c [b] ≫ P.bend [b, l] (V := [l, b]) rfl v = 𝟙 _ := by
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (crossWord_comp_mate c P [b] (L := [b, l, flip b, b])
    (M := [b, flip b, l, b]) rfl rfl rfl rfl rfl rfl)
  refine (P.bend_append (X := [b]) (Y := [l]) (V := [l, b]) (L := [flip l, flip b, l, b]) rfl rfl
    rfl rfl rfl rfl v).trans ?_
  refine (congrArg (fun z => inWord (o := o) (L := [b, l]) (L' := [b, flip b, l, b]) [b] [] rfl rfl
    z ≫ inWord (o := o) (L' := [l, b]) [] [l, b] rfl rfl (P.cap [b])) hv).trans ?_
  refine (congrArg (· ≫ inWord (o := o) (L' := [l, b]) [] [l, b] rfl rfl (P.cap [b]))
    ((inWord_of_comp [b] [] (L := [b, l]) (L'' := [b, flip b, l, b]) rfl rfl _ _).trans
      (congrArg₂ (· ≫ ·) (inWord_nest _ _ _ _ _ _ _ _ _) (inWord_nest _ _ _ _ _ _ _ _ _)))).trans ?_
  exact Category.assoc _ _ _

/-- The inverse of the half-braiding with one letter, between the letters as objects. -/
theorem splitHom_of_crossWord_comp (b : ι) {S : listObj o ([b] ++ [l]) ⟶ listObj o ([l] ++ [b])}
    (hS : crossWord c [b] ≫ S = 𝟙 _) :
    (ρ_ (o b)).inv ▷ listObj o [l] ≫ splitHom [b] [l] [l] [b] S ≫ listObj o [l] ◁ (ρ_ (o b)).hom =
      o b ◁ (ρ_ (o l)).hom ≫ (c.β (o b)).inv ≫ (ρ_ (o l)).inv ▷ o b := by
  have hc : (appIso o [b] [l]).inv ≫ S =
      listObj o [b] ◁ (ρ_ (o l)).hom ≫ (c.β (listObj o [b])).inv := by
    rw [← cancel_epi ((c.β (listObj o [b])).hom ≫ listObj o [b] ◁ (ρ_ (o l)).inv)]
    refine ((Category.assoc _ _ _).trans (Eq.trans ?_ hS)).trans ?_
    · simp [crossWord]
    · rw [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id]
  have hβ : (c.β (listObj o [b])).inv ≫ o l ◁ (ρ_ (o b)).hom =
      (ρ_ (o b)).hom ▷ o l ≫ (c.β (o b)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact c.naturality _
  have hα : (appIso o [l] [b]).hom = (ρ_ (o l)).inv ▷ listObj o [b] := by
    change o l ◁ (λ_ (o b ⊗ 𝟙_ C)).inv ≫ (α_ (o l) (𝟙_ C) (o b ⊗ 𝟙_ C)).inv =
      (ρ_ (o l)).inv ▷ (o b ⊗ 𝟙_ C)
    monoidal
  have e₁ : (ρ_ (o l)).inv ▷ (o b ⊗ 𝟙_ C) ≫ (o l ⊗ 𝟙_ C) ◁ (ρ_ (o b)).hom =
      o l ◁ (ρ_ (o b)).hom ≫ (ρ_ (o l)).inv ▷ o b := (whisker_exchange _ _).symm
  have e₂ : (ρ_ (o b)).inv ▷ (o l ⊗ 𝟙_ C) ≫ (o b ⊗ 𝟙_ C) ◁ (ρ_ (o l)).hom ≫
      (ρ_ (o b)).hom ▷ o l = o b ◁ (ρ_ (o l)).hom := by
    rw [whisker_exchange, inv_hom_whiskerRight_assoc]
  rw [splitHom, hα, reassoc_of% hc]
  simp only [Category.assoc]
  rw [e₁, reassoc_of% hβ, reassoc_of% e₂]

end Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- **The half-braiding before a crossing with two ends bent.** -/
theorem crossWord_comp_bend (Y : Center C) (a : C × Bool)
    (h : [(Y.1, false), a, (Y.1, true), opposite a] =
      revFlip opposite [opposite a, (Y.1, true)] ++ [(Y.1, true), opposite a]) :
    crossWord (o := lineLetter) (l := (Y.1, true)) Y.2 [opposite a] ≫
      linePairing.bend [opposite a, (Y.1, true)] h (letterCrossing Y a) = 𝟙 _ := by
  obtain ⟨A, _ | _⟩ := a
  · exact crossWord_comp_bend_of_eq (o := lineLetter) (l := (Y.1, true)) Y.2 linePairing (A, true) _
      ((bend_letterCrossing Y (A, false) rfl).trans (congrArg (fun z => inWord (o := lineLetter)
        (X := []) [(Y.1, true)] [] rfl rfl z ≫ _) (turnOn_false_eq_cup A)))
  · exact crossWord_comp_bend_of_eq (o := lineLetter) (l := (Y.1, true)) Y.2 linePairing (A, false)
      _ ((bend_letterCrossing Y (A, true) rfl).trans (congrArg (fun z => inWord (o := lineLetter)
        (X := []) [(Y.1, true)] [] rfl rfl z ≫ _) (turnOn_eq_cup A)))

/-- The morphism of a square with a crossing, turned so that it starts on the right of the
strand. -/
theorem squareHom_turn (Y : C) (a : C × Bool)
    (h : [(Y, true), opposite a, (Y, false), a] =
      ([(Y, true)] ++ [opposite a]) ++ oppositeLine ([opposite a] ++ [(Y, true)]))
    (h' : [(Y, false), a, (Y, true), opposite a] =
      revFlip opposite [opposite a, (Y, true)] ++ [(Y, true), opposite a])
    (c : 𝟙_ C ⟶ lineObj [(Y, false), a, (Y, true), opposite a]) :
    squareHom [opposite a] [(Y, true)] [(Y, true)] [opposite a] h
        (linePairing.turn [(Y, false), a] [(Y, true), opposite a] rfl rfl c) =
      linePairing.bend [opposite a, (Y, true)] h' c := by
  refine (squareHom_eq h (Z := [(Y, false), a]) (List.append_cancel_left
    (as := [(Y, true), opposite a]) h) (by simp [opposite, revFlip]) rfl _).trans ?_
  refine (linePairing.bend_turn_eq_bendRight linePairing_isCyclic (X := [opposite a, (Y, true)])
    (X' := [(Y, false), a]) (V := [(Y, true), opposite a])
    (L' := [(Y, false), a, (Y, true), opposite a]) (by simp [opposite, revFlip]) rfl rfl h'
    (by simp [opposite, revFlip]) _).symm.trans ?_
  exact congrArg _ (linePairing_isCyclic [(Y, false), a] [(Y, true), opposite a] rfl rfl c)

/-- **The crossing by a half-braiding on the tube**: the inverse of the half-braiding with the
letter that leaves the strand on its right. -/
theorem cutClass_letterCrossing (k : Type w) [Field k] [Preadditive C] [Linear k C] (Y : Center C)
    (a : C × Bool) (h : [(Y.1, true), opposite a, (Y.1, false), a] =
      ([(Y.1, true)] ++ [opposite a]) ++ oppositeLine ([opposite a] ++ [(Y.1, true)])) :
    cutClass k [opposite a] [(Y.1, true)] [(Y.1, true)] h (linePairing.turn [(Y.1, false), a]
        [(Y.1, true), opposite a] rfl rfl (letterCrossing Y a)) =
      Tube.mk k (lineLetter (opposite a)) (lineLetter (opposite a) ◁ (ρ_ Y.1).hom ≫
        (Y.2.β (lineLetter (opposite a))).inv ≫ (ρ_ Y.1).inv ▷ lineLetter (opposite a)) := by
  have h' : [(Y.1, false), a, (Y.1, true), opposite a] =
      revFlip opposite [opposite a, (Y.1, true)] ++ [(Y.1, true), opposite a] := by
    simp [revFlip, opposite_opposite]
  have key := crossWord_comp_bend Y a h'
  rw [cutClass, squareHom_turn Y.1 a h h']
  generalize linePairing.bend [opposite a, (Y.1, true)] h' (letterCrossing Y a) = S at key ⊢
  exact (Tube.mk_conj k (ρ_ (lineLetter (opposite a))) _).symm.trans (congrArg _
    (splitHom_of_crossWord_comp (o := lineLetter) (l := (Y.1, true)) Y.2 (opposite a) key))

end RefinedNotions.StringNet
