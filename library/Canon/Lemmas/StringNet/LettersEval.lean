/-
The nested caps of a word of letters.
-/
import Canon.Lemmas.StringNet.FaceDualityTurn
import Canon.Lemmas.StringNet.FaceLetters

/-!
# The nested caps of a word of letters

The word of a face is the product of its letters, and the word of the face with the opposite
orientation is the product of the letters read backwards with the opposite signs. The two are
paired by nested caps.

## Main definitions

* `StringNet.lettersEval`: the nested caps.

## Main results

* `StringNet.lettersEval_cons`, `StringNet.lettersEval_append`: the caps of a longer word.
* `StringNet.lettersEval_pairing`: the pairing of a face in terms of letters.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The nested caps of a word of letters with the word read backwards with the opposite signs. -/
def lettersEval (l : List (Bool × C)) :
    listObj (fun p : Bool × C => signed p.1 p.2) (l.reverse.map fun p => (!p.1, p.2)) ⊗
      listObj (fun p : Bool × C => signed p.1 p.2) l ⟶ 𝟙_ C :=
  eqToHom (listObj_map (fun p : Bool × C => signed p.1 p.2) (fun p => (!p.1, p.2)) l.reverse) ▷ _ ≫
    wordEval (fun p : Bool × C => signed p.1 p.2) (fun p => signed (!p.1) p.2)
      (fun p => signedDuality p.1 p.2) l

/-- The nested caps of letters as nested caps of a word. -/
theorem heq_lettersEval (l : List (Bool × C)) :
    HEq (lettersEval l) (wordEval (fun p : Bool × C => signed p.1 p.2) (fun p => signed (!p.1) p.2)
      (fun p => signedDuality p.1 p.2) l) := by
  have key : ∀ {T T' B : C} (e : T = T') (ε : T' ⊗ B ⟶ 𝟙_ C), HEq (eqToHom e ▷ B ≫ ε) ε := by
    rintro T T' B rfl ε
    simp
  exact key _ _

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- Identified products before morphisms that are equal up to equalities of the objects. -/
theorem heq_castIso_comp {L L' : Type*} {g : L → C} {g' : L' → C} {w w₁ : List L} {w' w₁' : List L'}
    (h : w = w₁) (h' : w' = w₁') (hw : listObj g w₁ = listObj g' w₁') {Z Z' : C} (hZ : Z = Z')
    {a : listObj g w₁ ⟶ Z} {a' : listObj g' w₁' ⟶ Z'} (ha : HEq a a') :
    HEq ((castIso g h).hom ≫ a) ((castIso g' h').hom ≫ a') := by
  subst h h' hZ
  simp only [castIso_refl, Iso.refl_hom]
  exact heq_comp hw hw rfl (by rw [hw]) ha

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- A vector of a product along a word, as one along an equal word. -/
theorem exists_comp_castIso {L : Type*} (g : L → C) {w w' : List L} (h : w = w')
    (φ : 𝟙_ C ⟶ listObj g w') :
    ∃ φ₀ : 𝟙_ C ⟶ listObj g w, HEq φ₀ φ ∧ φ₀ ≫ (castIso g h).hom = φ := by
  subst h
  exact ⟨φ, .rfl, by simp⟩

/-- The caps of a word with one more letter. -/
theorem lettersEval_cons (p : Bool × C) (l : List (Bool × C)) :
    lettersEval (p :: l) = ((castIso (fun p : Bool × C => signed p.1 p.2)
        (show (p :: l).reverse.map (fun p => (!p.1, p.2)) =
          l.reverse.map (fun p => (!p.1, p.2)) ++ [(!p.1, p.2)] by simp)).hom ≫
        (appIso (fun p : Bool × C => signed p.1 p.2) (l.reverse.map fun p => (!p.1, p.2))
          [(!p.1, p.2)]).hom ≫ _ ◁ (ρ_ (signed (!p.1) p.2)).hom) ▷ _ ≫
      nestCap (signedDuality p.1 p.2).evaluation (lettersEval l) := by
  have hm := fun w : List (Bool × C) =>
    listObj_map (fun p : Bool × C => signed p.1 p.2) (fun p => (!p.1, p.2)) w
  refine eq_of_heq ((heq_lettersEval _).trans ?_)
  rw [wordEval_cons]
  refine heq_nestCap (hm _).symm rfl (hm _).symm _ (heq_lettersEval l).symm ?_
  simp only [listObjReverseCons, Iso.trans_hom, whiskerLeftIso_hom]
  have ha := heq_appIso_map (fun p : Bool × C => (!p.1, p.2)) (fun p : Bool × C => signed p.1 p.2)
    l.reverse [p]
  have hr : ∀ {Y Y' : C} (_ : Y = Y') (Z : C), HEq (Y ◁ (ρ_ Z).hom) (Y' ◁ (ρ_ Z).hom) := by
    rintro Y _ rfl Z
    rfl
  have hw : listObj (fun p : Bool × C => signed (!p.1) p.2) (l.reverse ++ [p]) =
      listObj (fun p : Bool × C => signed p.1 p.2)
        (l.reverse.map (fun p => (!p.1, p.2)) ++ [(!p.1, p.2)]) := by
    rw [← hm, List.map_append]
    rfl
  exact heq_castIso_comp _ _ hw (by rw [hm])
    (heq_comp hw (by rw [hm]) (by rw [hm]) ha.symm (hr (hm _).symm _))

/-- The caps of a word cut in two. -/
theorem lettersEval_append (u v : List (Bool × C)) :
    lettersEval (u ++ v) = (((castIso (fun p : Bool × C => signed p.1 p.2)
        (show (u ++ v).reverse.map (fun p => (!p.1, p.2)) =
          v.reverse.map (fun p => (!p.1, p.2)) ++ u.reverse.map fun p => (!p.1, p.2) by simp)).hom ≫
        (appIso (fun p : Bool × C => signed p.1 p.2) (v.reverse.map fun p => (!p.1, p.2))
          (u.reverse.map fun p => (!p.1, p.2))).hom) ⊗ₘ
        (appIso (fun p : Bool × C => signed p.1 p.2) u v).hom) ≫
      nestCap (lettersEval u) (lettersEval v) := by
  have hm := fun w : List (Bool × C) =>
    listObj_map (fun p : Bool × C => signed p.1 p.2) (fun p => (!p.1, p.2)) w
  refine eq_of_heq ((heq_lettersEval _).trans ?_)
  rw [wordEval_append]
  have key : ∀ {A B R R' Q Q' T T' : C} (_ : R = R') (_ : Q = Q') (_ : T = T')
      {c : T ⟶ R ⊗ Q} {c' : T' ⟶ R' ⊗ Q'} (_ : HEq c c') {S : C} (i : S ⟶ A ⊗ B)
      {a : Q ⊗ A ⟶ 𝟙_ C} {a' : Q' ⊗ A ⟶ 𝟙_ C} (_ : HEq a a')
      {b : R ⊗ B ⟶ 𝟙_ C} {b' : R' ⊗ B ⟶ 𝟙_ C} (_ : HEq b b'),
      HEq ((c ⊗ₘ i) ≫ nestCap a b) ((c' ⊗ₘ i) ≫ nestCap a' b') := by
    rintro A B R _ Q _ T _ rfl rfl rfl c _ rfl S i a _ rfl b _ rfl
    rfl
  have hw : listObj (fun p : Bool × C => signed (!p.1) p.2) (v.reverse ++ u.reverse) =
      listObj (fun p : Bool × C => signed p.1 p.2)
        (v.reverse.map (fun p => (!p.1, p.2)) ++ u.reverse.map fun p => (!p.1, p.2)) := by
    rw [← hm, List.map_append]
  exact key (hm _).symm (hm _).symm (hm _).symm (heq_castIso_comp _ _ hw (by rw [hm, hm])
    (heq_appIso_map (fun p : Bool × C => (!p.1, p.2)) (fun p : Bool × C => signed p.1 p.2)
      v.reverse u.reverse).symm) _ (heq_lettersEval u).symm (heq_lettersEval v).symm

section Face

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  (k : Type w) [Field k] [Preadditive C] [Linear k C] [IsFusion k C] {X : E → C}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {f : F}
  {φ : 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f}
  {ψ : 𝟙_ C ⟶ boundaryWord M o base.1 X f} {l : List (Bool × C)}

/-- The pairing of a face in terms of its letters. -/
theorem lettersEval_pairing (hl : faceLetters M o X base.1 f = l)
    {φ₀ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (l.reverse.map fun p => (!p.1, p.2))}
    (hφ : HEq φ₀ φ) {ψ₀ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) l} (hψ : HEq ψ₀ ψ) :
    (λ_ (𝟙_ C)).inv ≫ (φ₀ ⊗ₘ ψ₀) ≫ lettersEval l =
      faceDuality M o k X base f φ ψ • 𝟙 (𝟙_ C) := by
  subst hl
  rw [← faceDuality_spec]
  refine pairing_congr (boundaryWord_eq_letters M o X base.1 f).symm ?_
    ((heq_lettersEval _).trans (heq_wordDuality_letters M o X base f).symm) hφ hψ
  rw [boundaryWord_mirror_eq_letters, listObj_map]

/-- The pairing of a face in terms of its letters, the first one apart. -/
theorem nestCap_pairing_cons {p q : Bool × C} (hl : faceLetters M o X base.1 f = p :: l)
    {A : List (Bool × C)} (hA : (l.reverse.map fun p => (!p.1, p.2)) = A) (hq : (!p.1, p.2) = q)
    {e : signed q.1 q.2 ⊗ signed p.1 p.2 ⟶ 𝟙_ C} (he : HEq e (signedDuality p.1 p.2).evaluation)
    {φ₁ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (A ++ [q])} (hφ : HEq φ₁ φ) {W : C}
    (hW : W = listObj (fun p : Bool × C => signed p.1 p.2) l)
    {a : listObj (fun p : Bool × C => signed p.1 p.2) A ⊗ W ⟶ 𝟙_ C} (ha : HEq a (lettersEval l))
    {ψ₁ : 𝟙_ C ⟶ signed p.1 p.2 ⊗ W} (hψ : HEq ψ₁ ψ) :
    (λ_ (𝟙_ C)).inv ≫ ((φ₁ ≫ (appIso (fun p : Bool × C => signed p.1 p.2) A [q]).hom ≫
        _ ◁ (ρ_ _).hom) ⊗ₘ ψ₁) ≫ nestCap e a =
      faceDuality M o k X base f φ ψ • 𝟙 (𝟙_ C) := by
  subst hA hq hW
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq he
  obtain ⟨φ₀, h₀, h₁⟩ := exists_comp_castIso (fun p : Bool × C => signed p.1 p.2)
    (show (p :: l).reverse.map (fun p => (!p.1, p.2)) =
      l.reverse.map (fun p => (!p.1, p.2)) ++ [(!p.1, p.2)] by simp) φ₁
  rw [← lettersEval_pairing k hl (h₀.trans hφ) hψ, lettersEval_cons, ← h₁]
  simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.assoc]

/-- The pairing of a face in terms of its letters, cut in two. -/
theorem nestCap_pairing_append {l' : List (Bool × C)} (hl : faceLetters M o X base.1 f = l ++ l')
    {A A' : List (Bool × C)} (hA : (l.reverse.map fun p => (!p.1, p.2)) = A)
    (hA' : (l'.reverse.map fun p => (!p.1, p.2)) = A')
    {φ₁ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) A' ⊗
      listObj (fun p : Bool × C => signed p.1 p.2) A}
    (hφ : HEq (φ₁ ≫ (appIso (fun p : Bool × C => signed p.1 p.2) A' A).inv) φ) {W W' : C}
    (hW : W = listObj (fun p : Bool × C => signed p.1 p.2) l)
    (hW' : W' = listObj (fun p : Bool × C => signed p.1 p.2) l')
    {a : listObj (fun p : Bool × C => signed p.1 p.2) A ⊗ W ⟶ 𝟙_ C} (ha : HEq a (lettersEval l))
    {a' : listObj (fun p : Bool × C => signed p.1 p.2) A' ⊗ W' ⟶ 𝟙_ C}
    (ha' : HEq a' (lettersEval l')) {ψ₁ : 𝟙_ C ⟶ W ⊗ W'}
    {ψ₀ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (l ++ l')} (hψ₀ : HEq ψ₀ ψ)
    (hψ : HEq ψ₁ (ψ₀ ≫ (appIso (fun p : Bool × C => signed p.1 p.2) l l').hom)) :
    (λ_ (𝟙_ C)).inv ≫ (φ₁ ⊗ₘ ψ₁) ≫ nestCap a a' = faceDuality M o k X base f φ ψ • 𝟙 (𝟙_ C) := by
  subst hA hA' hW hW'
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq ha'
  obtain rfl := eq_of_heq hψ
  obtain ⟨φ₀, h₀, h₁⟩ := exists_comp_castIso (fun p : Bool × C => signed p.1 p.2)
    (show (l ++ l').reverse.map (fun p => (!p.1, p.2)) =
      l'.reverse.map (fun p => (!p.1, p.2)) ++ l.reverse.map fun p => (!p.1, p.2) by simp)
    (φ₁ ≫ (appIso (fun p : Bool × C => signed p.1 p.2) _ _).inv)
  rw [← lettersEval_pairing k hl (h₀.trans hφ) hψ₀, lettersEval_append,
    tensorHom_comp_tensorHom_assoc, ← Category.assoc φ₀, h₁, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

end Face

end StringNet
