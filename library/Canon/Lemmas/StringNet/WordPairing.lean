import Canon.Lemmas.StringNet.PairingSymmetry

/-!
# The pairing of two words of signed labels

Nested caps depend on the labels of the letters alone, and the nested caps of a word of signed
labels and those of the reversed word with the opposite signs pair two vectors alike.

## Main results

* `StringNet.heq_wordEval_map`: nested caps of the image of a word.
* `StringNet.signed_pairing_symm`: the symmetry of the pairing of signed words.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

omit [MonoidalCategory C] in
/-- Composites of morphisms that are equal up to equalities of objects. -/
theorem heq_comp {X Y Z X' Y' Z' : C} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') {f : X ⟶ Y}
    {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'} (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst hX hY hZ
  rw [eq_of_heq hf, eq_of_heq hg]

/-- Pairings along evaluations that are equal up to equalities of objects. -/
theorem pairing_congr {A B A' B' : C} (hA : A = A') (hB : B = B') {e : B ⊗ A ⟶ 𝟙_ C}
    {e' : B' ⊗ A' ⟶ 𝟙_ C} (he : HEq e e') {φ : 𝟙_ C ⟶ B} {φ' : 𝟙_ C ⟶ B'} (hφ : HEq φ φ')
    {ψ : 𝟙_ C ⟶ A} {ψ' : 𝟙_ C ⟶ A'} (hψ : HEq ψ ψ') :
    (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫ e = (λ_ (𝟙_ C)).inv ≫ (φ' ⊗ₘ ψ') ≫ e' := by
  subst hA hB
  rw [eq_of_heq he, eq_of_heq hφ, eq_of_heq hψ]

omit [MonoidalCategory C] in
/-- Morphisms that identify equal objects are equal up to equalities of objects. -/
theorem heq_eqToHom {X Y X' Y' : C} (hX : X = X') (hY : Y = Y') (h : X = Y) (h' : X' = Y') :
    HEq (eqToHom h) (eqToHom h') := by
  subst hX hY
  rfl

/-- One step of splitting a product. -/
theorem heq_whiskerLeft_assoc {X A B S A' B' S' : C} (hA : A = A') (hB : B = B') (hS : S = S')
    {f : S ⟶ A ⊗ B} {f' : S' ⟶ A' ⊗ B'} (hf : HEq f f') :
    HEq (X ◁ f ≫ (α_ X A B).inv) (X ◁ f' ≫ (α_ X A' B').inv) := by
  subst hA hB hS
  rw [eq_of_heq hf]

/-- One step of nesting caps. -/
theorem heq_nestCap {X Y R A T R' A' T' : C} (hR : R = R') (hA : A = A') (hT : T = T')
    (e : Y ⊗ X ⟶ 𝟙_ C) {a : R ⊗ A ⟶ 𝟙_ C} {a' : R' ⊗ A' ⟶ 𝟙_ C} (ha : HEq a a')
    {b : T ⟶ R ⊗ Y} {b' : T' ⟶ R' ⊗ Y} (hb : HEq b b') :
    HEq (b ▷ (X ⊗ A) ≫ nestCap e a) (b' ▷ (X ⊗ A') ≫ nestCap e a') := by
  subst hR hA hT
  rw [eq_of_heq ha, eq_of_heq hb]

variable {L : Type t} {L' : Type*} (φ : L → L')

/-- The splitting of a product along the image of a word. -/
theorem heq_appIso_map (h : L' → C) : ∀ u v : List L,
    HEq (appIso h (u.map φ) (v.map φ)).hom (appIso (fun x => h (φ x)) u v).hom
  | [], v => by
    change HEq (λ_ (listObj h (v.map φ))).inv (λ_ (listObj (fun x => h (φ x)) v)).inv
    rw [listObj_map h φ v]
  | x :: u, v => by
    have ih := heq_appIso_map h u v
    simp only [List.cons_append, appIso_cons_hom]
    exact heq_whiskerLeft_assoc (listObj_map h φ u) (listObj_map h φ v)
      ((congrArg (listObj h) List.map_append.symm).trans (listObj_map h φ (u ++ v))) ih

/-- The reversed list of the image of a word. -/
theorem heq_listObjReverseCons_map (h : L' → C) (x : L) (w : List L) :
    HEq (listObjReverseCons h (φ x) (w.map φ)).hom
      (listObjReverseCons (fun y => h (φ y)) x w).hom := by
  simp only [listObjReverseCons, Iso.trans_hom]
  refine heq_comp (by rw [← List.map_cons, ← List.map_reverse, listObj_map])
    (by rw [← List.map_reverse, show [φ x] = [x].map φ from rfl, ← List.map_append, listObj_map])
    (by rw [← List.map_reverse, listObj_map]) ?_ ?_
  · simp only [castIso, eqToIso.hom]
    exact heq_eqToHom (by rw [← List.map_cons, ← List.map_reverse, listObj_map])
      (by rw [← List.map_reverse, show [φ x] = [x].map φ from rfl, ← List.map_append,
        listObj_map]) _ _
  · have ha := heq_appIso_map φ h w.reverse [x]
    rw [List.map_reverse] at ha
    refine heq_comp (by rw [← List.map_reverse, show [φ x] = [x].map φ from rfl,
      ← List.map_append, listObj_map]) (by rw [← List.map_reverse, listObj_map])
      (by rw [← List.map_reverse, listObj_map]) ha ?_
    rw [← List.map_reverse, listObj_map]

/-- Nested caps of the image of a word are those of the word with the labels pulled back. -/
theorem heq_wordEval_map {h h' : L' → C} (r : ∀ y, ExactPairing (h y) (h' y))
    (p : ∀ x, ExactPairing (h (φ x)) (h' (φ x)))
    (hp : ∀ x, (r (φ x)).evaluation = (p x).evaluation) : ∀ w : List L,
    HEq (wordEval h h' r (w.map φ)) (wordEval (fun x => h (φ x)) (fun x => h' (φ x)) p w)
  | [] => HEq.rfl
  | x :: w => by
    rw [List.map_cons, wordEval_cons, wordEval_cons]
    have ih := heq_wordEval_map r p hp w
    have hr := heq_listObjReverseCons_map φ h' x w
    rw [hp]
    exact heq_nestCap (by rw [← List.map_reverse, listObj_map]) (listObj_map h φ w)
      (by rw [← List.map_cons, ← List.map_reverse, listObj_map]) _ ih hr

/-- Nested caps of the image of a word, for labels and pairings that agree letter by letter. -/
theorem heq_wordEval_congr {h h' : L' → C} (r : ∀ y, ExactPairing (h y) (h' y)) {g g' : L → C}
    {p : ∀ x, ExactPairing (g x) (g' x)} (hg : (fun x => h (φ x)) = g)
    (hg' : (fun x => h' (φ x)) = g') (hp : ∀ x, HEq (r (φ x)).evaluation (p x).evaluation)
    (w : List L) : HEq (wordEval h h' r (w.map φ)) (wordEval g g' p w) := by
  subst hg hg'
  exact heq_wordEval_map φ r p (fun x => eq_of_heq (hp x)) w

section Signed

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- An object with the opposite sign is in duality with the object with its sign. -/
@[instance_reducible]
def signedDualityBack : ∀ (b : Bool) (Z : C), ExactPairing (signed (!b) Z) (signed b Z)
  | true, Z => signedDuality false Z
  | false, Z => signedDuality true Z

/-- The two dualities of an object with a sign are matched. -/
theorem isMatchedPair_signedDuality : ∀ (b : Bool) (Z : C),
    IsMatchedPair (signedDuality b Z).evaluation (signedDualityBack b Z).evaluation
  | true, Z => (isMatchedPair_signed Z).1
  | false, Z => (isMatchedPair_signed Z).2

variable [Preadditive C] {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- **The pairing of two signed words is symmetric.** Two vectors pair by the nested caps of a
word as they pair, in the other order, by the nested caps of the reversed word with opposite
signs. -/
theorem signed_pairing_symm (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (s : L → Bool) (Z : L → C) (w : List L)
    (φ₁ : 𝟙_ C ⟶ listObj (fun x => signed (!s x) (Z x)) w.reverse)
    (ψ₁ : 𝟙_ C ⟶ listObj (fun x => signed (s x) (Z x)) w)
    (φ₂ : 𝟙_ C ⟶ listObj (fun x => signed (s x) (Z x)) w.reverse.reverse) (hφ : HEq φ₂ ψ₁) :
    (λ_ (𝟙_ C)).inv ≫ (φ₁ ⊗ₘ ψ₁) ≫
        wordEval (fun x => signed (s x) (Z x)) (fun x => signed (!s x) (Z x))
          (fun x => signedDuality (s x) (Z x)) w =
      (λ_ (𝟙_ C)).inv ≫ (φ₂ ⊗ₘ φ₁) ≫
        wordEval (fun x => signed (!s x) (Z x)) (fun x => signed (s x) (Z x))
          (fun x => signedDualityBack (s x) (Z x)) w.reverse := by
  rw [(isMatchedPair_wordEval (fun x => signed (s x) (Z x)) (fun x => signed (!s x) (Z x))
    (fun x => signedDuality (s x) (Z x)) (fun x => signedDualityBack (s x) (Z x))
    (fun x => isMatchedPair_signedDuality (s x) (Z x)) w).pairing_eq hunit φ₁ ψ₁]
  refine pairing_congr rfl (by rw [List.reverse_reverse]) ?_ hφ.symm HEq.rfl
  rw [backEval_eq]
  have key : ∀ (T : C) (h : listObj (fun x => signed (s x) (Z x)) w = T) {B : C}
      (e : T ⊗ B ⟶ 𝟙_ C), HEq (eqToHom h ▷ B ≫ e) e := by
    rintro T rfl B e
    simp
  simp only [castIso, eqToIso.hom]
  exact key _ (congrArg _ w.reverse_reverse.symm) _

end Signed

end StringNet
