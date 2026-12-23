/-
The last vertex of a contraction is paired with the contracted part.
-/
import Canon.Lemmas.StringNet.PairingSymmetry
import Canon.Lemmas.StringNet.Planar.Contraction

/-!
# The last vertex of a contraction

When all strands of a vertex lead to the contracted part, the vertex is joined to it by the nested
pairing of their legs.

## Main definitions

* `StringNet.Contraction.close`: the contraction of such a vertex.

## Main results

* `StringNet.Contraction.reverseIso_comp_eval_close`: its morphism is the nested pairing.
-/

universe v u t t'

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Map

variable {D : Type t} {ι : Type t'} {C : Type u} [Category.{v} C] [MonoidalCategory C] (L : D → C)

/-- The objects of a word of images. -/
def mapIso (S : ι → D) : ∀ l : List ι, listObj (fun x => L (S x)) l ≅ listObj L (l.map S)
  | [] => Iso.refl _
  | _ :: l => whiskerLeftIso _ (mapIso S l)

private theorem map_reverse_aux {X A W W' Z Z' Q Y T : C} (i : Q ≅ W ⊗ (Y ⊗ 𝟙_ C)) (m : W ⟶ W')
    (j : W' ⊗ (Y ⊗ A) ⟶ Z) (m' : Q ⟶ Z') (j' : Z' ⊗ A ⟶ T) (c : T ⟶ Z)
    (h : (i.hom ≫ W ◁ (ρ_ Y).hom) ▷ A ≫ (α_ _ _ _).hom ≫ m ▷ (Y ⊗ A) ≫ j = m' ▷ A ≫ j' ≫ c) :
    ((X ◁ i.hom ≫ (α_ _ _ _).inv) ≫ (X ⊗ W) ◁ (ρ_ Y).hom) ▷ A ≫ (α_ _ _ _).hom ≫
        (X ◁ m) ▷ (Y ⊗ A) ≫ (α_ _ _ _).hom ≫ X ◁ j =
      (X ◁ m') ▷ A ≫ ((α_ _ _ _).hom ≫ X ◁ j') ≫ X ◁ c := by
  calc
    _ = (α_ _ _ _).hom ≫
        X ◁ ((i.hom ≫ W ◁ (ρ_ Y).hom) ▷ A ≫ (α_ _ _ _).hom ≫ m ▷ (Y ⊗ A) ≫ j) := by
      monoidal
    _ = _ := by
      rw [h]
      monoidal

/-- The last letter of a word of images, put in front of the word behind it. -/
theorem mapIso_append_singleton (f : D → D) (d : D) (a : List D) : ∀ R : List D,
    ((appIso (fun d => L (f d)) R [d]).hom ≫ _ ◁ (ρ_ _).hom) ▷ listObj L a ≫ (α_ _ _ _).hom ≫
        (mapIso L f R).hom ▷ _ ≫ (appIso L (R.map f) (f d :: a)).inv =
      (mapIso L f (R ++ [d])).hom ▷ listObj L a ≫ (appIso L ((R ++ [d]).map f) a).inv ≫
        (castIso L (show (R ++ [d]).map f ++ a = R.map f ++ f d :: a by simp)).hom
  | [] => by
    change ((λ_ (L (f d) ⊗ 𝟙_ C)).inv ≫ 𝟙_ C ◁ (ρ_ _).hom) ▷ listObj L a ≫ (α_ _ _ _).hom ≫
      𝟙 (𝟙_ C) ▷ _ ≫ (λ_ _).hom =
        (L (f d) ◁ 𝟙 (𝟙_ C)) ▷ listObj L a ≫ ((α_ _ _ _).hom ≫ L (f d) ◁ (λ_ _).hom) ≫ 𝟙 _
    monoidal
  | x :: R => by
    rw [castIso_cons' L (f x)]
    exact map_reverse_aux _ _ _ _ _ _ (mapIso_append_singleton f d a R)

end Map

namespace Contraction

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {base : F → D}

/-- A contraction behind the word `l` read backwards. -/
def behind : ∀ (l : List D) {a b : List D} (_ : Contraction M base a b),
    Contraction M base (l.reverseAux a) (l.reverseAux b)
  | [], _, _, s => s
  | d :: l, _, _, s => behind l (s.cons d)

/-- A word is joined with the other ends of its strands, which stand in front of it. -/
def capAll : ∀ w a : List D, Contraction M base ((w.map M.flip).reverseAux (w ++ a)) a
  | [], a => refl a
  | d :: w, a => (behind (w.map M.flip) (cap d (w ++ a))).trans (capAll w a)

/-- A vertex is joined with the other ends of its strands. -/
def close (f : F) (d : D) (w a : List D) (h : walk M (base f) = d :: w) :
    Contraction M base (((d :: w).map M.flip).reverseAux a) a :=
  (behind (w.map M.flip) (join f d w a h)).trans (capAll w a)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (L : D → C)

/-- The other ends of the strands of the word `w`, in the opposite order, in front of the word
`a`. -/
def reverseIso : ∀ w a : List D,
    listObj (fun d => L (M.flip d)) w.reverse ⊗ listObj L a ≅
      listObj L ((w.map M.flip).reverseAux a)
  | [], _ => λ_ _
  | d :: w, a => whiskerRightIso (listObjReverseCons (fun d => L (M.flip d)) d w) _ ≪≫ α_ _ _ _ ≪≫
      reverseIso w (M.flip d :: a)

/-- The word in front of `a` is the word of the other ends. -/
theorem reverseIso_hom : ∀ w a : List D, (reverseIso (M := M) L w a).hom =
    (mapIso L M.flip w.reverse).hom ▷ listObj L a ≫ (appIso L (w.reverse.map M.flip) a).inv ≫
      (castIso L (show w.reverse.map M.flip ++ a = (w.map M.flip).reverseAux a by
        rw [List.reverseAux_eq, List.map_reverse])).hom
  | [], a => by
    change (λ_ _).hom = 𝟙 (𝟙_ C) ▷ listObj L a ≫ (λ_ _).hom ≫ 𝟙 _
    simp
  | d :: w, a => by
    have h := mapIso_append_singleton L M.flip d a w.reverse
    have key : ∀ (R : List D) (hR : R = w.reverse ++ [d])
        (h' : R.map M.flip ++ a = (w.map M.flip).reverseAux (M.flip d :: a)),
        ((castIso (fun d => L (M.flip d)) hR).hom ≫ (appIso _ w.reverse [d]).hom ≫
            _ ◁ (ρ_ _).hom) ▷ listObj L a ≫ (α_ _ _ _).hom ≫
              (reverseIso (M := M) L w (M.flip d :: a)).hom =
          (mapIso L M.flip R).hom ▷ listObj L a ≫ (appIso L (R.map M.flip) a).inv ≫
            (castIso L h').hom := by
      rintro _ rfl h'
      rw [reverseIso_hom w, castIso_refl, Iso.refl_hom, Category.id_comp, reassoc_of% h,
        castIso_hom_trans]
    exact key _ List.reverse_cons _

variable {e : ∀ d, L (M.flip d) ⊗ L d ⟶ 𝟙_ C} {ψ : ∀ f, 𝟙_ C ⟶ listObj L (walk M (base f))}

/-- A contraction behind a word read backwards. -/
theorem reverseIso_comp_eval_behind : ∀ (w : List D) {a b : List D} (s : Contraction M base a b),
    (reverseIso (M := M) L w a).hom ≫ (behind (w.map M.flip) s).eval L e ψ =
      _ ◁ s.eval L e ψ ≫ (reverseIso L w b).hom
  | [], a, b, s => (leftUnitor_naturality _).symm
  | d :: w, a, b, s => by
    have h := reverseIso_comp_eval_behind w (s.cons (M.flip d))
    change ((listObjReverseCons (fun d => L (M.flip d)) d w).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      (reverseIso L w (M.flip d :: a)).hom) ≫
        (behind (w.map M.flip) (s.cons (M.flip d))).eval L e ψ =
      _ ◁ _ ≫ (listObjReverseCons (fun d => L (M.flip d)) d w).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        (reverseIso L w (M.flip d :: b)).hom
    rw [Category.assoc, Category.assoc, h, eval, whisker_exchange_assoc,
      associator_naturality_right_assoc]

omit [Finite D] in
private theorem capAll_aux {B B' X Y W W' A : C} (r : B' ⟶ B ⊗ X) (i : W' ⟶ W ⊗ A)
    (c : X ⊗ Y ⟶ 𝟙_ C) (w : B ⊗ W ⟶ 𝟙_ C) :
    r ▷ (Y ⊗ W') ≫ (α_ _ _ _).hom ≫ B ◁ ((α_ _ _ _).inv ≫ c ▷ W' ≫ (λ_ _).hom) ≫ B ◁ i ≫
        (α_ _ _ _).inv ≫ w ▷ A ≫ (λ_ _).hom =
      B' ◁ (Y ◁ i ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫ (r ▷ (Y ⊗ W) ≫ nestCap c w) ▷ A ≫
        (λ_ _).hom := by
  calc
    _ = r ▷ (Y ⊗ W') ⊗≫ B ◁ (c ▷ W' ≫ 𝟙_ C ◁ i) ⊗≫ w ▷ A ⊗≫ 𝟙 _ := by monoidal
    _ = (r ▷ (Y ⊗ W') ≫ (B ⊗ X) ◁ Y ◁ i) ⊗≫ B ◁ c ▷ (W ⊗ A) ⊗≫ w ▷ A ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [← whisker_exchange, nestCap]
      monoidal

variable (p : ∀ d, ExactPairing (L d) (L (M.flip d)))

/-- The caps of a word with the other ends of its strands are the nested pairing. -/
theorem reverseIso_comp_eval_capAll (hp : ∀ d, (p d).evaluation = e d) : ∀ w a : List D,
    (reverseIso (M := M) L w (w ++ a)).hom ≫ (capAll w a).eval L e ψ =
      _ ◁ (appIso L w a).hom ≫ (α_ _ _ _).inv ≫
        wordEval L (fun d => L (M.flip d)) p w ▷ listObj L a ≫ (λ_ _).hom
  | [], a => by
    change (λ_ (listObj L a)).hom ≫ 𝟙 _ = 𝟙_ C ◁ (λ_ (listObj L a)).inv ≫ (α_ _ _ _).inv ≫
      (ρ_ (𝟙_ C)).hom ▷ listObj L a ≫ (λ_ _).hom
    monoidal
  | d :: w, a => by
    have h := reverseIso_comp_eval_capAll hp w a
    have h' := reverseIso_comp_eval_behind (e := e) (ψ := ψ) L w (cap d (w ++ a))
    change ((listObjReverseCons (fun d => L (M.flip d)) d w).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      (reverseIso L w (M.flip d :: (d :: (w ++ a)))).hom) ≫
        (behind (w.map M.flip) (cap d (w ++ a))).eval L e ψ ≫ (capAll w a).eval L e ψ = _
    rw [Category.assoc, Category.assoc, reassoc_of% h', h, eval, appIso_cons_hom, wordEval_cons, hp]
    exact capAll_aux _ _ _ _

private theorem close_aux {B B' X Y W A : C} (r : B' ⟶ B ⊗ X) (φ : 𝟙_ C ⟶ Y ⊗ W)
    (c : X ⊗ Y ⟶ 𝟙_ C) (w : B ⊗ W ⟶ 𝟙_ C) :
    r ▷ A ≫ (α_ _ _ _).hom ≫ B ◁ (contractLeg c φ ▷ A) ≫ (α_ _ _ _).inv ≫ w ▷ A ≫ (λ_ _).hom =
      B' ◁ ((λ_ A).inv ≫ φ ▷ A) ≫ (α_ _ _ _).inv ≫ (r ▷ (Y ⊗ W) ≫ nestCap c w) ▷ A ≫
        (λ_ _).hom := by
  calc
    _ = 𝟙 _ ⊗≫ (r ▷ 𝟙_ C ≫ (B ⊗ X) ◁ φ) ▷ A ⊗≫ B ◁ c ▷ (W ⊗ A) ⊗≫ w ▷ A ⊗≫ 𝟙 _ := by
      dsimp only [contractLeg]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      dsimp only [nestCap]
      monoidal

/-- **The last vertex of a contraction is joined by the nested pairing.** -/
theorem reverseIso_comp_eval_close (hp : ∀ d, (p d).evaluation = e d) (f : F) (d : D)
    (w a : List D) (h : walk M (base f) = d :: w) :
    (reverseIso (M := M) L (d :: w) a).hom ≫ (close f d w a h).eval L e ψ =
      _ ◁ ((λ_ _).inv ≫ (ψ f ≫ (castIso L h).hom) ▷ listObj L a) ≫ (α_ _ _ _).inv ≫
        wordEval L (fun d => L (M.flip d)) p (d :: w) ▷ listObj L a ≫ (λ_ _).hom := by
  have h1 := reverseIso_comp_eval_behind (e := e) (ψ := ψ) L w (join f d w a h)
  have h2 := reverseIso_comp_eval_capAll L (ψ := ψ) p hp w a
  change ((listObjReverseCons (fun d => L (M.flip d)) d w).hom ▷ _ ≫ (α_ _ _ _).hom ≫
    (reverseIso L w (M.flip d :: a)).hom) ≫
      (behind (w.map M.flip) (join f d w a h)).eval L e ψ ≫ (capAll w a).eval L e ψ = _
  rw [Category.assoc, Category.assoc, reassoc_of% h1, h2, eval, wordEval_cons, hp,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact close_aux _ _ _ _

end Contraction

end StringNet
