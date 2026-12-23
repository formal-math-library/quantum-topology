/-
Strands threaded through the legs of a vertex and closed around it.
-/
import Canon.Lemmas.StringNet.ExtendedCylinderCells

/-!
# Threading followed by morphisms of the legs

A strand threaded through the legs of a vertex and closed around it (`StringNet.discDressWord`),
followed by a morphism on every leg together with the pieces of strand next to it, is the strand
passing one leg after the other.

## Main definitions and results

* `StringNet.passThread`: a strand passing the legs of a vertex one after the other.
* `StringNet.discDressWord_comp_listMap`: the comparison.
-/

universe w v u t

open CategoryTheory MonoidalCategory Autonomous

namespace StringNet

section Close

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t} {A B P S : ι → C}

/-- Threading a strand through the legs of a vertex, where it passes the leg `i` by `T i`, up to its
end, which is joined to a strand on the right of the legs. -/
def passThread (s : ι → ι) (T : ∀ i, P i ⊗ A i ⟶ B i ⊗ P (s i)) {Q : C} :
    ∀ (n : ℕ) (i : ι) (_ : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C),
      P i ⊗ (listObj A (List.iterate s i n) ⊗ Q) ⟶ listObj B (List.iterate s i n)
  | 0, i, ev => P i ◁ (λ_ Q).hom ≫ ev
  | n + 1, i, ev => P i ◁ (α_ (A i) _ Q).hom ≫ (α_ (P i) (A i) _).inv ≫
      T i ▷ (listObj A (List.iterate s (s i) n) ⊗ Q) ≫ (α_ (B i) (P (s i)) _).hom ≫
        B i ◁ passThread s T n (s i) ev

private theorem thread_zero_aux {P Q : C} (ev : P ⊗ Q ⟶ 𝟙_ C) :
    (α_ P (𝟙_ C) Q).inv ≫ ((ρ_ P).hom ≫ (λ_ P).inv) ▷ Q ≫ (α_ (𝟙_ C) P Q).hom ≫
      𝟙_ C ◁ ev ≫ (ρ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C) = P ◁ (λ_ Q).hom ≫ ev := by
  rw [Category.comp_id, ← unitors_equal, leftUnitor_naturality]
  monoidal

private theorem thread_succ_aux {P A S P' W W' P'' Q B B' : C} (κ : 𝟙_ C ⟶ S ⊗ P')
    (t : P' ⊗ W ⟶ W' ⊗ P'') (ev : P'' ⊗ Q ⟶ 𝟙_ C) (G : (P ⊗ A) ⊗ S ⟶ B) (M : W' ⟶ B') :
    (α_ P (A ⊗ W) Q).inv ≫ threadStep κ t ▷ Q ≫ (α_ _ P'' Q).hom ≫
        (((P ⊗ A) ⊗ S) ⊗ W') ◁ ev ≫ (ρ_ _).hom ≫ (G ⊗ₘ M) =
      P ◁ (α_ A W Q).hom ≫ (α_ P A (W ⊗ Q)).inv ≫
        ((ρ_ _).inv ≫ (P ⊗ A) ◁ κ ≫ (α_ _ _ _).inv ≫ G ▷ P') ▷ (W ⊗ Q) ≫ (α_ B P' _).hom ≫
          B ◁ ((α_ P' W Q).inv ≫ t ▷ Q ≫ (α_ _ P'' Q).hom ≫ W' ◁ ev ≫ (ρ_ _).hom ≫ M) := by
  have h := whisker_exchange G
    ((α_ P' W Q).inv ≫ t ▷ Q ≫ (α_ _ P'' Q).hom ≫ W' ◁ ev ≫ (ρ_ _).hom ≫ M)
  calc
    _ = 𝟙 _ ⊗≫ (P ⊗ A) ◁ κ ▷ (W ⊗ Q) ⊗≫ (((P ⊗ A) ⊗ S) ◁
        ((α_ P' W Q).inv ≫ t ▷ Q ≫ (α_ _ P'' Q).hom ≫ W' ◁ ev ≫ (ρ_ _).hom ≫ M) ≫ G ▷ B') := by
      rw [tensorHom_def', threadStep, insertCorner]
      monoidal
    _ = _ := by
      rw [h]
      monoidal

/-- Threading followed by morphisms of the legs. -/
theorem thread_comp_listMap (s : ι → ι) (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i))
    (G : ∀ i, (P i ⊗ A i) ⊗ S i ⟶ B i) (T : ∀ i, P i ⊗ A i ⟶ B i ⊗ P (s i))
    (hT : ∀ i, (ρ_ _).inv ≫ (P i ⊗ A i) ◁ κ i ≫ (α_ _ _ _).inv ≫ G i ▷ P (s i) = T i) {Q : C} :
    ∀ (n : ℕ) (i : ι) (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C),
      (α_ (P i) (listObj A (List.iterate s i n)) Q).inv ≫ thread s κ n i ▷ Q ≫
          (α_ _ (P (s^[n] i)) Q).hom ≫
          listObj (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s i n) ◁ ev ≫ (ρ_ _).hom ≫
            listMap G (List.iterate s i n) =
        passThread s T n i ev
  | 0, _, ev => thread_zero_aux ev
  | n + 1, i, ev => by
    refine (thread_succ_aux (κ i) (thread s κ n (s i)) ev (G i) (listMap G _)).trans ?_
    rw [hT i]
    exact congrArg (fun t => _ ≫ _ ≫ _ ≫ _ ≫ B i ◁ t) (thread_comp_listMap s κ G T hT n (s i) ev)

private theorem dress_none_aux {P W W' P'' Q B' : C} (cl : 𝟙_ C ⟶ P ⊗ Q) (ψ : 𝟙_ C ⟶ W)
    (t : P ⊗ W ⟶ W' ⊗ P'') (ev : P'' ⊗ Q ⟶ 𝟙_ C) (M : W' ⟶ B') :
    (cl ≫ ((ρ_ P).inv ≫ P ◁ ψ ≫ t) ▷ Q ≫ (α_ W' P'' Q).hom ≫ W' ◁ ev ≫ (ρ_ W').hom) ≫ M =
      cl ≫ P ◁ ((λ_ Q).inv ≫ ψ ▷ Q) ≫ 𝟙 _ ≫
        (α_ P W Q).inv ≫ t ▷ Q ≫ (α_ W' P'' Q).hom ≫ W' ◁ ev ≫ (ρ_ W').hom ≫ M := by
  monoidal

private theorem dress_some_aux {P W W' P'' Q B' : C} (y : Center C) (cl : 𝟙_ C ⟶ P ⊗ Q)
    (ψ : 𝟙_ C ⟶ y.1 ⊗ W) (t : P ⊗ W ⟶ W' ⊗ P'') (ev : P'' ⊗ Q ⟶ 𝟙_ C) (M : W' ⟶ B') :
    (cl ≫ ((ρ_ P).inv ≫ P ◁ ψ ≫ (α_ P y.1 W).inv ≫ (y.2.β P).inv ▷ W ≫ (α_ y.1 P W).hom ≫
          y.1 ◁ t ≫ (α_ y.1 W' P'').inv) ▷ Q ≫ (α_ (y.1 ⊗ W') P'' Q).hom ≫
        (y.1 ⊗ W') ◁ ev ≫ (ρ_ (y.1 ⊗ W')).hom) ≫ y.1 ◁ M =
      cl ≫ P ◁ ((λ_ Q).inv ≫ ψ ▷ Q) ≫
        (P ◁ (α_ y.1 W Q).hom ≫ (α_ P y.1 (W ⊗ Q)).inv ≫ (y.2.β P).inv ▷ (W ⊗ Q) ≫
          (α_ y.1 P (W ⊗ Q)).hom) ≫
        y.1 ◁ ((α_ P W Q).inv ≫ t ▷ Q ≫ (α_ W' P'' Q).hom ≫ W' ◁ ev ≫ (ρ_ W').hom ≫ M) := by
  monoidal

/-- The strand that comes from the left crosses the leg of an embedded disc by the inverse of the
half-braiding. -/
def crossLeg (P W Q : C) : ∀ y : Option (Center C),
    P ⊗ (discWord y W ⊗ Q) ⟶ discWord y (P ⊗ (W ⊗ Q))
  | none => 𝟙 _
  | some y => P ◁ (α_ y.1 W Q).hom ≫ (α_ P y.1 (W ⊗ Q)).inv ≫ (y.2.β P).inv ▷ (W ⊗ Q) ≫
      (α_ y.1 P (W ⊗ Q)).hom

/-- A dressed vertex followed by morphisms of its legs. -/
theorem discDressWord_comp_listMap (s : ι → ι) (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i))
    (G : ∀ i, (P i ⊗ A i) ⊗ S i ⟶ B i) (T : ∀ i, P i ⊗ A i ⟶ B i ⊗ P (s i))
    (hT : ∀ i, (ρ_ _).inv ≫ (P i ⊗ A i) ◁ κ i ≫ (α_ _ _ _).inv ≫ G i ▷ P (s i) = T i) {Q : C}
    (n : ℕ) (i : ι) (cl : 𝟙_ C ⟶ P i ⊗ Q) (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C) :
    ∀ (y : Option (Center C)) (φ : 𝟙_ C ⟶ discWord y (listObj A (List.iterate s i n))),
      discDressWord s κ n i cl ev y φ ≫ discMap y (listMap G (List.iterate s i n)) =
        cl ≫ P i ◁ ((λ_ Q).inv ≫ φ ▷ Q) ≫ crossLeg (P i) _ Q y ≫
          discMap y (passThread s T n i ev)
  | none, φ => (dress_none_aux cl φ (thread s κ n i) ev (listMap G _)).trans
      (congrArg (fun t => _ ≫ _ ≫ _ ≫ t) (thread_comp_listMap s κ G T hT n i ev))
  | some y, φ => (dress_some_aux y cl φ (thread s κ n i) ev (listMap G _)).trans
      (congrArg (fun t => _ ≫ _ ≫ _ ≫ y.1 ◁ t) (thread_comp_listMap s κ G T hT n i ev))

/-- A morphism out of a product with a dual object, bent and unbent. -/
theorem bend_unbend {Z B x x' : C} [ExactPairing x x'] (T : Z ⟶ B ⊗ x') :
    (ρ_ Z).inv ≫ Z ◁ η_ x x' ≫ (α_ Z x x').inv ≫
      (T ▷ x ≫ (α_ B x' x).hom ≫ B ◁ ε_ x x' ≫ (ρ_ B).hom) ▷ x' = T := by
  have h := ExactPairing.coevaluation_evaluation x x'
  calc
    _ = 𝟙 _ ⊗≫ (Z ◁ η_ x x' ≫ T ▷ (x ⊗ x')) ⊗≫ B ◁ (ε_ x x' ▷ x') ⊗≫ 𝟙 _ := by monoidal
    _ = T ⊗≫ B ◁ (x' ◁ η_ x x' ≫ (α_ x' x x').inv ≫ ε_ x x' ▷ x') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [h]; monoidal

end Close

end StringNet
