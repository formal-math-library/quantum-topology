/-
The tetrahedral graph cut into layers, as a composite of four bent vertices.
-/
import Canon.Lemmas.Pivotal.VertexCalculus
import Canon.CategoryTheory.Monoidal.Ribbon.GraphicalCalculus

/-!
# The layers of the tetrahedral graph

Four vectors `𝟙 ⟶ P ⊗ (Q ⊗ R)`, `𝟙 ⟶ I ⊗ (J ⊗ K)`, `𝟙 ⟶ E ⊗ (L ⊗ N)` and `𝟙 ⟶ U ⊗ (V ⊗ W)` are
placed in rows, five pairs of neighbouring ends are closed by evaluations and the last pair is
closed round the outgoing end `P`. The result is the composite of the four vertices with their
legs bent (`Pivotal.tetrahedralRows_eq`).
-/

open CategoryTheory MonoidalCategory StringDiagram

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism between the objects of two rows, among the further rows `p` and `q`. -/
def rowLayer (p q : List C) {a b : List C} (f : rowObj a ⟶ rowObj b) :
    rowObj (p ++ (a ++ q)) ⟶ rowObj (p ++ (b ++ q)) :=
  (rowAppend p (a ++ q)).hom ≫
    rowObj p ◁ ((rowAppend a q).hom ≫ f ▷ rowObj q ≫ (rowAppend b q).inv) ≫
    (rowAppend p (b ++ q)).inv

variable {P Q R I J K E L N U V W : C}

section


variable [ExactPairing P N] [ExactPairing E K] [ExactPairing U L]
  [ExactPairing V J] [ExactPairing I R] [ExactPairing W Q]

/-- The rows of the tetrahedral graph, with the last pair of ends closed round `P`, are the
composite of the four bent vertices. -/
theorem tetrahedralRows_eq (φ₂ : 𝟙_ C ⟶ P ⊗ (Q ⊗ R)) (φ₁ : 𝟙_ C ⟶ I ⊗ (J ⊗ K))
    (φ₀ : 𝟙_ C ⟶ E ⊗ (L ⊗ N)) (φ₃ : 𝟙_ C ⟶ U ⊗ (V ⊗ W)) :
    (λ_ P).inv ≫
        (rowLayer [] [] (a := []) (b := [P, Q, R]) φ₂ ≫
          rowLayer [P, Q, R] [] (a := []) (b := [I, J, K]) φ₁ ≫
          rowLayer [P, Q, R, I, J, K] [] (a := []) (b := [E, L, N]) φ₀ ≫
          rowLayer [P, Q] [J, K, E, L, N] (a := [R, I]) (b := []) (ε_ I R) ≫
          rowLayer [P, Q, J] [L, N] (a := [K, E]) (b := []) (ε_ E K) ≫
          rowLayer [P, Q, J, L] [N] (a := []) (b := [U, V, W]) φ₃ ≫
          rowLayer [P, Q, J] [V, W, N] (a := [L, U]) (b := []) (ε_ U L) ≫
          rowLayer [P, Q] [W, N] (a := [J, V]) (b := []) (ε_ V J) ≫
          rowLayer [P] [N] (a := [Q, W]) (b := []) (ε_ W Q)) ▷ P ≫
        (α_ P N P).hom ≫ P ◁ ε_ P N ≫ (ρ_ P).hom =
      splitLast P φ₀ ≫ splitLast E φ₁ ▷ L ≫ (α_ I J L).hom ≫
        I ◁ (tensorLeftHomEquiv L V J W).symm (splitFirst L φ₃) ≫
        (tensorRightHomEquiv I W Q P).symm (splitLast I φ₂) := by
  simp only [rowLayer, rowAppend, rowObj, List.cons_append, List.nil_append, splitLast,
    splitFirst, tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  dsimp only [rowAppend, rowObj, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, Iso.refl_inv, MonoidalCategory.whiskerLeftIso, Equiv.coe_fn_mk]
  calc
    _ = 𝟙 _ ⊗≫ φ₂ ▷ P ⊗≫ (P ⊗ (Q ⊗ R)) ◁ (φ₁ ▷ P) ⊗≫
          ((P ⊗ (Q ⊗ R)) ⊗ (I ⊗ (J ⊗ K))) ◁ (φ₀ ▷ P) ⊗≫
          (((P ⊗ Q) ◁ (ε_ I R ▷ ((J ⊗ K) ⊗ (E ⊗ L))) ⊗≫
              (P ⊗ Q) ◁ (J ◁ (ε_ E K ▷ L)) ⊗≫ (P ⊗ Q) ◁ ((J ⊗ L) ◁ φ₃) ⊗≫
              (P ⊗ Q) ◁ (J ◁ (ε_ U L ▷ (V ⊗ W))) ⊗≫ (P ⊗ Q) ◁ (ε_ V J ▷ W) ⊗≫
              P ◁ ε_ W Q ⊗≫ 𝟙 P) ▷ (N ⊗ P) ≫ P ◁ ε_ P N) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((φ₂ ⊗≫ (P ⊗ (Q ⊗ R)) ◁ φ₁) ▷ (𝟙_ C ⊗ P) ≫
            ((P ⊗ (Q ⊗ R)) ⊗ (I ⊗ (J ⊗ K))) ◁
              (φ₀ ▷ P ⊗≫ (E ⊗ L) ◁ ε_ P N)) ⊗≫
          (P ⊗ Q) ◁ (ε_ I R ▷ ((J ⊗ K) ⊗ (E ⊗ L))) ⊗≫
          (P ⊗ Q) ◁ (J ◁ (ε_ E K ▷ L)) ⊗≫ (P ⊗ Q) ◁ ((J ⊗ L) ◁ φ₃) ⊗≫
          (P ⊗ Q) ◁ (J ◁ (ε_ U L ▷ (V ⊗ W))) ⊗≫ (P ⊗ Q) ◁ (ε_ V J ▷ W) ⊗≫
          P ◁ ε_ W Q ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ φ₀ ▷ P ⊗≫ (E ⊗ L) ◁ ε_ P N ⊗≫ φ₂ ▷ (E ⊗ L) ⊗≫
          (P ⊗ (Q ⊗ R)) ◁ (φ₁ ▷ (E ⊗ L)) ⊗≫
          (P ⊗ Q) ◁ (ε_ I R ▷ ((J ⊗ K) ⊗ (E ⊗ L)) ≫
            𝟙_ C ◁ (𝟙 ((J ⊗ K) ⊗ (E ⊗ L)) ⊗≫ J ◁ (ε_ E K ▷ L) ⊗≫ (J ⊗ L) ◁ φ₃ ⊗≫
              J ◁ (ε_ U L ▷ (V ⊗ W)) ⊗≫
              ε_ V J ▷ W ⊗≫ 𝟙 W)) ⊗≫
          P ◁ ε_ W Q ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ φ₀ ▷ P ⊗≫ (E ⊗ L) ◁ ε_ P N ⊗≫
          (φ₂ ▷ (𝟙_ C ⊗ (E ⊗ L)) ≫
            (P ⊗ (Q ⊗ R)) ◁ (φ₁ ▷ (E ⊗ L) ⊗≫
              I ◁ (J ◁ (ε_ E K ▷ L) ⊗≫ (J ⊗ L) ◁ φ₃ ⊗≫ J ◁ (ε_ U L ▷ (V ⊗ W)) ⊗≫
                ε_ V J ▷ W ⊗≫ 𝟙 W))) ⊗≫
          (P ⊗ Q) ◁ (ε_ I R ▷ W) ⊗≫ P ◁ ε_ W Q ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

end

end Pivotal
