import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Evaluation

/-!
# Mixing two actions

Two actions on one category are mixed by crossings between strands of different actions: `swap`
lets the two strands pass each other, and `stay`, which exists for equal colours, is the inverse of
the difference of the left dot and the right dot. The laws are those that make the sum of the two
actions satisfy the quiver Hecke relations. The data and the laws are symmetric in the two actions.

## Main definitions

* `Canon.TwoKacMoody.Action.MixedCrossings`: the crossings between two actions.
* `Canon.TwoKacMoody.Action.IsMixing`: their laws.
-/

noncomputable section

open CategoryTheory

namespace Canon.TwoKacMoody.Action

open SignedIndex

universe u v w z

variable {k : Type z} [CommRing k] {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D]
  {I : Type u}

/-- A polynomial in the dots of two adjacent upward strands of two actions. -/
def evalPair₂ (A B : Action k D I) (p : MvPolynomial (Fin 2) k) (i j : I) (M : D) :
    (A.G (pos i)).obj ((B.G (pos j)).obj M) ⟶ (A.G (pos i)).obj ((B.G (pos j)).obj M) :=
  ∑ m ∈ p.support, MvPolynomial.coeff m p •
    ((A.dotPow i (m 0)).app _ ≫ (A.G (pos i)).map ((B.dotPow j (m 1)).app M))

/-- The divided difference of a polynomial in the dots of three upward strands of three actions
coloured `i j i`. -/
def evalDiff₃ (A B C : Action k D I) (p : MvPolynomial (Fin 2) k) (i j : I) (M : D) :
    (A.G (pos i)).obj ((B.G (pos j)).obj ((C.G (pos i)).obj M)) ⟶
      (A.G (pos i)).obj ((B.G (pos j)).obj ((C.G (pos i)).obj M)) :=
  ∑ m ∈ p.support, MvPolynomial.coeff m p • ∑ n ∈ Finset.range (m 0),
    ((A.dotPow i n).app _ ≫
      (A.G (pos i)).map ((B.G (pos j)).map ((C.dotPow i (m 0 - 1 - n)).app M))) ≫
        (A.G (pos i)).map ((B.dotPow j (m 1)).app _)

lemma evalPair₂_self (A : Action k D I) (p : MvPolynomial (Fin 2) k) (i j : I) (M : D) :
    evalPair₂ A A p i j M = A.evalTwo p i j M := rfl

lemma evalDiff₃_self (A : Action k D I) (p : MvPolynomial (Fin 2) k) (i j : I) (M : D) :
    evalDiff₃ A A A p i j M = A.evalDiff p i j M := rfl

/-- Crossings between the upward strands of two actions. -/
structure MixedCrossings (A B : Action k D I) where
  /-- The strands pass each other, `A` on the left at the bottom. -/
  swap₁₂ : ∀ i j, B.G (pos j) ⋙ A.G (pos i) ⟶ A.G (pos i) ⋙ B.G (pos j)
  /-- The strands pass each other, `B` on the left at the bottom. -/
  swap₂₁ : ∀ i j, A.G (pos j) ⋙ B.G (pos i) ⟶ B.G (pos i) ⋙ A.G (pos j)
  /-- The part of the crossing of equal colours that keeps `A` on the left. -/
  stay₁₂ : ∀ i, B.G (pos i) ⋙ A.G (pos i) ⟶ B.G (pos i) ⋙ A.G (pos i)
  /-- The part of the crossing of equal colours that keeps `B` on the left. -/
  stay₂₁ : ∀ i, A.G (pos i) ⋙ B.G (pos i) ⟶ A.G (pos i) ⋙ B.G (pos i)

namespace MixedCrossings

variable {A B : Action k D I} (X : MixedCrossings A B)

/-- The same crossings, read with the two actions exchanged. -/
def symm : MixedCrossings B A :=
  ⟨X.swap₂₁, X.swap₁₂, X.stay₂₁, X.stay₁₂⟩

@[simp] lemma symm_symm : X.symm.symm = X := rfl

/-- `swap₁₂` at an object. -/
abbrev f (i j : I) (M : D) :
    (A.G (pos i)).obj ((B.G (pos j)).obj M) ⟶ (B.G (pos j)).obj ((A.G (pos i)).obj M) :=
  (X.swap₁₂ i j).app M

/-- `swap₂₁` at an object. -/
abbrev g (i j : I) (M : D) :
    (B.G (pos i)).obj ((A.G (pos j)).obj M) ⟶ (A.G (pos j)).obj ((B.G (pos i)).obj M) :=
  (X.swap₂₁ i j).app M

/-- `stay₁₂` at an object. -/
abbrev r (i : I) (M : D) :
    (A.G (pos i)).obj ((B.G (pos i)).obj M) ⟶ (A.G (pos i)).obj ((B.G (pos i)).obj M) :=
  (X.stay₁₂ i).app M

/-- `stay₂₁` at an object. -/
abbrev r' (i : I) (M : D) :
    (B.G (pos i)).obj ((A.G (pos i)).obj M) ⟶ (B.G (pos i)).obj ((A.G (pos i)).obj M) :=
  (X.stay₂₁ i).app M

/-- The left dot minus the right dot, for equal colours. -/
abbrev dotSub (A B : Action k D I) (i : I) (M : D) :
    (A.G (pos i)).obj ((B.G (pos i)).obj M) ⟶ (A.G (pos i)).obj ((B.G (pos i)).obj M) :=
  (A.dot i).app ((B.G (pos i)).obj M) - (A.G (pos i)).map ((B.dot i).app M)

/-- The left dot minus the right dot, for equal colours with a strand between them. -/
abbrev dotSubOuter (A C B : Action k D I) (i j : I) (M : D) :
    (A.G (pos i)).obj ((C.G (pos j)).obj ((B.G (pos i)).obj M)) ⟶
      (A.G (pos i)).obj ((C.G (pos j)).obj ((B.G (pos i)).obj M)) :=
  (A.dot i).app ((C.G (pos j)).obj ((B.G (pos i)).obj M)) -
    (A.G (pos i)).map ((C.G (pos j)).map ((B.dot i).app M))

end MixedCrossings

/-- The quiver Hecke relations with parameters `Q`, at every object. -/
structure IsQuiverHecke (A : Action k D I) (Q : I → I → MvPolynomial (Fin 2) k) : Prop where
  nilHecke_left : ∀ i M, (A.dot i).app ((A.G (pos i)).obj M) ≫ A.crossApp i i M -
    A.crossApp i i M ≫ (A.G (pos i)).map ((A.dot i).app M) = 𝟙 _
  nilHecke_right : ∀ i M, A.crossApp i i M ≫ (A.dot i).app ((A.G (pos i)).obj M) -
    (A.G (pos i)).map ((A.dot i).app M) ≫ A.crossApp i i M = 𝟙 _
  dotSlide_left : ∀ i j, i ≠ j → ∀ M, (A.dot i).app ((A.G (pos j)).obj M) ≫ A.crossApp i j M =
    A.crossApp i j M ≫ (A.G (pos j)).map ((A.dot i).app M)
  dotSlide_right : ∀ i j, i ≠ j → ∀ M, (A.G (pos i)).map ((A.dot j).app M) ≫ A.crossApp i j M =
    A.crossApp i j M ≫ (A.dot j).app ((A.G (pos i)).obj M)
  cross_square : ∀ i j M, A.crossApp i j M ≫ A.crossApp j i M = A.evalTwo (Q i j) i j M
  braid : ∀ i j l, (i = l → i = j) → ∀ M,
    A.crossApp i j ((A.G (pos l)).obj M) ≫ (A.G (pos j)).map (A.crossApp i l M) ≫
        A.crossApp j l ((A.G (pos i)).obj M) =
      (A.G (pos i)).map (A.crossApp j l M) ≫ A.crossApp i l ((A.G (pos j)).obj M) ≫
        (A.G (pos l)).map (A.crossApp i j M)
  braid_difference : ∀ i j, i ≠ j → ∀ M,
    A.crossApp i j ((A.G (pos i)).obj M) ≫ (A.G (pos j)).map (A.crossApp i i M) ≫
        A.crossApp j i ((A.G (pos i)).obj M) -
      (A.G (pos i)).map (A.crossApp j i M) ≫ A.crossApp i i ((A.G (pos j)).obj M) ≫
        (A.G (pos i)).map (A.crossApp i j M) = A.evalDiff (Q i j) i j M

variable {A B : Action k D I}

/-- The laws of mixed crossings that begin with a strand of `A`. -/
structure IsHalfMixing (Q : I → I → MvPolynomial (Fin 2) k) (X : MixedCrossings A B) : Prop where
  square_of_ne : ∀ i j, i ≠ j → ∀ M, X.f i j M ≫ X.g j i M = evalPair₂ A B (Q i j) i j M
  square_self : ∀ i M, X.f i i M ≫ X.g i i M = -(X.r i M ≫ X.r i M)
  dot_left : ∀ i j M, (A.dot i).app ((B.G (pos j)).obj M) ≫ X.f i j M =
    X.f i j M ≫ (B.G (pos j)).map ((A.dot i).app M)
  dot_right : ∀ i j M, (A.G (pos i)).map ((B.dot j).app M) ≫ X.f i j M =
    X.f i j M ≫ (B.dot j).app ((A.G (pos i)).obj M)
  stay_dotSub : ∀ i M, X.r i M ≫ MixedCrossings.dotSub A B i M = 𝟙 _
  dotSub_stay : ∀ i M, MixedCrossings.dotSub A B i M ≫ X.r i M = 𝟙 _
  isIso_dotSubOuter₁ : ∀ i j M, IsIso (MixedCrossings.dotSubOuter A A B i j M)
  isIso_dotSubOuter₂ : ∀ i j M, IsIso (MixedCrossings.dotSubOuter A B B i j M)
  hex_f : ∀ i j l M,
    A.crossApp i j ((B.G (pos l)).obj M) ≫ (A.G (pos j)).map (X.f i l M) ≫
        X.f j l ((A.G (pos i)).obj M) =
      (A.G (pos i)).map (X.f j l M) ≫ X.f i l ((A.G (pos j)).obj M) ≫
        (B.G (pos l)).map (A.crossApp i j M)
  hex_g : ∀ i j l M,
    X.g i j ((A.G (pos l)).obj M) ≫ (A.G (pos j)).map (X.g i l M) ≫
        A.crossApp j l ((B.G (pos i)).obj M) =
      (B.G (pos i)).map (A.crossApp j l M) ≫ X.g i l ((A.G (pos j)).obj M) ≫
        (A.G (pos l)).map (X.g i j M)
  middle_of_ne : ∀ i j l, i ≠ l → ∀ M,
    X.f i j ((A.G (pos l)).obj M) ≫ (B.G (pos j)).map (A.crossApp i l M) ≫
        X.g j l ((A.G (pos i)).obj M) =
      (A.G (pos i)).map (X.g j l M) ≫ A.crossApp i l ((B.G (pos j)).obj M) ≫
        (A.G (pos l)).map (X.f i j M)
  middle_difference : ∀ i j, i ≠ j → ∀ M,
    X.f i j ((A.G (pos i)).obj M) ≫ (B.G (pos j)).map (A.crossApp i i M) ≫
          X.g j i ((A.G (pos i)).obj M) -
        (A.G (pos i)).map (X.g j i M) ≫ A.crossApp i i ((B.G (pos j)).obj M) ≫
          (A.G (pos i)).map (X.f i j M) = evalDiff₃ A B A (Q i j) i j M
  middle_self : ∀ i M,
    X.f i i ((A.G (pos i)).obj M) ≫ (B.G (pos i)).map (A.crossApp i i M) ≫
          X.g i i ((A.G (pos i)).obj M) -
        (A.G (pos i)).map (X.g i i M) ≫ A.crossApp i i ((B.G (pos i)).obj M) ≫
          (A.G (pos i)).map (X.f i i M) =
      (A.G (pos i)).map (X.r' i M) ≫ X.r i ((A.G (pos i)).obj M) ≫ (A.G (pos i)).map (X.r' i M) -
        X.r i ((A.G (pos i)).obj M) ≫ (A.G (pos i)).map (X.r' i M) ≫ X.r i ((A.G (pos i)).obj M)

/-- The laws of mixed crossings: those that begin with either action. -/
structure IsMixing (Q : I → I → MvPolynomial (Fin 2) k) (X : MixedCrossings A B) : Prop where
  left : IsHalfMixing Q X
  right : IsHalfMixing Q X.symm

lemma IsMixing.symm {Q : I → I → MvPolynomial (Fin 2) k} {X : MixedCrossings A B}
    (h : IsMixing Q X) : IsMixing Q X.symm :=
  ⟨h.right, h.left⟩

end Canon.TwoKacMoody.Action

end
