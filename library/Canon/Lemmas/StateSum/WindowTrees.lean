/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Rotation

/-!
# The trees of the window of a crossing

In the window of a crossing the slit `a b` is cut open from the bottom and the slit `c e` from
the top.  Then the ten triangles are a polygon with twelve sides and stay one through the nine
flips, so they have a tree of vectors, from the side `p top` into the product of the other
eleven.  Every flip is a rotation of two nodes, and completeness expands a tree in those after
the flip, with the weights of the tetrahedron of the flip.

The corners increase in the order `bot`, `a`, `c`, `q`, `p`, `b`, `e`, `top`; a triangle keeps
its state at its place in the table of the crossing, a flip its new diagonal at the place of the
old one.

## Main definitions

* `StateSum.WindowLabels`: the labels of the sides of the polygon.
* `StateSum.windowTree0`, …: the trees after some flips.
-/

open CategoryTheory MonoidalCategory TensorNetwork

universe u u₁ v₁

namespace StateSum

/-- The labels of the sides of the window: those of the two halves of each slit, of the two cuts
and of the sides to the neighbours and between them. -/
structure WindowLabels (J : Type*) where
  /-- The label of `p top`. -/
  pt : J
  /-- The label of `bot p`. -/
  pb : J
  /-- The label of the cut `bot b`. -/
  bb : J
  /-- The label of the lower half of `a b`. -/
  ad : J
  /-- The label of the upper half of `a b`. -/
  au : J
  /-- The label of `bot q`. -/
  bq : J
  /-- The label of `q top`. -/
  qt : J
  /-- The label of the cut `e top`. -/
  et : J
  /-- The label of the lower half of `c e`. -/
  cd : J
  /-- The label of the upper half of `c e`. -/
  cu : J

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*} (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c))
  (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))

/-- The block of the slit `c e`, cut open from the top. -/
abbrev WindowLabels.upperBlock (L : WindowLabels J) : C :=
  S L.et ⊗ (S L.cu ⊗ S' L.cd) ⊗ S' L.et

/-- The block of the slit `a b`, cut open from the bottom. -/
abbrev WindowLabels.lowerBlock (L : WindowLabels J) : C :=
  S' L.bb ⊗ (S L.au ⊗ S' L.ad) ⊗ S L.bb

/-- The sides of the window other than `p top`. -/
abbrev WindowLabels.sides (L : WindowLabels J) : C :=
  L.upperBlock S S' ⊗ (S L.qt ⊗ S L.bq) ⊗ L.lowerBlock S S' ⊗ S' L.pb

/-- The tree after 0 flips. -/
def windowTree0 (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) :
    S L.pt ⟶ L.sides S S' :=
  (node (vec102 S S' D B B' L.pt (ℓ 2) (ℓ 0) (r 1))
    (node (vec012 S S' D B B' (ℓ 4) (ℓ 2) L.au (r 3))
      (node (vec102 S S' D B B' (ℓ 4) (ℓ 8) (ℓ 3) (r 5))
        (node (vec012 S S' D B B' L.et (ℓ 8) L.cu (r 7))
          (𝟙 (S L.et))
          (𝟙 (S L.cu)))
        (node (vec201 S S' D B B' (ℓ 3) L.bb (ℓ 6) (r 4))
          (node (vec021 S S' D B B' L.cd (ℓ 5) (ℓ 6) (r 6))
            (𝟙 (S' L.cd))
            (node (vec012 S S' D B B' (ℓ 7) (ℓ 5) L.bq (r 8))
              (node (vec021 S S' D B B' L.et L.qt (ℓ 7) (r 9))
                (𝟙 (S' L.et))
                (𝟙 (S L.qt)))
              (𝟙 (S L.bq))))
          (𝟙 (S' L.bb))))
      (𝟙 (S L.au)))
    (node (vec201 S S' D B B' (ℓ 0) L.pb (ℓ 1) (r 0))
      (node (vec021 S S' D B B' L.ad L.bb (ℓ 1) (r 2))
        (𝟙 (S' L.ad))
        (𝟙 (S L.bb)))
      (𝟙 (S' L.pb)))) ⊗≫
    𝟙 (L.sides S S')

/-- The tree after 1 flips. -/
def windowTree1 (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) :
    S L.pt ⟶ L.sides S S' :=
  (node (vec102 S S' D B B' L.pt (ℓ 2) (ℓ 0) (r 1))
    (node (vec012 S S' D B B' (ℓ 4) (ℓ 2) L.au (r 3))
      (node (vec102 S S' D B B' (ℓ 4) (ℓ 8) (ℓ 3) (r 5))
        (node (vec012 S S' D B B' L.et (ℓ 8) L.cu (r 7))
          (𝟙 (S L.et))
          (𝟙 (S L.cu)))
        (node (vec120 S S' D B B' (ℓ 6) L.cd (ℓ 3) (r 6))
          (𝟙 (S' L.cd))
          (node (vec102 S S' D B B' (ℓ 6) (ℓ 5) L.bb (r 4))
            (node (vec012 S S' D B B' (ℓ 7) (ℓ 5) L.bq (r 8))
              (node (vec021 S S' D B B' L.et L.qt (ℓ 7) (r 9))
                (𝟙 (S' L.et))
                (𝟙 (S L.qt)))
              (𝟙 (S L.bq)))
            (𝟙 (S' L.bb)))))
      (𝟙 (S L.au)))
    (node (vec201 S S' D B B' (ℓ 0) L.pb (ℓ 1) (r 0))
      (node (vec021 S S' D B B' L.ad L.bb (ℓ 1) (r 2))
        (𝟙 (S' L.ad))
        (𝟙 (S L.bb)))
      (𝟙 (S' L.pb)))) ⊗≫
    𝟙 (L.sides S S')

/-- The tree after 2 flips. -/
def windowTree2 (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) :
    S L.pt ⟶ L.sides S S' :=
  (node (vec102 S S' D B B' L.pt (ℓ 2) (ℓ 0) (r 1))
    (node (vec012 S S' D B B' (ℓ 8) (ℓ 2) (ℓ 4) (r 5))
      (node (vec012 S S' D B B' L.et (ℓ 8) L.cu (r 7))
        (𝟙 (S L.et))
        (𝟙 (S L.cu)))
      (node (vec021 S S' D B B' (ℓ 3) L.au (ℓ 4) (r 3))
        (node (vec120 S S' D B B' (ℓ 6) L.cd (ℓ 3) (r 6))
          (𝟙 (S' L.cd))
          (node (vec102 S S' D B B' (ℓ 6) (ℓ 5) L.bb (r 4))
            (node (vec012 S S' D B B' (ℓ 7) (ℓ 5) L.bq (r 8))
              (node (vec021 S S' D B B' L.et L.qt (ℓ 7) (r 9))
                (𝟙 (S' L.et))
                (𝟙 (S L.qt)))
              (𝟙 (S L.bq)))
            (𝟙 (S' L.bb))))
        (𝟙 (S L.au))))
    (node (vec201 S S' D B B' (ℓ 0) L.pb (ℓ 1) (r 0))
      (node (vec021 S S' D B B' L.ad L.bb (ℓ 1) (r 2))
        (𝟙 (S' L.ad))
        (𝟙 (S L.bb)))
      (𝟙 (S' L.pb)))) ⊗≫
    𝟙 (L.sides S S')

/-- The tree after 3 flips. -/
def windowTree3 (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) :
    S L.pt ⟶ L.sides S S' :=
  (node (vec102 S S' D B B' L.pt (ℓ 8) (ℓ 2) (r 1))
    (node (vec012 S S' D B B' L.et (ℓ 8) L.cu (r 7))
      (𝟙 (S L.et))
      (𝟙 (S L.cu)))
    (node (vec201 S S' D B B' (ℓ 2) (ℓ 0) (ℓ 4) (r 5))
      (node (vec021 S S' D B B' (ℓ 3) L.au (ℓ 4) (r 3))
        (node (vec120 S S' D B B' (ℓ 6) L.cd (ℓ 3) (r 6))
          (𝟙 (S' L.cd))
          (node (vec102 S S' D B B' (ℓ 6) (ℓ 5) L.bb (r 4))
            (node (vec012 S S' D B B' (ℓ 7) (ℓ 5) L.bq (r 8))
              (node (vec021 S S' D B B' L.et L.qt (ℓ 7) (r 9))
                (𝟙 (S' L.et))
                (𝟙 (S L.qt)))
              (𝟙 (S L.bq)))
            (𝟙 (S' L.bb))))
        (𝟙 (S L.au)))
      (node (vec201 S S' D B B' (ℓ 0) L.pb (ℓ 1) (r 0))
        (node (vec021 S S' D B B' L.ad L.bb (ℓ 1) (r 2))
          (𝟙 (S' L.ad))
          (𝟙 (S L.bb)))
        (𝟙 (S' L.pb))))) ⊗≫
    𝟙 (L.sides S S')

/-- The tree after 4 flips. -/
def windowTree4 (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) :
    S L.pt ⟶ L.sides S S' :=
  (node (vec102 S S' D B B' L.pt (ℓ 8) (ℓ 2) (r 1))
    (node (vec012 S S' D B B' L.et (ℓ 8) L.cu (r 7))
      (𝟙 (S L.et))
      (𝟙 (S L.cu)))
    (node (vec201 S S' D B B' (ℓ 2) (ℓ 0) (ℓ 4) (r 5))
      (node (vec021 S S' D B B' (ℓ 3) L.au (ℓ 4) (r 3))
        (node (vec120 S S' D B B' (ℓ 6) L.cd (ℓ 3) (r 6))
          (𝟙 (S' L.cd))
          (node (vec102 S S' D B B' (ℓ 6) (ℓ 7) (ℓ 5) (r 4))
            (node (vec021 S S' D B B' L.et L.qt (ℓ 7) (r 9))
              (𝟙 (S' L.et))
              (𝟙 (S L.qt)))
            (node (vec201 S S' D B B' (ℓ 5) L.bb L.bq (r 8))
              (𝟙 (S L.bq))
              (𝟙 (S' L.bb)))))
        (𝟙 (S L.au)))
      (node (vec201 S S' D B B' (ℓ 0) L.pb (ℓ 1) (r 0))
        (node (vec021 S S' D B B' L.ad L.bb (ℓ 1) (r 2))
          (𝟙 (S' L.ad))
          (𝟙 (S L.bb)))
        (𝟙 (S' L.pb))))) ⊗≫
    𝟙 (L.sides S S')

/-- The tree after 5 flips. -/
def windowTree5 (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) :
    S L.pt ⟶ L.sides S S' :=
  (node (vec102 S S' D B B' L.pt (ℓ 8) (ℓ 2) (r 1))
    (node (vec012 S S' D B B' L.et (ℓ 8) L.cu (r 7))
      (𝟙 (S L.et))
      (𝟙 (S L.cu)))
    (node (vec201 S S' D B B' (ℓ 2) (ℓ 0) (ℓ 4) (r 5))
      (node (vec021 S S' D B B' L.cd (ℓ 3) (ℓ 4) (r 3))
        (𝟙 (S' L.cd))
        (node (vec012 S S' D B B' (ℓ 6) (ℓ 3) L.au (r 6))
          (node (vec102 S S' D B B' (ℓ 6) (ℓ 7) (ℓ 5) (r 4))
            (node (vec021 S S' D B B' L.et L.qt (ℓ 7) (r 9))
              (𝟙 (S' L.et))
              (𝟙 (S L.qt)))
            (node (vec201 S S' D B B' (ℓ 5) L.bb L.bq (r 8))
              (𝟙 (S L.bq))
              (𝟙 (S' L.bb))))
          (𝟙 (S L.au))))
      (node (vec201 S S' D B B' (ℓ 0) L.pb (ℓ 1) (r 0))
        (node (vec021 S S' D B B' L.ad L.bb (ℓ 1) (r 2))
          (𝟙 (S' L.ad))
          (𝟙 (S L.bb)))
        (𝟙 (S' L.pb))))) ⊗≫
    𝟙 (L.sides S S')

/-- The tree after 6 flips. -/
def windowTree6 (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) :
    S L.pt ⟶ L.sides S S' :=
  (node (vec102 S S' D B B' L.pt (ℓ 8) (ℓ 2) (r 1))
    (node (vec012 S S' D B B' L.et (ℓ 8) L.cu (r 7))
      (𝟙 (S L.et))
      (𝟙 (S L.cu)))
    (node (vec201 S S' D B B' (ℓ 2) (ℓ 0) (ℓ 4) (r 5))
      (node (vec021 S S' D B B' L.cd (ℓ 3) (ℓ 4) (r 3))
        (𝟙 (S' L.cd))
        (node (vec012 S S' D B B' (ℓ 6) (ℓ 3) L.au (r 6))
          (node (vec021 S S' D B B' L.et (ℓ 7) (ℓ 6) (r 4))
            (𝟙 (S' L.et))
            (node (vec102 S S' D B B' (ℓ 7) L.qt (ℓ 5) (r 9))
              (𝟙 (S L.qt))
              (node (vec201 S S' D B B' (ℓ 5) L.bb L.bq (r 8))
                (𝟙 (S L.bq))
                (𝟙 (S' L.bb)))))
          (𝟙 (S L.au))))
      (node (vec201 S S' D B B' (ℓ 0) L.pb (ℓ 1) (r 0))
        (node (vec021 S S' D B B' L.ad L.bb (ℓ 1) (r 2))
          (𝟙 (S' L.ad))
          (𝟙 (S L.bb)))
        (𝟙 (S' L.pb))))) ⊗≫
    𝟙 (L.sides S S')

/-- The tree after 7 flips. -/
def windowTree7 (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) :
    S L.pt ⟶ L.sides S S' :=
  (node (vec102 S S' D B B' L.pt (ℓ 8) (ℓ 2) (r 1))
    (node (vec012 S S' D B B' L.et (ℓ 8) L.cu (r 7))
      (𝟙 (S L.et))
      (𝟙 (S L.cu)))
    (node (vec201 S S' D B B' (ℓ 2) (ℓ 0) (ℓ 4) (r 5))
      (node (vec021 S S' D B B' L.cd (ℓ 3) (ℓ 4) (r 3))
        (𝟙 (S' L.cd))
        (node (vec021 S S' D B B' L.et (ℓ 6) (ℓ 3) (r 4))
          (𝟙 (S' L.et))
          (node (vec012 S S' D B B' (ℓ 7) (ℓ 6) L.au (r 6))
            (node (vec102 S S' D B B' (ℓ 7) L.qt (ℓ 5) (r 9))
              (𝟙 (S L.qt))
              (node (vec201 S S' D B B' (ℓ 5) L.bb L.bq (r 8))
                (𝟙 (S L.bq))
                (𝟙 (S' L.bb))))
            (𝟙 (S L.au)))))
      (node (vec201 S S' D B B' (ℓ 0) L.pb (ℓ 1) (r 0))
        (node (vec021 S S' D B B' L.ad L.bb (ℓ 1) (r 2))
          (𝟙 (S' L.ad))
          (𝟙 (S L.bb)))
        (𝟙 (S' L.pb))))) ⊗≫
    𝟙 (L.sides S S')

/-- The tree after 8 flips. -/
def windowTree8 (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) :
    S L.pt ⟶ L.sides S S' :=
  (node (vec102 S S' D B B' L.pt (ℓ 8) (ℓ 2) (r 1))
    (node (vec012 S S' D B B' L.et (ℓ 8) L.cu (r 7))
      (𝟙 (S L.et))
      (𝟙 (S L.cu)))
    (node (vec201 S S' D B B' (ℓ 2) L.pb (ℓ 0) (r 5))
      (node (vec012 S S' D B B' (ℓ 4) (ℓ 0) (ℓ 1) (r 0))
        (node (vec021 S S' D B B' L.cd (ℓ 3) (ℓ 4) (r 3))
          (𝟙 (S' L.cd))
          (node (vec021 S S' D B B' L.et (ℓ 6) (ℓ 3) (r 4))
            (𝟙 (S' L.et))
            (node (vec012 S S' D B B' (ℓ 7) (ℓ 6) L.au (r 6))
              (node (vec102 S S' D B B' (ℓ 7) L.qt (ℓ 5) (r 9))
                (𝟙 (S L.qt))
                (node (vec201 S S' D B B' (ℓ 5) L.bb L.bq (r 8))
                  (𝟙 (S L.bq))
                  (𝟙 (S' L.bb))))
              (𝟙 (S L.au)))))
        (node (vec021 S S' D B B' L.ad L.bb (ℓ 1) (r 2))
          (𝟙 (S' L.ad))
          (𝟙 (S L.bb))))
      (𝟙 (S' L.pb)))) ⊗≫
    𝟙 (L.sides S S')

/-- The tree after 9 flips. -/
def windowTree9 (L : WindowLabels J) (ℓ : Fin 9 → J) (r : Fin 10 → I₀) :
    S L.pt ⟶ L.sides S S' :=
  (node (vec102 S S' D B B' L.pt (ℓ 8) (ℓ 2) (r 1))
    (node (vec012 S S' D B B' L.et (ℓ 8) L.cu (r 7))
      (𝟙 (S L.et))
      (𝟙 (S L.cu)))
    (node (vec201 S S' D B B' (ℓ 2) L.pb (ℓ 0) (r 5))
      (node (vec021 S S' D B B' L.cd (ℓ 4) (ℓ 0) (r 0))
        (𝟙 (S' L.cd))
        (node (vec012 S S' D B B' (ℓ 3) (ℓ 4) (ℓ 1) (r 3))
          (node (vec021 S S' D B B' L.et (ℓ 6) (ℓ 3) (r 4))
            (𝟙 (S' L.et))
            (node (vec012 S S' D B B' (ℓ 7) (ℓ 6) L.au (r 6))
              (node (vec102 S S' D B B' (ℓ 7) L.qt (ℓ 5) (r 9))
                (𝟙 (S L.qt))
                (node (vec201 S S' D B B' (ℓ 5) L.bb L.bq (r 8))
                  (𝟙 (S L.bq))
                  (𝟙 (S' L.bb))))
              (𝟙 (S L.au))))
          (node (vec021 S S' D B B' L.ad L.bb (ℓ 1) (r 2))
            (𝟙 (S' L.ad))
            (𝟙 (S L.bb)))))
      (𝟙 (S' L.pb)))) ⊗≫
    𝟙 (L.sides S S')

end StateSum
