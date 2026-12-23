/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.GCrossed.TrivialComponent
import Canon.FieldTheoryResults.SurgeryHQFT.Presentation

/-!
# Drawings with neutral colours and the reversed braiding

In a drawing the labels of the slots are moved by group elements, which do nothing to a second
colour of degree `1` that is braided by the inverse braiding.  The trace of such a second
colouring is that of the neutral component with reversed braiding; summed over colours of the
link it is the surgery formula of that component.

## Main definitions

* `ShortProofs.SurgeryHQFT.neutralRowObj`, `ShortProofs.SurgeryHQFT.revWordHom`: rows and words.
* `ShortProofs.SurgeryHQFT.NeutralDecoration`: a second colouring of the graph of a filling.
* `ShortProofs.SurgeryHQFT.revValue`: the formula of a presentation for a second colouring.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {ι : Type}

section Rows

variable (V : ι → C)

/-- The product of the colours of a row, whatever the group elements of its labels. -/
def neutralRowObj : List (G × ι) → C
  | [] => 𝟙_ C
  | a :: r => V a.2 ⊗ neutralRowObj r

/-- The product of two rows side by side. -/
def neutralRowAppendIso : ∀ r r' : List (G × ι),
    neutralRowObj V (r ++ r') ≅ neutralRowObj V r ⊗ neutralRowObj V r'
  | [], _ => (λ_ _).symm
  | a :: r, r' => whiskerLeftIso (V a.2) (neutralRowAppendIso r r') ≪≫ (α_ _ _ _).symm

omit [Preadditive C] [Linear k C] in
/-- Moving the labels does nothing. -/
theorem neutralRowObj_moveLabel (g : G) : ∀ r : List (G × ι),
    neutralRowObj V (r.map (moveLabel g)) = neutralRowObj V r
  | [] => rfl
  | a :: r => congrArg (V a.2 ⊗ ·) (neutralRowObj_moveLabel g r)

omit [Group G] [Preadditive C] [Linear k C] in
/-- Renaming the labels composes the colours with the renaming. -/
theorem neutralRowObj_map {ι' : Type} (f : ι' → ι) : ∀ r : List (G × ι'),
    neutralRowObj V (r.map (Prod.map id f)) = neutralRowObj (fun a => V (f a)) r
  | [] => rfl
  | a :: r => congrArg (V (f a.2) ⊗ ·) (neutralRowObj_map f r)

variable (S : BraidedGCrossed k G C) (d : ι → G) (hV : ∀ a, S.grading.component 1 (V a))

/-- The morphism of a crossing for the reversed braiding. -/
def revCrossHom : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
    neutralRowObj V r ⟶ neutralRowObj V (crossRow d i e r)
  | 0, true, a :: b :: r =>
    (α_ _ _ _).inv ≫ (S.trivialBraiding (V b.2) (hV b.2) (V a.2)).inv ▷ neutralRowObj V r ≫
      (α_ _ _ _).hom
  | 0, false, a :: b :: r =>
    (α_ _ _ _).inv ≫ (S.trivialBraiding (V a.2) (hV a.2) (V b.2)).hom ▷ neutralRowObj V r ≫
      (α_ _ _ _).hom
  | _ + 1, _, [] => 𝟙 _
  | i + 1, e, a :: r => V a.2 ◁ revCrossHom i e r
  | 0, true, [] => 𝟙 _
  | 0, true, [_] => 𝟙 _
  | 0, false, [] => 𝟙 _
  | 0, false, [_] => 𝟙 _

/-- The morphism of a braid word for the reversed braiding. -/
def revWordHom {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
    neutralRowObj V r ⟶ neutralRowObj V (wordRow d w r)
  | [], _ => 𝟙 _
  | a :: w, r => revWordHom w r ≫ revCrossHom V S d hV a.1.val a.2 (wordRow d w r)

variable {m : ℕ} (inputs outputs : Fin m → List (G × ι)) (shift : Fin m → G)
  (f : ∀ c, neutralRowObj V (inputs c) ⟶ neutralRowObj V (outputs c))

/-- The morphism of the level of the coupons. -/
def neutralLayerHom : ∀ segs : List (Fin m ⊕ (G × ι)),
    neutralRowObj V (layerTop inputs shift segs) ⟶ neutralRowObj V (layerBottom outputs shift segs)
  | [] => 𝟙 _
  | .inl c :: r =>
    (neutralRowAppendIso V _ _).hom ≫
      ((eqToHom (neutralRowObj_moveLabel V (shift c) (inputs c)) ≫ f c ≫
        eqToHom (neutralRowObj_moveLabel V (shift c) (outputs c)).symm) ⊗ₘ neutralLayerHom r) ≫
      (neutralRowAppendIso V _ _).inv
  | .inr a :: r =>
    (neutralRowAppendIso V [a] _).hom ≫ (𝟙 _ ⊗ₘ neutralLayerHom r) ≫
      (neutralRowAppendIso V [a] _).inv

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The invariant of a closed braid with coupons for the reversed braiding. -/
def revTrace {n : ℕ} (w : List (Fin (n - 1) × Bool)) (segs : List (Fin m ⊕ (G × ι)))
    (h : wordRow d w (layerBottom outputs shift segs) = layerTop inputs shift segs) : k :=
  PivotalCategoryB.scalarTrace k
    (revWordHom V S d hV w (layerBottom outputs shift segs) ≫
      eqToHom (congrArg (neutralRowObj V) h) ≫ neutralLayerHom V inputs outputs shift f segs)

end Rows

variable {X : Type v'} [TopologicalSpace X] {x : X} {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- A second colouring of the graph of a filling, by objects of degree `1`. -/
structure NeutralDecoration (P : Filling S φ) where
  /-- The second colour of an arc. -/
  colour : P.graph.Arc → C
  colour_mem : ∀ a, S.grading.component 1 (colour a)
  /-- The second morphism of a coupon. -/
  hom : ∀ c, neutralRowObj colour (P.colouring.inputs c) ⟶
    neutralRowObj colour (P.colouring.outputs c)

variable [RightRigidCategory C] [PivotalCategoryB C] {P : Filling S φ}

/-- The second morphism of a coupon in a drawing. -/
def drawnNeutralHom (Q : SurgeryPresentation P) (A : NeutralDecoration P)
    (B : Fin Q.components → C) (c : Fin P.graph.coupons) :
    neutralRowObj (Sum.elim A.colour B) (P.drawnInputs c) ⟶
      neutralRowObj (Sum.elim A.colour B) (P.drawnOutputs c) :=
  eqToHom (neutralRowObj_map (Sum.elim A.colour B) Sum.inl (P.colouring.inputs c)) ≫ A.hom c ≫
    eqToHom (neutralRowObj_map (Sum.elim A.colour B) Sum.inl (P.colouring.outputs c)).symm

/-- The value `D ^ (-m - 1) ∑ (∏ dim) F` of a presentation for a second colouring, in the neutral
component with reversed braiding: the components of the link run over representatives `I` of the
simple objects of degree `1`. -/
def revValue (Q : SurgeryPresentation P) (A : NeutralDecoration P) (D : k) {N : ℕ}
    (I : Fin N → C) (hI : ∀ i, S.grading.component 1 (I i)) : k :=
  D ^ (-(Q.components : ℤ) - 1) * ∑ l : Fin Q.components → Fin N,
    (∏ c, PivotalCategoryB.scalarDim k (I (l c))) *
      revTrace (Sum.elim A.colour fun c => I (l c)) S
        (Sum.elim P.colouring.degree Q.linkDegree)
        (fun a => match a with
          | .inl a => A.colour_mem a
          | .inr c => hI (l c))
        P.drawnInputs P.drawnOutputs Q.shift (drawnNeutralHom Q A fun c => I (l c))
        Q.word Q.segments Q.row_eq

end ShortProofs.SurgeryHQFT

end
