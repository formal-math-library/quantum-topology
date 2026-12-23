/-
The values of sliced diagrams for isomorphic colours.
-/
import Canon.Published3.Tangle.Evaluation

/-!
# Isomorphic colours

When the colours of a sliced diagram without coupons are replaced by isomorphic objects, its value
changes by the isomorphisms between the objects of its ends.  So a closed diagram keeps its value.

## Main results

* `Published3.IsoColour.evaluation_comp_rowMap`: the values of a diagram for isomorphic colours.
* `Published3.IsoColour.evaluation_eq`: closed diagrams have the same value.
-/

universe u v w w'

namespace Published3.IsoColour

open CategoryTheory MonoidalCategory Diagram.Layered

variable {I : Type w} {K : Type w'} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {F F' : I → C} (φ : ∀ i, F i ≅ F' i)

/-- The isomorphism between the objects of an end. -/
def endMap : (a : TangleEnd I) → (a.toObject F ⟶ a.toObject F')
  | (i, true) => (φ i).hom
  | (i, false) => ((φ i).invᘁ : (F i)ᘁ ⟶ (F' i)ᘁ)

/-- The isomorphism between the objects of a row. -/
def rowMap : (s : List (TangleEnd I)) → (endsObject F s ⟶ endsObject F' s)
  | [] => 𝟙 _
  | a :: s => endMap φ a ⊗ₘ rowMap s

theorem rowMap_append (s t : List (TangleEnd I)) :
    rowMap φ (s ++ t) ≫ (endsObjectAppend F' s t).hom =
      (endsObjectAppend F s t).hom ≫ (rowMap φ s ⊗ₘ rowMap φ t) := by
  induction s with
  | nil => simp [endsObjectAppend, rowMap, endsObject]
  | cons a s ih =>
    have h {A A' X X' Y Z Y' Z' : C} (e : A ⟶ A') (r : X ⟶ X') (p : X ⟶ Y ⊗ Z) (p' : X' ⟶ Y' ⊗ Z')
        (y : Y ⟶ Y') (z : Z ⟶ Z') (h : r ≫ p' = p ≫ (y ⊗ₘ z)) :
        (e ⊗ₘ r) ≫ A' ◁ p' ≫ (α_ A' Y' Z').inv = (A ◁ p ≫ (α_ A Y Z).inv) ≫ ((e ⊗ₘ y) ⊗ₘ z) := by
      rw [Category.assoc, ← associator_inv_naturality, ← id_tensorHom, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h, Category.comp_id,
        Category.id_comp]
    exact h (endMap φ a) _ _ _ _ _ ih

theorem rowMap_append_inv (s t : List (TangleEnd I)) :
    (rowMap φ s ⊗ₘ rowMap φ t) ≫ (endsObjectAppend F' s t).inv =
      (endsObjectAppend F s t).inv ≫ rowMap φ (s ++ t) := by
  rw [Iso.comp_inv_eq, Category.assoc, rowMap_append, Iso.inv_hom_id_assoc]

/-- The isomorphisms commute with the addition of strands on both sides. -/
theorem rowMap_whisker (p q : List (TangleEnd I)) {s t : List (TangleEnd I)}
    {f : endsObject F s ⟶ endsObject F t} {f' : endsObject F' s ⟶ endsObject F' t}
    (h : rowMap φ s ≫ f' = f ≫ rowMap φ t) :
    rowMap φ (p ++ s ++ q) ≫ endsWhisker F' p q f' =
      endsWhisker F p q f ≫ rowMap φ (p ++ t ++ q) := by
  have h₁ : (rowMap φ p ⊗ₘ rowMap φ s) ≫ endsObject F' p ◁ f' =
      endsObject F p ◁ f ≫ (rowMap φ p ⊗ₘ rowMap φ t) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
      Category.comp_id, Category.id_comp]
  have h₂ : rowMap φ (p ++ s) ≫ ((endsObjectAppend F' p s).hom ≫ endsObject F' p ◁ f' ≫
      (endsObjectAppend F' p t).inv) = ((endsObjectAppend F p s).hom ≫ endsObject F p ◁ f ≫
        (endsObjectAppend F p t).inv) ≫ rowMap φ (p ++ t) := by
    rw [reassoc_of% rowMap_append, reassoc_of% h₁, rowMap_append_inv]
    simp only [Category.assoc]
  have h₃ {A A' B B' Q Q' : C} (r : A ⟶ A') (r' : B ⟶ B') (z : Q ⟶ Q') (x : A ⟶ B) (x' : A' ⟶ B')
      (h : r ≫ x' = x ≫ r') : (r ⊗ₘ z) ≫ x' ▷ Q' = x ▷ Q ≫ (r' ⊗ₘ z) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
      Category.comp_id, Category.id_comp]
  rw [endsWhisker, endsWhisker, reassoc_of% rowMap_append, reassoc_of% (h₃ _ _ (rowMap φ q) _ _ h₂),
    rowMap_append_inv]
  simp only [Category.assoc]

theorem rowMap_pair (a b : TangleEnd I) :
    rowMap φ [a, b] ≫ (endsObjectPair F' a b).hom =
      (endsObjectPair F a b).hom ≫ (endMap φ a ⊗ₘ endMap φ b) := by
  have h {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
      (f ⊗ₘ g ⊗ₘ 𝟙 (𝟙_ C)) ≫ A' ◁ (ρ_ B').hom = A ◁ (ρ_ B).hom ≫ (f ⊗ₘ g) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_id, rightUnitor_naturality, Category.comp_id, Category.id_comp]
  exact h _ _

theorem pair_inv_rowMap (a b : TangleEnd I) :
    (endsObjectPair F a b).inv ≫ rowMap φ [a, b] =
      (endMap φ a ⊗ₘ endMap φ b) ≫ (endsObjectPair F' a b).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, rowMap_pair, Iso.inv_hom_id_assoc]

theorem evaluation_naturality {X Y : C} (e : X ≅ Y) :
    ((e.invᘁ : Xᘁ ⟶ Yᘁ) ⊗ₘ e.hom) ≫ ε_ Y Yᘁ = ε_ X Xᘁ := by
  rw [tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation,
    ← MonoidalCategory.whiskerLeft_comp_assoc, e.hom_inv_id, whiskerLeft_id, Category.id_comp]

theorem coevaluation_naturality {X Y : C} (e : X ≅ Y) :
    η_ X Xᘁ ≫ (e.hom ⊗ₘ (e.invᘁ : Xᘁ ⟶ Yᘁ)) = η_ Y Yᘁ := by
  rw [tensorHom_def', reassoc_of% coevaluation_comp_rightAdjointMate, ← comp_whiskerRight,
    e.inv_hom_id, id_whiskerRight, Category.comp_id]

/-- The isomorphisms commute with the braidings. -/
theorem braiding_rowMap (a b : TangleEnd I)
    {c : a.toObject F ⊗ b.toObject F ⟶ b.toObject F ⊗ a.toObject F}
    {c' : a.toObject F' ⊗ b.toObject F' ⟶ b.toObject F' ⊗ a.toObject F'}
    (h : (endMap φ a ⊗ₘ endMap φ b) ≫ c' = c ≫ (endMap φ b ⊗ₘ endMap φ a)) :
    rowMap φ [a, b] ≫ (endsObjectPair F' a b).hom ≫ c' ≫ (endsObjectPair F' b a).inv =
      ((endsObjectPair F a b).hom ≫ c ≫ (endsObjectPair F b a).inv) ≫ rowMap φ [b, a] := by
  rw [reassoc_of% rowMap_pair, reassoc_of% h, ← pair_inv_rowMap]
  simp only [Category.assoc]

/-- The isomorphisms commute with the coevaluations. -/
theorem coevaluation_rowMap (a b : TangleEnd I) {c : 𝟙_ C ⟶ a.toObject F ⊗ b.toObject F}
    {c' : 𝟙_ C ⟶ a.toObject F' ⊗ b.toObject F'} (h : c ≫ (endMap φ a ⊗ₘ endMap φ b) = c') :
    rowMap φ [] ≫ c' ≫ (endsObjectPair F' a b).inv =
      (c ≫ (endsObjectPair F a b).inv) ≫ rowMap φ [a, b] := by
  rw [Category.assoc, pair_inv_rowMap, reassoc_of% h]
  exact Category.id_comp _

theorem rowMap_eqToHom {s t : List (TangleEnd I)} (h : s = t) :
    rowMap φ s ≫ eqToHom (congrArg (endsObject F') h) =
      eqToHom (congrArg (endsObject F) h) ≫ rowMap φ t := by
  subst h
  exact (Category.comp_id _).trans (Category.id_comp _).symm

variable [BraidedCategory C] {bot top : K → List (TangleEnd I)} (θ : 𝟭 C ≅ 𝟭 C)
  {G : ∀ k, endsObject F (bot k) ⟶ endsObject F (top k)}
  {G' : ∀ k, endsObject F' (bot k) ⟶ endsObject F' (top k)}

theorem twistedEvaluation_naturality {X Y : C} (e : X ≅ Y) :
    (e.hom ⊗ₘ (e.invᘁ : Xᘁ ⟶ Yᘁ)) ≫ ModifiedTrace.twistedEvaluation θ Y =
      ModifiedTrace.twistedEvaluation θ X := by
  have h {A A' B B' : C} (f : A ⟶ B) (g : A' ⟶ B') (t : A ⟶ A) (t' : B ⟶ B) (d : A' ⊗ A ⟶ 𝟙_ C)
      (d' : B' ⊗ B ⟶ 𝟙_ C) (ht : f ≫ t' = t ≫ f) (hd : (g ⊗ₘ f) ≫ d' = d) :
      (f ⊗ₘ g) ≫ t' ▷ B' ≫ (β_ B B').hom ≫ d' = t ▷ A' ≫ (β_ A A').hom ≫ d := by
    rw [← hd, ← BraidedCategory.braiding_naturality_assoc, ← tensorHom_id, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, ht, Category.comp_id,
      Category.id_comp]
  exact h _ _ _ _ _ _ (θ.hom.naturality e.hom) (evaluation_naturality e)

theorem twistedCoevaluation_naturality {X Y : C} (e : X ≅ Y) :
    ModifiedTrace.twistedCoevaluation θ X ≫ ((e.invᘁ : Xᘁ ⟶ Yᘁ) ⊗ₘ e.hom) =
      ModifiedTrace.twistedCoevaluation θ Y := by
  have h {A A' B B' : C} (f : A ⟶ B) (g : A' ⟶ B') (t : A ⟶ A) (t' : B ⟶ B) (d : 𝟙_ C ⟶ A ⊗ A')
      (d' : 𝟙_ C ⟶ B ⊗ B') (ht : f ≫ t' = t ≫ f) (hd : d ≫ (f ⊗ₘ g) = d') :
      (d ≫ (β_ A A').hom ≫ A' ◁ t) ≫ (g ⊗ₘ f) = d' ≫ (β_ B B').hom ≫ B' ◁ t' := by
    rw [← hd, Category.assoc, Category.assoc, Category.assoc,
      BraidedCategory.braiding_naturality_assoc, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ht, Category.comp_id, Category.id_comp]
  exact h _ _ _ _ _ _ (θ.hom.naturality e.hom) (coevaluation_naturality e)

/-- The isomorphisms commute with the values of the elementary tangles. -/
theorem rowMap_elementary (hG : ∀ k, rowMap φ (bot k) ≫ G' k = G k ≫ rowMap φ (top k)) :
    ∀ g : ElementaryTangle I K, rowMap φ (g.bottom bot) ≫ g.evaluation θ F' G' =
      g.evaluation θ F G ≫ rowMap φ (g.top top)
  | .inl k => hG k
  | .inr (.inl (i, true)) =>
    ((reassoc_of% rowMap_pair φ (i, false) (i, true)) _).trans
      ((congrArg (_ ≫ ·) (evaluation_naturality (φ i))).trans (Category.comp_id _).symm)
  | .inr (.inl (i, false)) =>
    ((reassoc_of% rowMap_pair φ (i, true) (i, false)) _).trans
      ((congrArg (_ ≫ ·) (twistedEvaluation_naturality θ (φ i))).trans (Category.comp_id _).symm)
  | .inr (.inr (.inl (i, true))) =>
    coevaluation_rowMap φ (i, true) (i, false) (coevaluation_naturality (φ i))
  | .inr (.inr (.inl (i, false))) =>
    coevaluation_rowMap φ (i, false) (i, true) (twistedCoevaluation_naturality θ (φ i))
  | .inr (.inr (.inr (a, b, true))) =>
    braiding_rowMap φ a b (BraidedCategory.braiding_naturality _ _)
  | .inr (.inr (.inr (a, b, false))) =>
    braiding_rowMap φ a b (by
      rw [Iso.comp_inv_eq, Category.assoc, BraidedCategory.braiding_naturality,
        Iso.inv_hom_id_assoc])

/-- The values of a diagram for isomorphic colours. -/
theorem evaluation_comp_rowMap (hG : ∀ k, rowMap φ (bot k) ≫ G' k = G k ≫ rowMap φ (top k))
    {s t : List (TangleEnd I)} (T : SlicedTangle bot top s t) :
    rowMap φ s ≫ T.evaluation θ F' G' = T.evaluation θ F G ≫ rowMap φ t := by
  have key : ∀ (w : List (SimpleTangle I K)) {s : List (TangleEnd I)}
      (h : IsPath TangleEnd.flip bot top s w t), rowMap φ s ≫ wordEvaluation θ F' G' w h =
        wordEvaluation θ F G w h ≫ rowMap φ t := by
    intro w
    induction w with
    | nil => exact fun h => rowMap_eqToHom φ h
    | cons l w ih =>
      intro s h
      have comb {A A' B B' D D' E E' : C} {r : A ⟶ A'} {r₁ : B ⟶ B'} {r₂ : D ⟶ D'} {r₃ : E ⟶ E'}
          {x : A ⟶ B} {x' : A' ⟶ B'} {y : B ⟶ D} {y' : B' ⟶ D'} {z : D ⟶ E} {z' : D' ⟶ E'}
          (hx : r ≫ x' = x ≫ r₁) (hy : r₁ ≫ y' = y ≫ r₂) (hz : r₂ ≫ z' = z ≫ r₃) :
          r ≫ x' ≫ y' ≫ z' = (x ≫ y ≫ z) ≫ r₃ := by
        rw [reassoc_of% hx, reassoc_of% hy, hz, Category.assoc, Category.assoc]
      exact comb (rowMap_eqToHom φ h.1)
        (rowMap_whisker φ l.1 l.2.2 (rowMap_elementary φ θ hG l.2.1)) (ih h.2)
  exact key T.1 T.2

/-- A closed diagram without coupons has the same value for isomorphic colours. -/
theorem evaluation_eq [IsEmpty K] (φ : ∀ i, F i ≅ F' i) (L : SlicedTangle bot top [] []) :
    L.evaluation θ F' isEmptyElim = L.evaluation θ F isEmptyElim :=
  (Category.id_comp _).symm.trans
    ((evaluation_comp_rowMap φ θ (fun k => isEmptyElim k) L).trans (Category.comp_id _))

end Published3.IsoColour
