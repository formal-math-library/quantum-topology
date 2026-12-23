/-
The vector of a vertex read from its next edge.
-/
import Canon.CategoryTheory.Monoidal.Spherical.GraphEvaluation
import Canon.Lemmas.BordismPresentation.StringNet.Words.LineTurn

/-!
# The vector of a vertex read from its next edge

The vector of a vertex with its first edge carried round is the turned vector.

## Main results

* `CategoryTheory.PivotalCategoryB.denote_map_bendVertex`: the morphism of a vertex with its first
  edge carried round.
* `CategoryTheory.PivotalCategoryB.turnList_bendVertex`: it is the turned vector.
-/

open CategoryTheory MonoidalCategory StringDiagram Autonomous

universe w t v u

namespace CategoryTheory.PivotalCategoryB

section Objects

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private theorem bend_conj {D A R S T V W : C} (c : 𝟙_ C ⟶ D ⊗ A) (φ : 𝟙_ C ⟶ R)
    (e : D ⊗ A ⟶ 𝟙_ C) (i₁ : D ⊗ A ≅ D ⊗ A) (i₂ : A ≅ 𝟙_ C ⊗ A) (i₃ : T ≅ R ⊗ A)
    (i₄ : S ≅ D ⊗ T) (i₅ : S ≅ (D ⊗ A) ⊗ V) (i₆ : V ≅ 𝟙_ C ⊗ V) (r : R ⟶ A ⊗ W) (j : W ⊗ A ⟶ V)
    (h₁ : i₁ = Iso.refl _) (h₂ : i₂ = (λ_ A).symm) (h₆ : i₆ = (λ_ V).symm)
    (h : D ◁ i₃.inv ≫ i₄.inv ≫ i₅.hom =
      D ◁ (r ▷ A ≫ (α_ A W A).hom ≫ A ◁ j) ≫ (α_ D A V).inv) :
    c ≫ (i₁.hom ≫ D ◁ (i₂.hom ≫ φ ▷ A ≫ i₃.inv) ≫ i₄.inv) ≫ i₅.hom ≫ e ▷ V ≫ i₆.inv =
      (c ≫ ((ρ_ D).inv ≫ D ◁ (φ ≫ r) ≫ (α_ D A W).inv ≫ e ▷ W ≫ (λ_ W).hom) ▷ A) ≫ j := by
  subst h₁ h₂ h₆
  have h' := reassoc_of% h
  simp only [Iso.refl_hom, Category.id_comp, whiskerLeft_comp, Category.assoc, h', Iso.symm_hom,
    Iso.symm_inv]
  have : j = (λ_ _).inv ≫ 𝟙_ C ◁ j ≫ (λ_ _).hom := by simp
  conv_rhs => rw [this]
  simp only [comp_whiskerRight, Category.assoc]
  have e1 : (λ_ W).hom ▷ A ≫ (λ_ (W ⊗ A)).inv = (α_ _ _ _).hom := by monoidal
  rw [reassoc_of% e1]
  have e2 : e ▷ W ▷ A ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ j = (α_ _ _ _).hom ≫ (D ⊗ A) ◁ j ≫ e ▷ V := by
    rw [associator_naturality_left_assoc, whisker_exchange]
  rw [reassoc_of% e2]
  simp

private theorem bend_iso (D A : C) {v w : List C} (hv : v = w ++ [A])
    (e₃ : A :: v = (A :: w) ++ [A]) (e₄ : D :: A :: v = [D] ++ (A :: v))
    (e₅ : D :: A :: v = [D, A] ++ v) :
    D ◁ (eqToIso (congrArg rowObj e₃) ≪≫ rowAppend (A :: w) [A]).inv ≫
      (eqToIso (congrArg rowObj e₄) ≪≫ rowAppend [D] (A :: v)).inv ≫
        (eqToIso (congrArg rowObj e₅) ≪≫ rowAppend [D, A] v).hom =
      D ◁ ((rowAppend [A] w).hom ▷ A ≫ (α_ A (rowObj w) A).hom ≫
        A ◁ ((rowAppend w [A]).inv ≫ eqToHom (congrArg rowObj hv.symm))) ≫
          (α_ D A (rowObj v)).inv := by
  subst hv
  cases w with
  | nil => simp [rowAppend]
  | cons y w => simp [rowAppend]

private theorem assoc_whisker (D : C) {A A' B B' E : C} (f : A ⟶ A') (g : B ⟶ B')
    (k : A' ⊗ B' ⟶ E) : (α_ D A B).hom ≫ D ◁ (f ⊗ₘ g) ≫ D ◁ k =
      (D ◁ f ⊗ₘ g) ≫ (α_ D A' B').hom ≫ D ◁ k := by
  rw [← id_tensorHom D (f ⊗ₘ g), ← id_tensorHom D f, associator_naturality_assoc]

private theorem id_whisker_comp (D : C) {A B : C} (e : D ⊗ A ⟶ B) : D ◁ 𝟙 A ≫ e = e := by
  simp

end Objects

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  [PivotalCategoryB C] {obj : L → C} {X : Type w} (K : X → SignedCoupon obj)

omit [PivotalCategoryB C] in
/-- The objects of a row with one more end. -/
theorem endRow_append_singleton (obj : L → C) (l : List (L × Bool)) (e : L × Bool) :
    endRow obj (l ++ [e]) = endRow obj l ++ [signedEnd obj e] :=
  List.map_append

/-- The morphism of a vertex with its first edge carried round: the edge is bent down on the left
and comes up again on the right. -/
theorem denote_map_bendVertex (x : L) (b : Bool) (l : List (L × Bool))
    (φ : 𝟙_ C ⟶ rowObj (endRow obj ((x, b) :: l)))
    {c : 𝟙_ C ⟶ signedEnd obj (x, !b) ⊗ signedEnd obj (x, b)}
    {e : signedEnd obj (x, !b) ⊗ signedEnd obj (x, b) ⟶ 𝟙_ C}
    (hc : (denote K).map (cupLeft K x b) = c) (he : (denote K).map (capLeft K x b) = e) :
    (denote K).map (bendVertex K x b l φ) =
      (c ≫ ((ρ_ (signedEnd obj (x, !b))).inv ≫ signedEnd obj (x, !b) ◁
          (φ ≫ (rowAppend [signedEnd obj (x, b)] (endRow obj l)).hom) ≫ (α_ _ _ _).inv ≫
            e ▷ _ ≫ (λ_ _).hom) ▷ signedEnd obj (x, b)) ≫
          (rowAppend (endRow obj l) [signedEnd obj (x, b)]).inv ≫
            eqToHom (congrArg rowObj (endRow_append_singleton obj l (x, b)).symm) := by
  subst hc he
  have h₁ : (denote K).map ((leftStrands [(x, !b)]).map
      ((rightStrands [(x, b)]).map (vertexLayer K ((x, b) :: l) φ))) = _ :=
    (denote_map_leftStrands [(x, !b)] _).trans (congrArg (fun t => _ ≫ _ ◁ t ≫ _)
      ((denote_map_rightStrands [(x, b)] _).trans
        (congrArg (fun t => _ ≫ t ▷ _ ≫ _) (denote_map_vertexLayer (K := K) _ φ))))
  refine (Functor.map_comp _ _ _).trans ((congrArg (_ ≫ ·) ((Functor.map_comp _ _ _).trans
    (congrArg₂ (· ≫ ·) h₁ (denote_map_rightStrands (l ++ [(x, b)]) (capLeft K x b))))).trans ?_)
  refine bend_conj _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · exact Iso.ext (Category.id_comp _)
  · exact Iso.ext (Category.id_comp _)
  · exact Iso.ext (Category.id_comp _)
  · exact bend_iso _ _ (endRow_append_singleton obj l (x, b))
      (congrArg (signedEnd obj (x, b) :: ·) (endRow_append_singleton obj l (x, b))) rfl rfl

/-- The product of the objects at the ends of a row, with the unit at the end, is the object of the
row. -/
def wordIso (obj : L → C) :
    ∀ a : List (L × Bool), listObj (signedEnd obj) a ≅ rowObj (endRow obj a)
  | [] => Iso.refl _
  | [e] => ρ_ (signedEnd obj e)
  | e :: e' :: a => whiskerLeftIso (signedEnd obj e) (wordIso obj (e' :: a))

omit [PivotalCategoryB C] in
/-- The first end of a row split off. -/
theorem wordIso_inv_comp_appIso (e : L × Bool) (l : List (L × Bool)) :
    (wordIso obj (e :: l)).inv ≫ (appIso (signedEnd obj) [e] l).hom =
      (rowAppend [signedEnd obj e] (endRow obj l)).hom ≫
        ((ρ_ (signedEnd obj e)).inv ⊗ₘ (wordIso obj l).inv) := by
  cases l with
  | nil =>
    change (ρ_ (signedEnd obj e)).inv ≫ signedEnd obj e ◁ (λ_ (𝟙_ C)).inv ≫ (α_ _ _ _).inv =
      (ρ_ (signedEnd obj e)).inv ≫ ((ρ_ (signedEnd obj e)).inv ⊗ₘ 𝟙 (𝟙_ C))
    monoidal
  | cons e' l =>
    change signedEnd obj e ◁ (wordIso obj (e' :: l)).inv ≫
        signedEnd obj e ◁ (λ_ (listObj (signedEnd obj) (e' :: l))).inv ≫ (α_ _ _ _).inv =
      𝟙 _ ≫ ((ρ_ (signedEnd obj e)).inv ⊗ₘ (wordIso obj (e' :: l)).inv)
    rw [tensorHom_def', Category.id_comp]
    monoidal

omit [PivotalCategoryB C] in
/-- The last end of a row split off. -/
theorem wordIso_append_inv (e : L × Bool) : ∀ l : List (L × Bool),
    (rowAppend (endRow obj l) [signedEnd obj e]).inv ≫
      eqToHom (congrArg rowObj (endRow_append_singleton obj l e).symm) ≫
        (wordIso obj (l ++ [e])).inv =
      ((wordIso obj l).inv ⊗ₘ (ρ_ (signedEnd obj e)).inv) ≫
        (appIso (signedEnd obj) l [e]).inv
  | [] => by
    change (λ_ (signedEnd obj e)).hom ≫ 𝟙 _ ≫ (ρ_ (signedEnd obj e)).inv =
      (𝟙 (𝟙_ C) ⊗ₘ (ρ_ (signedEnd obj e)).inv) ≫ (λ_ _).hom
    monoidal
  | [e'] => by
    change 𝟙 _ ≫ 𝟙 _ ≫ signedEnd obj e' ◁ (ρ_ (signedEnd obj e)).inv =
      ((ρ_ (signedEnd obj e')).inv ⊗ₘ (ρ_ (signedEnd obj e)).inv) ≫ (α_ _ _ _).hom ≫
        signedEnd obj e' ◁ (λ_ _).hom
    monoidal
  | e' :: e'' :: l => by
    have ih := wordIso_append_inv e (e'' :: l)
    have h : ∀ {v w : List C} (h : signedEnd obj e'' :: v = signedEnd obj e'' :: w),
        eqToHom (congrArg rowObj (congrArg (signedEnd obj e' :: ·) h)) =
          signedEnd obj e' ◁ eqToHom (congrArg rowObj h) := by
      intro v w h
      cases h
      exact (whiskerLeft_id _ _).symm
    refine (congrArg (fun t => _ ≫ t ≫ _)
      (h (endRow_append_singleton obj (e'' :: l) e).symm)).trans ?_
    change ((α_ _ _ _).hom ≫ signedEnd obj e' ◁
        (rowAppend (endRow obj (e'' :: l)) [signedEnd obj e]).inv) ≫
      signedEnd obj e' ◁ _ ≫ signedEnd obj e' ◁ (wordIso obj ((e'' :: l) ++ [e])).inv =
        (signedEnd obj e' ◁ (wordIso obj (e'' :: l)).inv ⊗ₘ (ρ_ (signedEnd obj e)).inv) ≫
          (α_ _ _ _).hom ≫ signedEnd obj e' ◁ (appIso (signedEnd obj) (e'' :: l) [e]).inv
    rw [Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, ih, whiskerLeft_comp]
    exact assoc_whisker _ _ _ _

/-- **The vector of a vertex with its first edge carried round is the turned vector.** -/
theorem turnList_bendVertex (x : L) (b : Bool) (l : List (L × Bool))
    (φ : 𝟙_ C ⟶ rowObj (endRow obj ((x, b) :: l))) :
    StringNet.turnList (signedEnd obj) [(x, b)] l rfl rfl
        (φ ≫ (wordIso obj ((x, b) :: l)).inv) =
      (denote K).map (bendVertex K x b l φ) ≫ (wordIso obj (l ++ [(x, b)])).inv := by
  rw [StringNet.turnList_apply]
  have h₁ : (φ ≫ (wordIso obj ((x, b) :: l)).inv) ≫
      (castIso (signedEnd obj) (rfl : (x, b) :: l = [(x, b)] ++ l)).hom ≫
        (appIso (signedEnd obj) [(x, b)] l).hom =
      (φ ≫ (rowAppend [signedEnd obj (x, b)] (endRow obj l)).hom) ≫
        ((ρ_ (signedEnd obj (x, b))).inv ⊗ₘ (wordIso obj l).inv) := by
    simp only [castIso_refl, Iso.refl_hom, Category.id_comp, Category.assoc]
    exact congrArg (φ ≫ ·) (wordIso_inv_comp_appIso (x, b) l)
  rw [h₁, StringNet.turnEquiv_comp_tensorHom, castIso_refl, Iso.refl_inv, Category.comp_id,
    Category.assoc, ← wordIso_append_inv]
  suffices h : StringNet.turnEquiv (signedEnd obj (x, b)) (rowObj (endRow obj l))
      (φ ≫ (rowAppend [signedEnd obj (x, b)] (endRow obj l)).hom) ≫
        (rowAppend (endRow obj l) [signedEnd obj (x, b)]).inv ≫
          eqToHom (congrArg rowObj (endRow_append_singleton obj l (x, b)).symm) =
      (denote K).map (bendVertex K x b l φ) from
    (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (wordIso obj (l ++ [(x, b)])).inv) ((Category.assoc _ _ _).trans h)))
  cases b with
  | false =>
    refine Eq.trans (congrArg (· ≫ _) ?_) (denote_map_bendVertex K x false l φ
      (denote_map_turn_false (K := K) x).2.2.1 (denote_map_turn_false (K := K) x).2.1).symm
    refine (BordismPresentation.StringNets.turnEquiv_lineLetter _ (obj x, false) _).trans ?_
    exact congrArg (fun t => η_ (obj x) (obj x)ᘁ ≫ ((ρ_ _).inv ≫ _ ◁ _ ≫ (α_ _ _ _).inv ≫
      t ▷ _ ≫ (λ_ _).hom) ▷ _) (id_whisker_comp (obj x) _)
  | true =>
    refine Eq.trans (congrArg (· ≫ _) ?_) (denote_map_bendVertex K x true l φ
      (denote_map_cupLeft_true (K := K) x) (denote_map_capLeft_true (K := K) x)).symm
    refine (BordismPresentation.StringNets.turnEquiv_lineLetter _ (obj x, true) _).trans ?_
    exact congrArg (fun t => (η_ (obj x)ᘁ (obj x)ᘁᘁ ≫ (obj x)ᘁ ◁ (pivotalIso (obj x)).inv) ≫
      ((ρ_ _).inv ≫ _ ◁ _ ≫ (α_ _ _ _).inv ≫ t ▷ _ ≫ (λ_ _).hom) ▷ _) (id_whisker_comp (obj x)ᘁ _)

end CategoryTheory.PivotalCategoryB
