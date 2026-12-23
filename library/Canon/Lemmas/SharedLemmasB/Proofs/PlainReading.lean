/-
Readings of expressions in elementary graphs that factor through their sliced diagrams.
-/
import Canon.Bridge.Proofs.CGP.Exists.Cut

/-!
# Readings of expressions that factor through sliced diagrams

An expression in elementary graphs has a class of sliced diagrams, whose coupons are coloured by
morphisms between the products of their ends, without a bracketing.  A reading of expressions in a
ribbon category therefore factors through this class as soon as the arrow of a coupon does not
depend on the bracketing of its legs.

## Main definitions and results

* `SharedLemmasB.PlainReading.IsPlain`: the condition on the coupons.
* `SharedLemmasB.PlainReading.map_sliced`: the evaluation of the class is the value.
* `SharedLemmasB.PlainReading.value_eq_of_sliced_eq`: one class, one value.
-/

universe v u v₁ u₁

open CategoryTheory MonoidalCategory

noncomputable section

namespace SharedLemmasB

open RibbonDiagramB RibbonDiagramB.OtherBridge
open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory
open Functor.OplaxMonoidal (δ η)

section Squares

variable {D : Type u₁} [Category.{v₁} D]

/-- A morphism between conjugates. -/
theorem conj_conj_eq {a b x x' y y' c d : D} (P : a ≅ x') (e : a ⟶ b) (Q : b ≅ x) (f : x ⟶ y)
    (R : c ≅ y) (e' : c ⟶ d) (S : d ≅ y') {s : x' ⟶ x} {t : y ⟶ y'}
    (hs : P.hom ≫ s = e ≫ Q.hom) (ht : R.hom ≫ t = e' ≫ S.hom) :
    P.inv ≫ e ≫ (Q.hom ≫ f ≫ R.inv) ≫ e' ≫ S.hom = s ≫ f ≫ t := by
  rw [← ht]
  simp [← reassoc_of% hs]

/-- An identification of the source of an isomorphism. -/
theorem eqToHom_comp_hom_comp {a m n r x : D} (E : n ≅ r) (L : m ≅ r) (M : a ≅ x) {s : r ⟶ x}
    (h₁ : a = n) (h₃ : m = n) (h₄ : m = a) (hL : L.hom = eqToHom h₃ ≫ E.hom)
    (hs : L.hom ≫ s = eqToHom h₄ ≫ M.hom) : eqToHom h₁ ≫ E.hom ≫ s = M.hom := by
  subst h₃ h₄
  simpa [hL] using hs

/-- A morphism between conjugates, followed by the way back. -/
theorem conj_comp_back {a a' n n' r r' x y : D} (E : n ≅ r) (E' : n' ≅ r') (s : r ⟶ x) (f : x ⟶ y)
    (t : y ≅ r') (h₁ : a = n) (h₂ : n' = a') (h₃ : a' = n') :
    (eqToHom h₁ ≫ E.hom ≫ (s ≫ f ≫ t.hom) ≫ E'.inv ≫ eqToHom h₂) ≫
        eqToHom h₃ ≫ E'.hom ≫ t.inv = (eqToHom h₁ ≫ E.hom ≫ s) ≫ f := by
  subst h₁ h₂
  simp

end Squares

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C]

/-- The colour of a coupon with right nested rows. -/
def nestBox {s t : List (TangleEnd C)} (f : CouponColour C s t) : BracketedColour C s t :=
  ⟨nest s, nest t, ends_nest s, ends_nest t, (bracketBox f).colour⟩

/-- A rebracketing of rows through the objects of their lines. -/
theorem lineIso_comp_project {Z X : FreeMonoidalCategory (C × Bool)} (s : Z ⟶ X)
    (h : evalFunctor.obj (line Z) = evalFunctor.obj (line X)) :
    (lineIso Z).hom ≫ (FreeMonoidalCategory.project signedObj).map s =
      eqToHom h ≫ (lineIso X).hom := by
  obtain ⟨h', hs⟩ := exists_project_map_eq_eqToHom s
  refine (evalFunctor_map_project s).symm.trans ?_
  rw [hs, eqToHom_map]

/-- The nested rows of the coupon of an expression. -/
theorem colour_nestBox {X Y : FreeMonoidalCategory (C × Bool)} (f : obj X ⟶ obj Y)
    (s : nest (line X).ends ⟶ X) (t : Y ⟶ nest (line Y).ends) :
    (nestBox (s := (line X).ends) (t := (line Y).ends)
      ((lineIso X).hom ≫ f ≫ (lineIso Y).inv)).colour =
      (FreeMonoidalCategory.project signedObj).map s ≫ f ≫
        (FreeMonoidalCategory.project signedObj).map t :=
  conj_conj_eq (lineIso (nest (line X).ends)) _ (lineIso X) f (lineIso Y) _
    (lineIso (nest (line Y).ends))
    (lineIso_comp_project s (congrArg evalFunctor.obj (line_nest (line X).ends)))
    (lineIso_comp_project t (congrArg evalFunctor.obj (line_nest (line Y).ends)).symm)

namespace PlainReading

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] [RibbonCategory D] (J : RibbonReading C D)

/-- What a coupon coloured by a morphism stands for. -/
def boxMap ⦃s t : List (TangleEnd C)⦄ (f : CouponColour C s t) :
    endsObject J.up s ⟶ endsObject J.up t :=
  J.boxMap (nestBox f)

/-- The evaluation of sliced diagrams with morphisms as coupons. -/
abbrev functor : DiagramCategory C (CouponColour C) ⥤ D :=
  DiagramCategory.evaluation (respectsCouponMoves J.up (boxMap J))

/-- The image of the line of a row. -/
abbrev lineObjIso (X : FreeMonoidalCategory (C × Bool)) :
    (functor J).obj (line X) ≅ (FreeMonoidalCategory.project J.point).obj X :=
  projectIso (functor J) point J.point (fun a => ρ_ _ ≪≫ eqToIso (J.endObject_eq a)) X

/-- The image of the line of a row is the product of its ends. -/
theorem lineObjIso_hom_eq : ∀ X : FreeMonoidalCategory (C × Bool),
    (lineObjIso J X).hom =
      eqToHom (congrArg (endsObject J.up) (ends_line X)) ≫ (J.endsRowIso X).hom
  | .of a => (Category.id_comp _).symm
  | .unit => (Category.id_comp _).symm
  | .tensor X Y => by
    refine (congrArg₂ (fun p q => δ (functor J) _ _ ≫ (p ⊗ₘ q))
      (lineObjIso_hom_eq X) (lineObjIso_hom_eq Y)).trans ?_
    refine (congrArg (· ≫ _) (RibbonReading.tensorListAppendIso_congr (endObject J.up)
      (ends_line X) (ends_line Y))).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (tensorHom_comp_tensorHom _ _ _ _).trans ?_
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl

/-- A rebracketing of rows through the images of their lines. -/
theorem lineObjIso_comp_project {Z X : FreeMonoidalCategory (C × Bool)} (s : Z ⟶ X)
    (h : (functor J).obj (line Z) = (functor J).obj (line X)) :
    (lineObjIso J Z).hom ≫ (FreeMonoidalCategory.project J.point).map s =
      eqToHom h ≫ (lineObjIso J X).hom := by
  obtain ⟨h', hs⟩ := exists_project_map_eq_eqToHom s
  refine (map_project_comp_projectIso (functor J) point J.point _ s).symm.trans ?_
  rw [hs, eqToHom_map]

/-- The rebracketing of a row from its nested line, through their images. -/
theorem endsRowIso_comp_project {X : FreeMonoidalCategory (C × Bool)}
    (s : nest (line X).ends ⟶ X) :
    eqToHom (congrArg (endsObject J.up) (ends_nest (line X).ends).symm) ≫
        (J.endsRowIso (nest (line X).ends)).hom ≫ (FreeMonoidalCategory.project J.point).map s =
      (lineObjIso J X).hom :=
  eqToHom_comp_hom_comp _ _ _ _ _ _ (lineObjIso_hom_eq J _)
    (lineObjIso_comp_project J s (congrArg (functor J).obj (line_nest (line X).ends)))

/-- The arrows of coupons do not depend on the bracketing of their legs: to rebracket the legs is to
rebracket the rows. -/
def IsPlain : Prop :=
  ∀ {X X' Y Y' : FreeMonoidalCategory (C × Bool)} (s : X' ⟶ X) (f : obj X ⟶ obj Y) (t : Y ⟶ Y'),
    J.coupon X' Y' ((FreeMonoidalCategory.project signedObj).map s ≫ f ≫
        (FreeMonoidalCategory.project signedObj).map t) =
      (FreeMonoidalCategory.project J.point).map s ≫ J.coupon X Y f ≫
        (FreeMonoidalCategory.project J.point).map t

variable {J}

/-- The image of the class of a coupon. -/
theorem boxMap_comp_lineObjIso (hJ : IsPlain J) {X Y : FreeMonoidalCategory (C × Bool)}
    (f : obj X ⟶ obj Y) :
    (boxMap J (s := (line X).ends) (t := (line Y).ends)
        ((lineIso X).hom ≫ f ≫ (lineIso Y).inv)) ≫ (lineObjIso J Y).hom =
      (lineObjIso J X).hom ≫ J.coupon X Y f := by
  let a : X ≅ nest (line X).ends := toNest (ends_line X).symm
  let b : Y ≅ nest (line Y).ends := toNest (ends_line Y).symm
  have e : J.coupon (nest (line X).ends) (nest (line Y).ends)
      (nestBox (s := (line X).ends) (t := (line Y).ends)
        ((lineIso X).hom ≫ f ≫ (lineIso Y).inv)).colour = _ :=
    (congrArg (J.coupon _ _) (colour_nestBox f a.inv b.hom)).trans (hJ a.inv f b.hom)
  rw [← endsRowIso_comp_project J a.inv, ← endsRowIso_comp_project J b.inv]
  exact (congrArg (fun m => (eqToHom _ ≫ (J.endsRowIso (nest (line X).ends)).hom ≫ m ≫
    (J.endsRowIso (nest (line Y).ends)).inv ≫ eqToHom _) ≫ _) e).trans
    (conj_comp_back _ _ _ _ ((FreeMonoidalCategory.project J.point).mapIso b) _ _ _)

/-- **The value of an expression is the image of its class of sliced diagrams.** -/
theorem map_sliced (hJ : IsPlain J) {X Y : FreeMonoidalCategory (C × Bool)}
    (T : RibbonDiagramB C X Y) :
    (functor J).map (sliced T) ≫ (lineObjIso J Y).hom =
      (lineObjIso J X).hom ≫ J.toInterpretation.value T := by
  have hR := isRibbonFunctor_evaluation (respectsCouponMoves J.up (boxMap J))
  rw [← value_slicedReading]
  refine Interpretation.map_value (functor J) slicedReading.toInterpretation J.toInterpretation _
    hR.map_braiding (fun A => (hR.map_twist A).trans (J.twist_eq _).symm)
    (fun {A B} f => by rw [J.twist_eq, J.twist_eq]; exact RibbonCategory.twist_naturality f)
    ?_ ?_ (fun X Y f => ?_) T
  · intro V
    refine (congrArg (· ≫ _) (eval_ofGenerator _ _ _)).trans ?_
    rw [← J.coevaluation_eq]
    show (η_ (J.up V) (J.up V)ᘁ ≫ J.up V ◁ (ρ_ (J.up V)ᘁ).inv) ≫
        (tensorListAppendIso (endObject J.up) [(V, true)] [(V, false)]).hom ≫
          (((ρ_ (J.up V)).hom ≫ 𝟙 (J.up V)) ⊗ₘ
            ((ρ_ (J.up V)ᘁ).hom ≫ eqToHom (J.endObject_eq (V, false)))) =
      𝟙 (𝟙_ D) ≫ η_ (J.up V) (J.up V)ᘁ ≫
        (𝟙 (J.up V) ⊗ₘ eqToHom (J.endObject_eq (V, false)))
    simp [tensorListAppendIso_cons, tensorListAppendIso_nil, endObject]
    monoidal
  · intro V
    refine (congrArg (· ≫ _) (eval_ofGenerator _ _ _)).trans ?_
    show ((J.up V)ᘁ ◁ (ρ_ (J.up V)).hom ≫ ε_ (J.up V) (J.up V)ᘁ) ≫ 𝟙 (𝟙_ D) =
      ((tensorListAppendIso (endObject J.up) [(V, false)] [(V, true)]).hom ≫
          (((ρ_ (J.up V)ᘁ).hom ≫ eqToHom (J.endObject_eq (V, false))) ⊗ₘ
            ((ρ_ (J.up V)).hom ≫ 𝟙 (J.up V)))) ≫ J.cap V
    rw [J.evaluation_eq]
    simp [tensorListAppendIso_cons, tensorListAppendIso_nil, endObject]
    monoidal
  · exact (congrArg (· ≫ _) (eval_ofGenerator _ _ _)).trans (boxMap_comp_lineObjIso hJ f)

/-- **A reading whose coupons do not see the bracketing of their legs factors through the classes
of sliced diagrams.** -/
theorem value_eq_of_sliced_eq (hJ : IsPlain J) {X Y : FreeMonoidalCategory (C × Bool)}
    {T T' : RibbonDiagramB C X Y} (h : sliced T = sliced T') :
    J.toInterpretation.value T = J.toInterpretation.value T' :=
  (cancel_epi (lineObjIso J X).hom).1 ((map_sliced hJ T).symm.trans
    ((congrArg (fun m => (functor J).map m ≫ _) h).trans (map_sliced hJ T')))

end PlainReading

end SharedLemmasB

end
