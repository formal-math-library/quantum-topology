import Canon.Bridge.Proofs.CGP.SlicedWord
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Words with the values of given expressions

Every expression in elementary graphs between nested rows has the class of the expression of a
word of slices.  The value of the word is then the Reshetikhin–Turaev value of the expression
between fixed isomorphisms, so a combination of expressions that vanishes gives a combination of
words that vanishes.

## Main results

* `Links5.RibbonRelation.exists_word_rowsValue_eq`
* `Links5.RibbonRelation.sum_smul_eval_forgetWord_eq_zero`
-/

universe w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Links5.RibbonRelation

open Canon (TangleEnd SlicedTangle RibbonCategory)
open Canon.SlicedTangle (DiagramCategory)
open RibbonDiagramB.OtherBridge

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- **Every expression between nested rows has the class of a word.** -/
theorem exists_word_rowsValue_eq {s t : List (TangleEnd V)}
    (E : RibbonDiagramB V (nest s) (nest t)) :
    ∃ w : SlicedTangle V (BracketedColour V) s t,
      rowsReading.value (rowsExpression w.slices w.isPath) = rowsReading.value E := by
  let m : (⟨s⟩ : DiagramCategory V (BracketedColour V)) ⟶ ⟨t⟩ :=
    eqToHom (lineRow_eq (ends_nest s)).symm ≫ rowsReading.value E ≫
      eqToHom (lineRow_eq (ends_nest t))
  obtain ⟨w, hw⟩ : ∃ w : SlicedTangle V (BracketedColour V) s t,
      DiagramCategory.homMk (X := ⟨s⟩) (Y := ⟨t⟩) w = m := Quotient.exists_rep m
  have cancel : ∀ {P P' Q Q' : DiagramCategory V (BracketedColour V)} (p : P = P') (q : Q = Q')
      (f : P ⟶ Q), eqToHom p ≫ (eqToHom p.symm ≫ f ≫ eqToHom q) ≫ eqToHom q.symm = f := by
    rintro P _ Q _ rfl rfl f
    simp
  exact ⟨w, (rowsValue_rowsExpression w).trans ((congrArg (fun m => _ ≫ m ≫ _) hw).trans
    (cancel _ _ _))⟩

variable [BraidedCategory V] [RibbonCategory V]

/-- The value of an expression with the class of a word is the value of the word between fixed
isomorphisms. -/
theorem eval_eq_eval_forgetWord (θ : 𝟭 V ≅ 𝟭 V)
    (hθ : ∀ X : V, θ.hom.app X = (RibbonCategory.twist X).hom) {s t : List (TangleEnd V)}
    {w : SlicedTangle V (BracketedColour V) s t} {E : RibbonDiagramB V (nest s) (nest t)}
    (h : rowsReading.value (rowsExpression w.slices w.isPath) = rowsReading.value E) :
    (forgetWord w).eval id (fun _ _ f => f) =
      (eqToHom (congrArg evalFunctor.obj (line_nest s)).symm ≫ (lineIso (nest s)).hom) ≫
        RibbonDiagramB.eval θ E ≫
          (lineIso (nest t)).inv ≫ eqToHom (congrArg evalFunctor.obj (line_nest t)) := by
  have conj : ∀ {P P' Q Q' : DiagramCategory V (Canon.CouponColour V)} (p : P = P') (q : Q = Q')
      (f : P' ⟶ Q') {A B : V} (a : evalFunctor.obj P ≅ A) (b : evalFunctor.obj Q ≅ B) (e : A ⟶ B),
      evalFunctor.map (eqToHom p ≫ f ≫ eqToHom q.symm) ≫ b.hom = a.hom ≫ e →
        evalFunctor.map f = (eqToHom (congrArg evalFunctor.obj p).symm ≫ a.hom) ≫ e ≫ b.inv ≫
          eqToHom (congrArg evalFunctor.obj q) := by
    rintro P _ Q _ rfl rfl f A B a b e he
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at he
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, ← Category.assoc, ← he,
      Category.assoc, b.hom_inv_id, Category.comp_id]
  refine conj (line_nest s) (line_nest t) (DiagramCategory.homMk (forgetWord w)) _ _ _ ?_
  refine (congrArg (fun m => evalFunctor.map m ≫ (lineIso (nest t)).hom) ?_).trans
    (evaluation_map_sliced θ hθ E)
  exact (sliced_rowsExpression w).symm.trans (sliced_eq_of_rowsValue_eq h)

variable {k : Type w} [CommRing k] [Preadditive V] [Linear k V]

/-- **Vanishing combinations of expressions are vanishing combinations of words.** -/
theorem sum_smul_eval_forgetWord_eq_zero (θ : 𝟭 V ≅ 𝟭 V)
    (hθ : ∀ X : V, θ.hom.app X = (RibbonCategory.twist X).hom)
    {X Y : FreeMonoidalCategory (V × Bool)} {s t : List (TangleEnd V)} (a : nest s ⟶ X)
    (b : Y ⟶ nest t) {n : ℕ} {c : Fin n → k} {D : Fin n → RibbonDiagramB V X Y}
    (hD : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0)
    {w : Fin n → SlicedTangle V (BracketedColour V) s t}
    (hw : ∀ i, rowsReading.value (rowsExpression (w i).slices (w i).isPath) =
      rowsReading.value ((RibbonDiagramB.struct a).comp ((D i).comp (RibbonDiagramB.struct b)))) :
    ∑ i, c i • (forgetWord (w i)).eval id (fun _ _ f => f) = 0 := by
  have key : ∀ {A X Y B : V} (f : A ⟶ X) (g : Y ⟶ B) (h : Fin n → (X ⟶ Y)),
      ∑ i, c i • h i = 0 → ∑ i, c i • (f ≫ h i ≫ g) = 0 := fun f g h he => by
    simp only [← Linear.comp_smul, ← Preadditive.comp_sum]
    simp only [Linear.comp_smul, ← Linear.smul_comp, ← Preadditive.sum_comp, he,
      Limits.zero_comp, Limits.comp_zero]
  simp only [fun i => eval_eq_eval_forgetWord θ hθ (hw i)]
  exact key _ _ _ (key _ _ _ hD)

end Links5.RibbonRelation
