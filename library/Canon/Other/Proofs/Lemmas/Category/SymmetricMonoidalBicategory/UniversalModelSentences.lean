import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.UniversalModel

/-!
# Sentences in the universal model

The universal model takes a sentence from the unit to the unit to a sentence isomorphic to it in
the presented bicategory.

## Main results

* `SymmetricMonoidalPresentation.Free.nonempty_iso_evalHom_universalModel`.
* `SymmetricMonoidalPresentation.Free.eval₂_universalModel_heq`: a paragraph between normalised
  sentences is its own value.
-/

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory SymmetricMonoidalComputad

universe u

variable {P : SymmetricMonoidalPresentation.{u}}

/-- A 2-morphism with an identity as value followed by one backwards is an identity. -/
theorem comp_eq_id_of_heq {M : Type*} [Category M] {p p' : M} (h : p' = p) {l : p' ⟶ p}
    {r : p ⟶ p'} (hl : HEq l (𝟙 p)) (hr : HEq r (𝟙 p)) : l ≫ r = 𝟙 p' ∧ r ≫ l = 𝟙 p := by
  subst h; cases hl; cases hr; simp

/-- Normalisation gives an isomorphic sentence. -/
def normaliseIso {a b : Word P.Obj} (f : Sentence P.Hom a b) :
    Iso (C := Free.mk (P := P) a ⟶ Free.mk (P := P) b) (normalise f) f where
  hom := cellMk (fromNormalise f)
  inv := cellMk (toNormalise f)
  hom_inv_id := cell_eq (η := .comp (fromNormalise f) (toNormalise f)) (θ := .id _) fun _ _ _ I =>
    (comp_eq_id_of_heq (evalHom_normalise _ f) (eval_fromNormalise I.toInterpretation f)
      (eval_toNormalise I.toInterpretation f)).1
  inv_hom_id := cell_eq (η := .comp (toNormalise f) (fromNormalise f)) (θ := .id _) fun _ _ _ I =>
    (comp_eq_id_of_heq (evalHom_normalise _ f) (eval_fromNormalise I.toInterpretation f)
      (eval_toNormalise I.toInterpretation f)).2

/-- The universal model takes a closed sentence to a sentence isomorphic to it. -/
theorem nonempty_iso_evalHom_universalModel (f : Sentence P.Hom .unit .unit) :
    Nonempty (Iso (C := Free.mk (P := P) .unit ⟶ Free.mk (P := P) .unit)
      ((universalModel (P := P)).evalHom f) f) :=
  ⟨eqToIso (eq_of_heq (ClassWords.eval_sentence f)) ≪≫ normaliseIso f⟩

/-- 2-morphisms with equal values in all small models are equal. -/
theorem heq_of_evalMember {a a' b b' : Free P} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    {η : f ⟶ g} {η' : f' ⟶ g'} (ha : a = a') (hb : b = b') (hf : HEq f f') (hg : HEq g g')
    (h : ∀ k, HEq (ClassWords.evalMember (F := SmallModel.model) k η)
      (ClassWords.evalMember (F := SmallModel.model) k η')) : HEq η η' := by
  subst ha hb
  cases hf; cases hg
  induction η using Quotient.inductionOn
  induction η' using Quotient.inductionOn
  exact heq_of_eq (ClassWords.cell_eq fun k => eq_of_heq (h k))

/-- A paragraph between normalised sentences is its own value in the universal model. -/
theorem eval₂_universalModel_heq {v w : Word P.Obj} {f g : Sentence P.Hom v w}
    (Q : P.toSymmetricMonoidalComputad.Paragraph f g) (hf : normalise f = f)
    (hg : normalise g = g) :
    HEq ((universalModel (P := P)).eval₂ Q)
      (cellMk (a := Free.mk v) (b := Free.mk w) (f := f) (g := g) Q) :=
  heq_of_evalMember (ClassWords.eval_word v) (ClassWords.eval_word w)
    ((ClassWords.eval_sentence f).trans (heq_of_eq hf))
    ((ClassWords.eval_sentence g).trans (heq_of_eq hg))
    fun k => ClassWords.evalMember_paragraph (F := SmallModel.model) k Q

end Canon.SymmetricMonoidalPresentation.Free
