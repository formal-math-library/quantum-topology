/-
Values under a homomorphism that are right at the associator, the braiding and the twist are
right on all paragraphs after a correction.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.BentContexts
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.Correction
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.HomomorphismValues
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.WordExtension

/-!
# The correction under a homomorphism

Let `Z` compare with the model of an anomaly-free modular object `D` of `LinCat^ss_k` on that of
`S`.  Let values in the target of `Z` be given of the 2-cells of `S` between sentences out of the
unit into a family of words to which every word is carried by structure symbols, keeping
composition, coherence paragraphs and whiskering by sentences between these words.  If they are
the images under `Z` at the associator, the braiding and the twist in injective contexts, then
they are the images under `Z` of all paragraphs up to invertible 2-cells at the sentences.

## Main results

* `ShortProofs.TuraevViroExtended.exists_map_correction`: the correction.
-/

universe w₁ v₁ u₁ w v u u' t₀

open CategoryTheory Bicategory BordismPresentation RibbonGen₁ RibbonGen₂
  CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {B : SymMonBicat.{w₁, v₁, u₁}} {S : ModularObjectData B}

/-- The values `v` are the images under `Z` at the generator `x` in some context out of the unit
into a word of the family `R` which is injective on 2-cells in the modular models in the target. -/
def IsImageAt {V : SymMonBicat.{w, v, u}} (Z : SymmetricMonoidalHomomorphism B V)
    (hS : S.IsAnomalyFree) {ι : Type t₀} (R : ι → FreeMonoidalCategory PUnit.{u' + 1})
    (v : ∀ i (s s' : BinarySentence RibbonGen₁.{u'} .unit (R i)),
      ((modelOfData S hS).sentence s ⟶ (modelOfData S hS).sentence s') →
        (Z.map ((modelOfData S hS).sentence s) ⟶ Z.map ((modelOfData S hS).sentence s')))
    {a b : FreeMonoidalCategory PUnit.{u' + 1}} {f g : BinarySentence RibbonGen₁.{u'} a b}
    (x : RibbonGen₂ f g) : Prop :=
  ∃ (i : ι) (K : Context RibbonGen₁.{u'} .unit (R i) a b),
    (∀ ψ : ModularModel.modularRelations.{u'}.Model V,
      Function.Injective (K.map V ψ.obj ψ.hom (f := f) (g := g))) ∧
    v i _ _ ((modelOfData S hS).paragraph (K.paragraph (Paragraph.ofGen x))) =
      Z.map₂ ((modelOfData S hS).paragraph (K.paragraph (Paragraph.ofGen x)))

/-- **The correction under a homomorphism.** -/
theorem exists_map_correction
    (hS : S.IsAnomalyFree) {k : Type w} [Field k] [IsAlgClosed k]
    {V : DeligneSymMonBicat.{w, v, u} k} {D : ModularObjectData V.toSymMonBicat}
    (hD : D.IsAnomalyFree) (hsimple : HasSimpleUnit V D)
    {Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat}
    (T : SentenceTransport Z (modelOfData.{w₁, v₁, u₁, u'} S hS) (modelOfData D hD))
    {ι : Type t₀} (R : ι → FreeMonoidalCategory PUnit.{u' + 1})
    (hR : ∀ y, ∃ i, Nonempty (StructureEquiv y (R i)))
    (v : ∀ i (s s' : BinarySentence RibbonGen₁.{u'} .unit (R i)),
      ((modelOfData S hS).sentence s ⟶ (modelOfData S hS).sentence s') →
        (Z.map ((modelOfData S hS).sentence s) ⟶ Z.map ((modelOfData S hS).sentence s')))
    (hcomp : ∀ i (s s' s'' : BinarySentence RibbonGen₁.{u'} .unit (R i))
      (η : (modelOfData S hS).sentence s ⟶ (modelOfData S hS).sentence s')
      (θ : (modelOfData S hS).sentence s' ⟶ (modelOfData S hS).sentence s''),
      v i s s'' (η ≫ θ) = v i s s' η ≫ v i s' s'' θ)
    (hcoh : ∀ i {s s' : BinarySentence RibbonGen₁.{u'} .unit (R i)}
      (p : Paragraph RibbonGen₂.{u'} s s'), p.IsCoherence →
        v i s s' ((modelOfData S hS).paragraph p) = Z.map₂ ((modelOfData S hS).paragraph p))
    (hwhisker : ∀ {i j} (h : BinarySentence RibbonGen₁.{u'} (R i) (R j))
      (s s' : BinarySentence RibbonGen₁.{u'} .unit (R i))
      (η : (modelOfData S hS).sentence s ⟶ (modelOfData S hS).sentence s'),
      v j (h.comp s) (h.comp s') (η ▷ (modelOfData S hS).sentence h) =
        (Z.mapComp ((modelOfData S hS).sentence s) ((modelOfData S hS).sentence h)).hom ≫
          v i s s' η ▷ Z.map ((modelOfData S hS).sentence h) ≫
            (Z.mapComp ((modelOfData S hS).sentence s') ((modelOfData S hS).sentence h)).inv)
    (halpha : IsImageAt Z hS R v RibbonGen₂.alpha) (hbeta : IsImageAt Z hS R v RibbonGen₂.beta)
    (htheta : IsImageAt Z hS R v RibbonGen₂.theta) :
    ∃ c : ∀ i (s : BinarySentence RibbonGen₁.{u'} .unit (R i)),
        Z.map ((modelOfData S hS).sentence s) ≅ Z.map ((modelOfData S hS).sentence s),
      ∀ i (s s' : BinarySentence RibbonGen₁.{u'} .unit (R i))
        (p : Paragraph RibbonGen₂.{u'} s s'),
        Z.map₂ ((modelOfData S hS).paragraph p) ≫ (c i s').hom =
          (c i s).hom ≫ v i s s' ((modelOfData S hS).paragraph p) := by
  obtain ⟨τ, hτ⟩ := exists_sentenceValues_of_words (tN := dataHom₂.{_, _, _, u'} S)
    (tM := dataHom₂.{_, _, _, u'} D) R hR (fun i s s' η => T.cellEquiv s s' (v i s s' η))
    (fun i s s' s'' η θ =>
      (congrArg (T.cellEquiv s s'') (hcomp i s s' s'' η θ)).trans (T.cellEquiv_comp _ _))
    (fun i _ _ p hp => (congrArg (T.cellEquiv _ _) (hcoh i p hp)).trans (T.cellEquiv_paragraph p))
    (fun h s s' η => (congrArg (T.cellEquiv _ _) (hwhisker h s s' η)).trans
      (T.cellEquiv_whiskerRight _ h))
  let ψN : ModularModel.modularRelations.{u'}.Model B :=
    { obj := (modelOfData S hS).obj, hom := (modelOfData S hS).hom
      hom₂ := (modelOfData S hS).hom₂
      rel_eq := fun p q h => (modelOfData S hS).rel_eq p q (anomalyFree_rel_of_modular h) }
  let ψM : ModularModel.modularRelations.{u'}.Model V.toSymMonBicat :=
    { obj := (modelOfData D hD).obj, hom := (modelOfData D hD).hom
      hom₂ := (modelOfData D hD).hom₂
      rel_eq := fun p q h => (modelOfData D hD).rel_eq p q (anomalyFree_rel_of_modular h) }
  have hrep : ∀ a, τ.Represented a := SentenceValues.represented_modular (ψN := ψN) (ψM := ψM) τ
  have gen {a b : FreeMonoidalCategory PUnit.{u' + 1}} {f g : BinarySentence RibbonGen₁.{u'} a b}
      (x : RibbonGen₂ f g) (h : IsImageAt Z hS R v x) :
      τ.Agree (dataHom₂ S x) (dataHom₂ D x) := by
    obtain ⟨i, K, hK, h⟩ := h
    refine (hrep a).agree_of_value_eq K (hK ψM) ((hτ i _ _ _).trans ?_)
    have e := (congrArg (T.cellEquiv _ _) h).trans (T.cellEquiv_paragraph _)
    have e₁ : B.evalParagraph (fun _ => S.obj) (dataHom S) (dataHom₂ S) (Paragraph.ofGen x) =
        dataHom₂ S x := rfl
    have e₂ : V.toSymMonBicat.evalParagraph (fun _ => D.obj) (dataHom D) (dataHom₂ D)
        (Paragraph.ofGen x) = dataHom₂ D x := rfl
    rw [← e₁, ← e₂, ← K.evalParagraph_paragraph B _ _ (dataHom₂ S),
      ← K.evalParagraph_paragraph V.toSymMonBicat _ _ (dataHom₂ D)]
    exact e
  obtain ⟨γ, hγ⟩ := SentenceValues.exists_correction hS hD hsimple τ (gen _ halpha) (gen _ hbeta)
    (gen _ htheta)
  let E {y : FreeMonoidalCategory PUnit.{u' + 1}} (s s' : BinarySentence RibbonGen₁.{u'} .unit y) :=
    T.cellEquiv s s'
  refine ⟨fun i s =>
    { hom := (E s s).symm (sentenceIso γ s).hom
      inv := (E s s).symm (sentenceIso γ s).inv
      hom_inv_id := (E s s).injective ((T.cellEquiv_comp _ _).trans
        ((congrArg₂ (· ≫ ·) ((E s s).apply_symm_apply _) ((E s s).apply_symm_apply _)).trans
          ((sentenceIso γ s).hom_inv_id.trans (T.cellEquiv_id s).symm)))
      inv_hom_id := (E s s).injective ((T.cellEquiv_comp _ _).trans
        ((congrArg₂ (· ≫ ·) ((E s s).apply_symm_apply _) ((E s s).apply_symm_apply _)).trans
          ((sentenceIso γ s).inv_hom_id.trans (T.cellEquiv_id s).symm))) },
    fun i s s' p => (E s s').injective ?_⟩
  refine (T.cellEquiv_comp _ _).trans ((congrArg₂ (· ≫ ·) (T.cellEquiv_paragraph p)
    ((E s' s').apply_symm_apply _)).trans ((hγ s s' p).trans ?_))
  exact ((congrArg₂ (· ≫ ·) ((E s s).apply_symm_apply _)
    (hτ i s s' ((modelOfData S hS).paragraph p)).symm).symm.trans (T.cellEquiv_comp _ _).symm)

end ShortProofs.TuraevViroExtended

end
