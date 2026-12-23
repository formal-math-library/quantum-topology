/-
The system of pieces of values of sentences in linear categories.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.Coherence
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.LinearColour

/-!
# Pieces of values in linear categories

Values of the generators of a computad in a Deligne symmetric monoidal structure on linear
categories give every sentence with coloured ends the space of morphisms from the pure tensor of
the target colours to the value at that of the source colours.  A simple family of colours for
each letter makes this a system of pieces: gluing is composition after the second functor, union
is the pure tensor, and a paragraph acts by its component.  Its spaces at the structure symbols
are spanned by the identifications of pure tensors.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.linearSystem`: the system.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.isSpanned_linearSystem`: the structure symbols are
  spanned by their vectors.
-/

open CategoryTheory Bicategory TensorProduct
open CategoryTheory.FinSemisimpleLinCat
open scoped CategoryTheory.Prod

universe w v u' u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u'} k) {G₀ : Type u}
  (o : G₀ → FinSemisimpleLinCat.{w, v, u'} k)
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (wordCat V o a ⟶ wordCat V o b))
  {I : Type u} (c : ∀ g, I → o g) {a b d a' b' : FreeMonoidalCategory G₀}

/-- The 1-cell of a sentence. -/
abbrev sentenceMap (s : BinarySentence G₁ a b) : wordCat V o a ⟶ wordCat V o b :=
  V.toSymMonBicat.evalSentence o m s

/-- The morphisms from the colours of the target to the value at those of the source. -/
abbrev pieceHom (s : BinarySentence G₁ a b) (X : WordColour I a) (Y : WordColour I b) : Type v :=
  colourPure V o c b Y ⟶ (sentenceMap V o m s).functor.obj (colourPure V o c a X)

/-- Composition after the second functor. -/
def pieceGlue (t : BinarySentence G₁ b d) (s : BinarySentence G₁ a b) (X : WordColour I a)
    (z : WordColour I b) (Y : WordColour I d) :
    pieceHom V o m c s X z →ₗ[k] pieceHom V o m c t z Y →ₗ[k]
      pieceHom V o m c (t.comp s) X Y :=
  LinearMap.mk₂ k (fun v w => w ≫ (sentenceMap V o m t).functor.map v)
    (fun _ _ w => (congrArg (w ≫ ·) (Functor.map_add _)).trans (Preadditive.comp_add _ _ _ w _ _))
    (fun r _ w => (congrArg (w ≫ ·) (Functor.map_smul _ _ _)).trans (Linear.comp_smul _ _ _ w r _))
    (fun _ w w' => Preadditive.add_comp _ _ _ w w' _)
    (fun r _ w => Linear.smul_comp _ _ _ r w _)

/-- The glued vector. -/
theorem pieceGlue_apply (t : BinarySentence G₁ b d) (s : BinarySentence G₁ a b)
    (X : WordColour I a) (z : WordColour I b) (Y : WordColour I d)
    (v : pieceHom V o m c s X z) (w : pieceHom V o m c t z Y) :
    pieceGlue V o m c t s X z Y v w = w ≫ (sentenceMap V o m t).functor.map v :=
  rfl

/-- The pure tensors of the pieces of two sentences identify the tensor product of their spaces
with the space of their union. -/
theorem exists_pieceUnion (s : BinarySentence G₁ a b) (t : BinarySentence G₁ a' b')
    (X : WordColour I a) (Y : WordColour I b) (X' : WordColour I a') (Y' : WordColour I b') :
    ∃ e : pieceHom V o m c s X Y ⊗[k] pieceHom V o m c t X' Y' ≃ₗ[k]
        pieceHom V o m c (s.tensor t) (X, X') (Y, Y'),
      ∀ v w, e (v ⊗ₜ w) = V.box.pureHom v w ≫ (V.box.mapPure (sentenceMap V o m s)
        (sentenceMap V o m t) (colourPure V o c a X) (colourPure V o c a' X')).inv := by
  obtain ⟨e, he⟩ := (V.box.isDeligneProduct (wordCat V o b) (wordCat V o b')).exists_homEquiv
    (colourPure V o c b Y) ((sentenceMap V o m s).functor.obj (colourPure V o c a X))
    (colourPure V o c b' Y') ((sentenceMap V o m t).functor.obj (colourPure V o c a' X'))
  refine ⟨e ≪≫ₗ Linear.homCongr k (Iso.refl _) (V.box.mapPure (sentenceMap V o m s)
    (sentenceMap V o m t) (colourPure V o c a X) (colourPure V o c a' X')).symm,
    fun v w => ?_⟩
  exact (Linear.homCongr_apply k _ _ _).trans ((congrArg (· ≫ _) (Category.id_comp _)).trans
    (congrArg (· ≫ _) (he v w)))

/-- The union of two pieces. -/
def pieceUnion (s : BinarySentence G₁ a b) (t : BinarySentence G₁ a' b')
    (X : WordColour I a) (Y : WordColour I b) (X' : WordColour I a') (Y' : WordColour I b') :
    pieceHom V o m c s X Y →ₗ[k] pieceHom V o m c t X' Y' →ₗ[k]
      pieceHom V o m c (s.tensor t) (X, X') (Y, Y') :=
  (TensorProduct.mk k _ _).compr₂ (exists_pieceUnion V o m c s t X Y X' Y').choose.toLinearMap

/-- The union is the pure tensor. -/
theorem pieceUnion_apply (s : BinarySentence G₁ a b) (t : BinarySentence G₁ a' b')
    (X : WordColour I a) (Y : WordColour I b) (X' : WordColour I a') (Y' : WordColour I b')
    (v : pieceHom V o m c s X Y) (w : pieceHom V o m c t X' Y') :
    pieceUnion V o m c s t X Y X' Y' v w = V.box.pureHom v w ≫
      (V.box.mapPure (sentenceMap V o m s) (sentenceMap V o m t) (colourPure V o c a X)
        (colourPure V o c a' X')).inv :=
  (exists_pieceUnion V o m c s t X Y X' Y').choose_spec v w

/-- The component of a 2-cell between sentences at coloured source, after a piece. -/
def pieceCell {f g : BinarySentence G₁ a b} (η : sentenceMap V o m f ⟶ sentenceMap V o m g)
    (X : WordColour I a) (Y : WordColour I b) :
    pieceHom V o m c f X Y →ₗ[k] pieceHom V o m c g X Y :=
  Linear.rightComp k (colourPure V o c b Y) (NatTrans.app η (colourPure V o c a X))

/-- The component after a piece. -/
theorem pieceCell_apply {f g : BinarySentence G₁ a b}
    (η : sentenceMap V o m f ⟶ sentenceMap V o m g) (X : WordColour I a) (Y : WordColour I b)
    (v : pieceHom V o m c f X Y) :
    pieceCell V o m c η X Y v = v ≫ NatTrans.app η (colourPure V o c a X) :=
  rfl

variable {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b →
    Type u}
  (t₂ : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (sentenceMap V o m f ⟶ sentenceMap V o m g))
  (hc : ∀ g, IsSimpleFamily k (c g))

/-- The system of pieces of values in linear categories. -/
def linearSystem : PieceSystem.{v} I k G₂ where
  space s X Y := ModuleCat.of k (pieceHom V o m c s X Y)
  glue t s X z Y := pieceGlue V o m c t s X z Y
  bijective_glue {a b _} t s X Y := by
    classical
    exact (isSimpleFamily_colourPure V o hc b).bijective_toModule (sentenceMap V o m t).functor
      (fun z => pieceGlue V o m c t s X z Y) fun _ _ _ => rfl
  union s t X Y X' Y' := pieceUnion V o m c s t X Y X' Y'
  bijective_union s t X Y X' Y' := by
    let e := (exists_pieceUnion V o m c s t X Y X' Y').choose
    have h : TensorProduct.lift (pieceUnion V o m c s t X Y X' Y') = e.toLinearMap :=
      TensorProduct.ext' fun v w => TensorProduct.lift.tmul v w
    rw [h]
    exact e.bijective
  symVec x X := (symPure V o c x X).inv
  symInvVec x Y := (symInvPure V o c x Y).inv
  act p X Y := pieceCell V o m c (V.toSymMonBicat.evalParagraph o m t₂ p) X Y

/-- An isomorphism from the value at colours to other colours spans the morphisms into it from
the colours. -/
theorem exists_eq_smul_inv {J : Type u} {D : FinSemisimpleLinCat.{w, v, u'} k} {G : J → D}
    (hG : IsSimpleFamily k G) {i j : J} {P : D} (e : P ≅ G j) (f : G i ⟶ P) :
    (i ≠ j → f = 0) ∧ (∀ h : i = j, ∃ r : k, f = r • (eqToHom (congrArg G h) ≫ e.inv)) := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [← cancel_mono e.hom, Limits.zero_comp]
    exact hG.eq_zero h _
  · rintro rfl
    obtain ⟨r, hr⟩ := hG.exists_eq_smul (f ≫ e.hom)
    refine ⟨r, ?_⟩
    rw [eqToHom_refl, Category.id_comp, ← cancel_mono e.hom, hr, Linear.smul_comp, e.inv_hom_id]

/-- The spaces at the structure symbols are spanned by the identifications of pure tensors. -/
theorem isSpanned_linearSystem : (linearSystem V o m c t₂ hc).IsSpanned where
  sym_eq_zero x X _ v h := (exists_eq_smul_inv (isSimpleFamily_colourPure V o hc _)
    (symPure V o c x X) v).1 (Ne.symm h)
  sym_eq_smul x X v := ((exists_eq_smul_inv (isSimpleFamily_colourPure V o hc _)
    (symPure V o c x X) v).2 rfl).imp fun r hr => hr.trans (congrArg (r • ·) (Category.id_comp _))
  symInv_eq_zero x Y _ v h := (exists_eq_smul_inv (isSimpleFamily_colourPure V o hc _)
    (symInvPure V o c x Y) v).1 (Ne.symm h)
  symInv_eq_smul x Y v := ((exists_eq_smul_inv (isSimpleFamily_colourPure V o hc _)
    (symInvPure V o c x Y) v).2 rfl).imp fun r hr => hr.trans (congrArg (r • ·) (Category.id_comp _))

end ShortProofs.TuraevViroExtended.Pieces

end
