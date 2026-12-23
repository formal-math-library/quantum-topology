/-
The eight handle cells of an anomaly-free modular object in `LinCat^ss_k` are forced by the five
invertible ones.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Category.Unique
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SentenceIso

/-!
# Correcting copants and cap so that the handle cells agree

Let `D` be an anomaly-free modular object of `LinCat^ss_k` and `D'` data with the same object,
pants, cup and invertible cells, whose eight remaining cells give values to paragraphs which
depend only on the values of the paragraphs in a second anomaly-free modular object `S`.  Then
`D'` is anomaly-free as well, hence there are invertible 2-cells between the copants and between
the caps which carry the eight cells of `D` to those of `D'`, and with them the value of every
paragraph.

In the comparison of the Turaev–Viro theory with a homomorphism, `S` is the standard input of
the bordism bicategory and `D'` the state sum values of the generators: only the five invertible
generators have to be compared by hand.

## Main results

* `ShortProofs.TuraevViroExtended.isAnomalyFree_of_dataValue_eq`: anomaly-freeness passes along
  values that depend only on values.
* `ShortProofs.TuraevViroExtended.exists_handleGauge_of_isAnomalyFree`: the correction between
  anomaly-free data.
* `ShortProofs.TuraevViroExtended.exists_handleGauge`: the correction when only the dependence on
  values in `S` is known.
* `ShortProofs.TuraevViroExtended.exists_handleGauge_of_map`: the same for a map of 2-cells
  which sends the values of paragraphs in `S` to those in `D'`.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u u'

open CategoryTheory Bicategory BordismPresentation RibbonGen₁ RibbonGen₂
open scoped CategoryTheory.Prod

namespace ShortProofs.TuraevViroExtended

/-- Data are an anomaly-free modular object when the values which they give to paragraphs depend
only on the values in an anomaly-free modular object. -/
theorem isAnomalyFree_of_dataValue_eq {B : SymMonBicat.{w₁, v₁, u₁}}
    {N : SymMonBicat.{w₂, v₂, u₂}} {S : ModularObjectData B} (hS : S.IsAnomalyFree)
    {D : ModularObjectData N}
    (hdep : ∀ {a b : FreeMonoidalCategory PUnit.{u' + 1}}
      {f g : BinarySentence RibbonGen₁.{u'} a b}
      (p q : Paragraph RibbonGen₂.{u'} f g), dataValue S p = dataValue S q →
        dataValue D p = dataValue D q) :
    D.IsAnomalyFree :=
  (forall_rel_iff.{w₂, v₂, u₂, u'} D).1 fun p q h => hdep p q ((forall_rel_iff S).2 hS p q h)

section Squares

variable {M : Type*} [Bicategory M] {a b : M} {f : a ⟶ b} {g g' : b ⟶ a}

/-- A cell into `f ≫ g`, moved by a change of `g`, in the form of a naturality square. -/
theorem unit_square_right (x : 𝟙 a ⟶ f ≫ g) (y : 𝟙 a ⟶ f ≫ g') (δ : g ≅ g')
    (h : x ≫ f ◁ δ.hom = y) :
    x ≫ (whiskerRightIso (Iso.refl f) g ≪≫ whiskerLeftIso f δ).hom =
      (Iso.refl (𝟙 a)).hom ≫ y := by
  simp [← h]

/-- A cell out of `f ≫ g`, moved by a change of `g`, in the form of a naturality square. -/
theorem counit_square_right (x : f ≫ g ⟶ 𝟙 a) (y : f ≫ g' ⟶ 𝟙 a) (δ : g ≅ g')
    (h : f ◁ δ.hom ≫ y = x) :
    x ≫ (Iso.refl (𝟙 a)).hom =
      (whiskerRightIso (Iso.refl f) g ≪≫ whiskerLeftIso f δ).hom ≫ y := by
  simp [← h]

/-- A cell into `g ≫ f`, moved by a change of `g`, in the form of a naturality square. -/
theorem unit_square_left (x : 𝟙 b ⟶ g ≫ f) (y : 𝟙 b ⟶ g' ≫ f) (δ : g ≅ g')
    (h : x ≫ δ.hom ▷ f = y) :
    x ≫ (whiskerRightIso δ f ≪≫ whiskerLeftIso g' (Iso.refl f)).hom =
      (Iso.refl (𝟙 b)).hom ≫ y := by
  simp [← h]

/-- A cell out of `g ≫ f`, moved by a change of `g`, in the form of a naturality square. -/
theorem counit_square_left (x : g ≫ f ⟶ 𝟙 b) (y : g' ≫ f ⟶ 𝟙 b) (δ : g ≅ g')
    (h : δ.hom ▷ f ≫ y = x) :
    x ≫ (Iso.refl (𝟙 b)).hom =
      (whiskerRightIso δ f ≪≫ whiskerLeftIso g' (Iso.refl f)).hom ≫ y := by
  simp [← h]

end Squares

variable {k : Type w} [Field k] [IsAlgClosed k]
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v, u} k}
  (D : ModularObjectData V.toSymMonBicat)
  (comul : D.obj ⟶ V.toSymMonBicat.monoidal.tensorObj D.obj D.obj)
  (counit : D.obj ⟶ V.toSymMonBicat.monoidal.tensorUnit.unit)
  (eta : 𝟙 (V.toSymMonBicat.monoidal.tensorObj D.obj D.obj) ⟶ D.mul ≫ comul)
  (epsilon : comul ≫ D.mul ⟶ 𝟙 D.obj)
  (etaDagger : D.mul ≫ comul ⟶ 𝟙 (V.toSymMonBicat.monoidal.tensorObj D.obj D.obj))
  (epsilonDagger : 𝟙 D.obj ⟶ comul ≫ D.mul)
  (nu : 𝟙 V.toSymMonBicat.monoidal.tensorUnit.unit ⟶ D.unit ≫ counit)
  (mu : counit ≫ D.unit ⟶ 𝟙 D.obj)
  (nuDagger : D.unit ≫ counit ⟶ 𝟙 V.toSymMonBicat.monoidal.tensorUnit.unit)
  (muDagger : 𝟙 D.obj ⟶ counit ≫ D.unit)

/-- The data `D` with copants, cap and the eight handle cells replaced. -/
abbrev withHandles : ModularObjectData V.toSymMonBicat :=
  { D with
    comul := comul, counit := counit, eta := eta, epsilon := epsilon,
    etaDagger := etaDagger, epsilonDagger := epsilonDagger, nu := nu, mu := mu,
    nuDagger := nuDagger, muDagger := muDagger }

variable {D comul counit}

/-- The comparison of the values of the generating 1-morphisms: the identity at pants and cup,
the given 2-cells at copants and cap. -/
def handleIso (δ : D.comul ≅ comul) (γ : D.counit ≅ counit) :
    {a b : FreeMonoidalCategory PUnit.{u' + 1}} → (x : RibbonGen₁.{u'} a b) →
      (dataHom D x ≅
        dataHom (withHandles D comul counit eta epsilon etaDagger epsilonDagger nu mu nuDagger
          muDagger) x)
  | _, _, .pants => Iso.refl _
  | _, _, .copants => δ
  | _, _, .cup => Iso.refl _
  | _, _, .cap => γ

variable {B : SymMonBicat.{w₁, v₁, u₁}} {S : ModularObjectData B}

/-- **The gauge lemma.**  Anomaly-free data which differ only in copants, cap and the eight handle
cells differ by a correction of the copants and of the cap, which carries the value of every
paragraph in the first to its value in the second. -/
theorem exists_handleGauge_of_isAnomalyFree (hD : D.IsAnomalyFree)
    (hD' : (withHandles D comul counit eta epsilon etaDagger epsilonDagger nu mu nuDagger
      muDagger).IsAnomalyFree) :
    ∃ (δ : D.comul ≅ comul) (γ : D.counit ≅ counit),
      ∀ {a b : FreeMonoidalCategory PUnit.{u' + 1}} {f g : BinarySentence RibbonGen₁.{u'} a b}
        (p : Paragraph RibbonGen₂.{u'} f g),
        dataValue D p ≫ (sentenceIso (handleIso eta epsilon etaDagger epsilonDagger nu mu nuDagger
            muDagger δ γ) g).hom =
          (sentenceIso (handleIso eta epsilon etaDagger epsilonDagger nu mu nuDagger muDagger δ γ)
              f).hom ≫
            dataValue (withHandles D comul counit eta epsilon etaDagger epsilonDagger nu mu
              nuDagger muDagger) p := by
  obtain ⟨δ, γ, ⟨h₁, h₂, h₃, h₄⟩, h₅, h₆, h₇, h₈⟩ :=
    CategoryOfModularObject.exists_iso_of_isAnomalyFree V D hD hD.1.1.2.2.2.1 comul counit eta
      epsilon etaDagger epsilonDagger nu mu nuDagger muDagger
      hD'
  refine ⟨δ, γ, fun p => evalParagraph_comp_sentenceIso _ (fun x => ?_) p⟩
  cases x with
  | alpha =>
    exact square_of_eq_id _ (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl) rfl)
      (whisker_eq_id rfl (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl) rfl))
  | alphaInv =>
    exact square_of_eq_id _
      (whisker_eq_id rfl (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl) rfl))
      (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl) rfl)
  | lam => exact square_of_eq_id _ (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl) rfl) rfl
  | lamInv => exact square_of_eq_id _ rfl (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl) rfl)
  | rho => exact square_of_eq_id _ (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl) rfl) rfl
  | rhoInv => exact square_of_eq_id _ rfl (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl) rfl)
  | beta => exact square_of_eq_id _ rfl (whisker_eq_id rfl rfl)
  | betaInv => exact square_of_eq_id _ (whisker_eq_id rfl rfl) rfl
  | theta => exact square_of_eq_id _ rfl rfl
  | thetaInv => exact square_of_eq_id _ rfl rfl
  | eta => exact unit_square_right _ _ δ h₁
  | epsilon => exact counit_square_left _ _ δ h₂
  | etaDagger => exact counit_square_right _ _ δ h₄
  | epsilonDagger => exact unit_square_left _ _ δ h₃
  | nu => exact unit_square_right _ _ γ h₅
  | mu => exact counit_square_left _ _ γ h₆
  | nuDagger => exact counit_square_right _ _ γ h₈
  | muDagger => exact unit_square_left _ _ γ h₇

/-- The gauge lemma when the values of paragraphs in the data with replaced handles depend
only on their values in an anomaly-free modular object: a correction of the copants and of the cap
carries the value of every paragraph in `D` to its value in these data. -/
theorem exists_handleGauge (hS : S.IsAnomalyFree) (hD : D.IsAnomalyFree)
    (hdep : ∀ {a b : FreeMonoidalCategory PUnit.{u' + 1}}
      {f g : BinarySentence RibbonGen₁.{u'} a b}
      (p q : Paragraph RibbonGen₂.{u'} f g), dataValue S p = dataValue S q →
        dataValue (withHandles D comul counit eta epsilon etaDagger epsilonDagger nu mu nuDagger
            muDagger) p =
          dataValue (withHandles D comul counit eta epsilon etaDagger epsilonDagger nu mu nuDagger
            muDagger) q) :
    ∃ (δ : D.comul ≅ comul) (γ : D.counit ≅ counit),
      ∀ {a b : FreeMonoidalCategory PUnit.{u' + 1}} {f g : BinarySentence RibbonGen₁.{u'} a b}
        (p : Paragraph RibbonGen₂.{u'} f g),
        dataValue D p ≫ (sentenceIso (handleIso eta epsilon etaDagger epsilonDagger nu mu nuDagger
            muDagger δ γ) g).hom =
          (sentenceIso (handleIso eta epsilon etaDagger epsilonDagger nu mu nuDagger muDagger δ γ)
              f).hom ≫
            dataValue (withHandles D comul counit eta epsilon etaDagger epsilonDagger nu mu
              nuDagger muDagger) p :=
  exists_handleGauge_of_isAnomalyFree eta epsilon etaDagger epsilonDagger nu mu nuDagger muDagger hD
    (isAnomalyFree_of_dataValue_eq hS hdep)

/-- The gauge lemma for a map `τ` on 2-cells between values of sentences, such as the state sum,
which sends the values of paragraphs in `S` to those in the data with replaced handles. -/
theorem exists_handleGauge_of_map (hS : S.IsAnomalyFree) (hD : D.IsAnomalyFree)
    (τ : ∀ {a b : FreeMonoidalCategory PUnit.{u' + 1}}
      (f g : BinarySentence RibbonGen₁.{u'} a b),
      (B.evalSentence (fun _ => S.obj) (dataHom S) f ⟶
          B.evalSentence (fun _ => S.obj) (dataHom S) g) →
        (V.toSymMonBicat.evalSentence (fun _ => D.obj) (dataHom (withHandles D comul counit eta
              epsilon etaDagger epsilonDagger nu mu nuDagger muDagger)) f ⟶
          V.toSymMonBicat.evalSentence (fun _ => D.obj) (dataHom (withHandles D comul counit eta
              epsilon etaDagger epsilonDagger nu mu nuDagger muDagger)) g))
    (hτ : ∀ {a b : FreeMonoidalCategory PUnit.{u' + 1}}
      {f g : BinarySentence RibbonGen₁.{u'} a b}
      (p : Paragraph RibbonGen₂.{u'} f g),
        τ f g (dataValue S p) = dataValue (withHandles D comul counit eta epsilon etaDagger
          epsilonDagger nu mu nuDagger muDagger) p) :
    ∃ (δ : D.comul ≅ comul) (γ : D.counit ≅ counit),
      ∀ {a b : FreeMonoidalCategory PUnit.{u' + 1}} {f g : BinarySentence RibbonGen₁.{u'} a b}
        (p : Paragraph RibbonGen₂.{u'} f g),
        dataValue D p ≫ (sentenceIso (handleIso eta epsilon etaDagger epsilonDagger nu mu nuDagger
            muDagger δ γ) g).hom =
          (sentenceIso (handleIso eta epsilon etaDagger epsilonDagger nu mu nuDagger muDagger δ γ)
              f).hom ≫ τ f g (dataValue S p) := by
  obtain ⟨δ, γ, h⟩ := exists_handleGauge eta epsilon etaDagger epsilonDagger nu mu nuDagger
    muDagger hS hD fun p q e => ((hτ p).symm.trans (congrArg (τ _ _) e)).trans (hτ q)
  exact ⟨δ, γ, fun p => (h p).trans (congrArg (_ ≫ ·) (hτ p).symm)⟩

end ShortProofs.TuraevViroExtended
