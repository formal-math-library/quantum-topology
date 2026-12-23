/-
Composites and associativity isomorphisms read in a presentation of the Brauer–Picard group.
-/
import Canon.Lemmas.TensorCat.Dual.AssociatorNaturality
import Canon.Lemmas.TensorCat.GradedExtension.CompositeFamily
import Canon.Lemmas.TensorCat.InducedPostcomp
import Canon.Lemmas.TensorCat.Picard.EquivalenceProduct
import Canon.Lemmas.TensorCat.Picard.Presentation
import Canon.Lemmas.TensorCat.Picard.UnitCoherence
import Canon.TensorCat.Picard.BrauerPicard

/-!
# The nerve of a class of invertible bimodule categories, read in a presentation

Let `S` be a 2-subgroup of invertible bimodule categories, presented as the categorical group `P`,
and let equivalences `F`, `G`, `H` name `M`, `N`, `L` by objects `X`, `Y`, `Z` of `P`.

* `TensorCat.BimodClass.isInvertible`, `exists_inverse`: consequences of the axioms.
* `TensorCat.BimodClass.GroupPresentation.Names`: a composite of `M` and `N` in `L` names a morphism
  `X ⊗ Y ⟶ Z`; `exists_names`, `Names.unique`, `exists_composite_names`.
* `TensorCat.BimodClass.GroupPresentation.nonempty_assocIso_iff`: four composites have an
  associativity isomorphism exactly when the named morphisms are associative.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w t v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

namespace FinBimodCat

variable {M N L L' : FinBimodCat k C C}

/-- A functor with an isomorphism to its composite with an equivalence is the identity. -/
theorem nonempty_iso_id_of_comp {f : M ⟶ L} (hf : f.toFunctor.IsEquivalence) {a : L ⟶ L}
    (e : f ≫ a ≅ f) : Nonempty (a ≅ 𝟙 L) := by
  obtain ⟨J, -, ⟨η⟩⟩ := exists_inverse_of_isEquivalence f hf
  exact ⟨(Bicategory.leftUnitor a).symm ≪≫ Bicategory.whiskerRightIso η.symm a ≪≫
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso J e ≪≫ η⟩

end FinBimodCat

open FinBimodCat

namespace BimodClass

variable {S : BimodClass.{w, w, w + 1, t} k C}

/-- An allowed equivalence has an allowed inverse. -/
theorem exists_inverse (S : BimodClass.{w, w, w + 1, t} k C) {M N : S.Obj}
    {F : S.toBimod M ⟶ S.toBimod N} (hF : S.IsEquiv F) :
    ∃ J, S.IsEquiv J ∧ Nonempty (F ≫ J ≅ 𝟙 _) ∧ Nonempty (J ≫ F ≅ 𝟙 _) := by
  obtain ⟨J, ⟨η₁⟩, ⟨η₂⟩⟩ := exists_inverse_of_isEquivalence F hF.2
  exact ⟨J, ⟨S.isHom_inverse hF.1 η₁ η₂, Functor.IsEquivalence.mk' F.toFunctor
    (toFunctorIso η₂).symm (toFunctorIso η₁)⟩, ⟨η₁⟩, ⟨η₂⟩⟩

/-- A composite of allowed equivalences is one. -/
theorem IsEquiv.comp {M N L : S.Obj} {F : S.toBimod M ⟶ S.toBimod N}
    {G : S.toBimod N ⟶ S.toBimod L} (hF : S.IsEquiv F) (hG : S.IsEquiv G) :
    S.IsEquiv (F ≫ G) :=
  ⟨S.isHom_comp hF.1 hG.1,
    have := hF.2; have := hG.2
    Functor.isEquivalence_trans F.toFunctor G.toFunctor⟩

/-- Every object of a 2-subgroup is an invertible bimodule category. -/
theorem isInvertible (S : BimodClass.{w, w, w + 1, t} k C) (M : S.Obj) :
    (S.toBimod M).IsInvertible := by
  obtain ⟨N, c, c', -, -⟩ := S.exists_inverse_obj M
  obtain ⟨E, hE⟩ := S.unit_isEquivalent
  exact ⟨S.toBimod N, ⟨c.postcomp E hE⟩, ⟨c'.postcomp E hE⟩⟩

/-- An object that is its own square is `C`, compatibly with the multiplication. -/
theorem exists_unit_of_composite (S : BimodClass.{w, w, w + 1, t} k C) {X : S.Obj}
    (c : Composite (S.toBimod X) (S.toBimod X) (S.toBimod X)) :
    ∃ U : S.toBimod X ⟶ FinBimodCat.regular C, U.toFunctor.IsEquivalence ∧
      c.IsInduced (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)) U U U :=
  c.exists_unit_of_idempotent ((S.isInvertible X).imp fun _ h => h.1)

namespace GroupPresentation

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] (pres : S.GroupPresentation P)

/-- The bimodule category named by an object of the presenting category. -/
abbrev named (X : P) : FinBimodCat k C C :=
  S.toBimod (pres.obj X)

/-- The composite `c` names the morphism `f` through `F`, `G` and `H`. -/
def Names {X Y Z : P} {M N L : S.Obj}
    (c : Composite (S.toBimod M) (S.toBimod N) (S.toBimod L)) (F : pres.named X ⟶ S.toBimod M)
    (G : pres.named Y ⟶ S.toBimod N) (H : pres.named Z ⟶ S.toBimod L) (f : X ⊗ Y ⟶ Z) : Prop :=
  (pres.tensor X Y).IsInduced c F G (pres.map f ≫ H)

variable {pres} {X Y Z : P} {M N L : S.Obj} {F : pres.named X ⟶ S.toBimod M}
  {G : pres.named Y ⟶ S.toBimod N} {H : pres.named Z ⟶ S.toBimod L}

/-- Every allowed composite names a morphism. -/
theorem exists_names {c : Composite (S.toBimod M) (S.toBimod N) (S.toBimod L)}
    (hc : S.IsComposite c) (hF : S.IsEquiv F) (hG : S.IsEquiv G) (hH : S.IsEquiv H) :
    ∃ f, pres.Names c F G H f := by
  obtain ⟨K, hK, hKe⟩ := (pres.tensor X Y).exists_isInduced_isEquivalence c F G hF.2 hG.2
  obtain ⟨J, hJ, ⟨η₁⟩, ⟨η₂⟩⟩ := S.exists_inverse hH
  have hK' : S.IsEquiv K :=
    ⟨S.isHom_of_isInduced (pres.tensor_isComposite X Y) hc hF.1 hG.1 hK, hKe⟩
  obtain ⟨f, ⟨e⟩⟩ := pres.map_surjective (K ≫ J) (hK'.comp hJ)
  refine ⟨f, IsInducedFunctor.of_iso ?_ hK⟩
  exact (Bicategory.rightUnitor K).symm ≪≫ Bicategory.whiskerLeftIso K η₂.symm ≪≫
    (Bicategory.associator K J _).symm ≪≫ Bicategory.whiskerRightIso e.symm _

/-- A composite names only one morphism. -/
theorem Names.unique {c : Composite (S.toBimod M) (S.toBimod N) (S.toBimod L)} (hH : H.toFunctor.IsEquivalence) {f g : X ⊗ Y ⟶ Z}
    (hf : pres.Names c F G H f) (hg : pres.Names c F G H g) : f = g := by
  obtain ⟨e⟩ := Composite.IsInduced.iso_of_iso hf hg (Iso.refl F) (Iso.refl G)
  obtain ⟨J, ⟨η₁⟩, -⟩ := exists_inverse_of_isEquivalence H hH
  exact pres.map_injective ⟨(Bicategory.rightUnitor _).symm ≪≫
    Bicategory.whiskerLeftIso _ η₁.symm ≪≫ (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso e J ≪≫ Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso _ η₁ ≪≫ Bicategory.rightUnitor _⟩

/-- Changing the name of the composite composes the named morphism. -/
theorem Names.of_comp {Z' : P} {c : Composite (S.toBimod M) (S.toBimod N) (S.toBimod L)}
    {H' : pres.named Z' ⟶ S.toBimod L} {f : X ⊗ Y ⟶ Z'}
    {g : Z' ⟶ Z} (h : pres.Names c F G H' f) (e : pres.map g ≫ H ≅ H') :
    pres.Names c F G H (f ≫ g) := by
  obtain ⟨e'⟩ := pres.map_comp f g
  exact IsInducedFunctor.of_iso ((Bicategory.whiskerRightIso e' H ≪≫
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ e).symm) h

/-- Every morphism is named by an allowed composite. -/
theorem exists_composite_names (hF : S.IsEquiv F) (hG : S.IsEquiv G)
    (hH : S.IsEquiv H) (f : X ⊗ Y ⟶ Z) :
    ∃ c : Composite (S.toBimod M) (S.toBimod N) (S.toBimod L),
      S.IsComposite c ∧ pres.Names c F G H f := by
  obtain ⟨L₀, c₀, hc₀⟩ := S.exists_isComposite M N
  obtain ⟨K, hK, hKe⟩ := (pres.tensor X Y).exists_isInduced_isEquivalence c₀ F G hF.2 hG.2
  have hK' : S.IsEquiv K :=
    ⟨S.isHom_of_isInduced (pres.tensor_isComposite X Y) hc₀ hF.1 hG.1 hK, hKe⟩
  obtain ⟨J, hJ, ⟨η₁⟩, ⟨η₂⟩⟩ := S.exists_inverse hK'
  have hE : S.IsEquiv (J ≫ pres.map f ≫ H) := hJ.comp ((pres.map_isEquiv f).comp hH)
  refine ⟨c₀.postcomp (J ≫ pres.map f ≫ H) hE.2, S.isComposite_postcomp hE.1 hc₀, ?_⟩
  refine IsInducedFunctor.of_iso ((Bicategory.associator K J (pres.map f ≫ H)).symm ≪≫
    Bicategory.whiskerRightIso η₁ _ ≪≫ Bicategory.leftUnitor _) ?_
  exact IsInducedFunctor.congr (c₀.postcomp _ hE.2).isBimoduleBalanced
    (Bicategory.rightUnitor F) (Bicategory.rightUnitor G)
    (IsInducedFunctor.comp hK (c₀.isInduced_postcomp _ hE.2))

section Associativity

variable {X₁ X₂ X₃ XP XQ XT : P} {M₁ M₂ M₃ MP MQ T : S.Obj}
  {F₁ : pres.named X₁ ⟶ S.toBimod M₁} {F₂ : pres.named X₂ ⟶ S.toBimod M₂}
  {F₃ : pres.named X₃ ⟶ S.toBimod M₃} {FP : pres.named XP ⟶ S.toBimod MP}
  {FQ : pres.named XQ ⟶ S.toBimod MQ} {FT : pres.named XT ⟶ S.toBimod T}
  {cP : Composite (S.toBimod M₁) (S.toBimod M₂) (S.toBimod MP)}
  {cX : Composite (S.toBimod MP) (S.toBimod M₃) (S.toBimod T)}
  {cQ : Composite (S.toBimod M₂) (S.toBimod M₃) (S.toBimod MQ)}
  {cY : Composite (S.toBimod M₁) (S.toBimod MQ) (S.toBimod T)} {fa : X₁ ⊗ X₂ ⟶ XP} {fl : XP ⊗ X₃ ⟶ XT} {fb : X₂ ⊗ X₃ ⟶ XQ}
  {fr : X₁ ⊗ XQ ⟶ XT}

/-- The associator of named composites is a functor `a` with `(fa ▷ _ ≫ fl) ≫ a` isomorphic to
the named `α ≫ _ ◁ fb ≫ fr`. -/
theorem exists_iso_of_isAssociator (na : pres.Names cP F₁ F₂ FP fa) (nl : pres.Names cX FP F₃ FT fl)
    (nb : pres.Names cQ F₂ F₃ FQ fb) (nr : pres.Names cY F₁ FQ FT fr) {a : S.toBimod T ⟶ S.toBimod T}
    (ha : Composite.IsAssociator cP cX cQ cY a) :
    Nonempty ((pres.map (fa ▷ X₃ ≫ fl) ≫ FT) ≫ a ≅
      pres.map ((α_ X₁ X₂ X₃).hom ≫ X₁ ◁ fb ≫ fr) ≫ FT) := by
  rw [← tensorHom_id, ← id_tensorHom]
  obtain ⟨i₁⟩ := pres.map_id X₃
  obtain ⟨i₂⟩ := pres.map_id X₁
  have h₁ : (pres.tensor (X₁ ⊗ X₂) X₃).IsInduced cX (pres.map fa ≫ FP) F₃
      (pres.map (fa ⊗ₘ 𝟙 X₃) ≫ pres.map fl ≫ FT) :=
    IsInducedFunctor.congr cX.isBimoduleBalanced (Iso.refl _)
      (Bicategory.whiskerRightIso i₁ _ ≪≫ Bicategory.leftUnitor _)
      (IsInducedFunctor.comp (pres.map_tensor fa (𝟙 X₃)) nl)
  have h₂ : (pres.tensor X₁ (X₂ ⊗ X₃)).IsInduced cY F₁ (pres.map fb ≫ FQ)
      (pres.map (𝟙 X₁ ⊗ₘ fb) ≫ pres.map fr ≫ FT) :=
    IsInducedFunctor.congr cY.isBimoduleBalanced
      (Bicategory.whiskerRightIso i₂ _ ≪≫ Bicategory.leftUnitor _) (Iso.refl _)
      (IsInducedFunctor.comp (pres.map_tensor (𝟙 X₁) fb) nr)
  obtain ⟨e⟩ := Composite.IsAssociator.nonempty_iso_comp (pres.map_associator X₁ X₂ X₃) ha na h₁
    nb h₂
  obtain ⟨c₁⟩ := pres.map_comp (fa ⊗ₘ 𝟙 X₃) fl
  obtain ⟨c₂⟩ := pres.map_comp (α_ X₁ X₂ X₃).hom ((𝟙 X₁ ⊗ₘ fb) ≫ fr)
  obtain ⟨c₃⟩ := pres.map_comp (𝟙 X₁ ⊗ₘ fb) fr
  exact ⟨Bicategory.whiskerRightIso
      (Bicategory.whiskerRightIso c₁ _ ≪≫ Bicategory.associator _ _ _) a ≪≫ e ≪≫
    Bicategory.whiskerLeftIso _ ((Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso c₃.symm _) ≪≫
    (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso c₂.symm _⟩

/-- **Associativity isomorphisms exist exactly when the named morphisms are associative.** -/
theorem nonempty_assocIso_iff (hFT : FT.toFunctor.IsEquivalence) (na : pres.Names cP F₁ F₂ FP fa)
    (nl : pres.Names cX FP F₃ FT fl) (nb : pres.Names cQ F₂ F₃ FQ fb)
    (nr : pres.Names cY F₁ FQ FT fr) :
    Nonempty (BimodClass.AssocIso cP cX cQ cY) ↔
      (α_ X₁ X₂ X₃).hom ≫ X₁ ◁ fb ≫ fr = fa ▷ X₃ ≫ fl := by
  constructor
  · rintro ⟨e⟩
    have ha : Composite.IsAssociator cP cX cQ cY (𝟙 (S.toBimod T)) :=
      ⟨cP.isBimoduleBalanced, cX.isBimoduleBalanced, cQ.isBimoduleBalanced,
        cY.isBimoduleBalanced, e.iso, e.isAssociatorIso⟩
    obtain ⟨i⟩ := exists_iso_of_isAssociator na nl nb nr ha
    obtain ⟨J, ⟨η₁⟩, -⟩ := exists_inverse_of_isEquivalence FT hFT
    exact (pres.map_injective ⟨(Bicategory.rightUnitor _).symm ≪≫
      Bicategory.whiskerLeftIso _ η₁.symm ≪≫ (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso ((Bicategory.rightUnitor _).symm ≪≫ i) J ≪≫
      Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ η₁ ≪≫
      Bicategory.rightUnitor _⟩).symm
  · intro h
    obtain ⟨a, -, ha, -, -⟩ := Composite.exists_isAssociator cP cX cQ cY
    obtain ⟨i⟩ := exists_iso_of_isAssociator na nl nb nr ha
    have := (pres.map_isEquiv (fa ▷ X₃ ≫ fl)).2
    have hf : (pres.map (fa ▷ X₃ ≫ fl) ≫ FT).toFunctor.IsEquivalence := by
      change ((pres.map (fa ▷ X₃ ≫ fl)).toFunctor ⋙ FT.toFunctor).IsEquivalence
      infer_instance
    obtain ⟨η⟩ := nonempty_iso_id_of_comp hf
      (i ≪≫ Bicategory.whiskerRightIso (eqToIso (congrArg pres.map h)) FT)
    exact BimodClass.nonempty_assocIso ha η

end Associativity

end GroupPresentation

end BimodClass

end TensorCat

end
