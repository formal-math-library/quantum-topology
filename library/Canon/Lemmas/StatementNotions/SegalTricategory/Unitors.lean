/-
Unitors from comparisons of composites and of identities.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.Bicategory.PointwiseEquivalence
import Canon.Lemmas.Bicategory.Rebracket
import Canon.Lemmas.StatementNotions.SegalTricategory.Strings

/-!
# Unitors from comparisons of composites and of identities

In a Segal diagram of bicategories, let `ι` compare an identity with the degenerate arrow at a
vertex, and let `χ` compare the composite of this arrow and an arrow `τ` with `τ`. Then
`(ι ⊗ 1) ≫ χ` is a left unitor, and similarly on the right.

* `StatementNotions.SegalTricategory.arrow_pair`: the arrow of a string on two objects.
* `StatementNotions.SegalTricategory.exists_leftUnitor_pair`,
  `StatementNotions.SegalTricategory.exists_rightUnitor_pair`: the unitors, for one pair of objects.
-/

universe w v u uO w₁ v₁ u₁

noncomputable section

open CategoryTheory Opposite CobordismLurie LabelledSimplex AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

open Trifunctor

section Unitors

variable {A : Type u} [Bicategory.{w, v} A] {H : Type u₁} [Bicategory.{w₁, v₁} H]
  (J : LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ H) {F : A ⥤ᵖ H}

/-- The constant pseudofunctor at the value of `J`. -/
abbrev constantAt : A ⥤ᵖ H :=
  ((Bicategory.Prod.sectL A pt).toPseudofunctor.comp (Bicategory.Prod.snd A _).toPseudofunctor).comp
    J

/-- The pair of a transformation from a constant pseudofunctor and of an identity. -/
def unitLeft (ι : constantAt J ⟶ F) :
    (Bicategory.Prod.sectR pt A).toPseudofunctor.comp (prodMap J (Pseudofunctor.id A)) ⟶
      pairing F (Pseudofunctor.id A) where
  app τ := ι.app τ ×ₘ 𝟙 τ
  naturality g := Iso.prod (ι.naturality g) (idNat g)
  naturality_naturality η := Prod.ext (ι.naturality_naturality η)
    ((Pseudofunctor.StrongTrans.id (Pseudofunctor.id A)).naturality_naturality η)
  naturality_id a := by
    have e₁ : ((pairing F (Pseudofunctor.id A)).mapId a).hom = ((F.mapId a).hom ×ₘ 𝟙 _) :=
      Prod.ext ((F.map₂_id _ =≫ _).trans (Category.id_comp _)) (Category.id_comp _)
    have e₂ : (((Bicategory.Prod.sectR pt A).toPseudofunctor.comp
        (prodMap J (Pseudofunctor.id A))).mapId a).hom = (((constantAt J).mapId a).hom ×ₘ 𝟙 _) :=
      Prod.ext (congrArg (fun i => J.map₂ i ≫ _) (Subsingleton.elim _ _)) (Category.id_comp _)
    rw [e₁, e₂]
    exact Prod.ext (ι.naturality_id a)
      ((Pseudofunctor.StrongTrans.id (Pseudofunctor.id A)).naturality_id a)
  naturality_comp f g := by
    have e₁ : ((pairing F (Pseudofunctor.id A)).mapComp f g).hom = ((F.mapComp f g).hom ×ₘ 𝟙 _) :=
      Prod.ext ((F.map₂_id _ =≫ _).trans (Category.id_comp _)) (Category.id_comp _)
    have e₂ : (((Bicategory.Prod.sectR pt A).toPseudofunctor.comp
        (prodMap J (Pseudofunctor.id A))).mapComp f g).hom =
          (((constantAt J).mapComp f g).hom ×ₘ 𝟙 _) :=
      Prod.ext (congrArg (fun i => J.map₂ i ≫ _) (Subsingleton.elim _ _)) (Category.id_comp _)
    rw [e₁, e₂]
    exact Prod.ext (ι.naturality_comp f g)
      ((Pseudofunctor.StrongTrans.id (Pseudofunctor.id A)).naturality_comp f g)

/-- The pair of an identity and of a transformation from a constant pseudofunctor. -/
def unitRight (ι : constantAt J ⟶ F) :
    (Bicategory.Prod.sectL A pt).toPseudofunctor.comp (prodMap (Pseudofunctor.id A) J) ⟶
      pairing (Pseudofunctor.id A) F where
  app τ := 𝟙 τ ×ₘ ι.app τ
  naturality g := Iso.prod (idNat g) (ι.naturality g)
  naturality_naturality η := Prod.ext
    ((Pseudofunctor.StrongTrans.id (Pseudofunctor.id A)).naturality_naturality η)
    (ι.naturality_naturality η)
  naturality_id a := by
    have e₁ : ((pairing (Pseudofunctor.id A) F).mapId a).hom = (𝟙 _ ×ₘ (F.mapId a).hom) :=
      Prod.ext (Category.id_comp _) ((F.map₂_id _ =≫ _).trans (Category.id_comp _))
    have e₂ : (((Bicategory.Prod.sectL A pt).toPseudofunctor.comp
        (prodMap (Pseudofunctor.id A) J)).mapId a).hom = (𝟙 _ ×ₘ ((constantAt J).mapId a).hom) :=
      Prod.ext (Category.id_comp _) (congrArg (fun i => J.map₂ i ≫ _) (Subsingleton.elim _ _))
    rw [e₁, e₂]
    exact Prod.ext ((Pseudofunctor.StrongTrans.id (Pseudofunctor.id A)).naturality_id a)
      (ι.naturality_id a)
  naturality_comp f g := by
    have e₁ : ((pairing (Pseudofunctor.id A) F).mapComp f g).hom = (𝟙 _ ×ₘ (F.mapComp f g).hom) :=
      Prod.ext (Category.id_comp _) ((F.map₂_id _ =≫ _).trans (Category.id_comp _))
    have e₂ : (((Bicategory.Prod.sectL A pt).toPseudofunctor.comp
        (prodMap (Pseudofunctor.id A) J)).mapComp f g).hom =
          (𝟙 _ ×ₘ ((constantAt J).mapComp f g).hom) :=
      Prod.ext (Category.id_comp _) (congrArg (fun i => J.map₂ i ≫ _) (Subsingleton.elim _ _))
    rw [e₁, e₂]
    exact Prod.ext ((Pseudofunctor.StrongTrans.id (Pseudofunctor.id A)).naturality_comp f g)
      (ι.naturality_comp f g)

/-- The left unitor `(ι ⊗ 1) ≫ χ`. -/
theorem exists_leftUnitor_pair (T : H × A ⥤ᵖ A) {P : A ⥤ᵖ A} (hP : Pseudofunctor.id A = P)
    (ι : constantAt J ⟶ F) (χ : (diag A).toPseudofunctor.comp ((F.prod P).comp T) ⟶ P)
    (hι : ∀ τ, Bicategory.IsEquivalence (ι.app τ)) (hχ : ∀ τ, Bicategory.IsEquivalence (χ.app τ)) :
    ∃ (l : Bicategory.Equivalence ((Bicategory.Prod.sectR pt A).toPseudofunctor.comp
          ((prodMap J (Pseudofunctor.id A)).comp T)) (Pseudofunctor.id A))
      (γ : ∀ τ, T.map (ι.app τ ×ₘ 𝟙 (P.obj τ)) ≫ χ.app τ ≅ l.hom.app (P.obj τ)),
      ∀ {τ τ' : A} (g : τ ⟶ τ'),
        T.map (J.map (𝟙 pt) ×ₘ P.map g) ◁ (γ τ').hom ≫ (l.hom.naturality (P.map g)).hom =
          (pasteNat ((T.mapComp (J.map (𝟙 pt) ×ₘ P.map g) (ι.app τ' ×ₘ 𝟙 (P.obj τ'))).symm ≪≫
              T.map₂Iso (Iso.prod (ι.naturality g) (idNat (P.map g))) ≪≫
              T.mapComp (ι.app τ ×ₘ 𝟙 (P.obj τ)) (F.map g ×ₘ P.map g)) (χ.naturality g)).hom ≫
            (γ τ).hom ▷ P.map g := by
  subst hP
  let σ :=
    (Pseudofunctor.StrongTrans.postWhisker (unitLeft J ι) T).rebracketTarget.rebracketSource ≫ χ
  obtain ⟨σ', ⟨u⟩, ⟨c⟩⟩ := Pseudofunctor.StrongTrans.isEquivalence_of_app σ fun τ => by
    obtain ⟨f, ⟨u⟩, ⟨c⟩⟩ := hι τ
    exact .comp (SymBicatGeneral.isEquivalence_pseudofunctor_map T (f := ι.app τ ×ₘ 𝟙 τ)
      ⟨f ×ₘ 𝟙 τ, ⟨Iso.prod u (λ_ _).symm⟩, ⟨Iso.prod c (λ_ _)⟩⟩) (hχ τ)
  refine ⟨.mkOfAdjointifyCounit u c, fun τ => Iso.refl _, fun {τ τ'} g => ?_⟩
  exact ((Bicategory.whiskerLeft_id _ _ =≫ _).trans (Category.id_comp _)).trans
    ((_ ≫= Bicategory.id_whiskerRight _ _).trans (Category.comp_id _)).symm

/-- The right unitor `(1 ⊗ ι) ≫ χ`. -/
theorem exists_rightUnitor_pair (T : A × H ⥤ᵖ A) {P : A ⥤ᵖ A} (hP : Pseudofunctor.id A = P)
    (ι : constantAt J ⟶ F) (χ : (diag A).toPseudofunctor.comp ((P.prod F).comp T) ⟶ P)
    (hι : ∀ τ, Bicategory.IsEquivalence (ι.app τ)) (hχ : ∀ τ, Bicategory.IsEquivalence (χ.app τ)) :
    ∃ (r : Bicategory.Equivalence ((Bicategory.Prod.sectL A pt).toPseudofunctor.comp
          ((prodMap (Pseudofunctor.id A) J).comp T)) (Pseudofunctor.id A))
      (δ : ∀ τ, T.map (𝟙 (P.obj τ) ×ₘ ι.app τ) ≫ χ.app τ ≅ r.hom.app (P.obj τ)),
      ∀ {τ τ' : A} (g : τ ⟶ τ'),
        T.map (P.map g ×ₘ J.map (𝟙 pt)) ◁ (δ τ').hom ≫ (r.hom.naturality (P.map g)).hom =
          (pasteNat ((T.mapComp (P.map g ×ₘ J.map (𝟙 pt)) (𝟙 (P.obj τ') ×ₘ ι.app τ')).symm ≪≫
              T.map₂Iso (Iso.prod (idNat (P.map g)) (ι.naturality g)) ≪≫
              T.mapComp (𝟙 (P.obj τ) ×ₘ ι.app τ) (P.map g ×ₘ F.map g)) (χ.naturality g)).hom ≫
            (δ τ).hom ▷ P.map g := by
  subst hP
  let σ :=
    (Pseudofunctor.StrongTrans.postWhisker (unitRight J ι) T).rebracketTarget.rebracketSource ≫ χ
  obtain ⟨σ', ⟨u⟩, ⟨c⟩⟩ := Pseudofunctor.StrongTrans.isEquivalence_of_app σ fun τ => by
    obtain ⟨f, ⟨u⟩, ⟨c⟩⟩ := hι τ
    exact .comp (SymBicatGeneral.isEquivalence_pseudofunctor_map T (f := 𝟙 τ ×ₘ ι.app τ)
      ⟨𝟙 τ ×ₘ f, ⟨Iso.prod (λ_ _).symm u⟩, ⟨Iso.prod (λ_ _) c⟩⟩) (hχ τ)
  refine ⟨.mkOfAdjointifyCounit u c, fun τ => Iso.refl _, fun {τ τ'} g => ?_⟩
  exact ((Bicategory.whiskerLeft_id _ _ =≫ _).trans (Category.id_comp _)).trans
    ((_ ≫= Bicategory.id_whiskerRight _ _).trans (Category.comp_id _)).symm

end Unitors

/-- The arrow of a string on two objects. -/
theorem arrow_pair {O : Type uO} (D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}) (a b : O) :
    Pseudofunctor.id (Arrow D a b) = arrow D (pair a b) 0 1 :=
  (D.map_id (op (pair a b))).symm.trans <|
    congrArg (fun f : pair a b ⟶ pair a b => D.map f.op) <| ext_pos fun i => match i with
      | 0 => rfl
      | 1 => rfl

end StatementNotions.SegalTricategory
