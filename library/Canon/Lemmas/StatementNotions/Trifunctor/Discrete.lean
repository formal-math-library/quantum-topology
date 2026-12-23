/-
The constraint cells of a trifunctor out of a set.
-/
import Canon.Lemmas.Bicategory.PointProjection
import Canon.Lemmas.StatementNotions.Tricategory.DiscretePseudofunctor
import Canon.StatementNotions.Trifunctor

/-!
# The constraint cells of a trifunctor out of a set

* `StatementNotions.comp_tensor`, `StatementNotions.comp_identity`: the restriction of the
  pseudofunctors `X ↦ F X ⊗ G X` and `X ↦ I_a` along a pseudofunctor.
* `StatementNotions.assocCell_naturality`, `StatementNotions.leftCell_naturality`,
  `StatementNotions.rightCell_naturality`: on a set, all families of cells `ω`, `γ` and `δ` are
  modifications.
-/

universe w v u w' v' u' w₁ v₁ u₁ u₀

open CategoryTheory AlgebraicTricategory
open CategoryTheory.Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions

open Trifunctor

variable {A : Type u} [Bicategory.{w, v} A] {B : Type u'} [Bicategory.{w', v'} B]

variable {𝒯 : AlgebraicTricategory.{w₁, v₁, u₁, u₀}} {a b c d : 𝒯.Obj}

section Tensor

variable (F : B ⥤ᵖ 𝒯.Hom a b) (G : B ⥤ᵖ 𝒯.Hom b c)

theorem tensor_mapId (x : B) : (tensor F G).mapId x =
    compHomIso 𝒯.comp (F.mapId x) (G.mapId x) ≪≫ compIdIso 𝒯.comp (F.obj x) (G.obj x) :=
  Iso.ext ((congrArg (· ≫ _) (((F.prod G).comp (𝒯.comp a b c)).map₂_id _)).trans
    (Category.id_comp _))

theorem tensor_mapComp_hom {x y z : B} (f : x ⟶ y) (g : y ⟶ z) : ((tensor F G).mapComp f g).hom =
    (compHomIso 𝒯.comp (F.mapComp f g) (G.mapComp f g)).hom ≫
      (compTensorator 𝒯.comp (F.map f) (F.map g) (G.map f) (G.map g)).inv :=
  (congrArg (· ≫ _) (((F.prod G).comp (𝒯.comp a b c)).map₂_id _)).trans (Category.id_comp _)

theorem comp_tensor (R : A ⥤ᵖ B) : R.comp (tensor F G) = tensor (R.comp F) (R.comp G) :=
  Pseudofunctor.ext_of_heq rfl
    (fun x => heq_of_eq (Iso.ext ((congrArg (_ ≫ Iso.hom ·) (tensor_mapId F G _)).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((𝒯.comp a b c).map₂_comp _ _).symm)).trans
          (congrArg Iso.hom (tensor_mapId (R.comp F) (R.comp G) x)).symm))))
    fun f g => heq_of_eq (Iso.ext ((congrArg (_ ≫ ·) (tensor_mapComp_hom F G _ _)).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((𝒯.comp a b c).map₂_comp _ _).symm)).trans
          (tensor_mapComp_hom (R.comp F) (R.comp G) f g).symm)))

end Tensor

theorem comp_identity (R : A ⥤ᵖ B) : R.comp (identity B a) = identity A a :=
  Pseudofunctor.ext_of_heq rfl
    (fun _ => heq_of_eq (Iso.ext ((congrArg (· ≫ _) ((𝒯.id a).map₂_id _)).trans
      (Category.id_comp _))))
    fun _ _ => heq_of_eq (Iso.ext ((congrArg (· ≫ _) ((𝒯.id a).map₂_id _)).trans
      (Category.id_comp _)))

section Cells

variable {f₀₁ : 𝒯.Hom a b} {f₁₂ : 𝒯.Hom b c} {f₂₃ : 𝒯.Hom c d} {f₀₂ : 𝒯.Hom a c} {f₁₃ : 𝒯.Hom b d}
  {f₀₃ : 𝒯.Hom a d} {p₀₁ : f₀₁ ⟶ f₀₁} {p₁₂ : f₁₂ ⟶ f₁₂} {p₂₃ : f₂₃ ⟶ f₂₃} {p₀₂ : f₀₂ ⟶ f₀₂}
  {p₁₃ : f₁₃ ⟶ f₁₃} {p₀₃ : f₀₃ ⟶ f₀₃} (e₀₁ : p₀₁ ≅ 𝟙 f₀₁) (e₁₂ : p₁₂ ≅ 𝟙 f₁₂) (e₂₃ : p₂₃ ≅ 𝟙 f₂₃)
  (e₀₂ : p₀₂ ≅ 𝟙 f₀₂) (e₁₃ : p₁₃ ≅ 𝟙 f₁₃) (e₀₃ : p₀₃ ≅ 𝟙 f₀₃)

/-- The naturality square of `χ` at identities. -/
def tensorSquare (χ₀₁₂ : compObj 𝒯.comp f₀₁ f₁₂ ⟶ f₀₂) :
    compHom 𝒯.comp p₀₁ p₁₂ ≫ χ₀₁₂ ≅ χ₀₁₂ ≫ p₀₂ :=
  unitSquare (compHomIso 𝒯.comp e₀₁ e₁₂ ≪≫ compIdIso 𝒯.comp f₀₁ f₁₂) e₀₂ χ₀₁₂

theorem assocCell_unitSquare {χ₀₁₂ : compObj 𝒯.comp f₀₁ f₁₂ ⟶ f₀₂}
    {χ₀₂₃ : compObj 𝒯.comp f₀₂ f₂₃ ⟶ f₀₃} {χ₁₂₃ : compObj 𝒯.comp f₁₂ f₂₃ ⟶ f₁₃}
    {χ₀₁₃ : compObj 𝒯.comp f₀₁ f₁₃ ⟶ f₀₃} (ω : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃) :
    compHom 𝒯.comp (compHom 𝒯.comp p₀₁ p₁₂) p₂₃ ◁ ω.hom ≫
        (pasteNat (compNat 𝒯.comp (tensorSquare e₀₁ e₁₂ e₀₂ χ₀₁₂) (idNat p₂₃))
          (tensorSquare e₀₂ e₂₃ e₀₃ χ₀₂₃)).hom =
      (pasteNat (assocNat 𝒯.associator p₀₁ p₁₂ p₂₃)
        (pasteNat (compNat 𝒯.comp (idNat p₀₁) (tensorSquare e₁₂ e₂₃ e₁₃ χ₁₂₃))
          (tensorSquare e₀₁ e₁₃ e₀₃ χ₀₁₃))).hom ≫ ω.hom ▷ p₀₃ := by
  simp only [tensorSquare]
  rw [idNat_eq_unitSquare e₂₃, idNat_eq_unitSquare e₀₁, compNat_unitSquare, compNat_unitSquare,
    assocNat_eq_unitSquare e₀₁ e₁₂ e₂₃, pasteNat_unitSquare, pasteNat_unitSquare,
    pasteNat_unitSquare, whiskerLeft_unitSquare]

theorem leftCell_unitSquare {i : 𝒯.Hom a a} {q : i ⟶ i} (e : q ≅ 𝟙 i) {ι : idObj 𝒯.id a ⟶ i}
    {χ : compObj 𝒯.comp i f₀₁ ⟶ f₀₁} (γ : LeftCell ι χ) :
    compHom 𝒯.comp (idHom 𝒯.id a) p₀₁ ◁ γ.hom ≫ (lNat 𝒯.leftUnitor p₀₁).hom =
      (pasteNat (compNat 𝒯.comp (unitSquare ((𝒯.id a).mapId pt) e ι) (idNat p₀₁))
        (tensorSquare e e₀₁ e₀₁ χ)).hom ≫ γ.hom ▷ p₀₁ := by
  simp only [tensorSquare]
  rw [idNat_eq_unitSquare e₀₁, compNat_unitSquare, lNat_eq_unitSquare e₀₁, pasteNat_unitSquare,
    whiskerLeft_unitSquare]

theorem rightCell_unitSquare {i : 𝒯.Hom b b} {q : i ⟶ i} (e : q ≅ 𝟙 i) {ι : idObj 𝒯.id b ⟶ i}
    {χ : compObj 𝒯.comp f₀₁ i ⟶ f₀₁} (δ : RightCell ι χ) :
    compHom 𝒯.comp p₀₁ (idHom 𝒯.id b) ◁ δ.hom ≫ (rNat 𝒯.rightUnitor p₀₁).hom =
      (pasteNat (compNat 𝒯.comp (idNat p₀₁) (unitSquare ((𝒯.id b).mapId pt) e ι))
        (tensorSquare e₀₁ e e₀₁ χ)).hom ≫ δ.hom ▷ p₀₁ := by
  simp only [tensorSquare]
  rw [idNat_eq_unitSquare e₀₁, compNat_unitSquare, rNat_eq_unitSquare e₀₁, pasteNat_unitSquare,
    whiskerLeft_unitSquare]

end Cells

section Modifications

variable {F₀₁ : A ⥤ᵖ 𝒯.Hom a b} {F₁₂ : A ⥤ᵖ 𝒯.Hom b c} {F₂₃ : A ⥤ᵖ 𝒯.Hom c d}
  {F₀₂ : A ⥤ᵖ 𝒯.Hom a c} {F₁₃ : A ⥤ᵖ 𝒯.Hom b d} {F₀₃ : A ⥤ᵖ 𝒯.Hom a d}

theorem naturality_tensor (χ : tensor F₀₁ F₁₂ ⟶ F₀₂) (τ : A) :
    χ.naturality (𝟙 τ) = tensorSquare (F₀₁.mapId τ) (F₁₂.mapId τ) (F₀₂.mapId τ) (χ.app τ) :=
  (naturality_id_eq_unitSquare χ τ).trans (congrArg (unitSquare · _ _) (tensor_mapId _ _ τ))

theorem naturality_identity {F : A ⥤ᵖ 𝒯.Hom a a}
    (ι : identity _ a ⟶ F) (τ : A) :
    ι.naturality (𝟙 τ) = unitSquare ((𝒯.id a).mapId pt) (F.mapId τ) (ι.app τ) :=
  (naturality_id_eq_unitSquare ι τ).trans (congrArg (unitSquare · _ _)
    (Iso.ext ((congrArg (· ≫ _) ((𝒯.id a).map₂_id _)).trans (Category.id_comp _))))

variable [HasOnlyIdentities A]

theorem assocCell_naturality (χ₀₁₂ : tensor F₀₁ F₁₂ ⟶ F₀₂) (χ₀₂₃ : tensor F₀₂ F₂₃ ⟶ F₀₃)
    (χ₁₂₃ : tensor F₁₂ F₂₃ ⟶ F₁₃) (χ₀₁₃ : tensor F₀₁ F₁₃ ⟶ F₀₃)
    (ω : ∀ τ, AssocCell (χ₀₁₂.app τ) (χ₀₂₃.app τ) (χ₁₂₃.app τ) (χ₀₁₃.app τ))
    {τ τ' : A} (g : τ ⟶ τ') :
    compHom 𝒯.comp (compHom 𝒯.comp (F₀₁.map g) (F₁₂.map g)) (F₂₃.map g) ◁ (ω τ').hom ≫
        (pasteNat (compNat 𝒯.comp (χ₀₁₂.naturality g) (idNat (F₂₃.map g)))
          (χ₀₂₃.naturality g)).hom =
      (pasteNat (assocNat 𝒯.associator (F₀₁.map g) (F₁₂.map g) (F₂₃.map g))
        (pasteNat (compNat 𝒯.comp (idNat (F₀₁.map g)) (χ₁₂₃.naturality g))
          (χ₀₁₃.naturality g))).hom ≫ (ω τ).hom ▷ F₀₃.map g := by
  induction g using hom_induction with
  | h τ =>
    rw [naturality_tensor, naturality_tensor, naturality_tensor, naturality_tensor]
    exact assocCell_unitSquare _ _ _ _ _ _ (ω τ)

theorem leftCell_naturality {F : A ⥤ᵖ 𝒯.Hom a a}
    (ι : identity _ a ⟶ F) (χ : tensor F F₀₁ ⟶ F₀₁) (γ : ∀ τ, LeftCell (ι.app τ) (χ.app τ))
    {τ τ' : A} (g : τ ⟶ τ') :
    compHom 𝒯.comp (idHom 𝒯.id a) (F₀₁.map g) ◁ (γ τ').hom ≫
        ((𝒯.leftUnitor a b).hom.naturality (F₀₁.map g)).hom =
      (pasteNat (compNat 𝒯.comp (ι.naturality g) (idNat (F₀₁.map g))) (χ.naturality g)).hom ≫
        (γ τ).hom ▷ F₀₁.map g := by
  induction g using hom_induction with
  | h τ =>
    rw [naturality_tensor, naturality_identity]
    exact leftCell_unitSquare _ _ (γ τ)

theorem rightCell_naturality {F : A ⥤ᵖ 𝒯.Hom b b}
    (ι : identity _ b ⟶ F) (χ : tensor F₀₁ F ⟶ F₀₁) (δ : ∀ τ, RightCell (ι.app τ) (χ.app τ))
    {τ τ' : A} (g : τ ⟶ τ') :
    compHom 𝒯.comp (F₀₁.map g) (idHom 𝒯.id b) ◁ (δ τ').hom ≫
        ((𝒯.rightUnitor a b).hom.naturality (F₀₁.map g)).hom =
      (pasteNat (compNat 𝒯.comp (idNat (F₀₁.map g)) (ι.naturality g)) (χ.naturality g)).hom ≫
        (δ τ).hom ▷ F₀₁.map g := by
  induction g using hom_induction with
  | h τ =>
    rw [naturality_tensor, naturality_identity]
    exact rightCell_unitSquare _ _ (δ τ)

end Modifications

end StatementNotions
