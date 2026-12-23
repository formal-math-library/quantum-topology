import Canon.Other.Proofs.Lemmas.Category.Action.CenteredDescent
import Canon.Other.Proofs.Lemmas.Category.Action.CenteringConjugation
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.TranslationExtension

/-!
# The centred structures of a horizontal composite

For centred bimodules `M : C₁ ⟶ D₁` and `N : C₂ ⟶ D₂` and composites `X` of the sources and `Y`
of the targets that translate their balanced product componentwise, the centred structure of `M`
for the first braided category and that of `N` for the last are centred structures of the product
as a bimodule category over `X` and `Y`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u v₁ v₂ v₃ u₁ u₂ u₃

/-- A monoidal isomorphism commutes with the comultiplications. -/
theorem δ_comp_tensorHom_of_isMonoidal {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
    (τ : F ≅ G) (hτ : NatTrans.IsMonoidal τ.hom) (a b : C) :
    δ F a b ≫ (τ.hom.app a ⊗ₘ τ.hom.app b) = τ.hom.app (a ⊗ b) ≫ δ G a b := by
  rw [← cancel_epi (μ F a b), Functor.Monoidal.μ_δ_assoc, hτ.tensor_assoc,
    Functor.Monoidal.μ_δ, Category.comp_id]

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {A : Type u₃} [Category.{v₃} A] [MonoidalCategory A]

private theorem δ_forget_inclLeft (F : A ⥤ DrinfeldCenter C) [F.Monoidal] {T : Type*} [Category T]
    [MonoidalCategory T] (P : C × D ⥤ T) [P.Monoidal] (a b : A) :
    δ ((F ⋙ DrinfeldCenter.forget C) ⋙ inclLeft C D ⋙ P) a b =
      P.map ((δ F a b).f ×ₘ (λ_ (𝟙_ D)).inv :
          ((F.obj (a ⊗ b)).1, 𝟙_ D) ⟶ ((F.obj a).1, 𝟙_ D) ⊗ ((F.obj b).1, 𝟙_ D)) ≫
        δ P ((F.obj a).1, 𝟙_ D) ((F.obj b).1, 𝟙_ D) := by
  simp only [Functor.OplaxMonoidal.comp_δ, Functor.comp_map]
  refine (P.map_comp_assoc _ _ _).symm.trans (congrArg (P.map · ≫ _) (Prod.ext ?_ ?_))
  · refine (congrArg (_ ≫ ·)
      (Functor.prod'_δ_fst (𝟭 C) (constUnit C D) _ _)).trans ?_
    exact (Category.comp_id _).trans (Category.comp_id _)
  · refine (congrArg (_ ≫ ·)
      (Functor.prod'_δ_snd (𝟭 C) (constUnit C D) _ _)).trans ?_
    exact Category.id_comp _

private theorem δ_forget_inclRight (F : A ⥤ DrinfeldCenter D) [F.Monoidal] {T : Type*} [Category T]
    [MonoidalCategory T] (P : C × D ⥤ T) [P.Monoidal] (a b : A) :
    δ ((F ⋙ DrinfeldCenter.forget D) ⋙ inclRight C D ⋙ P) a b =
      P.map ((λ_ (𝟙_ C)).inv ×ₘ (δ F a b).f :
          (𝟙_ C, (F.obj (a ⊗ b)).1) ⟶ (𝟙_ C, (F.obj a).1) ⊗ (𝟙_ C, (F.obj b).1)) ≫
        δ P (𝟙_ C, (F.obj a).1) (𝟙_ C, (F.obj b).1) := by
  simp only [Functor.OplaxMonoidal.comp_δ, Functor.comp_map]
  refine (P.map_comp_assoc _ _ _).symm.trans (congrArg (P.map · ≫ _) (Prod.ext ?_ ?_))
  · refine (congrArg (_ ≫ ·)
      (Functor.prod'_δ_fst (constUnit D C) (𝟭 D) _ _)).trans ?_
    exact Category.id_comp _
  · refine (congrArg (_ ≫ ·)
      (Functor.prod'_δ_snd (constUnit D C) (𝟭 D) _ _)).trans ?_
    exact (Category.comp_id _).trans (Category.comp_id _)

private theorem μ_forget_inclLeft (F : A ⥤ DrinfeldCenter C) [F.Monoidal] {T : Type*} [Category T]
    [MonoidalCategory T] (P : C × D ⥤ T) [P.Monoidal] (a b : A) :
    μ ((F ⋙ DrinfeldCenter.forget C) ⋙ inclLeft C D ⋙ P) a b =
      μ P ((F.obj a).1, 𝟙_ D) ((F.obj b).1, 𝟙_ D) ≫
        P.map ((μ F a b).f ×ₘ (λ_ (𝟙_ D)).hom :
          ((F.obj a).1, 𝟙_ D) ⊗ ((F.obj b).1, 𝟙_ D) ⟶ ((F.obj (a ⊗ b)).1, 𝟙_ D)) := by
  simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc]
  refine congrArg (_ ≫ ·) ((P.map_comp _ _).symm.trans (congrArg P.map (Prod.ext ?_ ?_)))
  · refine (congrArg (· ≫ _) (Functor.prod'_μ_fst (𝟭 C) (constUnit C D) _ _)).trans ?_
    exact (Category.id_comp _).trans (Category.id_comp _)
  · refine (congrArg (· ≫ _) (Functor.prod'_μ_snd (𝟭 C) (constUnit C D) _ _)).trans ?_
    exact Category.comp_id _

private theorem μ_forget_inclRight (F : A ⥤ DrinfeldCenter D) [F.Monoidal] {T : Type*} [Category T]
    [MonoidalCategory T] (P : C × D ⥤ T) [P.Monoidal] (a b : A) :
    μ ((F ⋙ DrinfeldCenter.forget D) ⋙ inclRight C D ⋙ P) a b =
      μ P (𝟙_ C, (F.obj a).1) (𝟙_ C, (F.obj b).1) ≫
        P.map ((λ_ (𝟙_ C)).hom ×ₘ (μ F a b).f :
          (𝟙_ C, (F.obj a).1) ⊗ (𝟙_ C, (F.obj b).1) ⟶ (𝟙_ C, (F.obj (a ⊗ b)).1)) := by
  simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc]
  refine congrArg (_ ≫ ·) ((P.map_comp _ _).symm.trans (congrArg P.map (Prod.ext ?_ ?_)))
  · refine (congrArg (· ≫ _) (Functor.prod'_μ_fst (constUnit D C) (𝟭 D) _ _)).trans ?_
    exact Category.comp_id _
  · refine (congrArg (· ≫ _) (Functor.prod'_μ_snd (constUnit D C) (𝟭 D) _ _)).trans ?_
    exact (Category.id_comp _).trans (Category.id_comp _)

end

namespace CenteredBimodule

open BalancedPair BalancedPair.ComponentwiseData

attribute [local instance] outerRightAction outerLeftAction fstLeftAction sndLeftAction
  fstRightAction sndRightAction MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  {γ : CentralAlgebraComposition C₁ C₂ X} {γ' : CentralAlgebraComposition D₁ D₂ Y}
  {M : CenteredBimodule C₁ D₁} {N : CenteredBimodule C₂ D₂}
  [∀ b : A₂.carrier, (MonoidalRightAction.actionRight M.carrier b).Additive]
  [∀ b : A₂.carrier, (MonoidalRightAction.actionRight M.carrier b).Linear k]
  [∀ b : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier b).Additive]
  [∀ b : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier b).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Linear k]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {B : BalancedFunctor k A₂.carrier M.carrier N.carrier P} (h : B.IsBalancedDeligneKellyProduct)
  [MonoidalLeftAction X.carrier P] [MonoidalRightAction Y.carrier P]
  [BimoduleCategory k X.carrier Y.carrier P]
  (s : SourceTranslations γ M N B) (t : TargetTranslations γ' M N B)
  (hmid : ∀ p q y,
    (BimoduleCategory.middle k (γ.proj.obj p) ((BalancedPair.extend B).obj y)
        (γ'.proj.obj q)).hom ≫
      γ.proj.obj p ⊴ₗ (t.iso q y).hom ≫ (s.iso p _).hom =
    (s.iso p y).hom ⊵ᵣ γ'.proj.obj q ≫ (t.iso q _).hom ≫
      (BalancedPair.extend B).map (pairCommHom M N p (mop q) y))
  {V : ∀ ⦃x y : C₁.carrier × C₂.carrier⦄, (γ.proj.obj x ⟶ γ.proj.obj y) → Prop}
  {S : ObjectProperty (X.carrier ⥤ P)}
  {V' : ∀ ⦃x y : D₁.carrier × D₂.carrier⦄, (γ'.proj.obj x ⟶ γ'.proj.obj y) → Prop}
  {S' : ObjectProperty (Y.carrier ⥤ P)} {T : ObjectProperty (P ⥤ P)}
  (hP : DescendsAlong γ.proj V S T) (hQ : DescendsAlong γ'.proj V' S' T)
  (hSP : ∀ z : P, S (MonoidalLeftAction.actionRight X.carrier z))
  (hSQ : ∀ z : P, S' (MonoidalRightAction.actionLeft Y.carrier z))
  (hTP : ∀ x : X.carrier, T (MonoidalLeftAction.actionLeft P x))
  (hTQ : ∀ x : Y.carrier, T (MonoidalRightAction.actionRight P x))

include h hmid hP hQ hSP hSQ hTP hTQ in
/-- The centred structure of `M` for the first braided category, on the product. -/
theorem exists_centeredLeft_of_translations :
    ∃ c : CenteredStructure k X.central.left Y.central.left P,
      ∀ (a : A₁.carrier) (y : BalancedPair k A₂.carrier M.carrier N.carrier),
        (c.iso a ((BalancedPair.extend B).obj y)).hom ≫
            (BalancedPair.extend B).obj y ⊴ᵣ γ'.leftIso.hom.app a ≫
              (t.iso ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier) y).hom =
          γ.leftIso.hom.app a ⊵ₗ (BalancedPair.extend B).obj y ≫
            (s.iso ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier) y).hom ≫
              (BalancedPair.extend B).map (centeringLeftPair M N a y).hom := by
  let _ := (sourcePairData M N).action k
  let _ := (targetPairData M N).action k
  let L := s.extension
  let R := t.extension
  let g (a : A₁.carrier) : C₁.carrier × C₂.carrier := ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier)
  let g' (a : A₁.carrier) : D₁.carrier × D₂.carrier :=
    ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier)
  let e₀ (a : A₁.carrier) (z : P) : γ.proj.obj (g a) ⊙ₗ z ≅ z ⊙ᵣ γ'.proj.obj (g' a) :=
    (centeringLeftLift M N h L R a).app z
  let ι (a : A₁.carrier) : (X.central.left.obj a).1 ≅ γ.proj.obj (g a) := γ.leftIso.app a
  let ι' (a : A₁.carrier) : (Y.central.left.obj a).1 ≅ γ'.proj.obj (g' a) := γ'.leftIso.app a
  let e (a : A₁.carrier) (z : P) := conjCentering (ι a) (ι' a) (e₀ a) z
  have he₀ : ∀ a {z z' : P} (φ : z ⟶ z'),
      γ.proj.obj (g a) ⊴ₗ φ ≫ (e₀ a z').hom = (e₀ a z).hom ≫ φ ⊵ᵣ γ'.proj.obj (g' a) :=
    fun a _ _ φ ↦ (centeringLeftLift M N h L R a).hom.naturality φ
  refine ⟨centeredStructureOfValues hP hQ hSP hSQ hTP hTQ e
    (fun a {z z'} φ ↦ conjCentering_natural (ι a) (ι' a) (e₀ a) (he₀ a) φ)
    ?_ ?_ ?_ ?_, fun a y ↦ ?_⟩
  · intro a b φ z
    refine conjCentering_naturality_left (ι a) (ι' a) (ι b) (ι' b) (e₀ a) (e₀ b)
      (γ.leftIso.hom.naturality φ) (γ'.leftIso.hom.naturality φ) z ?_
    refine ((congrArg (· ≫ _) (s.extension_actMap_app h _ z)).symm.trans
      (congr_app (centeringLeftLift_naturality M N h L R φ) z)).trans ?_
    exact congrArg (_ ≫ ·) (t.extension_actMap_app h _ z)
  · intro a p z
    refine conjCentering_left_crossing (ι a) (ι' a) (e₀ a) (γ.leftIso_crossing a p) z ?_
    refine (congr_app (centeringLeftLift_left_crossing M N h L R a p) z).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm.trans ?_
    refine (congrArg₂ (· ≫ ·) (s.extension_crossing h _ z)
      (congrArg (_ ≫ ·) (productComm_inv_app s t h hmid p (g' a) z))).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
  · intro a z q
    refine conjCentering_right_crossing (ι a) (ι' a) (e₀ a) (γ'.leftIso_crossing a q) z ?_
    refine (congr_app (centeringLeftLift_right_crossing M N h L R a q) z).trans ?_
    exact congrArg₂ (· ≫ ·) (productComm_inv_app s t h hmid (g a) q z)
      (congrArg (_ ≫ ·) (t.extension_crossing h (p := g' a) (q := q) _ z))
  · intro a b z
    refine conjCentering_tensor (ι a) (ι' a) (ι b) (ι' b) (ι (a ⊗ b)) (ι' (a ⊗ b))
      (e₀ a) (e₀ b) (e₀ (a ⊗ b)) (δ' := γ.proj.map ((δ C₁.central.left a b).f ×ₘ
          (λ_ (𝟙_ C₂.carrier)).inv : g (a ⊗ b) ⟶ g a ⊗ g b) ≫ δ γ.proj (g a) (g b))
      (π' := μ γ'.proj (g' a) (g' b) ≫ γ'.proj.map ((μ D₁.central.left a b).f ×ₘ
          (λ_ (𝟙_ D₂.carrier)).hom : g' a ⊗ g' b ⟶ g' (a ⊗ b))) ?_ ?_ z ?_
    · refine Eq.trans ?_ ((δ_comp_tensorHom_of_isMonoidal γ.leftIso γ.leftIso_isMonoidal a b).trans
        (congrArg (_ ≫ ·) (δ_forget_inclLeft C₁.central.left γ.proj a b)))
      exact congrArg (· ≫ _) (Category.comp_id _).symm
    · refine Eq.trans ?_ ((γ'.leftIso_isMonoidal.tensor a b).trans
        (congrArg (_ ≫ ·) (μ_forget_inclLeft D₁.central.left γ'.proj a b)))
      exact congrArg (· ≫ _) (Category.id_comp _).symm
    · refine (congr_app (centeringLeftLift_tensor M N h L R a b) z).trans ?_
      have hA : (R.actAssoc h.restrictsUniquely (mop (g' b)) (mop (g' a))).inv.app z =
          (αᵣ z (γ'.proj.obj (g' a)) (γ'.proj.obj (g' b))).inv ≫
            z ⊴ᵣ μ γ'.proj (g' a) (g' b) := by
        refine (cancel_epi ((R.actAssoc h.restrictsUniquely (mop (g' b)) (mop (g' a))).hom.app
          z)).1 ?_
        refine (Iso.hom_inv_id_app _ _).trans (Eq.trans ?_
          (congrArg (· ≫ _) (t.extension_actAssoc_hom_app h (g' a) (g' b) z)).symm)
        refine Eq.symm ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans ?_))
        refine (MonoidalRightAction.actionHomRight_comp _ _ _).symm.trans ?_
        rw [Functor.Monoidal.δ_μ, MonoidalRightAction.actionHomRight_id]
        rfl
      refine (congrArg₂ (· ≫ ·) (s.extension_actMap_app h _ z) (congrArg₂ (· ≫ ·)
        (s.extension_actAssoc_hom_app h (g a) (g b) z) (congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·)
          (productComm_inv_app s t h hmid (g a) (g' b) z) (congrArg (_ ≫ ·)
            (congrArg₂ (· ≫ ·) hA (t.extension_actMap_app h _ z))))))).trans ?_
      refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans (congrArg₂ (· ≫ ·) ?_ (congrArg (_ ≫ ·)
        (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)))))
      · exact (MonoidalLeftAction.comp_actionHomLeft _ _ _).symm
      · exact (Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (MonoidalRightAction.actionHomRight_comp _ _ _).symm)
  · change (conjCentering (ι a) (ι' a) (e₀ a) _).hom ≫ _ ⊴ᵣ (ι' a).hom ≫ _ = _
    have hv : (e₀ a ((BalancedPair.extend B).obj y)).hom = (s.iso (g a) y).hom ≫
        (BalancedPair.extend B).map (centeringLeftPair M N a y).hom ≫ (t.iso (g' a) y).inv :=
      ActionExtension.centering_hom_app h.restrictsUniquely L R _ _ y
    simp only [conjCentering_hom, hv, Category.assoc,
      MonoidalRightAction.actionHomRight_inv_hom_assoc]
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)))

include h hmid hP hQ hSP hSQ hTP hTQ in
/-- The centred structure of `N` for the last braided category, on the product. -/
theorem exists_centeredRight_of_translations :
    ∃ c : CenteredStructure k X.central.right Y.central.right P,
      ∀ (a : A₃.carrier) (y : BalancedPair k A₂.carrier M.carrier N.carrier),
        (c.iso a ((BalancedPair.extend B).obj y)).hom ≫
            (BalancedPair.extend B).obj y ⊴ᵣ γ'.rightIso.hom.app a ≫
              (t.iso (𝟙_ D₁.carrier, (D₂.central.right.obj a).1) y).hom =
          γ.rightIso.hom.app a ⊵ₗ (BalancedPair.extend B).obj y ≫
            (s.iso (𝟙_ C₁.carrier, (C₂.central.right.obj a).1) y).hom ≫
              (BalancedPair.extend B).map (centeringRightPair M N a y).hom := by
  let _ := (sourcePairData M N).action k
  let _ := (targetPairData M N).action k
  let L := s.extension
  let R := t.extension
  let g (a : A₃.carrier) : C₁.carrier × C₂.carrier := (𝟙_ C₁.carrier, (C₂.central.right.obj a).1)
  let g' (a : A₃.carrier) : D₁.carrier × D₂.carrier :=
    (𝟙_ D₁.carrier, (D₂.central.right.obj a).1)
  let e₀ (a : A₃.carrier) (z : P) : γ.proj.obj (g a) ⊙ₗ z ≅ z ⊙ᵣ γ'.proj.obj (g' a) :=
    (centeringRightLift M N h L R a).app z
  let ι (a : A₃.carrier) : (X.central.right.obj a).1 ≅ γ.proj.obj (g a) := γ.rightIso.app a
  let ι' (a : A₃.carrier) : (Y.central.right.obj a).1 ≅ γ'.proj.obj (g' a) := γ'.rightIso.app a
  let e (a : A₃.carrier) (z : P) := conjCentering (ι a) (ι' a) (e₀ a) z
  have he₀ : ∀ a {z z' : P} (φ : z ⟶ z'),
      γ.proj.obj (g a) ⊴ₗ φ ≫ (e₀ a z').hom = (e₀ a z).hom ≫ φ ⊵ᵣ γ'.proj.obj (g' a) :=
    fun a _ _ φ ↦ (centeringRightLift M N h L R a).hom.naturality φ
  refine ⟨centeredStructureOfValues hP hQ hSP hSQ hTP hTQ e
    (fun a {z z'} φ ↦ conjCentering_natural (ι a) (ι' a) (e₀ a) (he₀ a) φ)
    ?_ ?_ ?_ ?_, fun a y ↦ ?_⟩
  · intro a b φ z
    refine conjCentering_naturality_left (ι a) (ι' a) (ι b) (ι' b) (e₀ a) (e₀ b)
      (γ.rightIso.hom.naturality φ) (γ'.rightIso.hom.naturality φ) z ?_
    refine ((congrArg (· ≫ _) (s.extension_actMap_app h _ z)).symm.trans
      (congr_app (centeringRightLift_naturality M N h L R φ) z)).trans ?_
    exact congrArg (_ ≫ ·) (t.extension_actMap_app h _ z)
  · intro a p z
    refine conjCentering_left_crossing (ι a) (ι' a) (e₀ a) (γ.rightIso_crossing a p) z ?_
    refine (congr_app (centeringRightLift_left_crossing M N h L R a p) z).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm.trans ?_
    refine (congrArg₂ (· ≫ ·) (s.extension_crossing h _ z)
      (congrArg (_ ≫ ·) (productComm_inv_app s t h hmid p (g' a) z))).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
  · intro a z q
    refine conjCentering_right_crossing (ι a) (ι' a) (e₀ a) (γ'.rightIso_crossing a q) z ?_
    refine (congr_app (centeringRightLift_right_crossing M N h L R a q) z).trans ?_
    exact congrArg₂ (· ≫ ·) (productComm_inv_app s t h hmid (g a) q z)
      (congrArg (_ ≫ ·) (t.extension_crossing h (p := g' a) (q := q) _ z))
  · intro a b z
    refine conjCentering_tensor (ι a) (ι' a) (ι b) (ι' b) (ι (a ⊗ b)) (ι' (a ⊗ b))
      (e₀ a) (e₀ b) (e₀ (a ⊗ b)) (δ' := γ.proj.map ((λ_ (𝟙_ C₁.carrier)).inv ×ₘ
          (δ C₂.central.right a b).f : g (a ⊗ b) ⟶ g a ⊗ g b) ≫ δ γ.proj (g a) (g b))
      (π' := μ γ'.proj (g' a) (g' b) ≫ γ'.proj.map ((λ_ (𝟙_ D₁.carrier)).hom ×ₘ
          (μ D₂.central.right a b).f : g' a ⊗ g' b ⟶ g' (a ⊗ b))) ?_ ?_ z ?_
    · refine Eq.trans ?_
        ((δ_comp_tensorHom_of_isMonoidal γ.rightIso γ.rightIso_isMonoidal a b).trans
        (congrArg (_ ≫ ·) (δ_forget_inclRight C₂.central.right γ.proj a b)))
      exact congrArg (· ≫ _) (Category.comp_id _).symm
    · refine Eq.trans ?_ ((γ'.rightIso_isMonoidal.tensor a b).trans
        (congrArg (_ ≫ ·) (μ_forget_inclRight D₂.central.right γ'.proj a b)))
      exact congrArg (· ≫ _) (Category.id_comp _).symm
    · refine (congr_app (centeringRightLift_tensor M N h L R a b) z).trans ?_
      have hA : (R.actAssoc h.restrictsUniquely (mop (g' b)) (mop (g' a))).inv.app z =
          (αᵣ z (γ'.proj.obj (g' a)) (γ'.proj.obj (g' b))).inv ≫
            z ⊴ᵣ μ γ'.proj (g' a) (g' b) := by
        refine (cancel_epi ((R.actAssoc h.restrictsUniquely (mop (g' b)) (mop (g' a))).hom.app
          z)).1 ?_
        refine (Iso.hom_inv_id_app _ _).trans (Eq.trans ?_
          (congrArg (· ≫ _) (t.extension_actAssoc_hom_app h (g' a) (g' b) z)).symm)
        refine Eq.symm ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans ?_))
        refine (MonoidalRightAction.actionHomRight_comp _ _ _).symm.trans ?_
        rw [Functor.Monoidal.δ_μ, MonoidalRightAction.actionHomRight_id]
        rfl
      refine (congrArg₂ (· ≫ ·) (s.extension_actMap_app h _ z) (congrArg₂ (· ≫ ·)
        (s.extension_actAssoc_hom_app h (g a) (g b) z) (congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·)
          (productComm_inv_app s t h hmid (g a) (g' b) z) (congrArg (_ ≫ ·)
            (congrArg₂ (· ≫ ·) hA (t.extension_actMap_app h _ z))))))).trans ?_
      refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans (congrArg₂ (· ≫ ·) ?_ (congrArg (_ ≫ ·)
        (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)))))
      · exact (MonoidalLeftAction.comp_actionHomLeft _ _ _).symm
      · exact (Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (MonoidalRightAction.actionHomRight_comp _ _ _).symm)
  · change (conjCentering (ι a) (ι' a) (e₀ a) _).hom ≫ _ ⊴ᵣ (ι' a).hom ≫ _ = _
    have hv : (e₀ a ((BalancedPair.extend B).obj y)).hom = (s.iso (g a) y).hom ≫
        (BalancedPair.extend B).map (centeringRightPair M N a y).hom ≫ (t.iso (g' a) y).inv :=
      ActionExtension.centering_hom_app h.restrictsUniquely L R _ _ y
    simp only [conjCentering_hom, hv, Category.assoc,
      MonoidalRightAction.actionHomRight_inv_hom_assoc]
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)))

end CenteredBimodule

end Canon
