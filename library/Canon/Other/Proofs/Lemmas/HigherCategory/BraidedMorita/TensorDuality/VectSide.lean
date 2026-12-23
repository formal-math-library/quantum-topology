import Canon.Other.Proofs.Category.RestrictedAction
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Opposite
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModule
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Duality.Scalars
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.ReverseBimodule
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.VectSideAction

/-!
# Vector spaces on the other side of a presentable module category

Vector spaces act through the unit object wherever a tensor category acts cocontinuously, and
their action commutes with every cocontinuous linear action on the other side.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w u

variable {k : Type w} [Field k]
  {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]

/-- Where a tensor category acts from the right, so do vector spaces, through the unit object. -/
theorem TensorCat.exists_rightAction_vect (D : TensorCat.{w, w, w + 1} k)
    [MonoidalRightAction D.carrier M]
    (h₃ : ∀ d : D.carrier, IsCocontinuousLinear k (MonoidalRightAction.actionRight M d))
    (h₄ : ∀ m : M, IsCocontinuousLinear k (MonoidalRightAction.actionLeft D.carrier m)) :
    ∃ _ : MonoidalRightAction (ModuleCat.{w} k) M,
      (∀ V : ModuleCat.{w} k, IsCocontinuousLinear k (MonoidalRightAction.actionRight M V)) ∧
      ∀ m : M,
        IsCocontinuousLinear k (MonoidalRightAction.actionLeft (ModuleCat.{w} k) m) := by
  obtain ⟨R, _, hR, -⟩ := D.exists_scalars_centerFunctor
  exact ⟨restrictRightAction (R ⋙ DrinfeldCenter.forget D.carrier) M,
    fun V ↦ h₃ ((R ⋙ DrinfeldCenter.forget D.carrier).obj V), fun m ↦ hR.comp (h₄ m)⟩

/-- Maps out of the value at a vector space of a cocontinuous linear functor agree as soon as they
agree at its points. -/
theorem CocontinuousModule.hom_ext_of_points {L : Type u} [Category.{w} L] [Preadditive L]
    [Linear k L] {G : ModuleCat.{w} k ⥤ L} (hG : IsCocontinuousLinear k G) {V : ModuleCat.{w} k}
    {Y : L} {f g : G.obj V ⟶ Y}
    (h : ∀ t : 𝟙_ (ModuleCat.{w} k) ⟶ V, G.map t ≫ f = G.map t ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (isColimitMapPoint hG V (Module.Basis.ofVectorSpace k V)) _ _ fun i ↦
    h (point V (Module.Basis.ofVectorSpace k V i))

/-- A presentable module category with an action of vector spaces on the other side is a bimodule
category. -/
theorem nonempty_bimoduleCategory_moduleCat {P : Type (w + 1)} [Category.{w} P] [Preadditive P]
    [Linear k P] [MonoidalCategory P] [MonoidalLeftAction P M]
    [MonoidalRightAction (ModuleCat.{w} k) M]
    (h₁ : ∀ p : P, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M p))
    (h₂ : ∀ m : M, IsCocontinuousLinear k (MonoidalLeftAction.actionRight P m))
    (h₃ : ∀ V : ModuleCat.{w} k, IsCocontinuousLinear k (MonoidalRightAction.actionRight M V))
    (h₄ : ∀ m : M,
      IsCocontinuousLinear k (MonoidalRightAction.actionLeft (ModuleCat.{w} k) m)) :
    Nonempty (BimoduleCategory k P (ModuleCat.{w} k) M) := by
  refine nonempty_bimoduleCategory_of_ext (k := k) (V := ModuleCat.{w} k) (P := P) (M := M)
    (fun c m ↦ ?_)
    (fun {n} _ _ _ _ h ↦ CocontinuousModule.hom_ext_of_points (h₄ n) h)
    (fun {n} _ d' _ _ _ h ↦ CocontinuousModule.hom_ext_of_points
      (((BraidedTensorCat.vect k).isCocontinuousLinear_tensorRight d').comp (h₄ n)) h)
    (fun p ↦ (h₁ p).isRightExactLinear k) (fun m ↦ (h₂ m).isRightExactLinear k)
    (fun V ↦ (h₃ V).isRightExactLinear k) (fun m ↦ (h₄ m).isRightExactLinear k)
  let e : (c ⊙ₗ m) ⊙ᵣ 𝟙_ (ModuleCat.{w} k) ≅ c ⊙ₗ (m ⊙ᵣ 𝟙_ (ModuleCat.{w} k)) :=
    ρᵣ (c ⊙ₗ m) ≪≫ (MonoidalLeftAction.actionLeft M c).mapIso (ρᵣ m).symm
  let η := CocontinuousModule.extendIso (h₄ (c ⊙ₗ m)) ((h₄ m).comp (h₁ c)) e
  exact ⟨fun d ↦ η.app d, fun g ↦ η.hom.naturality g,
    CocontinuousModule.extend_app_line (h₄ (c ⊙ₗ m)) ((h₄ m).comp (h₁ c)) e.hom⟩

/-- Where a tensor category acts from the left, so do vector spaces, through the unit object. -/
theorem TensorCat.exists_leftAction_vect (D : TensorCat.{w, w, w + 1} k)
    [MonoidalLeftAction D.carrier M]
    (h₁ : ∀ d : D.carrier, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M d))
    (h₂ : ∀ m : M, IsCocontinuousLinear k (MonoidalLeftAction.actionRight D.carrier m)) :
    ∃ _ : MonoidalLeftAction (ModuleCat.{w} k) M,
      (∀ V : ModuleCat.{w} k, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M V)) ∧
      ∀ m : M,
        IsCocontinuousLinear k (MonoidalLeftAction.actionRight (ModuleCat.{w} k) m) := by
  obtain ⟨R, _, hR, -⟩ := D.exists_scalars_centerFunctor
  exact ⟨restrictLeftAction (R ⋙ DrinfeldCenter.forget D.carrier) M,
    fun V ↦ h₁ ((R ⋙ DrinfeldCenter.forget D.carrier).obj V), fun m ↦ hR.comp (h₂ m)⟩

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear
  monoidalOppositeMonoidalPreadditive monoidalOppositeMonoidalLinear in
/-- A presentable right module category with a left action of vector spaces is a bimodule
category. -/
theorem nonempty_bimoduleCategory_moduleCat_left {P : Type (w + 1)} [Category.{w} P] [Preadditive P]
    [Linear k P] [MonoidalCategory P] [MonoidalRightAction P M]
    [MonoidalLeftAction (ModuleCat.{w} k) M]
    (h₁ : ∀ V : ModuleCat.{w} k, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M V))
    (h₂ : ∀ m : M,
      IsCocontinuousLinear k (MonoidalLeftAction.actionRight (ModuleCat.{w} k) m))
    (h₃ : ∀ p : P, IsCocontinuousLinear k (MonoidalRightAction.actionRight M p))
    (h₄ : ∀ m : M, IsCocontinuousLinear k (MonoidalRightAction.actionLeft P m)) :
    Nonempty (BimoduleCategory k (ModuleCat.{w} k) P M) := by
  let := MonoidalLeftAction.monoidalOppositeLeftAction P M
  let := MonoidalRightAction.monoidalOppositeRightAction (ModuleCat.{w} k) M
  obtain ⟨B⟩ := nonempty_bimoduleCategory_of_ext (k := k) (V := (ModuleCat.{w} k)ᴹᵒᵖ) (P := Pᴹᵒᵖ)
    (M := M)
    (fun c m ↦ by
      let e : 𝟙_ (ModuleCat.{w} k) ⊙ₗ (m ⊙ᵣ c.unmop) ≅
          (𝟙_ (ModuleCat.{w} k) ⊙ₗ m) ⊙ᵣ c.unmop :=
        λₗ (m ⊙ᵣ c.unmop) ≪≫ (MonoidalRightAction.actionRight M c.unmop).mapIso (λₗ m).symm
      let η := CocontinuousModule.extendIso (h₂ (m ⊙ᵣ c.unmop)) ((h₂ m).comp (h₃ c.unmop)) e
      exact ⟨fun d ↦ η.app d.unmop, fun g ↦ η.hom.naturality g.unmop,
        CocontinuousModule.extend_app_line (h₂ (m ⊙ᵣ c.unmop)) ((h₂ m).comp (h₃ c.unmop)) e.hom⟩)
    (fun {n} _ _ _ _ h ↦ CocontinuousModule.hom_ext_of_points (h₂ n) fun t ↦ h t.mop)
    (fun {n} _ d' _ _ _ h ↦ CocontinuousModule.hom_ext_of_points
      (((BraidedTensorCat.vect k).isCocontinuousLinear_tensorLeft d'.unmop).comp (h₂ n))
        fun t ↦ h t.mop)
    (fun p ↦ (h₃ p.unmop).isRightExactLinear k) (fun m ↦ (h₄ m).unmop_comp.isRightExactLinear k)
    (fun V ↦ (h₁ V.unmop).isRightExactLinear k) (fun m ↦ (h₂ m).unmop_comp.isRightExactLinear k)
  exact nonempty_bimoduleCategory_of_reversed B (fun V ↦ (h₁ V).isRightExactLinear k)
    (fun m ↦ (h₂ m).isRightExactLinear k) (fun p ↦ (h₃ p).isRightExactLinear k)
    fun m ↦ (h₄ m).isRightExactLinear k

end Canon
