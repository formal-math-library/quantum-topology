/-
Cancelling a module transformation from a composite.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Module.TransformationComp
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.Descent
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PrismCancel

/-!
# Cancelling module transformations

Let `θ : F ⟶ G` be a module transformation whose components are equivalences and let a
transformation `σ` out of `G`, with a modification as comparison, be given. If `θ` followed by
`σ` is, up to an invertible modification, a module transformation with the pasted comparison,
then `σ` is a module transformation.

* `FarTopology.Fusion.cancelTransformation`: the module transformation on `σ`.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory HigherFusion HigherFusion.ModuleTwoFunctor
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open ModuleTwoFunctorData ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F G H : ModuleTwoFunctor A B}
  (θ : F ⟶ G) (hθ : ∀ m, Bicategory.IsEquivalence (θ.trans.app m))
  (σ : G.toPseudofunctor ⟶ H.toPseudofunctor)
  (cmp : ∀ (c : C) (m : M),
    G.χApp c m ≫ σ.app (A.actObj c m) ≅ B.actHom (𝟙 c) (σ.app m) ≫ H.χApp c m)
  (cmp_nat : ∀ {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m'),
    SquareComm (pasteNat (G.χNat f x) (σ.naturality (A.actHom f x)))
      (pasteNat (B.actNat (idNat f) (σ.naturality x)) (H.χNat f x))
      (cmp c m).hom (cmp c' m').hom)
  (Φ : F ⟶ H) (e : Φ.trans ≅ θ.trans ≫ σ)
  (he : ∀ (c : C) (m : M), (transportComparison Φ e c m).hom =
    (pasteNat (θ.comparison c m) (cmp c m)).hom ≫
      (B.mergeRight c (θ.trans.app m) (σ.app m)).hom ▷ H.χApp c m)

include hθ he in
/-- The associativity equation of the second factor. -/
theorem cancelTransformation_assoc (a b : C) (m : M) :
    G.χApp (MC.tensorObj a b) m ◁ (σ.naturality (A.assocApp a b m)).inv ⊗≫
      (G.ω a b m).hom ▷ σ.app (A.actObj a (A.actObj b m)) ⊗≫
      (B.assocApp a b (G.obj m) ≫ B.actHom (𝟙 a) (G.χApp b m)) ◁
        (cmp a (A.actObj b m)).hom ⊗≫
      B.assocApp a b (G.obj m) ◁
        (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (cmp b m)).hom ▷ H.χApp a (A.actObj b m) =
    𝟙 _ ⊗≫
      (cmp (MC.tensorObj a b) m).hom ▷ H.map (A.assocApp a b m) ⊗≫
      B.actHom (𝟙 (MC.tensorObj a b)) (σ.app m) ◁ (H.ω a b m).hom ⊗≫
      (B.assocIdNat a b (σ.app m)).hom ▷
        (B.actHom (𝟙 a) (H.χApp b m) ≫ H.χApp a (A.actObj b m)) ⊗≫ 𝟙 _ := by
  let S := B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (θ.comparison b m)
  let S' := B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (cmp b m)
  let T (c : C) (m : M) : F.χApp c m ≫ θ.trans.app (A.actObj c m) ≫ σ.app (A.actObj c m) ≅
      B.actHom (𝟙 c) (θ.trans.app m ≫ σ.app m) ≫ H.χApp c m := transportComparison Φ e c m
  let S'' := B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (T b m)
  have hT : ∀ (c : C) (m : M), (T c m).hom = (pasteNat (θ.comparison c m) (cmp c m)).hom ≫
      (B.mergeRight c (θ.trans.app m) (σ.app m)).hom ▷ H.χApp c m := he
  let mp := B.mergeRight (MC.tensorObj a b) (θ.trans.app m) (σ.app m)
  let mq := B.mergeRight₂ a b (θ.trans.app m) (σ.app m)
  let mr := B.mergeRight a (θ.trans.app (A.actObj b m)) (σ.app (A.actObj b m))
  have hS : SquareComm (pasteNat S S') S'' mq.hom mr.hom := by
    have h₁ := B.mergeRight_squareComm (𝟙 a) (θ.comparison b m) (cmp b m)
    rw [idNat_id_eq_refl] at h₁
    have h₀ : SquareComm (pasteNat (θ.comparison b m) (cmp b m))
        (T b m) (B.mergeRight b (θ.trans.app m) (σ.app m)).hom
        (Iso.refl (θ.trans.app (A.actObj b m) ≫ σ.app (A.actObj b m))).hom := by
      unfold SquareComm
      rw [Iso.refl_hom, whiskerLeft_id, Category.id_comp]
      exact hT b m
    have h₂ := B.actNat_squareComm (Iso.refl (𝟙 a ≫ 𝟙 a))
      (B.mergeRight b (θ.trans.app m) (σ.app m)) (Iso.refl _) h₀
    have e₀ : (B.actHomIso (Iso.refl (𝟙 a))
        (Iso.refl (θ.trans.app (A.actObj b m) ≫ σ.app (A.actObj b m)))).hom = 𝟙 _ :=
      B.act.map₂_id _
    rw [e₀] at h₂
    have h₃ := h₁.comp h₂
    rw [Category.comp_id] at h₃
    exact h₃
  have hS' : S''.hom = B.actHom (𝟙 a) (F.χApp b m) ◁ mr.inv ≫ (pasteNat S S').hom ≫
      mq.hom ▷ B.actHom (𝟙 a) (H.χApp b m) := by
    unfold SquareComm at hS
    rw [← hS, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  have hR : (B.assocIdNat a b (θ.trans.app m ≫ σ.app m)).hom =
      mp.inv ▷ B.assocApp a b (H.obj m) ≫
        (sqVPaste (B.assocIdNat a b (θ.trans.app m)) (B.assocIdNat a b (σ.app m))).hom ≫
          B.assocApp a b (F.obj m) ◁ mq.hom := by
    rw [← B.assocIdNat_comp, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  have hN : ((θ.trans ≫ σ).naturality (A.assocApp a b m)).inv = (pasteNat (θ.trans.naturality
      (A.assocApp a b m)) (σ.naturality (A.assocApp a b m))).inv :=
    congrArg Iso.inv (naturality_comp_eq_pasteNat θ.trans σ (A.assocApp a b m))
  have hcomp := transportComparison_assoc Φ e a b m
  refine core_assocPrism_cancel (F.ω a b m) (G.ω a b m) (H.ω a b m)
    (θ.trans.naturality (A.assocApp a b m)) (θ.comparison (MC.tensorObj a b) m)
    (θ.comparison a (A.actObj b m)) S (B.assocIdNat a b (θ.trans.app m))
    (σ.naturality (A.assocApp a b m)) (cmp (MC.tensorObj a b) m)
    (cmp a (A.actObj b m)) S' (B.assocIdNat a b (σ.app m))
    (θ.assoc_axiom a b m) mp mq mr ?_ ?_
  · rw [← hS', ← hR, ← hN, ← hT (MC.tensorObj a b) m, ← hT a (A.actObj b m)]
    refine Eq.trans ?_ (hcomp.trans ?_) <;>
      · simp only [T, S'', Pseudofunctor.StrongTrans.comp_app]; rfl
  · intro T f g φ ψ h
    exact (IsEquivalence.map' (B.actBy (MC.tensorObj a b)) (hθ m)).whiskerLeft_injective h

/-- **The module transformation on the second factor.** -/
def cancelTransformation : G ⟶ H where
  trans := σ
  comparison := cmp
  comparison_naturality f x := cmp_nat f x
  assoc_axiom := cancelTransformation_assoc θ hθ σ cmp Φ e he
  unit_axiom m := G.unit_axiom_of_assoc_axiom m (G := H) σ cmp
    (fun f x => cmp_nat f x) (cancelTransformation_assoc θ hθ σ cmp Φ e he)

end FarTopology.Fusion

end
