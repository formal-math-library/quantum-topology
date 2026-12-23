/-
Alpha induction at a 1-morphism commutes with passing.
-/
import Canon.HigherFusion.FusionTwo.EndTensor
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.AugmentedHom
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.Cell

/-!
# The cell of alpha induction at a 1-morphism

* `FarTopology.Fusion.passCell`: the invertible module modification.
* `FarTopology.Fusion.passModification_law`: its law, over plain cells.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor

/-- A cube as the law of a modification between composites of comparisons, over plain cells. -/
theorem core_cellLaw {D : Type*} [Bicategory D]
    {o o₁ o₂ o₃ o' o₁' o₂' o₃' q₀ q₁ q₀' q₁' : D} {tw : o ⟶ o₁} {a : o₁ ⟶ o₂} {p : o₂ ⟶ o₃}
    {tw' : o' ⟶ o₁'} {a' : o₁' ⟶ o₂'} {p' : o₂' ⟶ o₃'} {q : o ⟶ q₀} {r : q₀ ⟶ q₁}
    {T : q₁ ⟶ o₃} {q' : o' ⟶ q₀'} {r' : q₀' ⟶ q₁'} {T' : q₁' ⟶ o₃'} {w₁ : o₁ ⟶ o₁'}
    {w₂ : o₂ ⟶ o₂'} {W : o₃ ⟶ o₃'} {u : o ⟶ o'} {v : q₀ ⟶ q₀'} {v₁ : q₁ ⟶ q₁'}
    {M₁ M₂ : o ⟶ q₀'} (k : tw ≫ w₁ ≅ u ≫ tw') (θ : a ≫ w₂ ≅ w₁ ≫ a')
    (P : w₂ ≫ p' ≅ p ≫ W) (S : tw ≫ a ≫ p ≅ (q ≫ r) ≫ T)
    (S' : tw' ≫ a' ≫ p' ≅ (q' ≫ r') ≫ T') (N : v ≫ r' ≅ r ≫ v₁) (U : T ≫ W ≅ v₁ ≫ T')
    (m₁ : u ≫ q' ≅ M₁) (m₂ : q ≫ v ≅ M₂) (Γ : M₁ ⟶ M₂) (Q : u ≫ q' ≅ q ≫ v)
    (hQ : m₁.hom ≫ Γ = Q.hom ≫ m₂.hom)
    (h : SquareComm (pasteNat k.symm (pasteNat θ.symm P)) (pasteNat (pasteNat Q N) U.symm)
      S.hom S'.hom) :
    (tw ≫ a) ◁ P.hom ≫
      ((α_ _ p W).inv ≫ (α_ tw a p ≪≫ S ≪≫ α_ q r T).hom ▷ W ≫ (α_ _ _ _).hom ≫
        q ◁ (α_ r T W ≪≫ r ◁ᵢ U ≪≫ (α_ r v₁ T').symm ≪≫ N.symm ▷ᵢ T' ≪≫ α_ v r' T').hom ≫
          (α_ _ _ _).inv) ≫ m₂.hom ▷ (r' ≫ T') =
    (((α_ _ w₂ p').inv ≫
      (α_ tw a w₂ ≪≫ tw ◁ᵢ θ ≪≫ (α_ tw w₁ a').symm ≪≫ k ▷ᵢ a' ≪≫ α_ u tw' a').hom ▷ p' ≫
        (α_ _ _ _).hom ≫ u ◁ (α_ tw' a' p' ≪≫ S' ≪≫ α_ q' r' T').hom ≫ (α_ _ _ _).inv) ≫
      m₁.hom ▷ (r' ≫ T')) ≫ Γ ▷ (r' ≫ T') := by
  unfold SquareComm at h
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc] at h ⊢
  rw [← comp_whiskerRight, hQ, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ tw ◁ (θ.hom ≫ θ.inv) ▷ p' ⊗≫ (tw ≫ a) ◁ P.hom ⊗≫ S.hom ▷ W ⊗≫
        (q ≫ r) ◁ U.hom ⊗≫ q ◁ N.inv ▷ T' ⊗≫ m₂.hom ▷ (r' ≫ T') := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ tw ◁ θ.hom ▷ p' ⊗≫ (k.hom ≫ k.inv) ▷ (a' ≫ p') ⊗≫ tw ◁ θ.inv ▷ p' ⊗≫
        (tw ≫ a) ◁ P.hom ⊗≫ S.hom ▷ W ⊗≫ (q ≫ r) ◁ U.hom ⊗≫ q ◁ N.inv ▷ T' ⊗≫
        m₂.hom ▷ (r' ≫ T') := by
        rw [Iso.hom_inv_id k]; bicategory
    _ = 𝟙 _ ⊗≫ tw ◁ θ.hom ▷ p' ⊗≫ k.hom ▷ (a' ≫ p') ⊗≫
        ((α_ _ _ _).inv ≫ k.inv ▷ (a' ≫ p') ≫ (α_ _ _ _).hom ≫
          tw ◁ ((α_ _ _ _).inv ≫ θ.inv ▷ p' ≫ (α_ _ _ _).hom ≫ a ◁ P.hom ≫ (α_ _ _ _).inv) ≫
          (α_ _ _ _).inv ≫ S.hom ▷ W) ⊗≫
        (q ≫ r) ◁ U.hom ⊗≫ q ◁ N.inv ▷ T' ⊗≫ m₂.hom ▷ (r' ≫ T') := by
        bicategory
    _ = 𝟙 _ ⊗≫ tw ◁ θ.hom ▷ p' ⊗≫ k.hom ▷ (a' ≫ p') ⊗≫ u ◁ S'.hom ⊗≫
        Q.hom ▷ r' ▷ T' ⊗≫ q ◁ N.hom ▷ T' ⊗≫ (q ≫ r) ◁ (U.inv ≫ U.hom) ⊗≫
        q ◁ N.inv ▷ T' ⊗≫ m₂.hom ▷ (r' ≫ T') := by
        rw [← h]
        bicategory
    _ = 𝟙 _ ⊗≫ tw ◁ θ.hom ▷ p' ⊗≫ k.hom ▷ (a' ≫ p') ⊗≫ u ◁ S'.hom ⊗≫
        Q.hom ▷ r' ▷ T' ⊗≫ q ◁ (N.hom ≫ N.inv) ▷ T' ⊗≫ m₂.hom ▷ (r' ≫ T') := by
        rw [Iso.inv_hom_id U]; bicategory
    _ = _ := by rw [Iso.hom_inv_id N]; bicategory

/-- The law of the modification between passing `x` and passing `x'`, over plain cells. -/
theorem passModification_law {C : Type*} [Bicategory C] {MC : MonoidalBicategory C}
    {M : Type*} [Bicategory M] {A : ModuleTwoCategory MC M}
    (F : ModuleTwoFunctor A A) (β : Braiding MC.toTensorAssociator) {x x' : C} (f : x ⟶ x')
    (c : C) (m : M) :
    let tw := moduleActApp A β x c (F.obj m)
    let a := A.actHom (𝟙 x) (F.χApp c m)
    let p := F.χApp x (A.actObj c m)
    let tw' := moduleActApp A β x' c (F.obj m)
    let a' := A.actHom (𝟙 x') (F.χApp c m)
    let p' := F.χApp x' (A.actObj c m)
    let T := F.map (moduleActApp A β x c m)
    let T' := F.map (moduleActApp A β x' c m)
    let q := A.actHom (𝟙 c) (F.χApp x m)
    let r := F.χApp c (A.actObj x m)
    let r' := F.χApp c (A.actObj x' m)
    let u := A.actHom (𝟙 c) (A.actHom f (𝟙 (F.obj m)))
    let v := A.actHom (𝟙 c) (F.map (A.actHom f (𝟙 m)))
    let W := F.map (A.actHom f (𝟙 (A.actObj c m)))
    let w₂ := A.actHom f (𝟙 (F.obj (A.actObj c m)))
    let k : tw ≫ A.actHom f (𝟙 (A.actObj c (F.obj m))) ≅ u ≫ tw' :=
      Twist.comparisonCell A β f c (F.obj m)
    let θ : a ≫ w₂ ≅ A.actHom f (𝟙 (A.actObj c (F.obj m))) ≫ a' :=
      (actTrans A f).naturality (F.χApp c m)
    let P : w₂ ≫ p' ≅ p ≫ W := passNat F f (A.actObj c m)
    let N : v ≫ r' ≅ r ≫ F.map (A.actHom (𝟙 c) (A.actHom f (𝟙 m))) :=
      F.χNat (𝟙 c) (A.actHom f (𝟙 m))
    let U : T ≫ W ≅ F.map (A.actHom (𝟙 c) (A.actHom f (𝟙 m))) ≫ T' :=
      (F.mapComp _ _).symm ≪≫ F.map₂Iso (Twist.comparisonCell A β f c m) ≪≫ F.mapComp _ _
    (tw ≫ a) ◁ P.hom ≫
      ((α_ _ p W).inv ≫ (passComparison F β x c m).hom ▷ W ≫ (α_ _ _ _).hom ≫
        q ◁ (α_ r T W ≪≫ r ◁ᵢ U ≪≫ (α_ r _ T').symm ≪≫ N.symm ▷ᵢ T' ≪≫ α_ v r' T').hom ≫
          (α_ _ _ _).inv) ≫ (A.mergeRight c _ _).hom ▷ (r' ≫ T') =
    (((α_ _ w₂ p').inv ≫
      (α_ tw a w₂ ≪≫ tw ◁ᵢ θ ≪≫ (α_ tw _ a').symm ≪≫ k ▷ᵢ a' ≪≫ α_ u tw' a').hom ▷ p' ≫
        (α_ _ _ _).hom ≫ u ◁ (passComparison F β x' c m).hom ≫ (α_ _ _ _).inv) ≫
      (A.mergeRight c _ _).hom ▷ (r' ≫ T')) ≫
        A.act.map₂ (f := 𝟙 c ×ₘ (A.actHom f (𝟙 (F.obj m)) ≫ F.χApp x' m))
          (g := 𝟙 c ×ₘ (F.χApp x m ≫ F.map (A.actHom f (𝟙 m))))
          (𝟙 (𝟙 c) ×ₘ (passNat F f m).hom) ▷ (r' ≫ T') := by
  intro tw a p tw' a' p' T T' q r r' u v W w₂ k θ P N U
  refine core_cellLaw k θ P (passSquare F β x c m) (passSquare F β x' c m) N U
    (A.mergeRight c _ _) (A.mergeRight c _ _) _
    (A.actNat (idNat (𝟙 c)) (passNat F f m)) ?_ ?_
  · simp only [idNat_id_eq_refl, ActionData.actNat, ActionData.mergeRight, ActionData.actComp,
      ActionData.actHomIso, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
      Category.assoc, ← PrelaxFunctor.map₂_comp]
    rw [Iso.hom_inv_id_assoc, ← PrelaxFunctor.map₂_comp]
    congr 2
    exact Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  · have hs := passSquare_squareComm F β f c m
    rw [F.toPseudofunctor.mapSquare_symm] at hs
    rw [show θ = A.actNat (idNat f).symm (idNat (F.χApp c m)) from
      actTrans_naturality A f (F.χApp c m), ActionData.actNat_symm]
    exact hs

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)
  (X : ModuleTwoFunctor (algModule MB μ η) (algModule MB μ η)) {x x' : B} (f : x ⟶ x')

/-- The comparison of tensoring with `f` is that of the action on augmented objects. -/
theorem algActHom_comparison (c : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (algActHom H f).comparison c m = Twist.comparisonCell (algModule MB μ η) β f c m := by
  refine Iso.ext ?_
  simp only [Twist.comparisonCell, Twist.twistNat, Twist.trans_naturality, pasteNat,
    Iso.trans_hom, whiskerLeftIso_hom]
  change (Twist.comparisonCell (ModuleTwoCategory.regular MB) β f c m.obj).hom = _
  simp only [Twist.comparisonCell, Twist.twistNat, Twist.trans_naturality, pasteNat,
    Iso.trans_hom, whiskerLeftIso_hom]
  rfl

/-- **Alpha induction at a 1-morphism commutes with passing.** -/
def passCell
    (θ : X.comp (algActFunctor H x) ⟶ (algActFunctor H x).comp X)
    (θ' : X.comp (algActFunctor H x') ⟶ (algActFunctor H x').comp X)
    (h : θ.trans = passTrans X x) (h' : θ'.trans = passTrans X x')
    (hc : ∀ c m, (θ.comparison c m).hom ≍ (passComparison X β x c m).hom)
    (hc' : ∀ c m, (θ'.comparison c m).hom ≍ (passComparison X β x' c m).hom) :
    preTransformation X (algActHom H f) ≫ θ' ≅ θ ≫ postTransformation (algActHom H f) X := by
  obtain ⟨t, κ, _, _, _⟩ := θ
  obtain ⟨t', κ', _, _, _⟩ := θ'
  change t = passTrans X x at h
  change t' = passTrans X x' at h'
  subst h h'
  replace hc : ∀ c m, (κ c m).hom = (passComparison X β x c m).hom := fun c m => eq_of_heq (hc c m)
  replace hc' : ∀ c m, (κ' c m).hom = (passComparison X β x' c m).hom :=
    fun c m => eq_of_heq (hc' c m)
  refine ModuleTwoFunctor.isoMk (passModification X f) fun c m => ?_
  rw [comp_comparison_hom, comp_comparison_hom]
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, hc,
    hc']
  simp only [preTransformation, postTransformation, Transformation.preWhisker,
    Transformation.postWhisker, preComparison, postComparison, algActHom_comparison]
  exact passModification_law X β f c m

/-- The component of the cell is the passing of `f`. -/
theorem passCell_app
    (θ : X.comp (algActFunctor H x) ⟶ (algActFunctor H x).comp X)
    (θ' : X.comp (algActFunctor H x') ⟶ (algActFunctor H x').comp X)
    (h : θ.trans = passTrans X x) (h' : θ'.trans = passTrans X x')
    (hc : ∀ c m, (θ.comparison c m).hom ≍ (passComparison X β x c m).hom)
    (hc' : ∀ c m, (θ'.comparison c m).hom ≍ (passComparison X β x' c m).hom)
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (passCell H X f θ θ' h h' hc hc').hom.1.as.app m ≍ (passNat X f m).hom := by
  obtain ⟨t, κ, _, _, _⟩ := θ
  obtain ⟨t', κ', _, _, _⟩ := θ'
  change t = passTrans X x at h
  change t' = passTrans X x' at h'
  subst h h'
  rfl

end FarTopology.Fusion

end
