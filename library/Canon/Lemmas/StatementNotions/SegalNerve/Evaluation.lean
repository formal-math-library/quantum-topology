/-
The comparisons of the arrows of strings in a tricategory.
-/
import Canon.Lemmas.StatementNotions.SegalNerve.Diagram
import Canon.StatementNotions.PseudonaturalEquivalence
import Canon.StatementNotions.Trifunctor

/-!
# The comparisons of the arrows of strings in a tricategory

* `StatementNotions.SegalTricategory.CoherentString.composite`: the comparison of the composites.
* `StatementNotions.SegalTricategory.CoherentString.unit`: the comparison of the identities.
-/

universe w v u u₀

noncomputable section

open CategoryTheory AlgebraicTricategory Opposite
open Bicategory hiding idNat pasteNat
open Pseudofunctor (SqComm)
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod Simplicial

namespace StatementNotions.SegalTricategory.CoherentString

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {n : ℕ} {v : Fin (n + 1) → 𝒯.Obj}
  {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k)

theorem tensor_arrow_mapId (S : CoherentString v) :
    ((Trifunctor.tensor (arrow ij) (arrow jk)).mapId S).hom =
      ((𝒯.comp _ _ _).mapId (S.arr i j ij, S.arr j k jk)).hom := by
  refine (congrArg (· ≫ _) ((𝒯.comp _ _ _).map₂_id _)).trans ?_
  refine (Category.id_comp _).trans ?_
  refine (congrArg (· ≫ _) ((𝒯.comp _ _ _).map₂_id _)).trans ?_
  exact Category.id_comp _

theorem tensor_arrow_mapComp {S S' S'' : CoherentString v} (M : S ⟶ S') (N : S' ⟶ S'') :
    ((Trifunctor.tensor (arrow ij) (arrow jk)).mapComp M N).hom =
      ((𝒯.comp _ _ _).mapComp (M.app ij ×ₘ M.app jk) (N.app ij ×ₘ N.app jk)).hom := by
  refine (congrArg (· ≫ _) ((𝒯.comp _ _ _).map₂_id _)).trans ?_
  refine (Category.id_comp _).trans ?_
  refine (congrArg (· ≫ _) ((𝒯.comp _ _ _).map₂_id _)).trans ?_
  exact Category.id_comp _

/-- The comparison of composites. -/
def composite : Trifunctor.tensor (arrow (v := v) ij) (arrow jk) ⟶ arrow (ij.trans jk) where
  app S := S.χ ij jk
  naturality M := (M.χ ij jk).symm
  naturality_naturality φ := SqComm.naturality (T := 𝒯.comp _ _ _) (φ.χ ij jk)
  naturality_id S := (Pseudofunctor.idTri_inv (T := 𝒯.comp _ _ _)
    (o := (S.arr i j ij, S.arr j k jk)) (S.χ ij jk)).trans
      (congrArg (fun t => t ▷ S.χ ij jk ≫ _) (tensor_arrow_mapId ij jk S).symm)
  naturality_comp M N := (Pseudofunctor.stackSq_inv (T := 𝒯.comp _ _ _)
    (k₀ := M.app ij ×ₘ M.app jk) (l₀ := N.app ij ×ₘ N.app jk) (M.χ ij jk) (N.χ ij jk)).trans
      (congrArg (fun t => t ▷ _ ≫ _) (tensor_arrow_mapComp ij jk M N).symm)

theorem identity_mapComp {A : Type*} [Bicategory A] (b : 𝒯.Obj) {x y z : A} (f : x ⟶ y)
    (g : y ⟶ z) : ((Trifunctor.identity A b).mapComp f g).hom =
      (λ_ _).inv ≫ ((𝒯.id b).mapId pt).inv ▷ idHom 𝒯.id b := by
  have h : (𝒯.id b).map₂ (λ_ (𝟙 pt)).inv ≫ ((𝒯.id b).mapComp (𝟙 pt) (𝟙 pt)).hom =
      (λ_ _).inv ≫ ((𝒯.id b).mapId pt).inv ▷ idHom 𝒯.id b := by
    rw [← cancel_epi ((𝒯.id b).map₂ (λ_ (𝟙 pt)).hom), ← PrelaxFunctor.map₂_comp_assoc,
      Iso.hom_inv_id, PrelaxFunctor.map₂_id, Category.id_comp, (𝒯.id b).map₂_left_unitor]
    simp
  exact h

theorem identity_mapId {A : Type*} [Bicategory A] (b : 𝒯.Obj) (x : A) :
    ((Trifunctor.identity A b).mapId x).hom = ((𝒯.id b).mapId pt).hom :=
  (congrArg (· ≫ _) ((𝒯.id b).map₂_id (𝟙 pt))).trans (Category.id_comp _)

section

variable {a : 𝒯.Obj} {i i' i'' : 𝒯.Hom a a} {ι : idObj 𝒯.id a ⟶ i} {ι' : idObj 𝒯.id a ⟶ i'}
  {ι'' : idObj 𝒯.id a ⟶ i''} {p q : i ⟶ i'} {r : i' ⟶ i''}

theorem unit_naturality (y : ι ≫ p ≅ ι') (z : ι ≫ q ≅ ι') (φ : p ⟶ q)
    (h : ι ◁ φ ≫ z.hom = y.hom) :
    𝟙 (idHom 𝒯.id a) ▷ ι' ≫ (unitTri ι' ≪≫ z.symm).hom = (unitTri ι' ≪≫ y.symm).hom ≫ ι ◁ φ := by
  have h' : y.inv ≫ ι ◁ φ = z.inv := by
    rw [Iso.inv_comp_eq, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp [h']

variable (ι) in
theorem unit_naturality_id : (unitTri ι ≪≫ (ρ_ ι).symm).hom ≫ ι ◁ 𝟙 _ =
    ((𝒯.id a).mapId pt).hom ▷ ι ≫ (λ_ ι).hom ≫ (ρ_ ι).inv := by
  simp [unitTri]

theorem unit_naturality_comp (y : ι ≫ p ≅ ι') (z : ι' ≫ r ≅ ι'') :
    (unitTri ι'' ≪≫ (pushTri y r z).symm).hom ≫ ι ◁ 𝟙 (p ≫ r) =
      ((λ_ (idHom 𝒯.id a)).inv ≫ ((𝒯.id a).mapId pt).inv ▷ idHom 𝒯.id a) ▷ ι'' ≫ (α_ _ _ _).hom ≫
        idHom 𝒯.id a ◁ (unitTri ι'' ≪≫ z.symm).hom ≫ (α_ _ _ _).inv ≫
          (unitTri ι' ≪≫ y.symm).hom ▷ r ≫ (α_ _ _ _).hom := by
  simp only [unitTri, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
  generalize (𝒯.id a).mapId pt = η
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ ((η.hom ▷ ι'' ≫ (λ_ ι'').hom) ≫ z.inv) ≫ (η.inv ≫ η.hom) ▷ (ι' ≫ r)) ⊗≫
        y.inv ▷ r ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      simp [pushTri, bicategoricalComp]
    _ = 𝟙 _ ⊗≫ (η.inv ▷ (idHom 𝒯.id a ≫ ι'') ≫
          idHom 𝒯.id a ◁ ((η.hom ▷ ι'' ≫ (λ_ ι'').hom) ≫ z.inv)) ⊗≫ η.hom ▷ (ι' ≫ r) ⊗≫
        y.inv ▷ r ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by bicategory

end

/-- The comparison of identities. -/
def unit (i : Fin (n + 1)) : Trifunctor.identity (CoherentString v) (v i) ⟶ arrow (le_refl i) where
  app S := S.ι i
  naturality {_ S'} M := unitTri (S'.ι i) ≪≫ (M.ι i).symm
  naturality_naturality {_ _ M N} φ := (congrArg (· ▷ _ ≫ _) ((𝒯.id (v i)).map₂_id (𝟙 pt))).trans
    (unit_naturality (M.ι i) (N.ι i) (φ.app _) (φ.ι i))
  naturality_id S := (unit_naturality_id (S.ι i)).trans
    (congrArg (· ▷ S.ι i ≫ _) (identity_mapId (v i) S).symm)
  naturality_comp M N := (unit_naturality_comp (M.ι i) (N.ι i)).trans
    (congrArg (· ▷ _ ≫ _) (identity_mapComp (v i) M N).symm)

end StatementNotions.SegalTricategory.CoherentString
