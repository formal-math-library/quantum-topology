/-
The squares of joining at an identity.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaNatural

/-!
# Joining at an identity

When one of two successive 1-morphisms is an identity, their squares of joining are the squares
of the inverse associativity at one 1-morphism.

* `FarTopology.Fusion.splitNat_id_outer`: splitting with an identity outside.
* `FarTopology.Fusion.JoinSquares.reads_idRight`, `FarTopology.Fusion.JoinSquares.reads_idLeft`:
  the squares of a tensor comparison at an identity, read at an object.
-/

universe w₀ w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)

/-- Splitting with an identity outside drops it. -/
theorem splitNat_id_outer (x : C) {y y' : C} (g : y ⟶ y') (m : M) :
    (splitNat A (𝟙 x) g m).hom =
      A.actHom (𝟙 x) (A.actHom g (𝟙 m)) ◁ (A.actIdIso x (A.actObj y' m)).hom ≫ (ρ_ _).hom := by
  let q : (x, A.actObj y m) ⟶ (x, A.actObj y' m) := 𝟙 x ×ₘ A.actHom g (𝟙 m)
  let p : (x, A.actObj y' m) ⟶ (x, A.actObj y' m) := 𝟙 x ×ₘ 𝟙 _
  have h₂ : (A.act.mapComp q p).inv ≫ A.act.map₂ (ρ_ q).hom =
      A.act.map q ◁ (A.act.mapId (x, A.actObj y' m)).hom ≫ (ρ_ (A.act.map q)).hom := by
    rw [Pseudofunctor.map₂_right_unitor]
    exact Iso.inv_hom_id_assoc (A.act.mapComp q p) _
  refine Eq.trans ?_ h₂
  change _ ≫ A.act.map₂ _ = _
  congr 2
  exact Prod.ext unitors_equal rfl

/-- A read square after a change of its first leg. -/
theorem core_readsLeg {D : Type*} [Bicategory D] {p q r s : D} {U N W W' : p ⟶ q} {x x₀ : p ⟶ r}
    {y y₀ : q ⟶ s} {v : r ⟶ s} (φ : U ⟶ N) (eU : U ≅ W) (sp : N ≅ W') (i : W ≅ W')
    (hφ : φ ≫ sp.hom = eU.hom ≫ i.hom) {e : x ≅ x₀} {e' : y ≅ y₀} {n : N ≫ y ≅ x ≫ v}
    (Z : W' ≫ y₀ ≅ x₀ ≫ v)
    (h : SquareComm n (whiskerRightIso sp y₀ ≪≫ Z) e.hom e'.hom) :
    Reads (φ ▷ y ≫ n.hom) (readComp eU e') (readComp e (Iso.refl v))
      (whiskerRightIso i y₀ ≪≫ Z).hom := by
  unfold SquareComm at h
  simp only [Iso.trans_hom, whiskerRightIso_hom] at h
  unfold Reads
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    Bicategory.whiskerLeft_id, Category.comp_id, Category.assoc]
  rw [← h, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hφ]

end Plain

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {d : e ⟶ e}
  {μ : d ≫ d ⟶ d} {η : 𝟙 e ⟶ d} {β : Braiding MB.toTensorAssociator} {H : Hexagonators β}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)] [∀ p q : B, Linear k (p ⟶ q)]
  {hlin : MB.IsLinear k}
  {χ : ((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
      (OppEnd.tensorAssociator k (algModule MB μ η)).tensor ⟶
    MB.tensor.comp (alphaPseudo H k hlin)}

/-- The square at `f` and an identity reads as the square of the inverse associativity at `f`. -/
theorem JoinSquares.reads_idRight (hχ : JoinSquares H k hlin χ) {x x' : B} (f : x ⟶ x') (y : B)
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    let A := algModule MB μ η
    let α := alphaPseudo (μ := μ) (η := η) H k hlin
    Reads (cellApp k A (whiskerRightIso ((OppEnd.tensorAssociator k A).tensorHomIso
          (Iso.refl (α.map f)) (α.mapId y).symm) _ ≪≫
        tensorComparisonNat (S := MB.toTensorAssociator)
          (S' := OppEnd.tensorAssociator k A) χ f (𝟙 y)).hom m)
      (readComp (OppEnd.readRight k A (α.map f) (α.obj y) m ≪≫ Iso.refl _) (hχ.appIso x' y m))
      (readComp (hχ.appIso x y m) (Iso.refl _)) (actInvIdNat A f y m).hom := by
  intro A α
  refine core_readsLeg (cellApp k A ((OppEnd.tensorAssociator k A).tensorHomIso
    (Iso.refl (α.map f)) (α.mapId y).symm).hom m) _ (splitNat A f (𝟙 y) m)
    (A.actHomIso (Iso.refl f) (A.actIdIso y m).symm) ?_ (actInvNat A f (𝟙 y) (𝟙 m))
    (hχ.squareComm f (𝟙 y) m)
  have hI : (cellIso k A (α.mapId y) m).inv = (A.actIdIso y m).inv :=
    congrArg Iso.inv (Iso.ext (curryPseudo_mapId_app y m) :
      cellIso k A (α.mapId y) m = A.actIdIso y m)
  have hX : ((α.obj x).1.mapId (A.actObj y m)).hom = (A.actIdIso x (A.actObj y m)).hom :=
    actBy_mapId A x _
  have hφ : cellApp k A ((OppEnd.tensorAssociator k A).tensorHomIso
      (Iso.refl (α.map f)) (α.mapId y).symm).hom m =
      (A.actBy x).map₂ (A.actIdIso y m).inv ▷ A.actHom f (𝟙 (A.actObj y m)) := by
    rw [← hI]
    exact (congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)
  refine ((congrArg (· ≫ _) hφ).trans (splitNat_id_inner A f y m)).trans ?_
  rw [← hX]
  exact ((congrArg (· ≫ _) (Category.comp_id _)).trans (Category.assoc _ _ _)).symm

/-- The square at an identity and `g` reads as the square of the inverse associativity at `g`. -/
theorem JoinSquares.reads_idLeft (hχ : JoinSquares H k hlin χ) (x : B) {y y' : B} (g : y ⟶ y')
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    let A := algModule MB μ η
    let α := alphaPseudo (μ := μ) (η := η) H k hlin
    Reads (cellApp k A (whiskerRightIso ((OppEnd.tensorAssociator k A).tensorHomIso
          (α.mapId x).symm (Iso.refl (α.map g))) _ ≪≫
        tensorComparisonNat (S := MB.toTensorAssociator)
          (S' := OppEnd.tensorAssociator k A) χ (𝟙 x) g).hom m)
      (readComp (OppEnd.readLeft k A (α.obj x) (α.map g) m ≪≫
          (α.obj x).1.map₂Iso (Iso.refl ((α.map g).hom.trans.app m))) (hχ.appIso x y' m))
      (readComp (hχ.appIso x y m) (Iso.refl _)) (actInvMidNat A x g m).hom := by
  intro A α
  refine Reads.of_eq (core_readsLeg (cellApp k A ((OppEnd.tensorAssociator k A).tensorHomIso
    (α.mapId x).symm (Iso.refl (α.map g))).hom m) _ (splitNat A (𝟙 x) g m) (Iso.refl _) ?_
    (actInvNat A (𝟙 x) g (𝟙 m)) (hχ.squareComm (𝟙 x) g m)) ?_ ?_
  · have hI : (cellIso k A (α.mapId x) (A.actObj y' m)).inv =
        (A.actIdIso x (A.actObj y' m)).inv :=
      congrArg Iso.inv (Iso.ext (curryPseudo_mapId_app x _) :
        cellIso k A (α.mapId x) (A.actObj y' m) = A.actIdIso x (A.actObj y' m))
    have hφ : cellApp k A ((OppEnd.tensorAssociator k A).tensorHomIso
        (α.mapId x).symm (Iso.refl (α.map g))).hom m =
        A.actHom (𝟙 x) (A.actHom g (𝟙 m)) ◁ (A.actIdIso x (A.actObj y' m)).inv := by
      rw [← hI]
      exact (congrArg (· ≫ _) ((congrArg (· ▷ _) ((α.obj x).1.map₂_id _)).trans
        (id_whiskerRight _ _))).trans (Category.id_comp _)
    refine ((congrArg (· ≫ _) hφ).trans ?_).trans ((Category.comp_id _).trans
      ((congrArg (_ ≫ ·) ((α.obj x).1.map₂_id _)).trans (Category.comp_id _))).symm
    rw [splitNat_id_outer]
    exact whiskerLeft_inv_hom_assoc _ (A.actIdIso x (A.actObj y' m)) _
  · rfl
  · exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)

end FarTopology.Fusion

end
