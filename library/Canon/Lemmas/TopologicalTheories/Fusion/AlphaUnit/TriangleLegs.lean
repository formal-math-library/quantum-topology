/-
Squares of joins along legs through identities.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.SplitNatural

/-!
# Joins along legs through identities

Joining along successive 1-morphisms of which one is an identity is the square of the inverse
associativity at the other 1-morphism.

* `FarTopology.Fusion.joinNat_midLeg`, `FarTopology.Fusion.joinNat_idLeg`: the two cases.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o p : Q}

/-- An identity split off in front, moved and merged back. -/
theorem core_idLeg {u : o ⟶ p} {x x' : o ⟶ o} {P P' R : o ⟶ p} (i₀ : x ≅ 𝟙 o) (J : x ⟶ x')
    (c : P ≅ x ≫ u) (c' : P' ≅ x' ≫ u) (K : P ⟶ P') (hK : J ▷ u ≫ c'.inv = c.inv ≫ K)
    (L : P ≅ u) (hL : L.hom = c.hom ≫ i₀.hom ▷ u ≫ (λ_ u).hom) (F : P' ⟶ R) {E : 𝟙 o ⟶ x'}
    (hE : E = i₀.inv ≫ J) :
    ((λ_ u).inv ≫ E ▷ u) ≫ c'.inv ≫ F = L.inv ≫ K ≫ F := by
  have e : L = c ≪≫ whiskerRightIso i₀ u ≪≫ λ_ u := Iso.ext hL
  subst hE
  rw [e]
  simp [reassoc_of% hK]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M) (a c : C)

/-- One after the other, ending with an identity, cancels it. -/
theorem splitAt_id_right {n n' : M} (w : n ⟶ n') :
    (splitAt A (𝟙 a) w).hom =
      A.actHom (𝟙 a) w ◁ (A.actIdIso a n').hom ≫ (ρ_ (A.actHom (𝟙 a) w)).hom := by
  have h := A.act.map₂_right_unitor (𝟙 a ×ₘ w : (a, n) ⟶ (a, n'))
  simp only [splitAt, Iso.trans_hom, ActionData.actComp, ActionData.actHomIso,
    PrelaxFunctor.map₂Iso_hom, Iso.symm_hom, Iso.prod_hom]
  rw [unitors_equal]
  erw [h]
  erw [Iso.inv_hom_id_assoc]
  rfl

/-- Successive legs `1` and `g`, joined, are the square of the inverse associativity at `g`. -/
theorem joinNat_midLeg {c' : C} (g : c ⟶ c') (y : M) :
    whiskerRightIso ((ρ_ (A.actHom (𝟙 a) (A.actHom g (𝟙 y)))).symm ≪≫
        whiskerLeftIso (A.actHom (𝟙 a) (A.actHom g (𝟙 y)))
          (A.actIdIso a (A.actObj c' y)).symm) _ ≪≫ joinNat A (𝟙 a) g y =
      actInvMidNat A a g y := by
  have h : (ρ_ (A.actHom (𝟙 a) (A.actHom g (𝟙 y)))).symm ≪≫
      whiskerLeftIso (A.actHom (𝟙 a) (A.actHom g (𝟙 y)))
        (A.actIdIso a (A.actObj c' y)).symm = (splitNat A (𝟙 a) g y).symm := by
    have e : splitNat A (𝟙 a) g y = whiskerLeftIso (A.actHom (𝟙 a) (A.actHom g (𝟙 y)))
        (A.actIdIso a (A.actObj c' y)) ≪≫ ρ_ _ := Iso.ext (splitAt_id_right A a _)
    rw [e]
    ext
    simp
  rw [h]
  ext
  exact inv_hom_whiskerRight_assoc _ _ _

/-- Successive legs `g` and `1`, joined, are the square of the inverse associativity at `g`. -/
theorem joinNat_idLeg {a' : C} (g : a ⟶ a') (y : M) :
    whiskerRightIso ((λ_ (A.actHom g (𝟙 (A.actObj c y)))).symm ≪≫
        whiskerRightIso (((A.actBy a).mapId (A.actObj c y)).symm ≪≫
          (A.actBy a).map₂Iso (A.actIdIso c y).symm) _) _ ≪≫ joinNat A g (𝟙 c) y =
      actInvIdNat A g c y := by
  let z := A.actObj c y
  let i : A.actHom (𝟙 c) (𝟙 y) ⟶ 𝟙 z := (A.actIdIso c y).hom
  let j : 𝟙 z ⟶ A.actHom (𝟙 c) (𝟙 y) := (A.actIdIso c y).inv
  let E := ((A.actBy a).mapId z).symm ≪≫ (A.actBy a).map₂Iso (A.actIdIso c y).symm
  have hn := mapComp_inv_natural A.act (f := (𝟙 a ×ₘ 𝟙 z : (a, z) ⟶ (a, z)))
    (f' := (𝟙 a ×ₘ A.actHom (𝟙 c) (𝟙 y) : (a, z) ⟶ (a, z)))
    (g := (g ×ₘ 𝟙 z : (a, z) ⟶ (a', z))) (g' := (g ×ₘ 𝟙 z : (a, z) ⟶ (a', z)))
    (𝟙 (𝟙 a) ×ₘ j) (𝟙 _)
  have h : ((λ_ (A.actHom g (𝟙 z))).symm ≪≫ whiskerRightIso E _) ≪≫ splitNat A g (𝟙 c) y =
      A.actHomIso (Iso.refl g) (A.actIdIso c y).symm := by
    have hl := A.act.map₂_left_unitor (g ×ₘ 𝟙 z : (a, z) ⟶ (a', z))
    have hE : E.hom = (A.actIdIso a z).inv ≫
        A.act.map₂ (f := 𝟙 a ×ₘ 𝟙 z) (g := 𝟙 a ×ₘ A.actHom (𝟙 c) (𝟙 y)) (𝟙 (𝟙 a) ×ₘ j) := by
      refine (congrArg (· ≫ _) ?_).trans (congrArg (_ ≫ ·) (A.actBy_map₂ a j))
      exact congrArg Iso.inv (Iso.ext (actBy_mapId A a z) : (A.actBy a).mapId z = A.actIdIso a z)
    simp only [PrelaxFunctor.map₂_id, Bicategory.whiskerLeft_id] at hn
    refine Iso.ext ((core_idLeg (A.actIdIso a z)
      (A.act.map₂ (f := 𝟙 a ×ₘ 𝟙 z) (g := 𝟙 a ×ₘ A.actHom (𝟙 c) (𝟙 y)) (𝟙 (𝟙 a) ×ₘ j))
      (A.act.mapComp _ _) (A.act.mapComp _ _) _
      ((congrArg (· ≫ _) (Category.comp_id _).symm).trans
        ((Category.assoc _ _ _).trans hn))
      (A.act.map₂Iso (λ_ (g ×ₘ 𝟙 z : (a, z) ⟶ (a', z)))) hl
      (A.act.map₂ ((λ_ g).hom ×ₘ (ρ_ (A.actHom (𝟙 c) (𝟙 y))).hom)) hE).trans ?_)
    refine (congrArg (fun x => _ ≫ x) (A.act.map₂_comp _ _).symm).trans
      ((A.act.map₂_comp _ _).symm.trans (congrArg A.act.map₂ (Prod.ext ?_ ?_)))
    · simp
    · simp [unitors_inv_equal, j]
  ext
  simp only [joinNat, actInvIdNat]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine congrArg (· ≫ _) ((comp_whiskerRight _ _ _).symm.trans ?_)
  exact congrArg (· ▷ _) (congrArg Iso.hom h)

end FarTopology.Fusion

end
