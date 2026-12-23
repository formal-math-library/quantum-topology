/-
Joining at an identity, and readings of the squares of transformations.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairTrans
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.JoinAssociahedron
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Basic
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.JoinNatural

/-!
# Joining at an identity

Squares of successive 1-morphisms, one of which is an identity, with the identity cancelled.

* `FarTopology.Fusion.core_joinShift`, `FarTopology.Fusion.core_joinSlide`: inverse squares.
* `FarTopology.Fusion.core_transReads`: the naturality of equal transformations.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor

variable {Q : Type u} [Bicategory.{w, v} Q] {a b a' b' : Q}

/-- An inverse square followed by a rewriting of its side reads along a change of its ends. -/
theorem core_shiftReads {u u' : a ⟶ a'} {U : a ⟶ a'} {x y : a ⟶ b} {x' y' : a' ⟶ b'}
    {v : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {N : u ≫ y' ≅ y ≫ v} {e : x ≅ y} {e' : x' ≅ y'}
    (h : SquareComm n N e.hom e'.hom) (κ : u ⟶ u') (eu : u' ≅ U) :
    Reads (n.inv ≫ κ ▷ x') (readComp e (Iso.refl v)) (readComp eu e')
      (N.inv ≫ (κ ≫ eu.hom) ▷ y') := by
  unfold SquareComm at h
  simp only [Reads, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.refl_hom, Bicategory.whiskerLeft_id, Category.comp_id, Category.assoc]
  rw [Iso.inv_comp_eq, ← reassoc_of% h, Iso.hom_inv_id_assoc, whisker_exchange,
    comp_whiskerRight]
  simp

/-- A reading into a target with a unitor after it. -/
theorem core_readsUnitor {f g : a ⟶ b} {f' g' : a ⟶ b} {η : f ⟶ g} {ef : f ≅ f'}
    {eg : g ≅ 𝟙 a ≫ g'} {η' : f' ⟶ g'} (h : Reads η ef (eg ≪≫ λ_ g') η') :
    Reads η ef eg (η' ≫ (λ_ g').inv) := by
  unfold Reads at *
  rw [Iso.trans_hom] at h
  rw [← cancel_mono (λ_ g').hom, Category.assoc, h]
  simp

/-- The naturality at a changed 1-morphism of a transformation equal to another. -/
theorem core_transReads {R : Type u₂} [Bicategory.{w₂, v₂} R] {F G : Q ⥤ᵖ R} {θ θ' : F ⟶ G}
    (hθ : θ = θ') {t t' : a ⟶ b} (e : t ≅ t') :
    Reads (θ.naturality t).inv
      (readComp (eqToIso (congrArg (fun s => s.app a) hθ)) (G.map₂Iso e))
      (readComp (F.map₂Iso e) (eqToIso (congrArg (fun s => s.app b) hθ)))
      (θ'.naturality t').inv := by
  subst hθ
  have h := θ.naturality_naturality e.hom
  simp only [Reads, readComp, eqToIso_refl, Iso.trans_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp,
    Bicategory.whiskerLeft_id, Category.comp_id, PrelaxFunctor.map₂Iso_hom]
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact h

/-- Along identities a cell reads as itself. -/
theorem core_readsRefl {c c' : Q} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ b'} {y₁ : a ⟶ c'}
    {y₂ : c' ⟶ b'} {η η' : x₁ ≫ x₂ ≫ x₃ ⟶ y₁ ≫ y₂} (h : η = η') :
    Reads η (readComp (Iso.refl x₁) (readComp (Iso.refl x₂) (Iso.refl x₃)))
      (readComp (Iso.refl y₁) (Iso.refl y₂)) η' := by
  subst h
  simp [Reads, readComp]

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)

/-- Splitting at an identity inside, with the identity cancelled. -/
theorem core_splitNat_inner {a a' d : C} (f : a ⟶ a') (m : M) :
    ((A.actBy a).map₂ (A.actIdIso d m).hom ▷ A.actHom f (𝟙 (A.actObj d m))) ≫
        ((A.actBy a).mapId (A.actObj d m)).hom ▷ A.actHom f (𝟙 (A.actObj d m)) ≫
          (λ_ _).hom =
      (splitNat A f (𝟙 d) m).hom ≫
        (A.actHomIso (Iso.refl f) (A.actIdIso d m)).hom := by
  rw [actBy_mapId, ModuleTwoCategory.actBy_map₂]
  let ι := (A.actIdIso d m).hom
  let w : (𝟙 a ×ₘ A.actHom (𝟙 d) (𝟙 m) : (a, A.actObj d m) ⟶ (a, A.actObj d m)) ⟶
      𝟙 (a, A.actObj d m) := 𝟙 (𝟙 a) ×ₘ ι
  let u : (a, A.actObj d m) ⟶ (a', A.actObj d m) := f ×ₘ 𝟙 (A.actObj d m)
  have e : ((λ_ f).hom ×ₘ ((ρ_ (A.actHom (𝟙 d) (𝟙 m))).hom ≫ ι) :
      (𝟙 a ×ₘ A.actHom (𝟙 d) (𝟙 m) : (a, A.actObj d m) ⟶ (a, A.actObj d m)) ≫ u ⟶ u) =
      w ▷ u ≫ (λ_ u).hom :=
    Prod.ext (by simp [w, u]) (by simp [w, u, ι, unitors_equal])
  change A.act.map₂ w ▷ A.act.map u ≫ (A.act.mapId _).hom ▷ A.act.map u ≫ (λ_ _).hom =
    ((A.act.mapComp _ u).inv ≫ A.act.map₂ _) ≫ A.act.map₂ _
  refine Eq.trans (b := (A.act.mapComp _ u).inv ≫ A.act.map₂ (w ▷ u) ≫ A.act.map₂ (λ_ u).hom)
    ?_ ?_
  · have hr : A.act.map₂ (w ▷ u) = (A.act.mapComp _ u).hom ≫ A.act.map₂ w ▷ A.act.map u ≫
        (A.act.mapComp _ u).inv := A.act.map₂_whisker_right w u
    have hu : A.act.map₂ (λ_ u).hom = (A.act.mapComp _ u).hom ≫
        (A.act.mapId _).hom ▷ A.act.map u ≫ (λ_ (A.act.map u)).hom := A.act.map₂_left_unitor u
    rw [hr, hu]
    simp
  · rw [← A.act.map₂_comp, Category.assoc, ← A.act.map₂_comp]
    exact congrArg (fun t => (A.act.mapComp _ u).inv ≫ A.act.map₂ t)
      (e.symm.trans (Prod.ext (Category.comp_id _).symm rfl))

/-- Splitting at an identity outside, with the identity cancelled. -/
theorem core_splitNat_outer {a y y' : C} (g : y ⟶ y') (m : M) :
    A.actHom (𝟙 a) (A.actHom g (𝟙 m)) ◁ (A.actIdIso a (A.actObj y' m)).hom ≫ (ρ_ _).hom =
      (splitNat A (𝟙 a) g m).hom := by
  let v : (a, A.actObj y m) ⟶ (a, A.actObj y' m) := 𝟙 a ×ₘ A.actHom g (𝟙 m)
  change A.act.map v ◁ (A.act.mapId _).hom ≫ (ρ_ _).hom =
    (A.act.mapComp v (𝟙 _)).inv ≫ A.act.map₂ _
  refine Eq.trans ?_ (congrArg (fun t => (A.act.mapComp v (𝟙 _)).inv ≫ A.act.map₂ t)
    (Prod.ext unitors_equal.symm rfl : (ρ_ v).hom = ((λ_ (𝟙 a)).hom ×ₘ (ρ_ _).hom)))
  simp [Pseudofunctor.map₂_right_unitor]

/-- The inverse square at an identity inside, rewritten. -/
theorem core_joinShift (a b c d : C) (y : M) :
    (joinNat A (MC.assocApp a b c) (𝟙 d) y).inv ≫
        ((splitNat A (MC.assocApp a b c) (𝟙 d) y).hom ≫
          (A.actHomIso (Iso.refl (MC.assocApp a b c)) (A.actIdIso d y)).hom) ▷
          actInvApp A (MC.tensorObj a (MC.tensorObj b c)) d y =
      (joinShift A a b c d y).hom := by
  change (_ ≫ (splitNat A (MC.assocApp a b c) (𝟙 d) y).inv ▷ _) ≫ _ = _ ≫ _
  rw [Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id_assoc]
  rfl

/-- The inverse square at an identity outside, rewritten. -/
theorem core_joinSlide (a b c d : C) (y : M) :
    (joinNat A (𝟙 a) (MC.assocApp b c d) y).inv ≫
        (splitNat A (𝟙 a) (MC.assocApp b c d) y).hom ▷
          actInvApp A a (MC.tensorObj b (MC.tensorObj c d)) y =
      (joinSlide A a b c d y).hom := by
  change (_ ≫ (splitNat A (𝟙 a) (MC.assocApp b c d) y).inv ▷ _) ≫ _ = _
  rw [Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]
  rfl

end FarTopology.Fusion

end
