/-
The comparisons of the actions of 1-morphisms are functorial.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ActionSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AssocComposites
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.Comparison

/-!
# Functoriality of the comparisons

The comparisons of the actions of 1-morphisms with the commutation of two actions respect
2-morphisms, identities and composites.

* `FarTopology.Fusion.Twist.comparisonCell_map₂`: 2-morphisms.
* `FarTopology.Fusion.Twist.comparisonCell_id`: identities.
* `FarTopology.Fusion.Twist.comparisonCell_comp`: composites.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Plain

variable {D : Type u} [Bicategory.{w, v} D] {a a' b b' : D}

/-- A square at an identity read as the comparison of an identity. -/
theorem core_idComparison {x : a ⟶ b} {u i₁ : a ⟶ a} {v v' : b ⟶ b}
    (N : u ≫ x ≅ x ≫ v) (p : u ⟶ i₁) (q : v ⟶ 𝟙 b) (l : v' ⟶ v) (i : v' ⟶ 𝟙 b)
    (j : i₁ ≅ 𝟙 a) (hl : l ≫ q = i)
    (h : (p ≫ j.hom) ▷ x ≫ (λ_ x).hom ≫ (ρ_ x).inv = N.hom ≫ x ◁ q) :
    x ◁ i ≫ (ρ_ x).hom ≫ (λ_ x).inv ≫ j.inv ▷ x = (x ◁ l ≫ N.inv) ≫ p ▷ x := by
  have h' : N.inv ≫ p ▷ x = x ◁ q ≫ (ρ_ x).hom ≫ (λ_ x).inv ≫ j.inv ▷ x := by
    have : p ▷ x = (p ≫ j.hom) ▷ x ≫ j.inv ▷ x := by
      rw [← comp_whiskerRight, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [Iso.inv_comp_eq, ← reassoc_of% h, this]
    simp
  rw [Category.assoc, h', ← whiskerLeft_comp_assoc, hl]

/-- A pasting of two squares read as the comparison of a composite. -/
theorem core_compComparison {c c' : D} {x₁ : a ⟶ b} {x₂ : a' ⟶ b'} {x₃ : c ⟶ c'}
    {u₁ : a ⟶ a'} {v₁ v₁' : b ⟶ b'} {u₂ : a' ⟶ c} {v₂ v₂' : b' ⟶ c'} {u u'' : a ⟶ c}
    {v v' : b ⟶ c'} (N₁ : u₁ ≫ x₂ ≅ x₁ ≫ v₁) (N₂ : u₂ ≫ x₃ ≅ x₂ ≫ v₂) (N : u ≫ x₃ ≅ x₁ ≫ v)
    (P : u₁ ≫ u₂ ⟶ u) (Q : v₁ ≫ v₂ ⟶ v) (k : v' ⟶ v₁' ≫ v₂') (a₁ : v₁' ≅ v₁) (a₂ : v₂' ≅ v₂)
    (c₀ : v' ⟶ v) (m : u₁ ≫ u₂ ⟶ u'') (l : u ⟶ u'') (hP : P ≫ l = m)
    (hQ : k ≫ a₁.hom ▷ v₂' ≫ v₁ ◁ a₂.hom ≫ Q = c₀)
    (h : LegsComm (sqVPaste N₁ N₂) N P Q) :
    x₁ ◁ k ≫ (pasteNat (whiskerLeftIso x₁ a₁ ≪≫ N₁.symm)
        (whiskerLeftIso x₂ a₂ ≪≫ N₂.symm)).hom ≫ m ▷ x₃ =
      (x₁ ◁ c₀ ≫ N.inv) ≫ l ▷ x₃ := by
  unfold LegsComm at h
  have h' : (sqVPaste N₁ N₂).inv ≫ P ▷ x₃ = x₁ ◁ Q ≫ N.inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
  calc
    _ = 𝟙 (x₁ ≫ v') ⊗≫ x₁ ◁ k ⊗≫ x₁ ◁ a₁.hom ▷ v₂' ⊗≫
          (N₁.inv ▷ v₂' ≫ (u₁ ≫ x₂) ◁ a₂.hom) ⊗≫ u₁ ◁ N₂.inv ⊗≫ m ▷ x₃ := by
      simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
      bicategory
    _ = 𝟙 (x₁ ≫ v') ⊗≫ x₁ ◁ (k ≫ a₁.hom ▷ v₂' ≫ v₁ ◁ a₂.hom) ⊗≫
          (sqVPaste N₁ N₂).inv ⊗≫ m ▷ x₃ := by
      rw [← whisker_exchange]
      simp only [sqVPaste, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv]
      bicategory
    _ = 𝟙 (x₁ ≫ v') ⊗≫ x₁ ◁ (k ≫ a₁.hom ▷ v₂' ≫ v₁ ◁ a₂.hom) ⊗≫
          ((sqVPaste N₁ N₂).inv ≫ P ▷ x₃) ⊗≫ l ▷ x₃ := by
      rw [← hP]; bicategory
    _ = 𝟙 (x₁ ≫ v') ⊗≫ x₁ ◁ (k ≫ a₁.hom ▷ v₂' ≫ v₁ ◁ a₂.hom ≫ Q) ⊗≫ N.inv ⊗≫ l ▷ x₃ := by
      rw [h']; bicategory
    _ = _ := by rw [hQ]; bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)

namespace Twist

variable (β : Braiding MC.toTensorAssociator)

/-- The comparisons respect 2-morphisms. -/
theorem comparisonCell_map₂ {b b' : C} {f g : b ⟶ b'} (η : f ⟶ g) (c : C) (m : M) :
    twistApp A β c b m ◁ A.act.map₂ (f := f ×ₘ 𝟙 (A.actObj c m))
        (g := g ×ₘ 𝟙 (A.actObj c m)) (η ×ₘ 𝟙 (𝟙 (A.actObj c m))) ≫
        (comparisonCell A β g c m).hom =
      (comparisonCell A β f c m).hom ≫
        A.act.map₂ (f := 𝟙 c ×ₘ A.actHom f (𝟙 m)) (g := 𝟙 c ×ₘ A.actHom g (𝟙 m))
          (𝟙 (𝟙 c) ×ₘ A.act.map₂ (f := f ×ₘ 𝟙 m) (g := g ×ₘ 𝟙 m) (η ×ₘ 𝟙 (𝟙 m))) ▷
          twistApp A β c b' m := by
  have h := twistNat_legsComm A β (𝟙 (𝟙 c)) η (𝟙 (𝟙 m))
  unfold LegsComm at h
  have h' : twistApp A β c b m ◁
        A.act.map₂ (f := f ×ₘ A.actHom (𝟙 c) (𝟙 m)) (g := g ×ₘ A.actHom (𝟙 c) (𝟙 m))
          (η ×ₘ A.act.map₂ (f := 𝟙 c ×ₘ 𝟙 m) (g := 𝟙 c ×ₘ 𝟙 m) (𝟙 (𝟙 c) ×ₘ 𝟙 (𝟙 m))) ≫
        (twistNat A β (𝟙 c) g (𝟙 m)).inv =
      (twistNat A β (𝟙 c) f (𝟙 m)).inv ≫
        A.act.map₂ (f := 𝟙 c ×ₘ A.actHom f (𝟙 m)) (g := 𝟙 c ×ₘ A.actHom g (𝟙 m))
          (𝟙 (𝟙 c) ×ₘ A.act.map₂ (f := f ×ₘ 𝟙 m) (g := g ×ₘ 𝟙 m) (η ×ₘ 𝟙 (𝟙 m))) ▷
          twistApp A β c b' m := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [comparisonCell, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← h', ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
  refine congrArg (fun t => twistApp A β c b m ◁ t ≫ _) ?_
  refine ((A.act.map₂_comp _ _).symm.trans (congrArg A.act.map₂ (Prod.ext ?_ ?_))).trans
    (A.act.map₂_comp _ _)
  · exact (Category.comp_id η).trans (Category.id_comp η).symm
  · change 𝟙 _ ≫ (A.actIdIso c m).inv = (A.actIdIso c m).inv ≫ A.act.map₂ (𝟙 (𝟙 c ×ₘ 𝟙 m))
    rw [A.act.map₂_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The comparison at an identity is that of an identity transformation. -/
theorem comparisonCell_id (b c : C) (m : M) :
    twistApp A β c b m ◁ (A.actIdIso b (A.actObj c m)).hom ≫
        (ρ_ (twistApp A β c b m)).hom ≫ (λ_ (twistApp A β c b m)).inv ≫
          (A.actIdIso c (A.actObj b m)).inv ▷ twistApp A β c b m =
      (comparisonCell A β (𝟙 b) c m).hom ≫
        (A.actHomIso (Iso.refl (𝟙 c)) (A.actIdIso b m)).hom ▷ twistApp A β c b m := by
  have hn := (trans A β).naturality_id ((c, b), m)
  refine core_idComparison (twistNat A β (𝟙 c) (𝟙 b) (𝟙 m))
    (A.actHomIso (Iso.refl (𝟙 c)) (A.actIdIso b m)).hom
    ((A.actHomIso (Iso.refl (𝟙 b)) (A.actIdIso c m)).hom ≫ (A.actIdIso b (A.actObj c m)).hom)
    (A.actHomIso (Iso.refl (𝟙 b)) (A.actIdIso c m).symm).hom
    (A.actIdIso b (A.actObj c m)).hom (A.actIdIso c (A.actObj b m)) ?_ ?_
  · change A.act.map₂ _ ≫ A.act.map₂ _ ≫ _ = _
    rw [← A.act.map₂_comp_assoc]
    have e : ((Iso.refl (𝟙 b)).prod (A.actIdIso c m).symm).hom ≫
        ((Iso.refl (𝟙 b)).prod (A.actIdIso c m)).hom = 𝟙 (𝟙 b ×ₘ 𝟙 (A.actObj c m)) := by
      refine Prod.ext ?_ ?_
      · exact Category.id_comp _
      · exact (A.actIdIso c m).inv_hom_id
    rw [e, A.act.map₂_id]
    exact Category.id_comp _
  · have e₁ : ((iterAct A).mapId ((c, b), m)).hom =
        (A.actHomIso (Iso.refl (𝟙 c)) (A.actIdIso b m)).hom ≫
          (A.actIdIso c (A.actObj b m)).hom := by
      change (((Pseudofunctor.id C).prod A.act).comp A.act).map₂ (𝟙 _) ≫ _ = _
      rw [PrelaxFunctor.map₂_id]
      exact Category.id_comp _
    have e₂ : ((swapFst.comp (iterAct A)).mapId ((c, b), m)).hom =
        (A.actHomIso (Iso.refl (𝟙 b)) (A.actIdIso c m)).hom ≫
          (A.actIdIso b (A.actObj c m)).hom := by
      change (iterAct A).map₂ (𝟙 _) ≫
        (((Pseudofunctor.id C).prod A.act).comp A.act).map₂ (𝟙 _) ≫ _ = _
      rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
      exact (Category.id_comp _).trans (Category.id_comp _)
    rw [← e₁, ← e₂]
    exact hn.symm

/-- The action at a composite is the composite of the actions. -/
def actTransComp {b b' b'' : C} (f : b ⟶ b') (g : b' ⟶ b'') (m : M) :
    A.actHom (f ≫ g) (𝟙 m) ≅ A.actHom f (𝟙 m) ≫ A.actHom g (𝟙 m) :=
  A.actHomIso (Iso.refl (f ≫ g)) (λ_ (𝟙 m)).symm ≪≫ (A.actComp f g (𝟙 m) (𝟙 m)).symm

/-- The comparison at a composite is that of a composite transformation. -/
theorem comparisonCell_comp {b b' b'' : C} (f : b ⟶ b') (g : b' ⟶ b'') (c : C) (m : M) :
    twistApp A β c b m ◁ (actTransComp A f g (A.actObj c m)).hom ≫
        (pasteNat (comparisonCell A β f c m) (comparisonCell A β g c m)).hom ≫
          (A.mergeRight c (A.actHom f (𝟙 m)) (A.actHom g (𝟙 m))).hom ▷ twistApp A β c b'' m =
      (comparisonCell A β (f ≫ g) c m).hom ≫
        (A.actHomIso (Iso.refl (𝟙 c)) (actTransComp A f g m)).hom ▷ twistApp A β c b'' m := by
  let i := A.actIdIso c m
  let P : A.actHom (𝟙 c) (A.actHom f (𝟙 m)) ≫ A.actHom (𝟙 c) (A.actHom g (𝟙 m)) ≅
      A.actHom (𝟙 c ≫ 𝟙 c) (A.actHom (f ≫ g) (𝟙 m ≫ 𝟙 m)) :=
    A.actComp (𝟙 c) (𝟙 c) (A.actHom f (𝟙 m)) (A.actHom g (𝟙 m)) ≪≫
      A.actHomIso (Iso.refl _) (A.actComp f g (𝟙 m) (𝟙 m))
  let Q : A.actHom f (A.actHom (𝟙 c) (𝟙 m)) ≫ A.actHom g (A.actHom (𝟙 c) (𝟙 m)) ≅
      A.actHom (f ≫ g) (A.actHom (𝟙 c ≫ 𝟙 c) (𝟙 m ≫ 𝟙 m)) :=
    A.actComp f g (A.actHom (𝟙 c) (𝟙 m)) (A.actHom (𝟙 c) (𝟙 m)) ≪≫
      A.actHomIso (Iso.refl _) (A.actComp (𝟙 c) (𝟙 c) (𝟙 m) (𝟙 m))
  let L : A.actHom (𝟙 c ≫ 𝟙 c) (A.actHom (f ≫ g) (𝟙 m ≫ 𝟙 m)) ≅
      A.actHom (𝟙 c) (A.actHom (f ≫ g) (𝟙 m)) :=
    A.actHomIso (λ_ (𝟙 c)) (A.actHomIso (Iso.refl _) (λ_ (𝟙 m)))
  let R : A.actHom (f ≫ g) (A.actHom (𝟙 c ≫ 𝟙 c) (𝟙 m ≫ 𝟙 m)) ≅
      A.actHom (f ≫ g) (A.actHom (𝟙 c) (𝟙 m)) :=
    A.actHomIso (Iso.refl _) (A.actHomIso (λ_ (𝟙 c)) (λ_ (𝟙 m)))
  have h₁ : LegsComm (sqVPaste (twistNat A β (𝟙 c) f (𝟙 m)) (twistNat A β (𝟙 c) g (𝟙 m)))
      (twistNat A β (𝟙 c ≫ 𝟙 c) (f ≫ g) (𝟙 m ≫ 𝟙 m)) P.hom Q.hom := by
    let u : ((c, b), m) ⟶ ((c, b'), m) := (𝟙 c ×ₘ f) ×ₘ 𝟙 m
    let v : ((c, b'), m) ⟶ ((c, b''), m) := (𝟙 c ×ₘ g) ×ₘ 𝟙 m
    have e₁ : ((iterAct A).mapComp u v).inv = P.hom := by
      change (_ ≫ _) ≫ (((Pseudofunctor.id C).prod A.act).comp A.act).map₂
        (𝟙 (((Bicategory.Prod.reassoc C C M).map (u ≫ v)))) = _
      rw [PrelaxFunctor.map₂_id]
      exact Category.comp_id _
    have e₂ : ((swapFst.comp (iterAct A)).mapComp u v).inv = Q.hom := by
      change ((_ ≫ _) ≫ (((Pseudofunctor.id C).prod A.act).comp A.act).map₂
        (𝟙 (((Bicategory.Prod.reassoc C C M).map (swapFst.map (u ≫ v)))))) ≫
        (iterAct A).map₂ (𝟙 (swapFst.map (u ≫ v))) = _
      rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
      exact (Category.comp_id _).trans (Category.comp_id _)
    have h := (trans A β).naturality_sqVPaste u v
    rw [e₁, e₂] at h
    exact h
  have h₂ : LegsComm (twistNat A β (𝟙 c ≫ 𝟙 c) (f ≫ g) (𝟙 m ≫ 𝟙 m))
      (twistNat A β (𝟙 c) (f ≫ g) (𝟙 m)) L.hom R.hom :=
    twistNat_legsComm A β (λ_ (𝟙 c)).hom (𝟙 (f ≫ g)) (λ_ (𝟙 m)).hom
  refine core_compComparison (twistNat A β (𝟙 c) f (𝟙 m)) (twistNat A β (𝟙 c) g (𝟙 m))
    (twistNat A β (𝟙 c) (f ≫ g) (𝟙 m)) (P.hom ≫ L.hom) (Q.hom ≫ R.hom) _
    (A.actHomIso (Iso.refl f) i.symm) (A.actHomIso (Iso.refl g) i.symm)
    (A.actHomIso (Iso.refl (f ≫ g)) i.symm).hom _
    (A.actHomIso (Iso.refl (𝟙 c)) (actTransComp A f g m)).hom ?_ ?_ (h₁.comp h₂)
  · simp only [P, L, actTransComp, ActionData.mergeRight, ActionData.actComp,
      ActionData.actHomIso, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
      Category.assoc, ← PrelaxFunctor.map₂_comp]
    congr 2
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ (λ_ (𝟙 c)).hom ≫ 𝟙 _ = (λ_ (𝟙 c)).hom
      simp
    · change (A.act.mapComp _ _).inv ≫ A.act.map₂ _ ≫ A.act.map₂ _ ≫ (A.act.mapComp _ _).hom =
        𝟙 _
      rw [← A.act.map₂_comp_assoc]
      have e : ((Iso.refl (f ≫ g)).prod (λ_ (𝟙 m))).hom ≫
          ((Iso.refl (f ≫ g)).prod (λ_ (𝟙 m)).symm).hom = 𝟙 ((f ≫ g) ×ₘ (𝟙 m ≫ 𝟙 m)) := by
        refine Prod.ext ?_ ?_
        · exact Category.id_comp _
        · exact (λ_ (𝟙 m)).hom_inv_id
      rw [e]
      erw [A.act.map₂_id, Category.id_comp]
      exact Iso.inv_hom_id _
  · simp only [Q, R, actTransComp, ActionData.actComp, ActionData.actHomIso, Iso.trans_hom,
      Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
    let ι : A.actHom (𝟙 c) (𝟙 m) ≅ 𝟙 (A.actObj c m) := A.actIdIso c m
    have hn := Reduction.mapComp_inv_natural A.act
      (f := f ×ₘ 𝟙 (A.actObj c m)) (f' := f ×ₘ A.actHom (𝟙 c) (𝟙 m))
      (g := g ×ₘ 𝟙 (A.actObj c m)) (g' := g ×ₘ A.actHom (𝟙 c) (𝟙 m))
      (𝟙 f ×ₘ ι.inv) (𝟙 g ×ₘ ι.inv)
    erw [reassoc_of% hn]
    erw [Iso.hom_inv_id_assoc]
    simp only [← PrelaxFunctor.map₂_comp]
    congr 1
    refine Prod.ext ?_ ?_
    · change 𝟙 (f ≫ g) ≫ (𝟙 f ▷ g ≫ f ◁ 𝟙 g) ≫ 𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g) = 𝟙 (f ≫ g)
      simp
    · change (λ_ (𝟙 (A.actObj c m))).inv ≫
          (ι.inv ▷ 𝟙 (A.actObj c m) ≫ A.actHom (𝟙 c) (𝟙 m) ◁ ι.inv) ≫
          (A.act.mapComp (𝟙 c ×ₘ 𝟙 m) (𝟙 c ×ₘ 𝟙 m)).inv ≫
            A.act.map₂ ((λ_ (𝟙 c)).hom ×ₘ (λ_ (𝟙 m)).hom) = ι.inv
      have h := mapId_inv_whisker_mapComp A.act (c, m)
      erw [h]
      exact Iso.inv_hom_id_assoc _ _

end Twist

end FarTopology.Fusion

end
