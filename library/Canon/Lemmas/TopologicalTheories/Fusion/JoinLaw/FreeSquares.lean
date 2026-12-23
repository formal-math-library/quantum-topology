/-
The squares of a free module 2-functor are those of inverse associativities.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.JoinAssociahedron
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.PassBase
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.PairOver

/-!
# The squares of a free module 2-functor

Along the free module 2-functor at `m` the lift cell is the join of inverse associativities, so
passing through it is the commutation read bracketed to the right.

* `FarTopology.Fusion.liftCell_free`: the lift cell.
* `FarTopology.Fusion.overCell_twistFirst_free`: passing an object.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Plain

variable {D : Type*} [Bicategory D] {o O R U : D}

/-- A mate written out. -/
theorem core_mateFree {p₀ : o ⟶ O} {p₄ : O ⟶ U} {A₀ : O ⟶ o} {r : o ⟶ R} {e : R ⟶ U} {e' : U ⟶ R}
    (η : 𝟙 U ≅ e' ≫ e) (ε : p₀ ≫ A₀ ≅ 𝟙 o) (ω : p₄ ≫ e' ≅ A₀ ≫ r) :
    (mateSquare η ε ω.symm).hom =
      𝟙 (p₀ ≫ p₄) ⊗≫ (p₀ ≫ p₄) ◁ η.hom ⊗≫ p₀ ◁ ω.hom ▷ e ⊗≫ ε.hom ▷ (r ≫ e) ⊗≫
        𝟙 (r ≫ e) := by
  simp only [mateSquare, Iso.trans_hom, Iso.symm_hom, Iso.symm_symm_eq, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)

/-- **The lift cell of a free module 2-functor** is the join. -/
theorem liftCell_free (a b d : C) (m : M) :
    liftCell (A.freeFunctor m) a b d = overJoin A a b d m := by
  have h := core_conjugate (A.isEquivalence_assocApp (MC.tensorObj a b) d m)
    (A.isEquivalence_assocApp a b (A.actObj d m))
    (adje := A.act.mapAdjunction ((MC.assocAdjunction a b d).prod (Adjunction.id m)))
    (adj₄ := actAdjunction A (MC.tensorObj a b) d m)
    (adj₀ := actAdjunction A a b (A.actObj d m))
    (adjR₁ := actAdjunction A a (MC.tensorObj b d) m)
    (η₀ := A.assocUnit a b (A.actObj d m))
    (adjR₀ := A.act.mapAdjunction ((Adjunction.id a).prod (actAdjunction A b d m)))
    (ηe := A.act.mapUnitIso (Iso.prod (MC.assocUnitIso a b d) (ρ_ (𝟙 m)).symm :
      𝟙 ((MC.tensorObj (MC.tensorObj a b) d, m) : C × M) ≅
        (MC.assocApp a b d ×ₘ 𝟙 m : (MC.tensorObj (MC.tensorObj a b) d, m) ⟶
          (MC.tensorObj a (MC.tensorObj b d), m)) ≫ (MC.assocInvApp a b d ×ₘ 𝟙 m)))
    (ε₀ := actCounit A a b (A.actObj d m))
    rfl rfl rfl rfl rfl (congrArg Iso.hom (actBy_mapUnitIso_eq A a (A.assocUnit b d m))).symm
    (A.pentagonator a b d m) (A.freeωSquare m a b d) (A.freeωSquare_spec m a b d)
  have hη : (A.freePseudofunctor m).mapUnitIso (MC.assocUnitIso a b d) =
      A.act.mapUnitIso (Iso.prod (MC.assocUnitIso a b d) (ρ_ (𝟙 m)).symm :
      𝟙 ((MC.tensorObj (MC.tensorObj a b) d, m) : C × M) ≅
        (MC.assocApp a b d ×ₘ 𝟙 m : (MC.tensorObj (MC.tensorObj a b) d, m) ⟶
          (MC.tensorObj a (MC.tensorObj b d), m)) ≫ (MC.assocInvApp a b d ×ₘ 𝟙 m)) := by
    ext
    change ((A.freePseudofunctor m).mapId _).inv ≫ _ ≫ ((A.freePseudofunctor m).mapComp _ _).hom = _
    rw [show ((A.freePseudofunctor m).mapId _).inv = (A.act.mapId (_, m)).inv from
      congrArg Iso.inv (Iso.ext (A.freePseudofunctor_mapId m _)),
      ModuleTwoCategory.freePseudofunctor_mapComp]
    refine congrArg (fun t => _ ≫ t) ?_
    simp only [PrelaxFunctor.map₂Iso_hom, ModuleTwoCategory.freePseudofunctor_map₂]
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (fun t => t ≫ _) (A.act.map₂_comp _ _).symm)).trans ?_
    refine congrArg (fun t => A.act.map₂ t ≫ _) (Prod.ext ?_ ?_)
    · exact Category.comp_id _
    · exact (Category.id_comp _).trans (unitors_inv_equal (a := m))
  refine Iso.ext ((core_mateFree ((A.freePseudofunctor m).mapUnitIso (MC.assocUnitIso a b d))
    (actCounit A a b (A.actObj d m)) (freeJoin A a b d m)).trans (Eq.trans ?_ h))
  rw [hη]
  dsimp only [freeJoin, ModuleTwoCategory.freeω, Iso.symm_hom]
  bicategory

variable (β : Braiding MC.toTensorAssociator)

/-- An associativity at a joined point lies over the associator with identities removed. -/
theorem overCell_unjoin_free (a b d : C) (m : M) :
    (A.freePseudofunctor m).OverCell (overUnjoin A a b d m)
      ((A.freeFunctor m).ω a b d).symm (𝟙 _)
      (((λ_ (𝟙 (MC.tensorObj (MC.tensorObj a b) d))).hom ▷ MC.assocApp a b d) ≫
        (λ_ _).hom) := by
  let P := A.freePseudofunctor m
  have hX : Bicategory.IsEquivalence (MC.assocInvApp a b d) :=
    ⟨MC.assocApp a b d, ⟨(MC.assocCounitIso a b d).symm⟩, ⟨(MC.assocUnitIso a b d).symm⟩⟩
  have h₁ := overCell_assocUnit (A.freeFunctor m) a b d
  rw [liftCell_free] at h₁
  have h := (overCell_assocUnit_base A a b d m).comp h₁
  refine Pseudofunctor.OverCell.of_whiskerRight (F := P) (nx' := overJoin A a b d m) hX ?_
  refine LegsComm.of_eq h ?_ (congrArg P.map₂ ?_)
  · exact (A.assocUnit a b (A.actObj d m)).inv_hom_id.trans (id_whiskerRight _ _).symm
  · let J : 𝟙 (MC.tensorObj (MC.tensorObj a b) d) ≫ 𝟙 _ ⟶ 𝟙 _ := (λ_ _).hom
    change (((α_ _ _ _).hom ≫ (𝟙 (MC.tensorObj (MC.tensorObj a b) d) ≫ 𝟙 _) ◁
          (MC.assocUnitIso a b d).inv ≫ (ρ_ _).hom) ≫ (ρ_ _).hom) ≫
        (MC.assocUnitIso a b d).hom =
      (J ▷ MC.assocApp a b d ≫ (λ_ (MC.assocApp a b d)).hom) ▷ MC.assocInvApp a b d
    simp only [J]
    calc
      _ = 𝟙 _ ⊗≫ ((MC.assocUnitIso a b d).inv ≫ (MC.assocUnitIso a b d).hom) ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- **A commutation of the outer two of three** is passing through a free module 2-functor. -/
theorem overCell_twistFirst_free (p q r : C) (m : M) :
    (A.freePseudofunctor m).OverCell (overTwistFirst A β p q r m)
      (passSquare (A.freeFunctor m) β q p r) (𝟙 _)
      (𝟙 ((MC.assocInvApp p q r ≫ MC.tensorHom (β.bApp p q) (𝟙 r)) ≫ MC.assocApp q p r) ⊗≫
        𝟙 (MC.assocInvApp p q r ≫ MC.tensorHom (β.bApp p q) (𝟙 r) ≫ MC.assocApp q p r)) := by
  let P := A.freePseudofunctor m
  have h := (overCell_openTwist A β p q r m).comp
    (((overCell_unjoin_free A q p r m).whiskerLeft (F := P)
      (overActHom A (β.bApp p q) r m)).whiskerLeft (F := P) (overJoin A p q r m))
  have e : passSquare (A.freeFunctor m) β q p r = P.compOver (overJoin A p q r m)
      (P.compOver (overActHom A (β.bApp p q) r m) ((A.freeFunctor m).ω q p r).symm) := by
    unfold passSquare
    rw [liftCell_free, passNat_free]
    rfl
  rw [e]
  refine LegsComm.of_eq h ?_ (congrArg P.map₂ ?_)
  · exact (congrArg (fun t => _ ≫ _ ◁ t) (Bicategory.whiskerLeft_id _ _)).trans
      ((congrArg (fun t => _ ≫ t) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _))
  · bicategory

end FarTopology.Fusion

end
