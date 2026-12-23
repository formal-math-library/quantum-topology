/-
The associativity cell of alpha induction on the regular module in closed form.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.Augmented
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaCore
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaHexagon
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.TensorTriples

/-!
# The closed form of the associativity cell

The associativity cells of alpha induction descend along braidings. The shuffle equation of the
braiding identifies them, followed by two inverse associators, with composites of the cells of
the action and the hexagonator.

* `FarTopology.Fusion.regularAct_ω_eq`: the closed form on the regular module.
* `FarTopology.Fusion.algActFunctor_ω_eq`: the closed form on augmented objects.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction
open ModuleTwoCategory (regular)

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B}

variable {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)

/-- **The associativity cell of alpha induction on the regular module**, followed by two inverse
associators, is a composite of cells of the action and the hexagonator. -/
theorem regularAct_ω_eq (hsh : H.ShuffleThreeOne MB.pentagonator) (x a c m : B) :
    ((regularAct x H).ω a c m).hom ▷ (actInvApp (regular MB) x a (MB.tensorObj c m) ≫
        actInvApp (regular MB) (MB.tensorObj x a) c m) =
      (omegaPost (regular MB) H x a c m).hom := by
  let A := (regular MB).actNat (idNat (𝟙 a)).symm ((actTransfer x H).χSq c m)
  have hA : A.inv ≫ (regular MB).actHom (𝟙 a) ((regular MB).actHom (𝟙 c) (β.bApp m x)) ◁
      (actBySplit (regular MB) β a x c m).hom =
        (appendLeg (((regular MB).actBy a).mapCounitIso (MB.assocCounitIso x c m))
          (mapIso3 ((regular MB).actBy a) (H.hexS c m x))).hom := by
    refine Eq.trans ?_
      (map_appendLeg ((regular MB).actBy a) (MB.assocCounitIso x c m) (H.hexS c m x))
    have e : A = ((regular MB).actBy a).mapSquare ((actTransfer x H).χSq c m) := by
      rw [ModuleTwoCategory.actBy_mapSquare]
      simp [A, idNat_id_eq_refl]
      rfl
    rw [e]
    simp only [Pseudofunctor.mapSquare, Iso.trans_inv, Iso.symm_inv]
    exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans rfl)
  refine core_closed ((actTransfer x H).isEquivalence_act (MB.tensorObj a c) m)
    ⟨_, ⟨(MB.assocCounitIso a c (MB.tensorObj m x)).symm⟩,
      ⟨(MB.assocUnitIso a c (MB.tensorObj m x)).symm⟩⟩
    (MB.assocUnitIso x (MB.tensorObj a c) m) (MB.assocCounitIso x (MB.tensorObj a c) m)
    (MB.assocAdjunction x (MB.tensorObj a c) m) rfl rfl
    (MB.assocUnitIso x a (MB.tensorObj c m)) (MB.assocCounitIso x a (MB.tensorObj c m))
    (MB.assocAdjunction x a (MB.tensorObj c m)) rfl rfl
    (((regular MB).actBy a).mapUnitIso (MB.assocUnitIso x c m))
    (((regular MB).actBy a).mapCounitIso (MB.assocCounitIso x c m))
    (((regular MB).actBy a).mapAdjunction (MB.assocAdjunction x c m)) rfl rfl
    (H.hexS (MB.tensorObj a c) m x) (H.hexS a (MB.tensorObj c m) x)
    (mapIso3 ((regular MB).actBy a) (H.hexS c m x))
    ((actTransfer x H).χSq (MB.tensorObj a c) m) (openApp (regular MB) β x (MB.tensorObj a c) m) ?_
    ((actTransfer x H).χSq a (MB.tensorObj c m)) (openApp (regular MB) β x a (MB.tensorObj c m)) ?_
    A (actBySplit (regular MB) β a x c m) hA
    (actConj (regular MB) a c x m) (actInvIdNat (regular MB) (β.bApp a x) c m)
    (actConj (regular MB) a x c m)
    (actInvMidNat (regular MB) a (β.bApp c x) m) (actHexS (regular MB) H a c x m)
    (actConj (regular MB) x a c m) (β.bNat (MB.assocInvApp a c m) (𝟙 x))
    (MB.pentagonator.conjApp a c m x) (β.bNat (MB.assocApp a c m) (𝟙 x))
    (((regular MB).actBy x).mapUnitIso (MB.assocUnitIso a c m))
    ((regular MB).freeω x a c m) (MB.assocCounitIso a c (MB.tensorObj m x))
    ((regular MB).assocIdNat a c (β.bApp m x))
    (MB.assocInvNat (𝟙 a) (𝟙 c) (β.bApp m x) ≪≫
      whiskerLeftIso _ (MB.tensorHomIso (MB.tensorIdIso a c) (Iso.refl _)))
    (actCancel (regular MB) a c (MB.tensorObj x m))
    ((regularAct x H).ω a c m) ((actTransfer x H).squareComm_ω a c m) ?_ ?_ ?_
  · exact (congrArg _ (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)
  · exact (congrArg _ (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)
  · refine core_pentagon ?_ (β.bNat (MB.assocApp a c m) (𝟙 x))
      (β.bNat (MB.assocInvApp a c m) (𝟙 x)) ?_ (actConj (regular MB) x a c m)
      (ηe := MB.tensor.mapUnitIso (Iso.prod (MB.assocUnitIso a c m) (ρ_ (𝟙 x)).symm :
        𝟙 ((MB.tensorObj (MB.tensorObj a c) m, x) : B × B) ≅
          (MB.assocApp a c m ×ₘ 𝟙 x : (MB.tensorObj (MB.tensorObj a c) m, x) ⟶
            (MB.tensorObj a (MB.tensorObj c m), x)) ≫ (MB.assocInvApp a c m ×ₘ 𝟙 x)))
    · exact core_conjugate ((regular MB).isEquivalence_assocApp (MB.tensorObj a c) m x)
        ((regular MB).isEquivalence_assocApp a c (MB.tensorObj m x))
        (adje := MB.tensorAdjunction (MB.assocAdjunction a c m) (Adjunction.id x))
        (adj₄ := MB.assocAdjunction (MB.tensorObj a c) m x)
        (adj₀ := MB.assocAdjunction a c (MB.tensorObj m x))
        (adjR₁ := MB.assocAdjunction a (MB.tensorObj c m) x)
        (η₀ := MB.assocUnitIso a c (MB.tensorObj m x))
        (adjR₀ := MB.tensorAdjunction (Adjunction.id a) (MB.assocAdjunction c m x))
        rfl rfl rfl rfl rfl
        (congrArg Iso.hom (actBy_mapUnitIso_eq (regular MB) a (MB.assocUnitIso c m x))).symm
        (MB.pentagonator.app a c m x) ((regular MB).freeωSquare x a c m)
        ((regular MB).freeωSquare_spec x a c m)
    · refine (congrArg (fun η => IsInverseSquare _ η _ _)
        (actBy_mapUnitIso_eq (regular MB) x (MB.assocUnitIso a c m))).mpr ?_
      have h := isInverseSquare_naturality β.hom (Iso.prod (MB.assocUnitIso a c m)
        (ρ_ (𝟙 x)).symm : 𝟙 ((MB.tensorObj (MB.tensorObj a c) m, x) : B × B) ≅
          (MB.assocApp a c m ×ₘ 𝟙 x : (MB.tensorObj (MB.tensorObj a c) m, x) ⟶
            (MB.tensorObj a (MB.tensorObj c m), x)) ≫ (MB.assocInvApp a c m ×ₘ 𝟙 x))
      rw [Pseudofunctor.mapUnitIso_comp] at h
      have e : (Bicategory.Prod.swap B B).toPseudofunctor.mapUnitIso
          (Iso.prod (MB.assocUnitIso a c m) (ρ_ (𝟙 x)).symm :
            𝟙 ((MB.tensorObj (MB.tensorObj a c) m, x) : B × B) ≅
            (MB.assocApp a c m ×ₘ 𝟙 x : (MB.tensorObj (MB.tensorObj a c) m, x) ⟶
              (MB.tensorObj a (MB.tensorObj c m), x)) ≫ (MB.assocInvApp a c m ×ₘ 𝟙 x)) =
          (Iso.prod (ρ_ (𝟙 x)).symm (MB.assocUnitIso a c m) :
            𝟙 ((x, MB.tensorObj (MB.tensorObj a c) m) : B × B) ≅
              (𝟙 x ×ₘ MB.assocApp a c m : (x, MB.tensorObj (MB.tensorObj a c) m) ⟶
                (x, MB.tensorObj a (MB.tensorObj c m))) ≫ (𝟙 x ×ₘ MB.assocInvApp a c m)) := by
        ext
        simp [Pseudofunctor.mapUnitIso]
        exact (Category.id_comp _).trans (Category.comp_id _)
      exact e ▸ h
  · exact core_counit (MB.assocCounitIso a c (MB.tensorObj m x))
      (MB.assocAdjunction a c (MB.tensorObj m x)) rfl rfl
      (MB.tensorHomIso (MB.tensorIdIso a c).symm (Iso.refl _))
      ((regular MB).assocNat (𝟙 a) (𝟙 c) (β.bApp m x)) (MB.assocInvNat (𝟙 a) (𝟙 c) (β.bApp m x))
      ((regular MB).isInverseSquare_assocNat (𝟙 a) (𝟙 c) (β.bApp m x))
  · have h := hsh a c m x
    simp only [Hexagonators.shuffleThreeOneA, Hexagonators.shuffleThreeOneB, tensorLeftIso3_eq,
      tensorRightIso3_eq, mapIso3_symm, Iso.symm_hom] at h
    exact h

variable {e : B} {d : e ⟶ e} {μ : d ≫ d ⟶ d} {η : 𝟙 e ⟶ d}

-- The composite is compared with the regular one cell by cell.
set_option maxHeartbeats 1600000 in
/-- **The associativity cell of alpha induction on augmented objects**, followed by two inverse
associators, in the cells of the action. -/
theorem algActFunctor_ω_eq (hsh : H.ShuffleThreeOne MB.pentagonator) (x a c : B)
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    ((algActFunctor H x).ω a c m).hom ▷
        (actInvApp (algModule MB μ η) x a ((algModule MB μ η).actObj c m) ≫
          actInvApp (algModule MB μ η) (MB.tensorObj x a) c m) =
      (omegaPost (algModule MB μ η) H x a c m).hom := by
  have h := regularAct_ω_eq H hsh x a c m.obj
  simp only [omegaPost, omegaJ, omegaSource, omegaPsi, bicategoricalIsoComp,
    BicategoricalCoherence.iso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    Iso.refl_inv, Iso.refl_hom, whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.id_comp, Category.comp_id, id_whiskerRight,
    Category.assoc] at h ⊢
  exact h

end FarTopology.Fusion
