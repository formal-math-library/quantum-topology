import Canon.Lemmas.InfinityCat.LeftTensoredHomotopy
import Canon.Lemmas.LanglandsTheory.Family.BoxData
import Canon.Lemmas.LanglandsTheory.Family.PartValueFamilies

/-!
# Pullbacks of sections along homotopic maps

A homotopy between two maps of spaces over the base gives a natural equivalence between the
pullbacks of sections along them.

## Main results

* `SatakeTheory.exists_pullbackHomotopy`
* `SatakeTheory.exists_pullbackIso`: the isomorphism of functors of homotopy categories.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- An arrow over an identity lies over an identification. -/
theorem exists_map_eq_eqToHom {C D : Type*} [Category* C] [Category* D] {P : C ⥤ D} {R : D}
    {a b : C} {g : a ⟶ b} (h : P.IsHomLift (𝟙 R) g) : ∃ e, P.map g = eqToHom e :=
  ⟨(IsHomLift.domain_eq P (𝟙 R) g).trans (IsHomLift.codomain_eq P (𝟙 R) g).symm, by
    rw [IsHomLift.fac' P (𝟙 R) g]
    simp⟩

variable {B E K K' : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {a' : K' ⟶ B}
  {f₀ f₁ : K ⟶ K'} (r : K ⊗ (Δ[1] : SSet.{w}) ⟶ K') (hr : r ≫ a' = fst _ _ ≫ a)
  (h₀ : ι₀ ≫ r = f₀) (h₁ : ι₁ ≫ r = f₁) (hf₀ : f₀ ≫ a' = a) (hf₁ : f₁ ≫ a' = a)

include hr h₀ h₁ in
/-- **Pullbacks along homotopic maps are naturally equivalent.** -/
theorem exists_pullbackHomotopy [Quasicategory B] (hp : InnerFibration p) :
    ∃ (α : sectionsOn p a' ⊗ (Δ[1] : SSet.{w}) ⟶ sectionsOn p a)
      (α₀ : ι₀ ≫ α = sectionsPullback p f₀ hf₀) (α₁ : ι₁ ≫ α = sectionsPullback p f₁ hf₁),
      α ≫ coCartesianSectionsProj p _ = fst _ _ ≫ coCartesianSectionsProj p _ ∧
        ∀ y, IsIso (HomotopyCategory.homMk (MapEdge.component α α₀ α₁ y).toTruncated) := by
  let s : K ⊗ (sectionsOn p a' ⊗ (Δ[1] : SSet.{w})) ⟶ K' ⊗ sectionsOn p a' :=
    lift (K ◁ snd _ _ ≫ r) (snd _ _ ≫ fst _ _)
  obtain ⟨α, hα, hαp⟩ := exists_hom_coCartesianFamilies (q := p) (g := a ▷ NFin.{w})
    (s ≫ familiesMap p (a' ▷ NFin.{w})) (fst _ Δ[1] ≫ coCartesianSectionsProj p _) (by
      rw [Category.assoc, familiesMap_comp]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp [s, hr]
      · simp [s]) fun e y => isCoCartesianEdge_familiesMap _ y.1
  rw [uncurry_eq_familiesMap] at hα
  have hend : ∀ (i : Fin 2) {f : K ⟶ K'} (hf : f ≫ a' = a),
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ r = f →
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ α = sectionsPullback p f hf := by
    intro i f hf hi
    refine sectionsOn_hom_ext ?_ ?_
    · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hα,
        whiskerLeft_sectionsPullback_familiesMap, ← Category.assoc]
      refine congrArg (· ≫ familiesMap p _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [Category.assoc, lift_fst, ← whiskerLeft_comp_assoc, lift_snd, whiskerRight_fst, ← hi,
          ← Category.assoc]
        exact congrArg (· ≫ r) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
      · rw [Category.assoc, lift_snd, whiskerRight_snd, whiskerLeft_snd_assoc, lift_fst,
          Category.comp_id]
    · rw [Category.assoc, hαp, lift_fst_assoc, Category.id_comp, sectionsPullback_proj]
  refine ⟨α, hend 0 hf₀ h₀, hend 1 hf₁ h₁, hαp, fun y => ?_⟩
  have he : edgeFamily (MapEdge.component α (hend 0 hf₀ h₀) (hend 1 hf₁ h₁) y).edge =
      r ≫ familyAt y := by
    refine (congrArg (K ◁ · ≫ familiesMap p _) (Equiv.symm_apply_apply _ _)).trans ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hα, familyAt, ← Category.assoc,
      ← Category.assoc]
    refine congrArg (· ≫ familiesMap p _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, lift_fst, ← whiskerLeft_comp_assoc, lift_snd,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc, lift_fst,
        Category.comp_id]
    · rw [Category.assoc, lift_snd, whiskerLeft_snd_assoc, lift_fst, SSet.comp_const,
        Category.assoc, lift_snd, SSet.comp_const]
  refine isIso_homMk_of_coCartesian hp _ (m := pointedSetAt p a' y) ?_ fun v => ?_
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hαp, lift_fst_assoc, SSet.const_comp]
    exact const_app_one (A := (Δ[1] : SSet.{w})) (pointedSetAt p a' y) (SSet.yonedaEquiv (𝟙 _))
  · rw [he]
    exact isCoCartesianEdge_familyAt y (r.app _ _)

variable {r h₀ h₁ hf₀ hf₁} in
/-- The isomorphism of the functors of homotopy categories of a natural equivalence of pullbacks. -/
theorem exists_pullbackIso [Quasicategory B] (hp : InnerFibration p)
    {α : sectionsOn p a' ⊗ (Δ[1] : SSet.{w}) ⟶ sectionsOn p a}
    (α₀ : ι₀ ≫ α = sectionsPullback p f₀ hf₀) (α₁ : ι₁ ≫ α = sectionsPullback p f₁ hf₁)
    (hα : α ≫ coCartesianSectionsProj p _ = fst _ _ ≫ coCartesianSectionsProj p _)
    (hi : ∀ y, IsIso (HomotopyCategory.homMk (MapEdge.component α α₀ α₁ y).toTruncated)) :
    ∃ τ : sectionsFunctor p f₀ hf₀ ≅ sectionsFunctor p f₁ hf₁,
      (∀ V, ∃ e, (sectionsIndex p a).map (τ.hom.app V) = eqToHom e) ∧
      ∀ y, τ.hom.app (HomotopyCategory.mk y) =
        HomotopyCategory.homMk (MapEdge.component α α₀ α₁ y).toTruncated := by
  have := hp
  have := quasicategory_tensor_NFin B
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have : Quasicategory E := quasicategory_of_innerFibration p
  have := quasicategory_coCartesianSections_of_innerFibration p (a ▷ NFin.{w})
  let t : sectionsFunctor p f₀ hf₀ ⟶ sectionsFunctor p f₁ hf₁ :=
    HomotopyAction.homotopyNatTrans α α₀ α₁
  have : IsIso t := (NatTrans.isIso_iff_isIso_app t).2 fun V => by
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective V
    exact hi y
  have ht : ∀ y : (sectionsOn p a') _⦋0⦌,
      ∃ e, (sectionsIndex p a).map (t.app (HomotopyCategory.mk y)) = eqToHom e := fun y => by
    refine exists_map_eq_eqToHom (isHomLift_id_of_proj_eq (MapEdge.component α α₀ α₁ y)
      (R := nerveEquiv (pointedSetAt p a' y)) ?_)
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hα, lift_fst_assoc, SSet.const_comp]
    exact congrArg (fun v => SSet.yonedaEquiv (SSet.const v))
      (nerveEquiv.symm_apply_apply (pointedSetAt p a' y)).symm
  refine ⟨asIso t, fun V => ?_, fun y => rfl⟩
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective V
  exact ht y

end SatakeTheory

end
