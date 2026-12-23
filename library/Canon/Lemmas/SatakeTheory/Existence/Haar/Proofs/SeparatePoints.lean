import Canon.Lemmas.SatakeTheory.Existence.Haar.OperationLabels
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.SplitSheaves
import Canon.Lemmas.SatakeTheory.Existence.Haar.SectionPower
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.OperationPrestacks

/-!
# Points of the spectral space over separate labels

Over an operation whose output has separate labels a point of the spectral space is a tuple with a
point of `W` for each label.  So a sheaf that splits products with `W` gives one that splits the map
to the tuples.

## Main definitions and results

* `SatakeTheory.spectralValue`: the values of a point.
* `SatakeTheory.existsUnique_hom_of_values`: the points are products.
* `SatakeTheory.splitsAlong_spectralTuple`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial MonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement ClassicalLanglands
  CartesianMonoidalCategory LanglandsSpectral
open Limits (pullback pullback.fst pullback.snd pullback.lift pullback.condition)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  {ρ : FactorisationOperation.{u + 1}}

variable {X W} in
/-- The points of the spectral space over an operation lie over it. -/
theorem snd_toOperation :
    (pullback.snd _ _ : operationPoints (spectralSpace.toOperation X W) ρ ⟶ _) ≫
      spectralSpace.toOperation X W = SSet.const (nerveEquiv.symm ρ) :=
  pullback.condition.symm.trans (SSet.comp_const _ _)

/-- The value of a point at a label. -/
def spectralValue (j : labelPresheaf.{u}.obj (op ρ)) : spectralPrestack X W ρ ⟶ W :=
  ObjectProperty.homMk (Over.homMk (labelValue (pullback.snd _ _) (constLabel _ j)
    (snd_toOperation.trans (constLabel_proj _ j).symm)) (labelValue_proj _ _ _))

variable {X W}

/-- The operation of a family of points over one operation. -/
theorem comp_snd_toOperation {K : SSet.{u + 1}}
    (F : K ⟶ operationPoints (spectralSpace.toOperation X W) ρ)
    (j : labelPresheaf.{u}.obj (op ρ)) : (F ≫ pullback.snd _ _) ≫ spectralSpace.toOperation X W =
      constLabel K j ≫ nerveMap (PresheafElements.proj _) :=
  (Category.assoc _ _ _).trans ((congrArg (F ≫ ·) snd_toOperation).trans
    ((SSet.comp_const _ _).trans (constLabel_proj _ j).symm))

/-- The value of a family of points over one operation. -/
theorem comp_spectralValue {K : SSet.{u + 1}}
    (F : K ⟶ operationPoints (spectralSpace.toOperation X W) ρ)
    (j : labelPresheaf.{u}.obj (op ρ)) : F ≫ Prestack.Hom.points (spectralValue X W j) =
      labelValue (F ≫ pullback.snd _ _) (constLabel K j) (comp_snd_toOperation F j) :=
  comp_labelValue _ _ (snd_toOperation.trans (constLabel_proj _ j).symm) F rfl
    (SSet.comp_const _ _) _

/-- **Points over separate labels** are tuples with a value for each label. -/
theorem existsUnique_hom_of_values (hρ : (FactorisationOperation.colour ρ).cluster = ⊥)
    {Z : Prestack k} (h : Z ⟶ tuplePrestack X ρ) (g : labelPresheaf.{u}.obj (op ρ) → (Z ⟶ W)) :
    ∃! f : Z ⟶ spectralPrestack X W ρ,
      f ≫ spectralTuple X W ρ = h ∧ ∀ j, f ≫ spectralValue X W j = g j := by
  let t : operationPoints ((operationTuples X).hom ≫ fst _ _) ρ ⟶ (operationTuples X).left :=
    pullback.snd _ _
  have ht : t ≫ (operationTuples X).hom ≫ fst _ _ = SSet.const (nerveEquiv.symm ρ) :=
    pullback.condition.symm.trans (SSet.comp_const _ _)
  let s := fun j => classAt t (constLabel _ j) (constLabel_condition ht j)
  let r : Z.points ⟶ operationPoints ((operationTuples X).hom ≫ fst _ _) ρ := Prestack.Hom.points h
  have sq := isPullback_operationPointsMap (g := (spectralSpace X W).hom)
    (ω := (operationTuples X).hom ≫ fst _ _) (ω' := spectralSpace.toOperation X W) rfl ρ
  obtain ⟨f₀, ⟨hf₀, hg₀⟩, hu⟩ := variablePower.existsUnique_of_sections
    (isDiscreteRightFibration_classesOver X) (s := s) (t := t) (fun j => classAt_hom _ _ _)
    (fun x z hz => existsUnique_classAt ht hρ x z hz) (a := operationTuples.toAlgebras X)
    (q := W.proj) r (fun j => Prestack.Hom.points (g j)) (fun j =>
      (Prestack.Hom.points_proj (g j)).trans (Prestack.Hom.points_proj h).symm)
  let q : operationPoints (spectralSpace.toOperation X W) ρ ⟶ (spectralSpace X W).left :=
    pullback.snd _ _
  have key : ∀ (F : Z.points ⟶ operationPoints (spectralSpace.toOperation X W) ρ)
      (hF : (F ≫ q) ≫ (spectralSpace X W).hom = r ≫ t) j,
      F ≫ Prestack.Hom.points (spectralValue X W j) = pullback.lift (F ≫ q) (r ≫ s j)
        (hF.trans ((congrArg (r ≫ ·) (classAt_hom _ _ _)).symm.trans
          (Category.assoc _ _ _).symm)) ≫ spectralSpace.value X W := fun F hF j => by
    have hr : (r ≫ t) ≫ (operationTuples X).hom ≫ fst _ _ = SSet.const (nerveEquiv.symm ρ) :=
      (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) ht).trans (SSet.comp_const _ _))
    have e : r ≫ s j = classAt (r ≫ t) (constLabel _ j) (constLabel_condition hr j) :=
      comp_classAt _ _ _ r rfl (SSet.comp_const _ _) _
    refine (comp_spectralValue F j).trans
      ((labelValue_eq _ _ _ hF (constLabel_condition hr j)).trans
        (congrArg (· ≫ spectralSpace.value X W) (pullback.hom_ext ?_ ?_)))
    · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
    · exact (pullback.lift_snd _ _ _).trans (e.symm.trans (pullback.lift_snd _ _ _).symm)
  have ext : ∀ {Y : Prestack k} {f f' : Z ⟶ Y}, Prestack.Hom.points f = Prestack.Hom.points f' →
      f = f' := fun h => ObjectProperty.hom_ext _ (Over.OverMorphism.ext h)
  let F := sq.lift f₀ r hf₀
  have hFq : F ≫ q = f₀ := sq.lift_fst f₀ r hf₀
  have hFr : F ≫ operationPointsMap rfl ρ = r := sq.lift_snd f₀ r hf₀
  refine ⟨ObjectProperty.homMk (Over.homMk F ?_), ⟨ext hFr, fun j => ext ?_⟩,
    fun f ⟨hf, hg⟩ => ext ?_⟩
  · refine (congrArg (F ≫ ·) (operationPointsMap_base (β := operationTuples.toAlgebras X)
      (β' := spectralSpace.toAlgebras X W) rfl rfl ρ).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hFr).trans
      (Prestack.Hom.points_proj h))
  · refine (key F ((congrArg (· ≫ _) hFq).trans hf₀) j).trans (Eq.trans ?_ (hg₀ j))
    refine congrArg (· ≫ spectralSpace.value X W) (pullback.hom_ext ?_ ?_)
    · exact (pullback.lift_fst _ _ _).trans (hFq.trans (pullback.lift_fst _ _ _).symm)
    · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  · have hr : Prestack.Hom.points f ≫ operationPointsMap rfl ρ = r :=
      congrArg Prestack.Hom.points hf
    have hF : (Prestack.Hom.points f ≫ q) ≫ (spectralSpace X W).hom = r ≫ t :=
      (Category.assoc _ _ _).trans ((congrArg (Prestack.Hom.points f ≫ ·) sq.w).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ t) hr)))
    exact sq.hom_ext ((hu _ ⟨hF, fun j => (key _ hF j).symm.trans
      (congrArg Prestack.Hom.points (hg j))⟩).trans hFq.symm) (hr.trans hFr.symm)

/-- **A sheaf that splits products** with `W` splits the points over separate labels. -/
theorem splitsAlong_spectralTuple [CharZero k] {R : SheafClasses W} (hR : SplitsProducts W R)
    (hρ : (FactorisationOperation.colour ρ).cluster = ⊥) {J : Type*} [Fintype J]
    (e : J ≃ labelPresheaf.{u}.obj (op ρ)) :
    SplitsAlong (spectralTuple X W ρ) (∏ j, pullbackClass (spectralValue X W (e j)) R) := by
  have := Tori.hasFiniteProducts_prestack k
  let v : spectralPrestack X W ρ ⟶ ∏ᶜ fun _ : J => W :=
    Limits.Pi.lift fun j => spectralValue X W (e j)
  have hv : ∀ j, v ≫ Limits.Pi.π _ j = spectralValue X W (e j) := Limits.Pi.lift_π _
  have : IsIso (Prestack.prod.lift v (spectralTuple X W ρ)) := by
    obtain ⟨f, ⟨hf, hf'⟩, -⟩ := existsUnique_hom_of_values hρ
      (Prestack.prod.snd (∏ᶜ fun _ : J => W) (tuplePrestack X ρ))
      fun j => Prestack.prod.fst _ _ ≫ Limits.Pi.π _ (e.symm j)
    have hf'' : f ≫ v = Prestack.prod.fst _ _ := Limits.Pi.hom_ext _ _ fun j => by
      rw [Category.assoc, hv, hf', e.symm_apply_apply]
    refine ⟨f, (existsUnique_hom_of_values hρ (spectralTuple X W ρ) (spectralValue X W)).unique
      ⟨?_, fun j => ?_⟩ ⟨Category.id_comp _, fun j => Category.id_comp _⟩, prod.hom_ext ?_ ?_⟩
    · rw [Category.assoc, hf, prod.lift_snd]
    · rw [Category.assoc, hf', ← Category.assoc, prod.lift_fst, hv, e.apply_symm_apply]
    · rw [Category.assoc, prod.lift_fst, hf'', Category.id_comp]
    · rw [Category.assoc, prod.lift_snd, hf, Category.id_comp]
  have h := hR.pi J (Limits.productIsProduct fun _ : J => W) v (spectralTuple X W ρ)
    (isPointwiseEquivalence_of_isIso _)
  simp_rw [map_prod, pullbackClass_pullbackClass] at h
  exact (congrArg (SplitsAlong _) (Finset.prod_congr rfl fun j _ =>
    congrArg (fun f => pullbackClass f R) (hv j))).mp h

end SatakeTheory
