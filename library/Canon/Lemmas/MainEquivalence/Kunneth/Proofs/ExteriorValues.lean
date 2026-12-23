import Canon.Lemmas.InfinityCat.Operators.TensorComm
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ExteriorSheaves
import Canon.Lemmas.MainEquivalence.Kunneth.TwoVariables
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TwoVariables

/-!
# Tensor products of two functors to sheaves

Let two functors take values in sheaves on a prestack. If one variable is fixed, then the tensor
product of the values is the value of the other functor times the class of a sheaf.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_map₂_obj_iso`: the first variable is fixed.
* `SatakeTheory.CoarseFunctor.nonempty_map₂_flip_obj_iso`: the second variable is fixed.
* `SatakeTheory.CoarseFunctor.nonempty_snd_comp_iso`: functors that keep exterior products, at inverse
  images from the second factor.
* `SatakeTheory.CoarseFunctor.nonempty_fst_comp_iso`: the same for the first factor.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsSpectral LanglandsSpectral.RankOne SSet
  SatakeTheory.Tori MainEquivalence
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

section Tensor

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {Y : Prestack k} {T} (hT : (qcohMonoidal hm Y).IsTensorProduct T) {A C : SSet.{u + 1}}
  {hA : IsStableCategory A} {hC : IsStableCategory C} (p : A ⟶ QCoh Y) (q : C ⟶ QCoh Y)

include hT

/-- **Tensor products of two functors** with the second variable fixed. -/
theorem nonempty_map₂_flip_obj_iso (c : C _⦋0⦌) :
    Nonempty ((StableHomotopy.map₂ hA hC (isStableCategory_qcoh Y)
        (lift (fst _ _ ≫ p) (snd _ _ ≫ q) ≫ T)).flip.obj (hoObj c) ≅
      StableHomotopy.map hA (isStableCategory_qcoh Y) p ⋙
        tensorClass (sheafClass (q.app _ c))) := by
  have e : lift (𝟙 A) (SSet.const c) ≫ lift (fst _ _ ≫ p) (snd _ _ ≫ q) ≫ T =
      p ≫ lift (𝟙 _) (SSet.const (q.app _ c)) ≫ T := by
    rw [comp_lift_assoc, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.id_comp,
      Category.comp_id, SSet.const_comp, SSet.comp_const]
  obtain ⟨j⟩ := nonempty_twist_iso_tensorClass hm hT (q.app _ c)
  exact ⟨eqToIso ((StableHomotopy.map₂_flip_obj _ c).trans ((congrArg _ e).trans
    (StableHomotopy.map_comp (hD := isStableCategory_qcoh _) p _))) ≪≫ Functor.isoWhiskerLeft _ j⟩

/-- **Tensor products of two functors** with the first variable fixed. -/
theorem nonempty_map₂_obj_iso (a : A _⦋0⦌) :
    Nonempty ((StableHomotopy.map₂ hA hC (isStableCategory_qcoh Y)
        (lift (fst _ _ ≫ p) (snd _ _ ≫ q) ≫ T)).obj (hoObj a) ≅
      StableHomotopy.map hC (isStableCategory_qcoh Y) q ⋙
        tensorClass (sheafClass (p.app _ a))) := by
  have := quasicategory_qcoh Y
  have h := Operators.areNaturallyEquivalent_tensor_comm hT q (SSet.const (p.app _ a))
  have e₁ : lift (SSet.const a) (𝟙 C) ≫ lift (fst _ _ ≫ p) (snd _ _ ≫ q) ≫ T =
      lift (SSet.const (p.app _ a)) q ≫ T := by
    rw [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.id_comp, SSet.const_comp]
  have e₂ : lift q (SSet.const (p.app _ a)) ≫ T =
      q ≫ lift (𝟙 _) (SSet.const (p.app _ a)) ≫ T := by
    rw [comp_lift_assoc, Category.comp_id, SSet.comp_const]
  rw [e₂] at h
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := hC) (hD := isStableCategory_qcoh Y) h
  obtain ⟨j⟩ := nonempty_twist_iso_tensorClass hm hT (p.app _ a)
  exact ⟨eqToIso ((StableHomotopy.map₂_obj _ a).trans (congrArg _ e₁)) ≪≫ i.symm ≪≫
    eqToIso (StableHomotopy.map_comp (hD := isStableCategory_qcoh _) q _) ≪≫
      Functor.isoWhiskerLeft _ j⟩

end Tensor

section Exterior

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {Z T : Prestack k} {m} (hm' : (qcohMonoidal hm (prod Z T)).IsTensorProduct m)

include hm'

/-- **Exterior products with the structure sheaf of the first factor** are inverse images from the
second one. -/
theorem nonempty_exteriorSheaves_flip_obj_iso :
    Nonempty ((StableHomotopy.map₂ (isStableCategory_qcoh T) (isStableCategory_qcoh Z)
      (isStableCategory_qcoh _) (exteriorSheaves m)).flip.obj (unitObject Z) ≅
        hoPull (prod.snd Z T)) := by
  obtain ⟨i⟩ := nonempty_map₂_flip_obj_iso (hA := isStableCategory_qcoh T)
    (hC := isStableCategory_qcoh Z) hm' (underlyingPullback (prod.snd Z T))
    (underlyingPullback (prod.fst Z T)) (structureSheaf Z)
  obtain ⟨j⟩ := nonempty_tensorClass_one_iso (Y := prod Z T)
  rw [underlyingPullback_structureSheaf, sheafClass_structureSheaf] at i
  exact ⟨i ≪≫ Functor.isoWhiskerLeft _ j⟩

/-- **Exterior products with the structure sheaf of the second factor** are inverse images from the
first one. -/
theorem nonempty_exteriorSheaves_obj_iso :
    Nonempty ((StableHomotopy.map₂ (isStableCategory_qcoh T) (isStableCategory_qcoh Z)
      (isStableCategory_qcoh _) (exteriorSheaves m)).obj (unitObject T) ≅
        hoPull (prod.fst Z T)) := by
  obtain ⟨i⟩ := nonempty_map₂_obj_iso (hA := isStableCategory_qcoh T)
    (hC := isStableCategory_qcoh Z) hm' (underlyingPullback (prod.snd Z T))
    (underlyingPullback (prod.fst Z T)) (structureSheaf T)
  obtain ⟨j⟩ := nonempty_tensorClass_one_iso (Y := prod Z T)
  rw [underlyingPullback_structureSheaf, sheafClass_structureSheaf] at i
  exact ⟨i ≪≫ Functor.isoWhiskerLeft _ j⟩

end Exterior

section Functors

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {Z T Y : Prestack k} {m}
  (hm' : (qcohMonoidal hm (prod Z T)).IsTensorProduct m) {m'}
  (hm'' : (qcohMonoidal hm Y).IsTensorProduct m') {C D : SSet.{u + 1}} {hC : IsStableCategory C}
  {hD : IsStableCategory D} {F : (QCoh T : SSet.{u + 1}) ⊗ C ⟶ D} {j : D ⟶ QCoh Y} {t : Y ⟶ T}
  {v : C ⟶ QCoh Y} (hF : F ≫ j = lift (fst _ _ ≫ underlyingPullback t) (snd _ _ ≫ v) ≫ m')
  {M : StableHomotopy (isStableCategory_qcoh (prod Z T)) ⥤ StableHomotopy hD}
  {N : StableHomotopy (isStableCategory_qcoh Z) ⥤ StableHomotopy hC}
  (i : StableHomotopy.map₂ (isStableCategory_qcoh T) (isStableCategory_qcoh Z)
      (isStableCategory_qcoh _) (exteriorSheaves m) ⋙ (Functor.whiskeringRight _ _ _).obj M ≅
    StableHomotopy.map₂ (isStableCategory_qcoh T) hC hD F ⋙ (Functor.whiskeringLeft _ _ _).obj N)

include hm' hm'' hF i

/-- Functors that keep exterior products, at inverse images from the second factor. -/
theorem nonempty_snd_comp_iso : Nonempty (hoPull (prod.snd Z T) ⋙ M ⋙
    StableHomotopy.map hD (isStableCategory_qcoh Y) j ≅ hoPull t ⋙ tensorClass
      (sheafClass (v.app _ (N.obj (unitObject Z)).as.as))) := by
  obtain ⟨e⟩ := nonempty_exteriorSheaves_flip_obj_iso hm'
  obtain ⟨l⟩ := nonempty_map₂_flip_obj_iso (hA := isStableCategory_qcoh T) (hC := hC) hm''
    (underlyingPullback t) v (N.obj (unitObject Z)).as.as
  rw [← hF, StableHomotopy.map₂_comp (hD := hD)] at l
  exact ⟨Functor.isoWhiskerRight e.symm _ ≪≫ Functor.isoWhiskerRight
    (Functor.whiskeringFlipObj i (unitObject Z)) (StableHomotopy.map hD _ j) ≪≫ l⟩

/-- Functors that keep exterior products, at inverse images from the first factor. -/
theorem nonempty_fst_comp_iso : Nonempty (hoPull (prod.fst Z T) ⋙ M ⋙
    StableHomotopy.map hD (isStableCategory_qcoh Y) j ≅
      N ⋙ StableHomotopy.map hC (isStableCategory_qcoh Y) v) := by
  obtain ⟨e⟩ := nonempty_exteriorSheaves_obj_iso hm'
  obtain ⟨l⟩ := nonempty_map₂_obj_iso (hA := isStableCategory_qcoh T) (hC := hC) hm''
    (underlyingPullback t) v (structureSheaf T)
  obtain ⟨o⟩ := nonempty_tensorClass_one_iso (Y := Y)
  rw [← hF, StableHomotopy.map₂_comp (hD := hD), underlyingPullback_structureSheaf,
    sheafClass_structureSheaf] at l
  exact ⟨Functor.isoWhiskerRight e.symm _ ≪≫ Functor.isoWhiskerRight
    (Functor.whiskeringObj i (unitObject T)) (StableHomotopy.map hD _ j) ≪≫
      Functor.isoWhiskerLeft N (l ≪≫ Functor.isoWhiskerLeft _ o)⟩

end Functors

end SatakeTheory.CoarseFunctor

end
