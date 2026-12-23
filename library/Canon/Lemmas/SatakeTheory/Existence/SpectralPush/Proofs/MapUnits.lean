import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.BaseChange.StrictPullback
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.LabelledMaps
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.LinkedMaps
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.SpectralUnits

/-!
# Maps of spectral spaces with compact units

Let `P ⟶ Y` be an affine left fibration of prestacks, as the point over the classifying stack of an
affine group.  Over dg points of the tuples with one operation the map of the spaces of tuples with
a point of `P`, or of `Y`, for each class of linked labels has compact units; labels may meet on
some of the parameters only.

## Main results

* `SatakeTheory.IsLabelling.hasCompactUnits_spectralSpace_map`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial InfinityCat DerivedGeometry
  LanglandsStatement SSet

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] {K L L' : SSet.{u + 1}} {t : K ⟶ (operationTuples X).left} {J : Type}
  [Finite J] {l : ∀ x : K _⦋0⦌, J → TupleLabel X (tupleAt t x)}

/-- **Maps of spectral spaces have compact units** when they come from affine left fibrations. -/
theorem IsLabelling.hasCompactUnits_spectralSpace_map (hl : IsLabelling t l) {P Y : Prestack k}
    {φ : P ⟶ Y} (hφ : leftFibrations (Prestack.Hom.points φ))
    (haff : IsAffineMorphism (Prestack.Hom.points φ)) {v : K ⟶ DGAlgebra k} (hv : leftFibrations v)
    (h : v ≫ toAnimated k = t ≫ operationTuples.toAlgebras X) {a : L ⟶ (spectralSpace X Y).left}
    {f : L ⟶ K} (sq : IsPullback a f (spectralSpace X Y).hom t)
    {a' : L' ⟶ (spectralSpace X P).left} {m : L' ⟶ L}
    (sq' : IsPullback a' m (spectralSpace.map X φ) a) :
    HasCompactUnits (isModuleFamily_moduleFamilyProj k) (f ≫ v) m := by
  let Λ := meetingLocus t l
  have hh := Prestack.Hom.points_proj φ
  have key : ∀ w : K ⟶ animatedAlgebras k, v ≫ toAnimated k = w →
      ∀ (e : (linkedFamilies P.proj w Λ : SSet.{u + 1}) ⟶ (spectralSpace X P).left)
        (e' : (linkedFamilies Y.proj w Λ : SSet.{u + 1}) ⟶ (spectralSpace X Y).left),
        IsPullback e (linkedFamilies.proj P.proj w Λ) (spectralSpace X P).hom t →
        IsPullback e' (linkedFamilies.proj Y.proj w Λ) (spectralSpace X Y).hom t →
        e ≫ spectralSpace.map X φ = linkedFamilies.map hh w Λ ≫ e' →
          HasCompactUnits (isModuleFamily_moduleFamilyProj k) (f ≫ v) m := by
    rintro _ rfl e e' he he' hee
    obtain ⟨i, hi, hip, him⟩ := exists_isIso_linkedFamilies_baseChange
      (Prestack.isPullback_dgPoints P) v Λ
    obtain ⟨i', hi', hip', him'⟩ := exists_isIso_linkedFamilies_baseChange
      (Prestack.isPullback_dgPoints Y) v Λ
    let μ := linkedFamilies.map (Prestack.dgPointsMap_algebra φ) v Λ
    have hu : HasCompactUnits (isModuleFamily_moduleFamilyProj k)
        (linkedFamilies.proj (Prestack.dgPoints.algebra Y) v Λ ≫ v) μ :=
      hasCompactUnits_linkedFamilies_map (unitGenerates_moduleFamily k) (hasPushouts_dgAlgebra k)
        (Prestack.leftFibrations_dgPointsMap φ hφ)
        (Prestack.isAffineMorphism_dgPointsMap φ hφ (isEquivalence_toAnimated k) haff)
        (Prestack.leftFibrations_dgPointsAlgebra Y) _ hv (fun i j _ _ a => hl.mem_meetingLocus a)
        fun i j => (hl.isFunctionLocus_meetingLocus h i j).isLocallyCutOut hv
    have hi₁ : i ≫ linkedFamilies.map hh (v ≫ toAnimated k) Λ = μ ≫ i' := by
      refine linkedFamilies.hom_ext (hip.trans (congrArg (μ ≫ ·) hip').symm) fun j => ?_
      exact (congrArg (· ≫ Prestack.Hom.points φ) (him j)).trans
        ((congrArg (linkedFamilies.member _ v Λ j ≫ ·) (Prestack.isPullback_dgPointsMap φ).w).trans
          (congrArg (μ ≫ ·) (him' j)).symm)
    have sq₁ := IsPullback.of_bot he hee he'
    let u := (sq.isoIsPullback _ _ he').hom
    have hu₁ : u ≫ e' = a := sq.isoIsPullback_hom_fst _ _ he'
    have hu₂ : u ≫ linkedFamilies.proj Y.proj _ Λ = f := sq.isoIsPullback_hom_snd _ _ he'
    have hw : a' ≫ spectralSpace.map X φ = (m ≫ u) ≫ e' := by rw [sq'.w, Category.assoc, hu₁]
    have sq₂ : IsPullback (sq₁.lift a' (m ≫ u) hw) m _ u :=
      .of_right (by rw [sq₁.lift_fst, hu₁]; exact sq') (sq₁.lift_snd _ _ _) sq₁
    have sq₃ : IsPullback (inv i) (linkedFamilies.map hh (v ≫ toAnimated k) Λ) μ (inv i') :=
      .of_horiz_isIso ⟨by rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, hi₁]⟩
    have := hu.of_isPullback (sq₂.paste_horiz sq₃)
      (MorphismProperty.of_isIso SSet.leftHornInclusions.{u + 1}.rlp _)
    convert this using 1
    rw [← hip', Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, ← Category.assoc, hu₂]
  obtain ⟨e, e', he, he', hee⟩ := hl.exists_isPullback_map φ
  exact key _ h e e' he he' hee

end SatakeTheory

end
