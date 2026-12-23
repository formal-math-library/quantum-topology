import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.UnitLocus
import Canon.Lemmas.SatakeTheory.DisjointAction.LocusIso
import Canon.Lemmas.SatakeTheory.DisjointAction.RestrictedPoints

/-!
# Dg points over operations that satisfy a condition

A condition on points over operations and animated algebras gives one on their dg points.  The dg
points of the prestack of the restricted points over an operation are the restricted dg points.

## Main definitions

* `SatakeTheory.DisjointAction.restrictedPrestackInclusion`

## Main results

* `SatakeTheory.DisjointAction.exists_restrictedDGPointsIso`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral

noncomputable section

namespace SatakeTheory.DisjointAction

variable {k : Type u} [Field k] {O K : Type (u + 1)} [Category.{0} O]
  [Category.{0} K] {π : O ⥤ FinPtd.{u + 1}} {π' : K ⥤ FinPtd.{u + 1}}
  {F : Operation π' ⥤ Operation π} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k}

/-- The points over one operation under its dg points. -/
theorem operationInclusion_beforeChange (ρ : Operation π') :
    operationInclusion ρ ≫ beforeChange F ω a (toAnimated k) =
      operationDGPointsForget ω a (F.obj ρ) ≫ operationInclusion ρ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, beforeChange, pullback.lift_fst, operationInclusion,
      operationInclusion, pullback.lift_fst, pullback.lift_fst, operationDGPointsForget,
      pullback.lift_fst_assoc]
  · rw [Category.assoc, Category.assoc, beforeChange, pullback.lift_snd, operationInclusion,
      operationInclusion, pullback.lift_snd_assoc, pullback.lift_snd, operationDGPointsForget_snd]

variable {P : Set ((pullback (nerveMap F) ω : SSet.{u + 1}) _⦋0⦌)}
  {Q : Set ((pullback (nerveMap F) (pullback.fst a (toAnimated k) ≫ ω) : SSet.{u + 1}) _⦋0⦌)}
  (hQ : ∀ v, v ∈ Q ↔ (beforeChange F ω a (toAnimated k)).app _ v ∈ P)
  (hW : SSet.leftFibrations (lift ω a))
  (hR : SSet.leftFibrations (lift (restrictedPoints.toOperation F ω P)
    (restrictedPoints.toWhole F ω P ≫ a)))

/-- The restricted points over one operation, as a prestack over that of all its points. -/
def restrictedPrestackInclusion (ρ : Operation π') :
    operationPrestack (restrictedPoints.toOperation F ω P)
        (restrictedPoints.toWhole F ω P ≫ a) hR ρ ⟶
      operationPrestack ω a hW (F.obj ρ) :=
  ObjectProperty.homMk (Over.homMk (restrictedInclusion ρ)
    ((pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)))

/-- A map of prestacks of points over operations restricts when their points do. -/
theorem exists_restrictedPrestackHom {ρ σ : Operation π'}
    (h : operationPrestack ω a hW (F.obj ρ) ⟶ operationPrestack ω a hW (F.obj σ))
    (g : operationPoints (restrictedPoints.toOperation F ω P) ρ ⟶
      operationPoints (restrictedPoints.toOperation F ω P) σ)
    (w : restrictedInclusion ρ ≫ Prestack.Hom.points h = g ≫ restrictedInclusion σ) :
    ∃ φ : operationPrestack (restrictedPoints.toOperation F ω P)
          (restrictedPoints.toWhole F ω P ≫ a) hR ρ ⟶
        operationPrestack (restrictedPoints.toOperation F ω P)
          (restrictedPoints.toWhole F ω P ≫ a) hR σ,
      φ.hom.left = g ∧ restrictedPrestackInclusion hW hR ρ ≫ h =
        φ ≫ restrictedPrestackInclusion hW hR σ := by
  have e := fun τ => Over.w (restrictedPrestackInclusion hW hR τ).hom
  refine ⟨ObjectProperty.homMk (Over.homMk g ?_), rfl,
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext w)⟩
  refine (congrArg (g ≫ ·) (e σ).symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) w.symm).trans ((Category.assoc _ _ _).trans ?_)))
  exact (congrArg (restrictedInclusion ρ ≫ ·) (Over.w h.hom)).trans (e ρ)

include hQ in
/-- **Restricted dg points** over an operation are the dg points of the restricted prestack. -/
theorem exists_restrictedDGPointsIso (ρ : Operation π') :
    ∃ i : (Prestack.dgPoints (operationPrestack (restrictedPoints.toOperation F ω P)
        (restrictedPoints.toWhole F ω P ≫ a) hR ρ) : SSet.{u + 1}) ≅
      operationPoints (restrictedPoints.toOperation F (pullback.fst a (toAnimated k) ≫ ω) Q) ρ,
      i.hom ≫ operationPoints.base _ (restrictedPoints.toWhole F _ Q ≫ pullback.snd a _) ρ =
          Prestack.dgPoints.algebra _ ∧
        i.hom ≫ restrictedInclusion ρ = Prestack.dgPointsMap (restrictedPrestackInclusion hW hR ρ) ≫
          (operationDGPointsIso hW (F.obj ρ)).hom := by
  let D := beforeChange F ω a (toAnimated k)
  obtain rfl : Q = {v | D.app _ v ∈ P} := Set.ext hQ
  obtain ⟨f', hf', sq⟩ := exists_isPullback_fullSubcomplex_preimage D P
  let j := operationDGPointsIso hW (F.obj ρ)
  have sq₁ := (Prestack.isPullback_dgPointsMap (restrictedPrestackInclusion hW hR ρ)).paste_horiz
    (isPullback_restrictedInclusion (F := F) (ω := ω) (P := P) ρ)
  have sq₂ := (isPullback_restrictedInclusion (F := F)
    (ω := pullback.fst a (toAnimated k) ≫ ω) (P := {v | D.app _ v ∈ P}) ρ).paste_horiz sq.flip
  have hj : j.hom ≫ operationInclusion ρ ≫ D =
      ((Prestack.dgPoints _).ι ≫ fst _ _) ≫ operationInclusion ρ := by
    rw [operationInclusion_beforeChange, ← Category.assoc, operationDGPointsIso_hom_forget]
    rfl
  have sq₃ := sq₁.of_iso (Iso.refl _) (Iso.refl _) j (Iso.refl _)
    (fst' := ((Prestack.dgPoints _).ι ≫ fst _ _) ≫ pullback.snd _ _)
    (snd' := Prestack.dgPointsMap (restrictedPrestackInclusion hW hR ρ) ≫ j.hom)
    (f' := (InfinityCat.fullSubcomplex _ P).ι) (g' := operationInclusion ρ ≫ D)
    (by simp) (by simp) (by simp) (by simpa using hj.symm)
  have h := sq₃.isoIsPullback_hom_snd _ _ sq₂
  refine ⟨sq₃.isoIsPullback _ _ sq₂, ?_, h⟩
  refine (congrArg (_ ≫ ·) (restrictedInclusion_base ρ).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans ?_)))
  exact (congrArg (_ ≫ ·) (operationDGPointsIso_hom_base hW _)).trans
    (Prestack.dgPointsMap_algebra _)

end SatakeTheory.DisjointAction

end
