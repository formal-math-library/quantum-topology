import Canon.Lemmas.CategoryTheory.FourierMukai.Convolution
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Acyclic
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.PerfectCech
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.PointBundle
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The Čech complex of a family of bundles at a rational point

For a family over `Spec R` induced from the Poincaré bundle, the reduction of the Čech complex at
a rational point is the Čech complex of the bundle of the image point. It is therefore exact in
the degrees in which that bundle has no cohomology.

## Main results

* `AlgebraicGeometry.isPullback_whiskerLeft_rationalPoint`: the fibre over a rational point.
* `AlgebraicGeometry.exists_isPullback_retractionPoint`: the fibre modulo the maximal ideal.
* `AlgebraicGeometry.exactAt_extendScalars_cechModuleComplex_point`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite Limits

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ModuleCat.extendScalars_additive_of_adj

variable {k : Type u} [Field k]

/-- The rational point of `Spec R` given by a retraction of the structure map. -/
def retractionPoint {R : CommRingCat.{u}} {φ : CommRingCat.of k ⟶ R} (ψ : R ⟶ CommRingCat.of k)
    (hψ : φ ≫ ψ = 𝟙 _) :
    𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Over.mk (Spec.map φ) :=
  Over.homMk (Spec.map ψ) (by simp [← Spec.map_comp, hψ])

variable (A : Over (Spec (CommRingCat.of k)))

/-- The fibre of `A × T ⟶ T` over a rational point of `T` is `A`. -/
lemma isPullback_whiskerLeft_rationalPoint {T : Over (Spec (CommRingCat.of k))} (y : 𝟙_ _ ⟶ T) :
    IsPullback ((ρ_ A).inv ≫ A ◁ y).left A.hom (snd A T).left y.left := by
  have h := ((FourierMukai.isPullback_snd_whiskerLeft A y).flip).map (Over.forget _)
  refine h.of_iso ((Over.forget _).mapIso (ρ_ A)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans
      ((congrArg Over.Hom.left (Iso.hom_inv_id_assoc (ρ_ A) (A ◁ y))).symm.trans
        (Over.comp_left _ _ _ _ _))
  · exact (Over.w (snd A (𝟙_ _))).trans (Over.w (ρ_ A).hom).symm
  · simp
  · simp

variable {A} [GrpObj A] [IsAbelianVariety A] {B : Over (Spec (CommRingCat.of k))}
  (P : RigidifiedLineBundle (MonObj.one : 𝟙_ _ ⟶ A) B) {R : CommRingCat.{u}}
  {φ : CommRingCat.of k ⟶ R} (b : Over.mk (Spec.map φ) ⟶ B) (ψ : R ⟶ CommRingCat.of k)
  (hψ : φ ≫ ψ = 𝟙 _)

/-- The bundle of the image of a rational point is the restriction of the induced family. -/
def pointBundleIso :
    (Scheme.Modules.pullback ((ρ_ A).inv ≫ A ◁ retractionPoint ψ hψ).left).obj
        (P.pullback b).bundle.1 ≅
      pointBundle P (retractionPoint ψ hψ ≫ b) :=
  (pullbackComp _ _).app _ ≪≫ (pullbackCongr (by
      simp only [← Over.comp_left, MonoidalCategory.whiskerLeft_comp, Category.assoc])).app _ ≪≫
    ((pullbackComp _ _).app _).symm

omit [GrpObj A] [IsAbelianVariety A] in
/-- The fibre of `A × Spec R ⟶ Spec R` modulo the maximal ideal of a rational point is `A`. -/
theorem exists_isPullback_retractionPoint :
    ∃ e : Spec (CommRingCat.of k) ≅ Spec (CommRingCat.of (R ⧸ RingHom.ker ψ.hom)),
      IsPullback ((ρ_ A).inv ≫ A ◁ retractionPoint ψ hψ).left (A.hom ≫ e.hom)
        (snd A (Over.mk (Spec.map φ))).left
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker ψ.hom)))) := by
  have hsurj : Function.Surjective ψ.hom := fun a ↦ ⟨φ a, congr($(hψ) a)⟩
  let ε : CommRingCat.of (R ⧸ RingHom.ker ψ.hom) ≅ CommRingCat.of k :=
    (RingHom.quotientKerEquivOfSurjective hsurj).toCommRingCatIso
  have hε : CommRingCat.ofHom (Ideal.Quotient.mk _) ≫ ε.hom = ψ :=
    CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  refine ⟨asIso (Spec.map ε.hom),
    (isPullback_whiskerLeft_rationalPoint A (retractionPoint ψ hψ)).of_iso (Iso.refl _)
    (Iso.refl _) (asIso (Spec.map ε.hom)) (Iso.refl _) (by simp) (by simp) (by simp) ?_⟩
  simp only [asIso_hom, Iso.refl_hom, Category.comp_id, ← Spec.map_comp, hε]
  rfl

include hψ in
/-- The reduction of the Čech complex of an induced family at a rational point is exact in each
degree in which the bundle of the image point has no cohomology. -/
theorem exactAt_extendScalars_cechModuleComplex_point {ι : Type} [LinearOrder ι] [Fintype ι]
    {U : ι → (A ⊗ Over.mk (Spec.map φ)).left.Opens} (hU : ⨆ i, U i = ⊤)
    (haff : ∀ i, IsAffineOpen (U i)) {n : ℕ}
    (h : ∀ α : openCohomology (⊤ : A.left.Opens) (pointBundle P (retractionPoint ψ hψ ≫ b)) n,
      α = 0) :
    (((ModuleCat.extendScalars.{u, u, u}
        (Ideal.Quotient.mk (RingHom.ker ψ.hom))).mapHomologicalComplex _).obj
      (cechModuleComplex (snd A (Over.mk (Spec.map φ))).left U
        (P.pullback b).bundle.1)).ExactAt n := by
  let T := Over.mk (Spec.map φ)
  let y := retractionPoint ψ hψ
  obtain ⟨e, hsq⟩ := exists_isPullback_retractionPoint (A := A) (φ := φ) ψ hψ
  let mk : R ⟶ CommRingCat.of (R ⧸ RingHom.ker ψ.hom) :=
    CommRingCat.ofHom (Ideal.Quotient.mk _)
  let g : A.left ⟶ (A ⊗ T).left := ((ρ_ A).inv ≫ A ◁ y).left
  have : IsProper A.hom := IsAbelianVariety.toIsProper
  have : IsProper (snd A T).left := inferInstanceAs (IsProper (pullback.snd A.hom T.hom))
  have := isSeparated_of_spec (snd A T).left
  have hP : (P.pullback b).bundle.1.IsInvertible := (P.pullback b).bundle.2
  have := hP.isQuasicoherent
  have : A.left.IsSeparated := isSeparated_of_spec A.hom
  have : (pointBundle P (y ≫ b)).IsQuasicoherent :=
    (isInvertible_pointBundle (P := P) (y ≫ b)).isQuasicoherent
  have hU' : ⨆ i, g ⁻¹ᵁ U i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top]
  have : IsAffineHom g :=
    MorphismProperty.of_isPullback hsq.flip (isAffineHom_of_isAffine (Spec.map mk))
  exact (exactAt_cechModuleComplex_of_forall_openCohomology_eq_zero (A.hom ≫ e.hom) _ hU'
    (fun i ↦ (haff i).preimage g) h).of_iso
      ((extendScalarsCechIso (snd A T).left hsq _ haff ≪≫
        cechModuleComplexMapIso _ _ (pointBundleIso P b ψ hψ)).symm)

end SatakeTheory.RankOne.AlgebraicGeometry
