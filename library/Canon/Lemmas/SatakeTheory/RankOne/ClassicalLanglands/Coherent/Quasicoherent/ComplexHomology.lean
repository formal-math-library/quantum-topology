import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DirectImageFinite
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Quasicoherent.CoherentPresentation
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Quasicoherent.KFlatPullback

/-!
# The homology of a complex of quasi-coherent modules

The homology modules of a complex of modules with quasi-coherent terms are those of the complex of
quasi-coherent modules, and their sections over an affine open are the homology of the sections.

## Main results

* `AlgebraicGeometry.Scheme.Modules.homologyLiftIso`,
  `AlgebraicGeometry.Scheme.Modules.homologySectionsIso`.
* `AlgebraicGeometry.Scheme.Modules.exists_bounds_of_finset`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} (K : CochainComplex X.Modules ℤ)
  (hK : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.X n))

/-- The homology in all modules is the homology in quasi-coherent modules. -/
def homologyLiftIso (n : ℤ) : ((Scheme.liftQuasicoherent K hK).homology n).obj ≅ K.homology n :=
  (((Scheme.liftQuasicoherent K hK).sc n).mapHomologyIso (qcProp X).ι).symm

include hK in
/-- The homology of a complex with quasi-coherent terms is quasi-coherent. -/
theorem isQuasicoherent_homology (n : ℤ) : (K.homology n).IsQuasicoherent :=
  (qcProp X).prop_of_iso (homologyLiftIso K hK n) (ObjectProperty.FullSubcategory.property _)

/-- Over an affine open the sections of the homology are the homology of the sections. -/
def homologySectionsIso {W : X.Opens} (hW : IsAffineOpen W) (n : ℤ) :
    (sectionsComplex K W).homology n ≅ (openModuleSections W).obj (K.homology n) :=
  have := preservesHomology_qcModuleSections hW
  ((Scheme.liftQuasicoherent K hK).sc n).mapHomologyIso ((qcProp X).ι ⋙ openModuleSections W) ≪≫
    (openModuleSections W).mapIso (homologyLiftIso K hK n)

/-- On a locally Noetherian scheme finitely presented homology is coherent homology. -/
theorem coherent_homology_lift (n : ℤ)
    [SheafOfModules.IsFinitePresentation.{u} (R := X.ringCatSheaf) (K.homology n)] :
    coherent ((Scheme.liftQuasicoherent K hK).homology n).obj :=
  coherent.prop_of_iso (homologyLiftIso K hK n).symm
    ⟨isQuasicoherent_homology K hK n, hasFiniteSections_of_isFinitePresentation _⟩

/-- A complex of quasi-coherent modules whose homology in the modules vanishes outside finitely
many degrees is bounded in cohomology. -/
theorem exists_bounds_of_finset (s : Finset ℤ) (h : ∀ n ∉ s, IsZero (K.homology n)) :
    ∃ a b : ℤ, (Scheme.liftQuasicoherent K hK).IsGE a ∧
      (Scheme.liftQuasicoherent K hK).IsLE b := by
  obtain ⟨a, ha⟩ := s.bddBelow
  obtain ⟨b, hb⟩ := s.bddAbove
  have hz (n : ℤ) (hn : n ∉ s) : (Scheme.liftQuasicoherent K hK).ExactAt n := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
    exact InducedCategory.hom_ext (((h n hn).of_iso (homologyLiftIso K hK n)).eq_of_src _ _)
  exact ⟨a, b, (CochainComplex.isGE_iff _ _).2 fun n hn ↦ hz n fun hs ↦ (ha hs).not_gt hn,
    (CochainComplex.isLE_iff _ _).2 fun n hn ↦ hz n fun hs ↦ (hb hs).not_gt hn⟩

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
