/-
The triangle maps of the finger moves at the complex structure.
-/
import Canon.Lemmas.FloerTheory.Naturality.InducedBijection
import Canon.Models.FurtherNotions.GenusOneTriangles.FingerDiscs
import Canon.Models.FurtherNotions.GenusOneTriangles.StepMaps

/-!
# Values of the triangle maps of the finger moves

At the complex structure the Floer groups of the standard diagram of genus one, and of the diagrams
with a finger of one circle, are their chain groups, with one generator at each level.  Each of the
two finger moves has exactly one triangle map between them, and that map is bijective.

## Main results

* `FurtherNotions.GenusOneTriangles.exists_bijective_isMap_upperStep_iff`,
  `FurtherNotions.GenusOneTriangles.exists_bijective_isMap_lowerStep_iff`.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis FloerAnalysis.FingerSteps
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.CliffordMoves
open StabilisationExample (baseSphere)

noncomputable section

namespace FurtherNotions.GenusOneTriangles

/-- Between complexes with one generator and without differential exactly one map of the homology is
induced by carrying the generator along, and it is bijective. -/
theorem exists_bijective_forall_inducesOnHomology_iff {G G' : Type*} {L : Set ℤ}
    {c : G → G → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2} (h : levelDifferential c L = 0)
    (h' : levelDifferential c' L = 0) {x : G} {y : G'} (hx : ∀ x', x' = x) (hy : ∀ y', y' = y) :
    ∃ m : levelHomology c L →ₗ[(ZMod 2)[X]] levelHomology c' L, Function.Bijective m ∧ ∀ m',
      InducesOnHomology (Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun p : G × L => (y, p.2)) m' ↔
        m' = m := by
  have hbij : Function.Bijective fun p : G × L => (y, p.2) :=
    ⟨fun p q h => Prod.ext ((hx _).trans (hx _).symm) (Prod.ext_iff.1 h).2,
      fun p => ⟨(x, p.2), Prod.ext (hy _).symm rfl⟩⟩
  obtain ⟨m, hm⟩ := exists_inducesOnHomology (cG := c) (cG' := c')
    (f := Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun p : G × L => (y, p.2))
    (by rw [h, h', LinearMap.comp_zero, LinearMap.zero_comp])
    (Finsupp.lhom_ext fun p r => by
      simp only [lowerLevel, LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      split_ifs <;> simp)
  refine ⟨m, FloerTheory.InducesOnHomology.bijective_of_bijective hm ?_, fun m' =>
    ⟨fun hm' => hm'.unique hm, fun hm' => hm' ▸ hm⟩⟩
  exact ⟨Finsupp.mapDomain_injective hbij.1, Finsupp.mapDomain_surjective hbij.2⟩

/-- Where all discs are constant the differential vanishes. -/
theorem levelDifferential_eq_zero_of_const {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} (hc : HasConstantDiscs D)
    (A : Set D.Generator) (L : Set ℤ) :
    levelDifferential (fun x y : A => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint (complexStructurePath D.SymProduct) x.1.1 y.1.1) L = 0 := by
  rw [show (fun x y : A => levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
    D.basepoint (complexStructurePath D.SymProduct) x.1.1 y.1.1) = fun _ _ _ => 0 from
      funext fun x => funext fun y => funext fun k => levelCount_eq_zero_of_const hc x.1 y.1 k]
  exact Finsupp.lhom_ext fun q r => by simp [levelDifferential]

/-- The complex structure is near symmetry for the data of the finger of the longitude. -/
theorem isNearlySymmetricPathFor_upper : IsNearlySymmetricPathFor SymmetricProductSpace.mk
    upperData.nearDiagonal upperData.metric (complexStructurePath upperBase.SymProduct) :=
  upperData.exists_isNearlySymmetric.elim fun _ h =>
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I h.1.1.2.2.2.1 _

/-- The complex structure is near symmetry for the data of the finger of the meridian. -/
theorem isNearlySymmetricPathFor_lower : IsNearlySymmetricPathFor SymmetricProductSpace.mk
    lowerData.nearDiagonal lowerData.metric (complexStructurePath lowerBase.SymProduct) :=
  lowerData.exists_isNearlySymmetric.elim fun _ h =>
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I h.1.1.2.2.2.1 _

variable (f : Flavour) (s : baseSphere.SpinClass)

/-- **The finger of the longitude has exactly one triangle map**, and it is bijective. -/
theorem exists_bijective_isMap_upperStep_iff :
    ∃ m : upperBase.homology (complexStructurePath _) f (upperBase.spinGenerators s) →ₗ[(ZMod 2)[X]]
        upperImage.homology (complexStructurePath _) f (upperImage.spinGenerators s),
      Function.Bijective m ∧ ∀ m',
        (upperStep f s isNearlySymmetricPathFor_upper isNearlySymmetricPathFor_upper).IsMap m' ↔
          m' = m := by
  obtain ⟨m, hm, hm'⟩ := exists_bijective_forall_inducesOnHomology_iff
    (levelDifferential_eq_zero_of_const hasConstantDiscs_upperBase _ f.levels)
    (levelDifferential_eq_zero_of_const hasConstantDiscs_upperImage _ f.levels)
    (x := upperSource s) (y := upperTarget s) eq_upperSource eq_upperTarget
  exact ⟨m, hm, fun m' => (isMap_upperStep_iff _ _ m').trans (hm' m')⟩

/-- **The finger of the meridian has exactly one triangle map**, and it is bijective. -/
theorem exists_bijective_isMap_lowerStep_iff :
    ∃ m : lowerBase.homology (complexStructurePath _) f (lowerBase.spinGenerators s) →ₗ[(ZMod 2)[X]]
        lowerImage.homology (complexStructurePath _) f (lowerImage.spinGenerators s),
      Function.Bijective m ∧ ∀ m',
        (lowerStep f s isNearlySymmetricPathFor_lower isNearlySymmetricPathFor_lower).IsMap m' ↔
          m' = m := by
  obtain ⟨m, hm, hm'⟩ := exists_bijective_forall_inducesOnHomology_iff
    (levelDifferential_eq_zero_of_const hasConstantDiscs_lowerBase _ f.levels)
    (levelDifferential_eq_zero_of_const hasConstantDiscs_lowerImage _ f.levels)
    (x := lowerSource s) (y := lowerTarget s) eq_lowerSource eq_lowerTarget
  exact ⟨m, hm, fun m' => (isMap_lowerStep_iff _ _ m').trans (hm' m')⟩

end FurtherNotions.GenusOneTriangles

end
