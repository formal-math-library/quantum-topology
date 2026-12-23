import Canon.Other.Proofs.Lemmas.Floer.Heegaard.HFHat
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.SphereBigonComplex
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.SphereHemispheres
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface

/-!
# A two-pointed diagram on the sphere

Two great circles and two base points, as a pointed Heegaard diagram. Its homology has rank two.
-/

noncomputable section

open Metric Set Function Module
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.Examples

/-- The sphere with two great circles and two base points, as a pointed Heegaard diagram. -/
def bigonDiagram : PointedHeegaardDiagram where
  surface := S2
  orientation := roundSphere
  genus := 0
  numBasepoints := 2
  isSurfaceOfGenus := isSurfaceOfType_sphere
  numBasepoints_pos := two_pos
  curves := sphereBigon
  alpha_circle _ := ⟨_, isSmoothEmbedding_greatCircle equatorMap, range_greatCircle_equatorMap⟩
  beta_circle _ := ⟨_, isSmoothEmbedding_greatCircle meridianMap, range_greatCircle_meridianMap⟩
  alpha_disjoint i j h := absurd (Subsingleton.elim (α := Fin 1) i j) h
  beta_disjoint i j h := absurd (Subsingleton.elim (α := Fin 1) i j) h
  isTransverse := isTransverse_sphereBigon
  base_mem_complement i := openLune_subset_complement _ (base_mem_openLune i)
  existsUnique_base_alpha z hz := by
    rw [alphaUnion_sphereBigon] at hz ⊢
    exact existsUnique_base 2 (by simp [hemisphere, sphereBigon, lunePole, sign'])
      (by simp [hemisphere, sphereBigon, lunePole, sign']) hz
  existsUnique_base_beta z hz := by
    rw [betaUnion_sphereBigon] at hz ⊢
    exact existsUnique_base 0 (by simp [hemisphere, sphereBigon, lunePole, sign'])
      (by simp [hemisphere, sphereBigon, lunePole, sign']) hz

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- The two-pointed diagram is nice. -/
theorem isNice_bigonDiagram : bigonDiagram.IsNice := isNice_sphereBigon

/-- The two-pointed diagram is admissible. -/
theorem isAdmissible_bigonDiagram : bigonDiagram.IsAdmissible := isAdmissible_sphereBigon

/-- The homology of the two-pointed diagram has rank two. -/
theorem finrank_combinatorialHFHat_bigonDiagram : finrank (ZMod 2)
    (bigonDiagram.combinatorialHFHat isNice_bigonDiagram isAdmissible_bigonDiagram) = 2 := by
  rw [bigonDiagram.finrank_combinatorialHFHat_of_boundaryCoeff_eq_zero isNice_bigonDiagram
    isAdmissible_bigonDiagram boundaryCoeff_sphereBigon]
  exact (Nat.card_congr (Equiv.ofBijective poleGenerator
    ⟨poleGenerator_injective, poleGenerator_surjective⟩)).symm.trans (by simp)

end Canon.Floer.Heegaard.Examples

end
