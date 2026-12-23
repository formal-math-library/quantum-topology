/-
Floer data of the point in dimension zero.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.FloerData
import Canon.Lemmas.FurtherNotions.KahlerFloer.HamiltonianField
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Constant
import Canon.Lemmas.Symplectic.PointModel

/-!
# Floer data of the point

* `EmbeddedKahler.Models.unitPointData`: the point of `ℂ` with the gradings `0` and `1`.
* `EmbeddedKahler.Models.hasDegree_unitPointData`: its generator has degree one alone.

They serve the refutations of wrong definitions of Floer cohomology with signs, which cannot
import the tests.
-/

noncomputable section

namespace EmbeddedKahler.Models

open Set HeegaardFloer Manifold
open scoped ContDiff InnerProductSpace

/-- The point with the gradings `0` and `1`. -/
def unitPointData :
    FloerData (d := 0) ({0} : Set ℂ)
      (fun _ => AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) 1) {0} (fun _ => 0) {0} (fun _ => 1) where
  M := Point
  ι := pointEmb
  isKahlerEmbedding := isKahlerEmbedding_point
  range_eq := range_pointEmb
  isVolumeFormOn := isVolumeFormOn_const_one _ fun _ _ => rfl
  isGradedLagrangian_fst := isGradedLagrangian_singleton _ ⟨0, by simp⟩
  isGradedLagrangian_snd := isGradedLagrangian_singleton _ ⟨1, by simp⟩
  isCompact_fst := isCompact_singleton
  isCompact_snd := isCompact_singleton
  hamiltonian := fun _ _ => 0
  flow := fun _ y => y
  isHamiltonianFlow := SeidelSmith.isHamiltonianFlow_id (range_pointEmb ▸
    FurtherNotions.KahlerFloer.isSymplecticSubmanifold_range isKahlerEmbedding_point)
  grading := fun _ _ => 1
  continuousOn_grading := continuousOn_const
  grading_zero := fun _ _ => rfl
  hasSquaredPhase := fun y hy s _ => by
    obtain rfl : y = 0 := hy
    simp only [image_id']
    refine (hasSquaredPhase_point_iff _).2 ?_
    simp
  J := complexStructurePath Point
  isRegularPath := isRegularPath_point

/-- Its generator has the degree one and no other. -/
theorem hasDegree_unitPointData (x : unitPointData.Generator) (k : ℤ) :
    unitPointData.HasDegree x k ↔ k = 1 := by
  have hz : unitPointData.ι x = (0 : ℂ) := rfl
  simp only [FloerData.HasDegree, hz]
  simp only [unitPointData, image_id', tangent_singleton_zero, hasMaslovDegree_point_iff,
    mem_singleton_iff, exists_eq_left, sub_zero, true_and]
  exact_mod_cast Iff.rfl

/-- The generator of the point. -/
def unitGenerator : unitPointData.Generator := ⟨(0 : Point), rfl, 0, rfl, rfl⟩

/-- Its complex of chains in degree one is not zero. -/
theorem nontrivial_supported (R : Type) [CommRing R] [Nontrivial R] :
    Nontrivial ↥(Finsupp.supported R R {x | unitPointData.HasDegree x 1}) :=
  ⟨⟨⟨Finsupp.single unitGenerator 1,
    Finsupp.single_mem_supported _ _ ((hasDegree_unitPointData _ _).2 rfl)⟩, 0,
    fun h => by simpa using congrArg Subtype.val h⟩⟩

end EmbeddedKahler.Models

end
