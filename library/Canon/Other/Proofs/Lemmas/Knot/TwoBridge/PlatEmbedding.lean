import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatChart
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Skein.LocalizedSkeinModule

/-!
# The thickened twice-punctured disc in the exterior of a plat

For a knot that covers the plat of a plane diffeomorphism, the coordinates of the upper handlebody
give an orientation-preserving embedding of the thickened twice-punctured disc in the complement
of the knot in the three-sphere. Its range is the upper half space less the knot.

## Main definitions

* `Canon.PlatModel.platEmbedding`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function
open Canon.Skein (twicePuncturedDisc thickeningOrientation)
open Canon.Skein.TwicePuncturedDisc (discModel discToSpace discToSpace_mem discRegion spaceModel
  isOpen_discRegion contMDiff_discToSpace differential_discToSpace discOrientation_orient)

namespace Canon.PlatModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} {K : Knot}

lemma handlebodyMap_pos {x : (ℝ × ℝ) × ℝ} (hx : x ∈ discRegion) : 0 < handlebodyMap x 2 :=
  (image_handlebodyMap.le (mem_image_of_mem _ hx)).1

lemma handlebodyMap_notMem (hf : f '' endPoints = endPoints) {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ discRegion) : handlebodyMap x ∉ platSet f := fun h =>
  (image_handlebodyMap.le (mem_image_of_mem _ hx)).2
    ((mem_platSet_iff_of_nonneg hf (handlebodyMap_pos hx).le).1 h)

/-- The embedding of the thickened twice-punctured disc in the complement of a plat as the part
above the plane. -/
def platEmbedding (hf : f '' endPoints = endPoints) (hK : K.1.image = platSet f)
    (x : twicePuncturedDisc × openUnitInterval) : K.sphereComplement :=
  ⟨toSphereThree (handlebodyMap (discToSpace x)), fun ⟨_, hp, he⟩ =>
    handlebodyMap_notMem hf (discToSpace_mem x) (toSphereThree_injective he ▸ hK ▸ hp)⟩

variable (hf : f '' endPoints = endPoints) (hK : K.1.image = platSet f)

theorem contMDiff_platEmbedding : ContMDiff discModel (𝓡 3) ∞ (platEmbedding hf hK) :=
  fun x => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ x).1
    (contMDiff_toSphereThree.comp (contDiffOn_handlebodyMap.contMDiffOn.comp_contMDiff
      contMDiff_discToSpace discToSpace_mem) x)

theorem injective_platEmbedding : Injective (platEmbedding hf hK) := fun x y h => by
  have := injOn_handlebodyMap (discToSpace_mem x) (discToSpace_mem y)
    (toSphereThree_injective (congrArg Subtype.val h))
  exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) (Subtype.ext (congrArg Prod.snd this))

/-- The range is the part of the complement strictly above the plane. -/
theorem range_platEmbedding : range (platEmbedding hf hK) =
    {p : K.sphereComplement | ∃ q : E, toSphereThree q = p.1 ∧ 0 < q 2} := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl, handlebodyMap_pos (discToSpace_mem x)⟩
  · rintro ⟨q, hq, hpos⟩
    have hnot : q ∉ straighten '' cups := fun h => p.2 (hq ▸
      ⟨q, hK.symm ▸ (mem_platSet_iff_of_nonneg hf hpos.le).2 h, rfl⟩)
    obtain ⟨z, hz, rfl⟩ := image_handlebodyMap.ge ⟨hpos, hnot⟩
    exact ⟨(⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩), Subtype.ext hq⟩

theorem isOrientationPreserving_platEmbedding :
    IsOrientationPreserving (thickeningOrientation Skein.TwicePuncturedDisc.orientation)
      K.complementOrientation (platEmbedding hf hK) := by
  intro x
  have hd : MDifferentiableAt discModel spaceModel discToSpace x :=
    contMDiff_discToSpace.mdifferentiableAt (by simp)
  have hm : DifferentiableAt ℝ handlebodyMap (discToSpace x) :=
    (contDiffOn_handlebodyMap.contDiffAt
      (isOpen_discRegion.mem_nhds (discToSpace_mem x))).differentiableAt (by simp)
  have hG : PreservesOrientationAt (thickeningOrientation Skein.TwicePuncturedDisc.orientation)
      (standardOrientation 3) (handlebodyMap ∘ discToSpace) x := by
    unfold PreservesOrientationAt
    rw [discOrientation_orient, differential_comp hm.hasFDerivAt.hasMFDerivAt.mdifferentiableAt hd,
      differential_discToSpace, ContinuousLinearMap.comp_id]
    show PreservesOrientation (differential spaceModel (𝓡 3) handlebodyMap _).toLinearMap _
      (euclideanOrientation 3)
    rw [show differential spaceModel (𝓡 3) handlebodyMap (discToSpace x) =
      fderiv ℝ handlebodyMap (discToSpace x) from mfderiv_eq_fderiv]
    exact preservesOrientation_fderiv_handlebodyMap (discToSpace_mem x)
  have hval : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : K.sphereComplement → SphereThree)
      (platEmbedding hf hK x) := (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hcomp := (preservesOrientationAt_toSphereThree _).comp hG
    (contMDiff_toSphereThree.mdifferentiableAt (by simp))
    (hm.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp x hd)
  exact PreservesOrientationAt.of_comp_left (g := Subtype.val)
    (ManifoldOrientation.isOrientationPreserving_restrict _ _ _) hcomp hval
    ((contMDiff_platEmbedding hf hK).mdifferentiableAt (by simp))

end Canon.PlatModel

end
