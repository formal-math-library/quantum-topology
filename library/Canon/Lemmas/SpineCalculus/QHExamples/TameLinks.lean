/-
The union of the curves of a tame link of the sphere.
-/
import Canon.Lemmas.SpineCalculus.TameKnot
import Canon.Lemmas.SpineCalculus.TameLinkImage
import Canon.Lemmas.Knot.StandardTube
import Canon.Lemmas.Knot.TameLinkSmooth
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Knot.Tame
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Curves and subsets

A tame link of the sphere given by parametrised curves has a tame link as its union: after an
ambient isotopy it is a smooth link, whose tubes are pairwise disjoint solid tori.

## Main results

* `SpineCalculus.isTameLink_iUnion_range`: the union of the curves of a tame link of the sphere.
-/

noncomputable section

open Set Metric Topology QuantumHyperbolic

namespace SpineCalculus

/-- The centre of the closed disc. -/
private def centre : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩

/-- The union of the curves of a tame link of the sphere is a tame link. -/
theorem isTameLink_iUnion_range {l : ℕ} {γ : Fin l → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hγ : Knot.IsTameLink γ) :
    IsTameLink (⋃ i, range (γ i)) := by
  obtain ⟨J, g, σ, θ, -, -, hg⟩ := hγ.exists_link_orientedLinkAmbientIsotopic
  have hU : (⋃ i, range (γ i)) = g '' ⋃ i, range (J i) := by
    rw [image_iUnion]
    refine (Equiv.iSup_congr σ fun i => ?_).symm
    rw [← range_comp]
    exact ((θ i).surjective.range_comp (γ (σ i))).symm.trans
      (congrArg range (funext fun t => (hg i t).symm))
  rw [hU]
  obtain ⟨T⟩ := Knot.Tube.nonempty_sphere J
  refine isTameLink_image_homeomorph ⟨l, fun i => range (J i), fun i j hij => ?_, rfl, fun i =>
    ⟨fun p => T.solidTorusMap i (p.2, p.1), Knot.IsTube.of_isEmbedding
      ((T.isClosedEmbedding_solidTorusMap i).isEmbedding.comp
        (Homeomorph.prodComm Circle (closedBall (0 : ℂ) 1)).isEmbedding) ?_⟩⟩ g
  · exact disjoint_left.2 fun x hx hx' => by
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, ht⟩ := hx'
      exact hij (J.injective ht).1.symm
  · ext y
    constructor
    · rintro ⟨⟨v, w⟩, hw, rfl⟩
      refine ⟨Complex.arg (v : ℂ), ?_⟩
      have hw' : (w : ℂ) = 0 := hw
      rw [← T.core]
      simp [Knot.Tube.solidTorusMap, hw']
    · rintro ⟨t, rfl⟩
      refine ⟨(Circle.exp t, centre), rfl, ?_⟩
      rw [← T.core]
      exact T.solidTorusMap_exp i centre t

end SpineCalculus
