/-
Infinitely many disjoint open discs of the plane: an open surface with infinitely many components.
-/
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens

/-!
# Infinitely many discs

`Surface.infiniteDiscs` is the union of the open unit discs of the plane about the points
`(3 n, 0)`, `n` an integer.  The discs are pairwise disjoint, each of them is a connected
component, homeomorphic to the plane, and there are infinitely many of them.

## Main statements

* `Surface.not_finite_connectedComponents_infiniteDiscs`: the space has infinitely many
  connected components;
* `Surface.nonempty_homeomorph_connectedComponent_infiniteDiscs`: each component is homeomorphic
  to the plane.
-/

open Set

namespace Surface

/-- The union of the open unit discs of the plane about the points `(3 n, 0)`, `n` an integer:
infinitely many disjoint discs. -/
def infiniteDiscs : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨⋃ n : ℤ, Metric.ball (!₂[3 * (n : ℝ), 0]) 1, isOpen_iUnion fun _ => Metric.isOpen_ball⟩

/-- A point of the disc about `(3 n, 0)` has first coordinate nearest to `3 n`: the number `n`
is read off the point. -/
theorem round_div_three_of_mem_ball {n : ℤ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.ball (!₂[3 * (n : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1) :
    round (z 0 / 3) = n := by
  have h0 := PiLp.norm_apply_le (z - !₂[3 * (n : ℝ), 0]) 0
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h1 : |z 0 - 3 * n| < 1 := by
    refine lt_of_le_of_lt ?_ hz
    simpa [Real.norm_eq_abs] using h0
  rw [abs_lt] at h1
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> linarith [h1.1, h1.2]

/-- The number of the disc that contains a point of `Surface.infiniteDiscs` is a locally
constant function of the point. -/
theorem isLocallyConstant_round_infiniteDiscs :
    IsLocallyConstant fun x : infiniteDiscs => round ((x : EuclideanSpace ℝ (Fin 2)) 0 / 3) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  obtain ⟨n, hn⟩ := mem_iUnion.1 x.2
  refine ⟨Subtype.val ⁻¹' Metric.ball (!₂[3 * (n : ℝ), 0]) 1,
    Metric.isOpen_ball.preimage continuous_subtype_val, hn, fun y hy => ?_⟩
  show round ((y : EuclideanSpace ℝ (Fin 2)) 0 / 3) =
    round ((x : EuclideanSpace ℝ (Fin 2)) 0 / 3)
  rw [round_div_three_of_mem_ball hy, round_div_three_of_mem_ball hn]

/-- The space `Surface.infiniteDiscs` has infinitely many connected components: the number of
the disc is constant on each of them and takes every integer value. -/
theorem not_finite_connectedComponents_infiniteDiscs :
    ¬ Finite (ConnectedComponents infiniteDiscs) := by
  intro hfin
  have hf := isLocallyConstant_round_infiniteDiscs
  have hsurj : Function.Surjective hf.continuous.connectedComponentsLift := by
    intro n
    refine ⟨((⟨!₂[3 * (n : ℝ), 0], mem_iUnion.2 ⟨n, Metric.mem_ball_self one_pos⟩⟩ :
      infiniteDiscs) : ConnectedComponents infiniteDiscs), ?_⟩
    rw [Continuous.connectedComponentsLift_apply_coe]
    exact round_div_three_of_mem_ball (Metric.mem_ball_self one_pos)
  have : Finite ℤ := Finite.of_surjective _ hsurj
  exact not_finite ℤ

/-- The points of `Surface.infiniteDiscs` that lie in the disc about `(3 n, 0)` are, in the
plane, that whole disc. -/
theorem image_val_preimage_ball_infiniteDiscs (n : ℤ) :
    Subtype.val '' (Subtype.val ⁻¹' Metric.ball (!₂[3 * (n : ℝ), 0]) 1 : Set infiniteDiscs) =
      Metric.ball (!₂[3 * (n : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hz
    exact ⟨⟨z, mem_iUnion.2 ⟨n, hz⟩⟩, hz, rfl⟩

/-- The component of a point of `Surface.infiniteDiscs` is the disc that contains it. -/
theorem connectedComponent_infiniteDiscs {n : ℤ} {x : infiniteDiscs}
    (hx : (x : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball (!₂[3 * (n : ℝ), 0]) 1) :
    connectedComponent x =
      Subtype.val ⁻¹' Metric.ball (!₂[3 * (n : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hfib : (Subtype.val ⁻¹' Metric.ball (!₂[3 * (n : ℝ), 0]) 1 : Set infiniteDiscs) =
      {y : infiniteDiscs | round ((y : EuclideanSpace ℝ (Fin 2)) 0 / 3) = n} := by
    ext y
    constructor
    · intro hy
      exact round_div_three_of_mem_ball hy
    · intro hy
      obtain ⟨m, hm⟩ := mem_iUnion.1 y.2
      have h1 : round ((y : EuclideanSpace ℝ (Fin 2)) 0 / 3) = m :=
        round_div_three_of_mem_ball hm
      have h2 : round ((y : EuclideanSpace ℝ (Fin 2)) 0 / 3) = n := hy
      rw [h1] at h2
      rw [← h2]
      exact hm
  apply Subset.antisymm
  · have hclopen : IsClopen
        (Subtype.val ⁻¹' Metric.ball (!₂[3 * (n : ℝ), 0]) 1 : Set infiniteDiscs) := by
      rw [hfib]
      exact isLocallyConstant_round_infiniteDiscs.isClopen_fiber n
    exact hclopen.connectedComponent_subset hx
  · have hpre : IsPreconnected
        (Subtype.val ⁻¹' Metric.ball (!₂[3 * (n : ℝ), 0]) 1 : Set infiniteDiscs) := by
      refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
      convert (convex_ball (!₂[3 * (n : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected
      exact image_val_preimage_ball_infiniteDiscs n
    exact hpre.subset_connectedComponent hx

/-- Each connected component of `Surface.infiniteDiscs` is an open disc, homeomorphic to the
plane. -/
theorem nonempty_homeomorph_connectedComponent_infiniteDiscs (x : infiniteDiscs) :
    Nonempty (connectedComponent x ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨n, hn⟩ := mem_iUnion.1 x.2
  have e₁ : connectedComponent x ≃ₜ
      Metric.ball (!₂[3 * (n : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1 :=
    (Homeomorph.setCongr (connectedComponent_infiniteDiscs hn)).trans
      ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
        (Homeomorph.setCongr (image_val_preimage_ball_infiniteDiscs n)))
  let u := OpenPartialHomeomorph.univBall (!₂[3 * (n : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1
  have e₂ : EuclideanSpace ℝ (Fin 2) ≃ₜ
      Metric.ball (!₂[3 * (n : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1 :=
    (Homeomorph.Set.univ _).symm.trans
      ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source _ _).symm).trans
        (u.toHomeomorphSourceTarget.trans
          (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target _ one_pos))))
  exact ⟨e₁.trans e₂.symm⟩

end Surface
