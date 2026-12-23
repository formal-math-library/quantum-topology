/-
The passage through the chart of the bridge arm for a picture known by its dictionary.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgePassage

/-!
# A picture across the bridge, read in the model chart

Let `K` be a set of the neighbourhood of the standard handlebody whose points in the slab
`|p 0| ≤ δ` of the model chart of the bridge arm are known: the model chart carries a point `p`
of that slab into `K` exactly when `p` lies in a set `P` of a model cylinder.  Then the three
set conditions of the local relations for twists hold for `K` and its image under the bridge
twist, with the model twist of `P` in the cylinder:

* `Surface.StandardModel.image_inter_bridgeModelChart_cylinder_of_dictionary`: `K` meets the
  image of the cylinder in the image of `P`;
* `Surface.StandardModel.image_bridgeTwist_inter_bridgeModelChart_cylinder_of_dictionary`: the
  image of `K` under the bridge twist meets it in the image of the twisted set
  `Surface.axisTwist (Surface.twistAngle (1 / (12 g))) '' P`;
* `Surface.StandardModel.image_diff_bridgeModelChart_cylinder_of_dictionary`: `K` and its twist
  have the same points outside the image of the cylinder.

Any number of strands at any depths is allowed: `P` is an arbitrary subset of the cylinder.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.TwoStrand

variable {g : ℕ} {ε δ ρ : ℝ} {P : Set (EuclideanSpace ℝ (Fin 3))}

/-- The model cylinders of half-length at most `1 / (10 g)` and radius at most `1` lie in the
slab of the ball on which the model chart of the bridge arm is a chart. -/
theorem cylinder_subset_twistBall_of_le_one (hg : 2 ≤ g) (hε : 0 < ε)
    (hδ : δ ≤ 1 / (10 * g)) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1) :
    cylinder δ ρ ⊆ twistBall (1 / (9 * g)) (4 + ε) := by
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have h10 : (1 : ℝ) / (10 * g) < 1 / (9 * g) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have h10' : (1 : ℝ) / (10 * g) ≤ 1 / 20 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rintro p ⟨hp0, hp⟩
  have hp0' := abs_le.1 (hp0.trans hδ)
  refine ⟨(hp0.trans hδ).trans_lt h10, ?_⟩
  rw [norm_sq_eq_three]
  have h1 : p 0 ^ 2 ≤ 1 := by nlinarith
  have h2 : ρ ^ 2 ≤ 1 := by nlinarith
  linarith

/-- A point of the neighbourhood of the handlebody in the support of the bridge twist is the
image under the model chart of a point of the slab of the ball with first coordinate of absolute
value at most `1 / (12 g)`. -/
theorem exists_bridgeModelChart_eq_of_mem_bridgeBand (hg : 2 ≤ g) (hε : 0 < ε)
    (hε' : ε ≤ 1 / (3 * g)) {x : handleNbhd hg ε}
    (hx : (x : EuclideanSpace ℝ (Fin 3)) ∈ bridgeBand g) :
    ∃ p ∈ twistBall (1 / (9 * g)) (4 + ε), |p 0| ≤ 1 / (12 * g) ∧
      bridgeModelChart g p = (x : EuclideanSpace ℝ (Fin 3)) := by
  have harm := isTwistArm_bridge hg hε hε'
  have hxD : (x : EuclideanSpace ℝ (Fin 3)) ∈ bridgeCore g ε := harm.inter_subset ⟨x.2, hx⟩
  have hq := harm.mapsTo hxD
  set q := bridgeChart g x with hqdef
  set p := (rotAxis (Real.pi / 2)).symm q with hpdef
  have hrot : rotAxis (Real.pi / 2) p = q := (rotAxis (Real.pi / 2)).apply_symm_apply q
  have hp0 : p 0 = q 0 := by
    rw [← hrot]
    exact (axisTwist_apply_zero (fun _ => Real.pi / 2) p).symm
  have hnorm : ‖p‖ = ‖q‖ := by
    rw [← hrot]
    exact ((rotAxis (Real.pi / 2)).norm_map p).symm
  have hq0 : q 0 = (x : EuclideanSpace ℝ (Fin 3)) 1 := by
    show coordCycle (plusChart g x) 0 = _
    rw [coordCycle_apply_zero,
      plusChart_apply_one_of_mem_bridgeSlab hg (bridgeCore_subset_bridgeSlab hg ε hxD)]
  refine ⟨p, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hp0]
    exact hq.1
  · rw [hnorm]
    exact hq.2
  · rw [hp0, hq0]
    exact hx.1
  · rw [bridgeModelChart, hrot]
    exact harm.leftInvOn hxD

section Dictionary

variable {hg : 2 ≤ g} {K : Set (handleNbhd hg ε)}

/-- **The picture in the cylinder.**  If the model chart carries a point `p` of a model
cylinder into `K` exactly when `p` lies in the subset `P` of the cylinder, then `K` meets the
image of the cylinder in the image of `P`. -/
theorem image_inter_bridgeModelChart_cylinder_of_dictionary (hP : P ⊆ cylinder δ ρ)
    (hdict : ∀ p ∈ cylinder δ ρ, bridgeModelChart g p ∈ Subtype.val '' K ↔ p ∈ P) :
    Subtype.val '' K ∩ bridgeModelChart g '' cylinder δ ρ = bridgeModelChart g '' P := by
  ext q
  constructor
  · rintro ⟨hq, p, hp, rfl⟩
    exact ⟨p, (hdict p hp).1 hq, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(hdict p (hP hp)).2 hp, p, hP hp, rfl⟩

/-- The points of `K` in the support of the bridge twist lie in the image of `P`. -/
theorem mem_image_of_mem_bridgeBand_of_dictionary (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    (hδ' : 1 / (12 * g) ≤ δ)
    (hdict : ∀ p ∈ twistBall (1 / (9 * g)) (4 + ε), |p 0| ≤ δ →
      (bridgeModelChart g p ∈ Subtype.val '' K ↔ p ∈ P))
    {x : handleNbhd hg ε} (hx : x ∈ K) (hxB : (x : EuclideanSpace ℝ (Fin 3)) ∈ bridgeBand g) :
    (x : EuclideanSpace ℝ (Fin 3)) ∈ bridgeModelChart g '' P := by
  obtain ⟨p, hp, hp0, hpx⟩ := exists_bridgeModelChart_eq_of_mem_bridgeBand hg hε hε' hxB
  exact ⟨p, (hdict p hp (hp0.trans hδ')).1 (hpx ▸ mem_image_of_mem _ hx), hpx⟩

/-- **The twisted picture in the cylinder.**  Let the model chart carry a point `p` of the slab
`|p 0| ≤ δ` of the ball into `K` exactly when `p` lies in the subset `P` of the model cylinder of
half-length `δ ≥ 1 / (12 g)`.  Then the image of `K` under the bridge twist meets the image of
the cylinder in the image of the model twist of `P`. -/
theorem image_bridgeTwist_inter_bridgeModelChart_cylinder_of_dictionary (hε : 0 < ε)
    (hε' : ε ≤ 1 / (3 * g)) (hδ' : 1 / (12 * g) ≤ δ)
    (hcyl : cylinder δ ρ ⊆ twistBall (1 / (9 * g)) (4 + ε)) (hP : P ⊆ cylinder δ ρ)
    (hdict : ∀ p ∈ twistBall (1 / (9 * g)) (4 + ε), |p 0| ≤ δ →
      (bridgeModelChart g p ∈ Subtype.val '' K ↔ p ∈ P)) :
    Subtype.val '' (bridgeTwist hg hε hε' '' K) ∩ bridgeModelChart g '' cylinder δ ρ =
      bridgeModelChart g '' (axisTwist (twistAngle (1 / (12 * g))) '' P) := by
  have hin := image_inter_bridgeModelChart_cylinder_of_dictionary (K := K) hP
    fun p hp => hdict p (hcyl hp) hp.1
  ext y
  constructor
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hy⟩
    have hxp : (x : EuclideanSpace ℝ (Fin 3)) ∈ bridgeModelChart g '' P := by
      by_cases hxB : (x : EuclideanSpace ℝ (Fin 3)) ∈ bridgeBand g
      · exact mem_image_of_mem_bridgeBand_of_dictionary hε hε' hδ' hdict hx hxB
      · rw [bridgeTwist_of_notMem hg hε hε' hxB] at hy
        rw [← hin]
        exact ⟨mem_image_of_mem _ hx, hy⟩
    obtain ⟨p, hp, hpx⟩ := hxp
    exact ⟨_, ⟨p, hp, rfl⟩,
      (bridgeTwist_bridgeModelChart hg hε hε' (hcyl (hP hp)) hpx.symm).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨x, hx, hxp⟩ := (hdict p (hcyl (hP hp)) (hP hp).1).2 hp
    refine ⟨⟨_, ⟨x, hx, rfl⟩, bridgeTwist_bridgeModelChart hg hε hε' (hcyl (hP hp)) hxp⟩, _, ?_,
      rfl⟩
    exact (axisTwist_mem_cylinder_iff _).2 (hP hp)

/-- **The picture and its twist agree outside the cylinder.**  Under the hypotheses of
`Surface.StandardModel.image_bridgeTwist_inter_bridgeModelChart_cylinder_of_dictionary`, the
set `K` and its image under the bridge twist have the same points outside the image of the
model cylinder. -/
theorem image_diff_bridgeModelChart_cylinder_of_dictionary (hε : 0 < ε)
    (hε' : ε ≤ 1 / (3 * g)) (hδ' : 1 / (12 * g) ≤ δ)
    (hcyl : cylinder δ ρ ⊆ twistBall (1 / (9 * g)) (4 + ε)) (hP : P ⊆ cylinder δ ρ)
    (hdict : ∀ p ∈ twistBall (1 / (9 * g)) (4 + ε), |p 0| ≤ δ →
      (bridgeModelChart g p ∈ Subtype.val '' K ↔ p ∈ P)) :
    Subtype.val '' K \ bridgeModelChart g '' cylinder δ ρ =
      Subtype.val '' (bridgeTwist hg hε hε' '' K) \ bridgeModelChart g '' cylinder δ ρ := by
  have hband : ∀ x ∈ K, (x : EuclideanSpace ℝ (Fin 3)) ∈ bridgeBand g →
      (x : EuclideanSpace ℝ (Fin 3)) ∈ bridgeModelChart g '' P := fun x hx hxB =>
    mem_image_of_mem_bridgeBand_of_dictionary hε hε' hδ' hdict hx hxB
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    have hxB : (x : EuclideanSpace ℝ (Fin 3)) ∉ bridgeBand g := fun hxB =>
      hy (image_mono hP (hband x hx hxB))
    exact ⟨⟨_, ⟨x, hx, rfl⟩, by rw [bridgeTwist_of_notMem hg hε hε' hxB]⟩, hy⟩
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hy⟩
    have hxB : (x : EuclideanSpace ℝ (Fin 3)) ∉ bridgeBand g := by
      intro hxB
      obtain ⟨p, hp, hpx⟩ := hband x hx hxB
      refine hy ⟨_, ?_, (bridgeTwist_bridgeModelChart hg hε hε' (hcyl (hP hp)) hpx.symm).symm⟩
      exact (axisTwist_mem_cylinder_iff _).2 (hP hp)
    rw [bridgeTwist_of_notMem hg hε hε' hxB] at hy ⊢
    exact ⟨mem_image_of_mem _ hx, hy⟩

end Dictionary

end Surface.StandardModel
