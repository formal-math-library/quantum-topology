/-
Fibred tubes of the fibration of type (1, 2) of the 3-sphere, positive and mirrored.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.ExceptionalFibres
import Canon.Lemmas.Manifold3.SeifertFibred.MirrorTube
import Canon.Lemmas.Manifold3.SeifertInvariants.SphereOneTwoSections

/-!
# Systems of tubes in the fibration of type (1, 2) of the 3-sphere

* `Manifold3.SphereOneTwo.tubes`: positive tubes around the regular fibre `v = 0` and around the
  exceptional fibre, with boundary pairs `-1` and `1` over `slice`.
* `Manifold3.SphereOneTwo.mirroredTubes`: their mirror images, with boundary pairs `0` and `1`
  over `slicePos`.
-/

open scoped Manifold Topology
open Set Metric

noncomputable section

namespace Manifold3.SphereOneTwo

/-- The tube of type `(-1, 2)` around the exceptional fibre `u = 0`. -/
def singularTube : fibration.FibredTube where
  toFun := singularMap
  p := -1
  α := 2
  isClosedEmbedding := isClosedEmbedding_singularMap
  isCoprime := isCoprime_one_left.neg_left
  α_pos := two_pos
  comap_fibres := comap_singularMap
  mem_range_of_rel := mem_range_singularMap_of_rel
  range_mem_nhdsSet := range_singularMap_mem_nhdsSet

/-- The tube of type `(0, 1)` and radius `r` around the fibre of invariant `c`. -/
def regularTube (c : ℂ) (r : ℝ) (hr : 0 < r) : fibration.FibredTube where
  toFun := regularMap c r
  p := 0
  α := 1
  isClosedEmbedding := isClosedEmbedding_regularMap c hr
  isCoprime := isCoprime_one_right
  α_pos := one_pos
  comap_fibres := comap_regularMap c hr
  mem_range_of_rel := mem_range_regularMap_of_rel c r
  range_mem_nhdsSet := range_regularMap_mem_nhdsSet c hr

/-- The tubes around the regular fibre `v = 0` and around the exceptional fibre. -/
def tubes : Fin 2 → fibration.FibredTube :=
  ![regularTube 0 (1 / 2) one_half_pos, singularTube]

/-- Outside the two open tubes lies the annulus `|u| / 2 ≤ |v| ≤ 2 |u|`. -/
theorem mem_remainder_tubes {x : S3} : x ∈ (⋃ i, (tubes i).openPart)ᶜ ↔
    ‖v x‖ ≤ 2 * ‖u x‖ ∧
      ‖u x‖ ≤ 2 * ‖v x‖ := by
  rw [mem_compl_iff, mem_iUnion, not_exists, Fin.forall_fin_two]
  exact mem_remainder_iff

/-- The two tubes serve to compute invariants, and the slice is a section outside them. -/
theorem tubes_isTubeSystem :
    fibration.IsTubeSystem tubes ∧
      fibration.IsSectionOff tubes slice := by
  refine ⟨FurtherNotions.isTubeSystem_of_forall_regular ?_ rfl (fun i => ?_) fun x hx => ?_,
    slice_isSection.1,
    fun x hx => mem_remainder_tubes.2 hx.1,
    fun x hx => slice_isSection.2 x (mem_remainder_tubes.1 hx)⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_ranges
    · exact disjoint_ranges.symm
    · exact absurd rfl hij
  · fin_cases i
    exact le_rfl
  · exact ⟨regularTube _ 1 one_pos, mem_core_regularMap fun h =>
      hx 0 (mem_core_singularMap.2 h), rfl⟩

/-- A positive tube, which is not positive for the reversed orientation. -/
theorem isPositive_singular :
    singularTube.IsPositive (Manifold.sphereOrientation 3) ∧
      ¬singularTube.IsPositive (-Manifold.sphereOrientation 3) :=
  chart_singularMap

/-- The regular tube around `v = 0` is positive. -/
theorem isPositive_regular :
    (regularTube 0 (1 / 2) one_half_pos).IsPositive (Manifold.sphereOrientation 3) :=
  chart_regularMap

/-- In the example the meridians are `-H` and `2 Q + H`, not `H` and `2 Q - H`. -/
theorem boundaryPair_values :
    (regularTube 0 (1 / 2) one_half_pos).HasBoundaryPair slice (-1) ∧
      singularTube.HasBoundaryPair slice 1 := by
  refine ⟨⟨⟨fun t => (t, t), by fun_prop⟩, 1, 1, fun s t h => congrArg Prod.fst h,
    slice_boundary_regular, ?_, ?_, ?_, ?_⟩,
    ⟨⟨fun t => (t, t⁻¹), by fun_prop⟩, 1, -1, fun s t h => congrArg Prod.fst h,
    slice_boundary_singular, ?_, ?_, ?_, ?_⟩⟩
  · simp only [zpow_one]; exact .refl _
  iterate 3 norm_num [regularTube]
  · simp only [zpow_one, zpow_neg_one]; exact .refl _
  all_goals norm_num [singularTube]

/-- Over `slicePos` the meridians are `Q` and `2 Q - H`. -/
theorem boundaryPair_slicePos :
    (tubes 0).HasBoundaryPair slicePos 0 ∧ (tubes 1).HasBoundaryPair slicePos (-1) := by
  refine ⟨⟨⟨fun t => (t, 1), by fun_prop⟩, 1, 0, fun s t h => congrArg Prod.fst h,
    slicePos_boundary_regular, ?_, ?_, ?_, ?_⟩,
    ⟨⟨fun t => (1, t), by fun_prop⟩, 0, 1, fun s t h => congrArg Prod.snd h,
    slicePos_boundary_singular, ?_, ?_, ?_, ?_⟩⟩
  · simp only [zpow_one, zpow_zero]; exact .refl _
  iterate 3 norm_num [tubes, regularTube]
  · simp only [zpow_one, zpow_zero]; exact .refl _
  all_goals norm_num [tubes, singularTube]

/-- The mirror images of the tubes. -/
def mirroredTubes : Fin 2 → fibration.FibredTube := fun i => (tubes i).mirror

/-- The mirrored tubes form a tube system, with the positive-`u` section outside them. -/
theorem mirroredTubes_isTubeSystem :
    fibration.IsTubeSystem mirroredTubes ∧ fibration.IsSectionOff mirroredTubes slicePos :=
  ⟨tubes_isTubeSystem.1.mirror, SeifertFibration.isSectionOff_mirror_iff.2 ⟨isClosed_slicePos,
    fun _ hx => mem_remainder_tubes.2 hx.1,
    fun _ hx => existsUnique_slicePos (mem_remainder_tubes.1 hx)⟩⟩

/-- Over `slicePos` the mirrored meridians are `Q` and `2 Q + H`. -/
theorem mirroredTubes_boundaryPair :
    (mirroredTubes 0).HasBoundaryPair slicePos 0 ∧
      (mirroredTubes 1).HasBoundaryPair slicePos 1 := by
  simpa [mirroredTubes] using
    And.intro boundaryPair_slicePos.1.mirror boundaryPair_slicePos.2.mirror

end Manifold3.SphereOneTwo
