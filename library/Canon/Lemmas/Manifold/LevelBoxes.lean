/-
The level set of a function with coordinates in which it is the last one is a manifold.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Level sets through boxes

A box of the function `φ` at the level `c` is a smooth parametrisation of an open set of `M` by
an open set of `ℝⁿ × ℝ` in which `φ` is `c` plus the last coordinate.  If the boxes cover the
level `c`, then their restrictions to `ℝⁿ × {0}` are parametrisations of a smooth structure on
the level, for which the inclusion is smooth.

* `Manifold.IsLevelBox φ c B`: the boxes.
* `Manifold.exists_levelBox_structure`: the smooth structure of the level.
-/

open Set
open scoped Manifold ContDiff Topology

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] {φ : M → ℝ} {c : ℝ}

/-- A smooth parametrisation by `ℝⁿ × ℝ` in which `φ` is `c` plus the last coordinate. -/
structure IsLevelBox (φ : M → ℝ) (c : ℝ)
    (B : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n) × ℝ) M) : Prop where
  /-- The parametrisation is smooth. -/
  smooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) (𝓡 (n + 1)) ∞ B B.source
  /-- Its inverse is smooth. -/
  smooth_symm : ContMDiffOn (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) ∞ B.symm B.target
  /-- The function is the last coordinate. -/
  apply_eq : ∀ p ∈ B.source, φ (B p) = c + p.2

namespace IsLevelBox

variable {B : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n) × ℝ) M}

/-- The points of the box at the level have last coordinate `0`. -/
theorem snd_symm (h : IsLevelBox φ c B) {x : M} (hx : φ x = c) (hxB : x ∈ B.target) :
    (B.symm x).2 = 0 := by
  have := h.apply_eq _ (B.map_target hxB)
  rw [B.right_inv hxB, hx] at this
  linarith

/-- The points with last coordinate `0` are at the level. -/
theorem apply_zero (h : IsLevelBox φ c B) {z : EuclideanSpace ℝ (Fin n)}
    (hz : (z, (0 : ℝ)) ∈ B.source) : φ (B (z, 0)) = c := by
  rw [h.apply_eq _ hz, add_zero]

open Classical in
/-- The chart of the level that a box gives, with `x₀` as junk value. -/
noncomputable def chart (h : IsLevelBox φ c B) (x₀ : {x // φ x = c}) :
    OpenPartialHomeomorph {x // φ x = c} (EuclideanSpace ℝ (Fin n)) where
  toFun x := (B.symm x).1
  invFun z := if hz : (z, (0 : ℝ)) ∈ B.source then ⟨B (z, 0), h.apply_zero hz⟩ else x₀
  source := Subtype.val ⁻¹' B.target
  target := (fun z => (z, (0 : ℝ))) ⁻¹' B.source
  map_source' x hx := by
    have h0 : ((B.symm x).1, (0 : ℝ)) = B.symm x := Prod.ext rfl (h.snd_symm x.2 hx).symm
    show ((B.symm x).1, (0 : ℝ)) ∈ B.source
    rw [h0]
    exact B.map_target hx
  map_target' z hz := by
    have hz' : (z, (0 : ℝ)) ∈ B.source := hz
    simp only [mem_preimage, dif_pos hz']
    exact B.map_source hz'
  left_inv' x hx := by
    have h0 : ((B.symm x).1, (0 : ℝ)) = B.symm x := Prod.ext rfl (h.snd_symm x.2 hx).symm
    have hs : ((B.symm x).1, (0 : ℝ)) ∈ B.source := h0.symm ▸ B.map_target hx
    simp only [dif_pos hs]
    exact Subtype.ext ((congrArg B h0).trans (B.right_inv hx))
  right_inv' z hz := by
    have hz' : (z, (0 : ℝ)) ∈ B.source := hz
    simp only [dif_pos hz', B.left_inv hz']
  open_source := B.open_target.preimage continuous_subtype_val
  open_target := B.open_source.preimage (continuous_id.prodMk continuous_const)
  continuousOn_toFun := continuous_fst.comp_continuousOn
    (B.continuousOn_symm.comp continuous_subtype_val.continuousOn fun _ hx => hx)
  continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.2 <|
    (B.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hz => hz).congr fun z hz => by
        have hz' : (z, (0 : ℝ)) ∈ B.source := hz
        simp only [Function.comp_apply, dif_pos hz', id_eq]

/-- The chart is the first coordinate. -/
theorem chart_apply (h : IsLevelBox φ c B) (x₀ x : {x // φ x = c}) :
    h.chart x₀ x = (B.symm x).1 :=
  rfl

/-- The domain of the chart is the part of the level in the box. -/
theorem chart_source (h : IsLevelBox φ c B) (x₀ : {x // φ x = c}) :
    (h.chart x₀).source = Subtype.val ⁻¹' B.target :=
  rfl

/-- The range of the chart is the part of the box with last coordinate `0`. -/
theorem chart_target (h : IsLevelBox φ c B) (x₀ : {x // φ x = c}) :
    (h.chart x₀).target = (fun z => (z, (0 : ℝ))) ⁻¹' B.source :=
  rfl

/-- The inverse of the chart is the box. -/
theorem val_chart_symm (h : IsLevelBox φ c B) (x₀ : {x // φ x = c})
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ (h.chart x₀).target) :
    ((h.chart x₀).symm z : M) = B (z, 0) := by
  classical
  have hz' : (z, (0 : ℝ)) ∈ B.source := hz
  exact congrArg Subtype.val (dif_pos hz' : (if hz : (z, (0 : ℝ)) ∈ B.source then
    (⟨B (z, 0), h.apply_zero hz⟩ : {x // φ x = c}) else x₀) = _)

/-- The change between the charts of two boxes is smooth. -/
theorem contDiffOn_transition (h : IsLevelBox φ c B)
    {B' : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n) × ℝ) M} (h' : IsLevelBox φ c B')
    (x₀ x₁ : {x // φ x = c}) :
    ContDiffOn ℝ ∞ ((h.chart x₀).symm ≫ₕ h'.chart x₁) ((h.chart x₀).symm ≫ₕ h'.chart x₁).source
    := by
  have hin : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) ∞
      fun z => (z, (0 : ℝ)) := (contDiff_id.prodMk contDiff_const).contMDiff
  refine (contMDiffOn_iff_contDiffOn.1 (ContMDiffOn.congr
    (contDiff_fst.contMDiff.comp_contMDiffOn ((h'.smooth_symm.comp
      ((h.smooth.comp hin.contMDiffOn (t := B.source) (fun z hz => hz)).mono
        (s := (fun z => (z, (0 : ℝ))) ⁻¹' B.source)
        (t := ((h.chart x₀).symm ≫ₕ h'.chart x₁).source) fun z hz => hz.1)
      fun z hz => ?_))) fun z hz => ?_))
  · have h1 := hz.2
    simp only [mem_preimage, h'.chart_source] at h1
    show B (z, 0) ∈ B'.target
    rwa [← h.val_chart_symm x₀ hz.1]
  · show (B'.symm ((h.chart x₀).symm z : M)).1 = _
    rw [h.val_chart_symm x₀ hz.1]
    rfl

end IsLevelBox

/-- **The smooth structure of a level covered by boxes.**  The charts are the first coordinates
of the boxes; in them the inclusion is the box at last coordinate `0`. -/
theorem exists_levelBox_structure
    (hbox : ∀ x, φ x = c → ∃ B : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n) × ℝ) M,
      IsLevelBox φ c B ∧ x ∈ B.target) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) {x // φ x = c},
      IsManifold (𝓡 n) ∞ {x // φ x = c} ∧
      ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ (Subtype.val : {x // φ x = c} → M) ∧
      ∀ {B : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n) × ℝ) M} (h : IsLevelBox φ c B)
        (x₀ : {x // φ x = c}), h.chart x₀ ∈ atlas (EuclideanSpace ℝ (Fin n)) {x // φ x = c} := by
  choose B hB hxB using fun x : {x // φ x = c} => hbox x x.2
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin n)) {x // φ x = c} :=
    { atlas := {e | ∃ (B : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n) × ℝ) M)
        (h : IsLevelBox φ c B) (x₀ : {x // φ x = c}), e = h.chart x₀}
      chartAt := fun x => (hB x).chart x
      mem_chart_source := fun x => hxB x
      chart_mem_atlas := fun x => ⟨B x, hB x, x, rfl⟩ }
  let _ := cs
  have hm : IsManifold (𝓡 n) ∞ {x // φ x = c} := by
    refine isManifold_of_contDiffOn (𝓡 n) ∞ _ ?_
    rintro e e' ⟨B₀, h₀, x₀, rfl⟩ ⟨B₁, h₁, x₁, rfl⟩
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, preimage_id, range_id, inter_univ, id_eq] using
      h₀.contDiffOn_transition h₁ x₀ x₁
  refine ⟨cs, hm, fun x => ?_, fun {B'} h x₀ => ⟨B', h, x₀, rfl⟩⟩
  set e := (hB x).chart x
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) {x // φ x = c} := chart_mem_atlas _ x
  have h1 : ContMDiffOn (𝓡 n) (𝓡 (n + 1)) ∞
      (fun y : {x // φ x = c} => B x (e y, 0)) e.source :=
    ((hB x).smooth.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
      (s := e.target) fun z hz => hz).comp
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)) e.mapsTo
  refine (h1.contMDiffAt (e.open_source.mem_nhds (hxB x))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds (hxB x)] with y hy
  exact ((congrArg Subtype.val (e.left_inv hy)).symm.trans
    ((hB x).val_chart_symm x (e.map_source hy)))

end Manifold
