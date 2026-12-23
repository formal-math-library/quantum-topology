/-
The maps of an isotopy which fixes the boundary keep the points near the origin of a chart of
framed points in standard position near its axis region.
-/
import Canon.Lemmas.Skein.RelFibred.ThinClean

/-!
# Points near the origin of a chart of standard ends

Let `χ i` be the half-plane charts of a surface `F` at which framed points are in standard
position.  This file proves a fact used to move the centre lines of a collared framing along an
isotopy of the surface.

## Main results

* `Skein.RelFibred.IsStandardEnds.exists_forall_symm_eq`: a continuous family of maps `Ψi u` of
  the surface which fix the boundary points sends the points with small coordinates in the
  chart `χ i` to points with coordinates `(x, y)`, `x < σ` and `|y| < 1`, in the same chart,
  uniformly for `u` in `[0, 1]`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred

variable {W : Type*} {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

namespace IsStandardEnds

/-- **Points near the origin of a chart stay near its axis region.**  Let `Ψi u` be a
continuous family of maps of the surface which fix the boundary points, and let `σ > 0`.  For
some `ρ > 0` and all `u` in `[0, 1]`, the maps `Ψi u` send the points with coordinates `(X, Y)`,
`0 ≤ X < ρ` and `|Y| < ρ`, in the chart `χ i` to points with coordinates `(x, y)`, `x < σ` and
`|y| < 1`, in the same chart. -/
theorem exists_forall_symm_eq (hst : IsStandardEnds s ξ χ) (i : Fin k) {Ψi : ℝ → F → F}
    (hΨi : Continuous fun q : ℝ × F => Ψi q.1 q.2)
    (hbi : ∀ u, ∀ y ∈ (𝓡∂ 2).boundary F, Ψi u y = y) {σ : ℝ} (hσ : 0 < σ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ X Y : ℝ, 0 ≤ X → X < ρ → |Y| < ρ →
      ∃ x y : ℝ, 0 ≤ x ∧ x < σ ∧ x ≤ 1 ∧ |y| < 1 ∧
        Ψi u ((χ i).symm (halfPoint X Y)) = (χ i).symm (halfPoint x y) := by
  -- the open set of the points with coordinates `(x, y)`, `x < σ`, `x ≤ 1`, `|y| < 1`
  set V : Set (EuclideanHalfSpace 2) := {z | z.1 0 < min σ 1 ∧ |z.1 1| < 1} with hVdef
  have c0 : Continuous fun z : EuclideanHalfSpace 2 => z.1 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
  have c1 : Continuous fun z : EuclideanHalfSpace 2 => |z.1 1| :=
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val).abs
  have hVo : IsOpen V := (isOpen_lt c0 continuous_const).inter (isOpen_lt c1 continuous_const)
  have hVt : V ⊆ (χ i).target := by
    intro z hz
    rw [← halfPoint_eta z]
    exact hst.halfPoint_mem_target i (hz.1.le.trans (min_le_right _ _)) hz.2.le
  have hUo : IsOpen ((χ i).symm '' V) := (χ i).symm.isOpen_image_of_subset_source hVo hVt
  -- the family read at the points of the chart
  set G : ℝ × ℝ × ℝ → F := fun q => Ψi q.1 ((χ i).symm (halfPoint q.2.1 q.2.2)) with hGdef
  have hGc : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ × ℝ => (χ i).symm (halfPoint q.2.1 q.2.2))
        (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
      (hst.continuousOn_symm_halfPoint i).comp continuousOn_snd fun q hq =>
        ⟨hq.2.1, ⟨by linarith [hq.2.2.1], by linarith [hq.2.2.2]⟩⟩
    exact hΨi.comp_continuousOn (continuousOn_fst.prodMk h1)
  -- the parameters whose points leave the open set form a compact set
  have hbox : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hBc : IsCompact ((Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∩
      G ⁻¹' ((χ i).symm '' V)ᶜ) :=
    hbox.of_isClosed_subset (hGc.preimage_isClosed_of_isClosed hbox.isClosed hUo.isClosed_compl)
      inter_subset_left
  have horigin : ∀ u, G (u, 0, 0) ∈ (χ i).symm '' V := by
    intro u
    have hb : (χ i).symm (halfPoint 0 0) ∈ (𝓡∂ 2).boundary F :=
      (hst.isBoundaryPoint_symm_halfPoint_iff i zero_le_one (by simp)).2 le_rfl
    rw [hGdef]
    simp only
    rw [hbi u _ hb]
    exact ⟨halfPoint 0 0, ⟨by simp [halfPoint_val_zero, hσ], by simp [halfPoint_val_one]⟩, rfl⟩
  obtain ⟨r, hr, hle⟩ := hBc.exists_forall_le' (f := fun q : ℝ × ℝ × ℝ => max |q.2.1| |q.2.2|)
    ((continuous_abs.comp (continuous_fst.comp continuous_snd)).max
      (continuous_abs.comp (continuous_snd.comp continuous_snd))).continuousOn (a := 0) (by
      rintro ⟨u, X, Y⟩ ⟨-, hq⟩
      by_contra hcon
      have h0 : max |X| |Y| = 0 :=
        le_antisymm (not_lt.1 hcon) (le_max_of_le_left (abs_nonneg X))
      have hX : X = 0 := abs_eq_zero.1 (le_antisymm (h0 ▸ le_max_left _ _) (abs_nonneg X))
      have hY : Y = 0 := abs_eq_zero.1 (le_antisymm (h0 ▸ le_max_right _ _) (abs_nonneg Y))
      subst hX hY
      exact hq (horigin u))
  refine ⟨min r 1, lt_min hr one_pos, min_le_right _ _, fun u hu X Y hX0 hX hY => ?_⟩
  have hmem : ((u, X, Y) : ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    ⟨hu, ⟨hX0, hX.le.trans (min_le_right _ _)⟩, abs_le.1 (hY.le.trans (min_le_right _ _))⟩
  have hin : G (u, X, Y) ∈ (χ i).symm '' V := by
    by_contra hcon
    have h1 := hle (u, X, Y) ⟨hmem, hcon⟩
    have h2 : max |X| |Y| < r :=
      max_lt (by rw [abs_of_nonneg hX0]; exact hX.trans_le (min_le_left _ _))
        (hY.trans_le (min_le_left _ _))
    exact absurd h1 (not_le.2 h2)
  obtain ⟨z, hz, he⟩ := hin
  refine ⟨z.1 0, z.1 1, z.2, hz.1.trans_le (min_le_left _ _), hz.1.le.trans (min_le_right _ _),
    hz.2, ?_⟩
  rw [halfPoint_eta]
  exact he.symm

end IsStandardEnds

end Skein.RelFibred
