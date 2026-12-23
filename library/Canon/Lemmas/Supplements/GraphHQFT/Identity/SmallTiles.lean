/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Cylinder
import Canon.Lemmas.Supplements.GraphHQFT.Tiles.Ends
import Canon.Lemmas.FurtherProofs.Exterior.PointExtension

/-!
# Small squares around marked points

The squares around the marked points of a surface over which the cylinder has its arcs are tiles, if
they are small.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.exists_tiles_eq`
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open FurtherTheorems.GraphHQFT (unitTile)
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace MarkedSurface

variable {M : MarkedSurface X x}

/-- A small square is in the middle of a larger one. -/
theorem tile_of_le {a : M.marks} {r r' : ℝ} (h : r' ≠ 0) (q : ℝ × ℝ) :
    tile a r q = tile a r' ((1 / 2, 0) + (r / r') • (q - (1 / 2, 0))) := by
  refine congrArg (fun v => (extChartAt (𝓡 2) (a : M.M)).symm (extChartAt (𝓡 2) (a : M.M) a + v)) ?_
  rw [add_sub_cancel_left, map_smul, place_apply, place_apply, smul_sub]
  simp only [smul_smul]
  congr 2 <;> field_simp

/-- Smaller squares are disjoint, too. -/
theorem AreSizes.mono {r r' : M.marks → ℝ} (h : M.AreSizes r') (h₀ : ∀ a, 0 < r a)
    (h₁ : ∀ a, r a ≤ r' a) : M.AreSizes r := by
  have key : ∀ a, tile a (r a) '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆
      tile a (r' a) '' (Icc 0 1 ×ˢ Icc (-1) 1) := fun a => by
    rintro _ ⟨q, hq, rfl⟩
    have hr' := (h₀ a).trans_le (h₁ a)
    refine ⟨_, ?_, (tile_of_le hr'.ne' q).symm⟩
    have h₂ : r a / r' a ≤ 1 := (div_le_one hr').2 (h₁ a)
    have h₃ : 0 ≤ r a / r' a := div_nonneg (h₀ a).le hr'.le
    have hm : ((1 / 2, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    exact ((convex_Icc 0 1).prod (convex_Icc (-1) 1)).add_smul_sub_mem hm hq ⟨h₃, h₂⟩
  exact ⟨fun a => (h.1 a).mono (h₀ a) (h₁ a), fun a b hab => (h.2 a b hab).mono (key a) (key b)⟩

/-- There are squares that keep off the base points and are disjoint when they are three times as
large. -/
theorem exists_small_sizes (M : MarkedSurface X x) : ∃ r : M.marks → ℝ,
    M.AreSizes (fun a => 3 * r a) ∧ M.AreSizes r ∧
      ∀ a, ∀ q ∈ unitTile, tile a (r a) q ∉ M.basepoints := by
  obtain ⟨r, hr⟩ := M.exists_areSizes
  have h : ∀ a : M.marks, ∃ ρ > 0, ∀ r > 0, r ≤ ρ → ∀ q ∈ unitTile,
      tile a r q ∉ M.basepoints := fun a => by
    have hn : (extChartAt (𝓡 2) (a : M.M)).symm ⁻¹' M.basepointsᶜ ∈
        𝓝 (extChartAt (𝓡 2) (a : M.M) a) :=
      extChartAt_preimage_mem_nhds (I := 𝓡 2)
        ((HQFTExterior.finite_basepoints M.toPointedClosedManifold).isClosed.isOpen_compl.mem_nhds
          fun h => disjoint_left.1 M.disjoint_marks a.2 h)
    obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.1 hn
    refine ⟨ρ, hρ, fun r hr hr' q hq => hb ?_⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact (subset_patch hr hq).trans_le hr'
  choose ρ hρ h using h
  have h₀ : ∀ a, 0 < min (r a) (ρ a) / 3 := fun a => div_pos (lt_min (hr.1 a).1 (hρ a)) three_pos
  have h₁ : ∀ a, 3 * (min (r a) (ρ a) / 3) = min (r a) (ρ a) := fun a => by ring
  refine ⟨fun a => min (r a) (ρ a) / 3, hr.mono (fun a => mul_pos three_pos (h₀ a))
    (fun a => (h₁ a).trans_le (min_le_left _ _)), hr.mono h₀ fun a => ?_, fun a => h a _ (h₀ a) ?_⟩
  · linarith [h₀ a, h₁ a, min_le_left (r a) (ρ a)]
  · linarith [h₀ a, h₁ a, min_le_right (r a) (ρ a)]

end MarkedSurface

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Small squares around the marked points are tiles. -/
theorem ColouredSurface.exists_tiles_eq {M : ColouredSurface S φ} {r : M.marks → ℝ}
    (hr : M.AreSizes r) (hb : ∀ a, ∀ q ∈ unitTile, M.tile a (r a) q ∉ M.basepoints) :
    ∃ T : Tiles M.toMarkedSurface, ∀ a, ∀ q ∈ unitTile, T.tile a q = M.tile a (r a) q := by
  have := M.finite_marks.to_subtype
  let e := Finite.equivFin M.marks
  let f := M.cylinderEnd hr e false
  have hf : ∀ a (q : ℝ × ℝ), (M.cylinderGraph hr e).graph.arc (f.tip a).1
      (q.1, level (f.tip a).2, q.2) = f.toFun (M.tile a (r a) q) := fun a q => by
    refine (M.rise_cylinderGraph hr e a (q.1, level (M.sign a == false)) q.2).trans
      (congrArg (M.bare.slice · _) ?_)
    show projIcc 0 1 zero_le_one (turned (M.sign a) (level (M.sign a == false))) = ⊥
    rw [turned_level]
    cases M.sign a <;> exact projIcc_left zero_le_one
  have hi : Function.Injective f.toFun :=
    fun m m' h => congrArg (fun w => (pair (M := M.bare) w).2) h
  obtain ⟨T, hT⟩ := f.exists_tiles fun a q hq => by
    rw [hf]
    rintro ⟨m, hm, h⟩
    exact hb a q hq (hi h ▸ hm)
  exact ⟨T, fun a q hq => hi (((hT a).self_of_nhdsSet q hq).trans (hf a q))⟩

end FurtherTheory.GraphHQFT

end
