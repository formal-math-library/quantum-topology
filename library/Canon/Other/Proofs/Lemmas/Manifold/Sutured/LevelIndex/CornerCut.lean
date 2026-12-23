import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Graph
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Position

/-!
# The cornered cut at a level

The cornered cut of width `ε` at a small height `c` follows the edge of the rounded cut above
`c` and drops from there along walls over the seams in the edge. Its two parts are patterns with
corners, the outer piece and the collar about the sheet. In a collar that keeps the level the walls
are products with the seam on the level too.

Original definition: the cut with corners in the level argument for the genus bound in zero surgery.

## Main definitions

* `Canon.Sutured.Piece.KeepsLevel`
* `Canon.Sutured.Piece.cornerCut`, `Canon.Sutured.Piece.OuterDiscsClean`

## Main results

* `Canon.Sutured.Piece.IsLevelPosition.exists_collar`
* `Canon.Sutured.CutCollar.Bounds.IsThin.exists_eq_window`: what is in the collar below `2 c`.
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {z : N → ℝ} {r : ℝ}

/-- A collar keeps the level when points on one of its lines are in the level together. -/
structure KeepsLevel (C : CutCollar P φ) (z : N → ℝ) (r : ℝ) : Prop where
  collar : ∀ x t, z (C.collar (x, t)) = r ↔ z x.1 = r
  window : ∀ l s, z (C.window (l, s)).1 = r ↔ z l.1 = r
  band : ∀ a s, z (C.band (a, s)).1 = r ↔ z a.1 = r

/-- The cornered cut of width `ε` at the height `c`: the outer piece (`false`) is where
`ε ≤ |φ - 1|² max (height, c)`, the collar (`true`) the rest, closed. Below `c` the sheets are
walls over their seams in the edge. On each copy the seam is a suture of the pattern in which the
sign of the edge differs from that of the copy, filled over a circle parallel to a filled
suture. -/
def cornerCut (P : Piece N) (φ : N → ℂ) (c ε : ℝ) (b : Bool) : Pattern N :=
  let g : N → ℝ := fun x => cutGauge φ x * max (P.height x) c
  let side : Set N := P.side ∩ bif b then {x | g x ≤ ε} else {x | ε ≤ g x}
  let copies : Set N := P.side ∩ {x | g x = ε}
  let switch : N → ℝ := fun x => (bif b then -1 else 1) * (P.sign x * (φ x).im)
  { side := side
    edge := P.edge ∩ side ∪ copies
    sutures := P.sutures ∩ side ∪ {x ∈ P.edge ∩ copies | 0 ≤ switch x}
    filled := P.filled ∩ side ∪ {x ∈ P.edge ∩ copies | 0 < switch x ∧
      ∃ y ∈ connectedComponentIn {p ∈ P.edge | cutGauge φ p ≤ ε / c} x,
        P.IsParallelToFilled φ y} }

/-- The hypothesis on discs of the outer pattern, which comes from tautness by the rounding. -/
def OuterDiscsClean (P : Piece N) (φ : N → ℂ) (c ε : ℝ) : Prop :=
  ∀ f : ℂ → N, IsDiscMap f →
    MapsTo f (closedBall 0 1)
      ((P.cornerCut φ c ε false).edge \ (P.cornerCut φ c ε false).filled) →
    ∀ x ∈ (P.cornerCut φ c ε false).sutures,
    connectedComponentIn (P.cornerCut φ c ε false).sutures x ⊆ f '' closedBall 0 1 →
      Nonempty (connectedComponentIn (P.cornerCut φ c ε false).edge x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      connectedComponentIn (P.cornerCut φ c ε false).edge x ∩ (P.cornerCut φ c ε false).sutures =
        connectedComponentIn (P.cornerCut φ c ε false).sutures x ∧
      Disjoint (connectedComponentIn (P.cornerCut φ c ε false).edge x)
        (P.cornerCut φ c ε false).filled

variable {c ε : ℝ} {b : Bool} {x : N}

/-- The side of the outer piece. -/
theorem mem_cornerCut_side_false :
    x ∈ (P.cornerCut φ c ε false).side ↔
      0 ≤ P.height x ∧ ε ≤ cutGauge φ x * max (P.height x) c :=
  Iff.rfl

/-- The side of the collar. -/
theorem mem_cornerCut_side_true :
    x ∈ (P.cornerCut φ c ε true).side ↔
      0 ≤ P.height x ∧ cutGauge φ x * max (P.height x) c ≤ ε :=
  Iff.rfl

/-- The two parts fill the piece. -/
theorem cornerCut_union_side :
    (P.cornerCut φ c ε false).side ∪ (P.cornerCut φ c ε true).side = P.side := by
  ext x
  refine ⟨fun h => h.elim And.left And.left, fun h => ?_⟩
  exact (le_total ε (cutGauge φ x * max (P.height x) c)).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h, h'⟩

/-- The two parts meet in the copies of the sheet. -/
theorem cornerCut_inter_side :
    (P.cornerCut φ c ε false).side ∩ (P.cornerCut φ c ε true).side =
      P.side ∩ {x | cutGauge φ x * max (P.height x) c = ε} := by
  ext x
  exact ⟨fun h => ⟨h.1.1, le_antisymm h.2.2 h.1.2⟩,
    fun h => ⟨⟨h.1, h.2.ge⟩, ⟨h.1, h.2.le⟩⟩⟩

/-- On the edge the parts are read by the gauge. -/
theorem mul_max_height_of_mem_edge (hc : 0 ≤ c) (hx : x ∈ P.edge) :
    cutGauge φ x * max (P.height x) c = cutGauge φ x * c := by
  rw [show P.height x = 0 from hx, max_eq_right hc]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A level in position has collars that keep it. -/
theorem IsLevelPosition.exists_collar (hpos : P.IsLevelPosition φ z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) (hφ : P.IsSheet φ) :
    ∃ C : CutCollar P φ, KeepsLevel C z r :=
  have ⟨C, h1, h2, h3⟩ := hφ.exists_cutCollar_level hz hpos.level.transverse hpos.rim_transverse
    hpos.sutures_transverse hpos.off_triple
  ⟨C, h1, h2, h3⟩

end Piece

namespace CutCollar

open Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} (C : CutCollar P φ)

/-- A line of the window through a suture is in the sutures. -/
theorem sign_window_eq_zero_iff (l : P.rim φ) (s : Ioo (-1 : ℝ) 1) :
    P.sign (C.window (l, s)).1 = 0 ↔ P.sign l.1 = 0 := by
  rcases lt_or_ge |P.sign l.1| C.margin with h | h
  · rw [C.sign_window_eq l s h]
  have hm := C.margin_pos
  rcases le_abs'.1 h with h' | h'
  · have := C.sign_window_le l s h'
    exact iff_of_false (by linarith) (by linarith)
  · have := C.margin_le_sign_window l s h'
    exact iff_of_false (by linarith) (by linarith)

/-- The window misses the filled sutures. -/
theorem window_notMem_filled (hφ : P.IsSheet φ) (p : P.rim φ × Ioo (-1 : ℝ) 1) :
    (C.window p).1 ∉ P.filled := fun hf => by
  obtain ⟨l, s⟩ := p
  have hl : P.sign l.1 = 0 := (C.sign_window_eq_zero_iff l s).1 (P.filled_subset hf).2
  let γ : Ioo (-1 : ℝ) 1 → N := fun u => (C.window (l, u)).1
  have hγ : Continuous γ := continuous_subtype_val.comp
    (C.isOpenEmbedding_window.continuous.comp (continuous_const.prodMk continuous_id))
  have : PreconnectedSpace (Ioo (-1 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  have := (isPreconnected_range hγ).subset_connectedComponentIn ⟨s, rfl⟩
    (F := {y | P.height y = 0 ∧ P.sign y = 0}) fun y ⟨u, hu⟩ =>
      hu ▸ ⟨(C.window (l, u)).2, (C.sign_window_eq_zero_iff l u).2 hl⟩
  have hmem := P.filled_components _ hf (this ⟨⟨0, by norm_num⟩, rfl⟩)
  rw [show γ ⟨0, by norm_num⟩ = l.1 from C.window_zero l] at hmem
  exact hφ.ne_one_of_filled _ hmem l.2.2

namespace Bounds.IsThin

variable {C} {B : C.Bounds} {c ε : ℝ} (hB : B.IsThin c ε)
include hB

/-- A point of the edge of gauge at most `ε / c` is in the window. -/
theorem mem_range_window_of_le {x : P.edge} (hx : cutGauge φ x.1 ≤ ε / c) :
    x ∈ range C.window :=
  by_contra fun h => (hB.div_lt_cutGauge h).not_ge hx

/-- Below twice the small height the collar of the cornered cut lies over the middle of the
window. -/
theorem exists_eq_window {y : N} (hy : y ∈ (P.cornerCut φ c ε true).side)
    (hc : P.height y < 2 * c) :
    ∃ l s t, 0 ≤ t.1 ∧ C.collar (C.window (l, s), t) = y ∧
      cutGauge φ (C.window (l, s)).1 ≤ ε / c := by
  obtain ⟨hy0, hyg⟩ := hy
  have hcpos := hB.height_pos
  obtain ⟨⟨x, t⟩, rfl⟩ := C.mem_range_collar y hy0 (by linarith [hB.height_lt_depth])
  have ht : 0 ≤ t.1 := by
    have h0 : 0 ≤ P.height (C.collar (x, t)) := hy0
    rw [C.height_collar] at h0
    exact nonneg_of_mul_nonneg_right h0 C.depth_pos
  have hg : cutGauge φ (C.collar (x, t)) ≤ ε / c := by
    rw [le_div_iff₀ hcpos]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (Complex.normSq_nonneg _)).trans hyg
  have hxw : x ∈ range C.window := by_contra fun hx => by
    have h1 := C.gauge_collar x t hx ht
    rw [le_div_iff₀ hcpos] at hg
    nlinarith [hB.width_height, hB.width_pos, mul_le_mul_of_nonneg_right h1 hcpos.le]
  obtain ⟨⟨l, s⟩, rfl⟩ := hxw
  refine ⟨l, s, t, ht, rfl, ?_⟩
  have he : cutGauge φ (C.collar (C.window (l, s), t)) = cutGauge φ (C.window (l, s)).1 := by
    simp only [cutGauge, C.apply_collar l s t ht]
  exact he ▸ hg

end Bounds.IsThin

end CutCollar

end Canon.Sutured

end
