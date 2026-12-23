import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Insert
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.ModelArcs
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Realises
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.StarSlam

/-!
# The surgery of an upright tree in the coordinates of its leaf

Seen in the coordinates of the chart of its special leaf, an upright tree that realises a motion
leaves behind a map of space and two closed sets: the region of the tree and the cores of the
surgery. Over the column of the leaf the region is the box of the leaf and the cores are the
hairpin.

## Main definitions

* `Canon.Clasper.LeafModel`: these data;
* `Canon.Clasper.LeafModel.moved`: curves with the motion in the place of the lines through the
  tree;
* `Canon.Clasper.LeafModel.grownCores`, `Canon.Clasper.LeafModel.grownMap`: the cores after
  growing at the leaf and the map followed by one that slams the new edges.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.Clasper

open UnknotTube (V)
open PlaneMotion (shadow MeetsInLines IsTracks slabConj)
open ClasperModels (starEdge)

/-- The column over the leaf in its own coordinates. -/
def leafColumn : Set ℂ := {w | w.re ∈ Icc (-49 / 10 : ℝ) 3 ∧ |w.im| ≤ 3}

/-- The rectangle of the leaf with the column and the strip from it towards negative `y`. -/
def leafClearing : Set ℂ :=
  {w | w.re ∈ Icc (-3 : ℝ) 6 ∧ |w.im| ≤ 2 ∨ w.re ∈ Icc (-49 / 10 : ℝ) 3 ∧ w.im ≤ 3}

/-- The map that an upright tree realising `F` on the points `S` leaves in the coordinates of its
leaf, where it stands between the heights `lo` and `hi`. -/
structure LeafModel where
  /-- The surgery map. -/
  psi : V → V
  /-- The region of the tree. -/
  region : Set V
  /-- The cores of the surgery. -/
  cores : Set V
  /-- The plan of the tree. -/
  C : Set ℂ
  /-- The points at the other leaves. -/
  S : Set ℂ
  /-- The motion realised. -/
  F : PlaneMotion
  /-- The bottom of the tree. -/
  lo : ℝ
  /-- The top of the tree. -/
  hi : ℝ
  /-- The enlargement of the box in which the tree grows. -/
  δ : ℝ
  delta_mem : δ ∈ Ioo (0 : ℝ) (1 / 2)
  lo_lt : lo < -2 - δ
  lt_hi : 2 + δ < hi
  isCompact_C : IsCompact C
  subset_interior : S ∪ leafColumn ⊆ interior C
  isClosed_region : IsClosed region
  isClosed_cores : IsClosed cores
  cores_subset : cores ⊆ region
  region_subset : ∀ p ∈ region, shadow p ∈ C ∧ p 2 ∈ Ioo lo hi
  column_subset : ∀ p ∈ region, shadow p ∈ leafColumn → p ∈ slab
  cores_column : ∀ p ∈ cores, shadow p ∈ leafColumn → p 0 ≤ 2 → p ∈ hairpin
  psi_eq : ∀ p ∉ region, psi p = p
  contDiffOn_psi : ContDiffOn ℝ ∞ psi coresᶜ
  injOn_psi : InjOn psi coresᶜ
  injective_fderiv_psi : ∀ p ∈ coresᶜ, Injective (fderiv ℝ psi p)
  supportedIn : F.SupportedIn (C \ {w | w.re ∈ Icc (-3 : ℝ) 6 ∧ |w.im| ≤ 2})
  side_back : ∀ b ∈ Ioo (-3 : ℝ) (-5 / 2), F.toFun 1 ⟨0, b⟩ = ⟨0, b⟩
  others_back : ∀ w ∈ S, F.toFun 1 w = w
  others_outside : Disjoint S leafClearing
  others_avoid : ∀ p ∈ cores, shadow p ∉ S
  surgery : ∀ P : Set ℂ, P ⊆ S ∪ {w | w.re ∈ Ioo (-1 / 2 : ℝ) 4 ∧ w.im = 0}
      ∪ {w | w.re = 0 ∧ w.im ∈ Ioo (-3 : ℝ) (-5 / 2)} → S ⊆ P →
    ∀ (K : Knot) (h : MeetsInLines K C P) (hγ : IsTracks C P F.tracks),
      ∃ K' : Knot, K'.curve = slabConj lo hi psi ∘ K.curve ∧
        K'.IsotopicNear (PlaneMotion.slab C) (h.insert hγ)

namespace LeafModel

variable (M : LeafModel)

/-- The cores after growing at the leaf: the old ones and the four ovals of the new edges. -/
def grownCores : Set V :=
  M.cores ∪ boxSqueeze M.δ '' ⋃ x : Fin 2 × Bool, starEdge x.1.succ '' oval x.2

open Classical in
/-- The curves with the motion in the place of their vertical parts where the tree stands. -/
def moved (c : ℂ → ℝ → V) (q : ℂ) (u : ℝ) : V :=
  if shadow (c q u) ∈ M.C ∧ c q u 2 ∈ Icc M.lo M.hi then
    PlaneMotion.point (M.F.toFun ((c q u 2 - M.lo) / (M.hi - M.lo)) (shadow (c q u))) (c q u 2)
  else c q u

/-- The map of the model after a map `χ` given in the coordinates of the star. -/
def grownMap (χ : V → V) : V → V :=
  M.psi ∘ Function.extend (boxSqueeze M.δ) (boxSqueeze M.δ ∘ χ) id

end LeafModel

end Canon.Clasper
