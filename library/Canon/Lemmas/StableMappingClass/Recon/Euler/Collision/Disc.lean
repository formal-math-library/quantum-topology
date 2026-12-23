/-
Smooth curves with a disc at a mark, and a further point in the disc.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Deformation

/-!
# A point in the disc at a mark

A smooth curve with a coordinate disc of radius `2` at a mark gets one more mark at any other
point of that disc.  Nearby such curves are compared by maps of small dilatation that respect the
marks and the coordinates of the discs.

## Main definitions

* `StableMappingClass.Recon.DiscCurve g n i`, `DiscCurve.addPoint`.
* `DiscCurve.IsDiscMap`: almost conformal maps respecting marks and discs.
-/

open Set Function Filter Topology Metric StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

/-- A smooth curve with a coordinate disc of radius `2` centred at its `i`-th mark and free of
the other marks. -/
structure DiscCurve (g n : ℕ) (i : Fin n) where
  /-- The curve. -/
  curve : StableNodalCurve g n
  nodes_eq : curve.nodes = 0
  /-- The coordinate. -/
  chart : OpenPartialHomeomorph curve.carrier ℂ
  chart_mem : chart ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω curve.carrier
  mark_mem : curve.mark i ∈ chart.source
  chart_mark : chart (curve.mark i) = 0
  closedBall_subset : closedBall 0 2 ⊆ chart.target
  mark_notMem : ∀ j ≠ i, curve.mark j ∉ chart.symm '' closedBall 0 2

namespace DiscCurve

variable {g n : ℕ} {i : Fin n} (D : DiscCurve g n i)

/-- The point of the disc with the given coordinate. -/
def point (t : ℂ) : D.curve.carrier := D.chart.symm t

/-- The centre is the mark. -/
theorem point_zero : D.point 0 = D.curve.mark i := by
  rw [point, ← D.chart_mark, D.chart.left_inv D.mark_mem]

/-- A point of the disc has its coordinate. -/
theorem chart_point {t : ℂ} (ht : ‖t‖ ≤ 2) :
    D.point t ∈ D.chart.source ∧ D.chart (D.point t) = t :=
  have h := D.closedBall_subset (mem_closedBall_zero_iff.2 ht)
  ⟨D.chart.map_target h, D.chart.right_inv h⟩

/-- The other points of the disc are no marks. -/
theorem point_ne_mark {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ ≤ 2) (j : Fin n) :
    D.point t ≠ D.curve.mark j := fun h => by
  rcases eq_or_ne j i with rfl | hj
  · exact ht0 (by rw [← (D.chart_point ht).2, h, D.chart_mark])
  · exact D.mark_notMem j hj ⟨t, mem_closedBall_zero_iff.2 ht, h⟩

/-- The curve with a further mark at a point of the disc. -/
@[reducible] def addPoint (t : ℂ) (ht0 : t ≠ 0) (ht : ‖t‖ ≤ 2) : StableNodalCurve g (n + 1) where
  carrier := D.curve.carrier
  compactSpace := D.curve.compactSpace
  nodes := D.curve.nodes
  node := D.curve.node
  mark := Fin.snoc D.curve.mark (D.point t)
  injective_branch := D.curve.injective_branch
  injective_mark := Fin.snoc_injective_iff.2
    ⟨D.curve.injective_mark, fun ⟨j, hj⟩ => D.point_ne_mark ht0 ht j hj.symm⟩
  mark_ne_branch _ p := (Fin.cast D.nodes_eq p.1).elim0
  connected := D.curve.connected
  genus_eq := D.curve.genus_eq
  stable x hx := (D.curve.stable x hx).trans <| add_le_add_left (Nat.card_le_card_of_injective
    (fun j => ⟨j.1.castSucc, by simpa using j.2⟩)
    fun _ _ h => Subtype.ext (Fin.castSucc_injective n (congrArg Subtype.val h))) _

variable {D}

/-- A map of curves with discs: an almost conformal homeomorphism carrying marks to marks and
points of the disc to the points with the same coordinates. -/
def IsDiscMap {D D' : DiscCurve g n i} (ε : ℝ) (H : D.curve.carrier ≃ₜ D'.curve.carrier) :
    Prop :=
  ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 H ∧ HasDilatationLE H univ ε ∧
    (∀ j, H (D.curve.mark j) = D'.curve.mark j) ∧ ∀ t : ℂ, ‖t‖ ≤ 2 → H (D.point t) = D'.point t

end DiscCurve

end StableMappingClass.Recon
