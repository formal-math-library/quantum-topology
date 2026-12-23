import Canon.Other.Proofs.Floer.Heegaard.CurveSystem
import Canon.Other.Proofs.Floer.Heegaard.Domain

/-!
# The darts of a transverse curve system

A dart is a crossing with one of its four quadrants, numbered by a chosen crossing chart. It has
a region; the corner sum of a region at a crossing counts its darts there. A quadrant is named
also by the signs of the coordinates along and across one of the two axes.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.dartRegion`: the region of a dart;
* `Canon.Floer.Heegaard.CurveSystem.cornerSum_regionChain`: corners are darts;
* `Canon.Floer.Heegaard.CurveSystem.mem_regionSet_dartRegion`: the points of the quadrant near
  the crossing are in the region of the dart.
-/

open Set Function
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.CurveSystem

variable {S : Type*} [TopologicalSpace S] {m k : ℕ} {H : CurveSystem S m k}

/-- A point is in a region when it is off the curves and its component is that region. -/
theorem mem_regionSet {z : S} {R : H.Region} :
    z ∈ H.regionSet R ↔ ∃ h : z ∈ H.complement, ConnectedComponents.mk ⟨z, h⟩ = R :=
  ⟨by rintro ⟨⟨z, h⟩, hR, rfl⟩; exact ⟨h, hR⟩, fun ⟨h, hR⟩ => ⟨⟨z, h⟩, hR, rfl⟩⟩

theorem regionSet_subset_complement (R : H.Region) : H.regionSet R ⊆ H.complement :=
  fun _ hz => (mem_regionSet.1 hz).1

/-- Different regions are disjoint. -/
theorem eq_of_mem_regionSet {z : S} {R R' : H.Region} (h : z ∈ H.regionSet R)
    (h' : z ∈ H.regionSet R') : R = R' := by
  obtain ⟨_, rfl⟩ := mem_regionSet.1 h
  obtain ⟨_, rfl⟩ := mem_regionSet.1 h'
  rfl

/-- A connected set off the curves lies in one region. -/
theorem subset_regionSet_of_isPreconnected {T : Set S} (hT : IsPreconnected T)
    (hsub : T ⊆ H.complement) {z : S} (hz : z ∈ T) {R : H.Region} (hR : z ∈ H.regionSet R) :
    T ⊆ H.regionSet R := by
  intro y hy
  obtain ⟨h, rfl⟩ := mem_regionSet.1 hR
  refine mem_regionSet.2 ⟨hsub hy, ?_⟩
  rw [ConnectedComponents.coe_eq_coe']
  have hT' : IsPreconnected (Subtype.val ⁻¹' T : Set H.complement) := by
    rwa [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right hsub]
  exact hT'.subset_connectedComponent (x := ⟨z, h⟩) hz
    (show (⟨y, hsub hy⟩ : H.complement) ∈ Subtype.val ⁻¹' T from hy)

/-- The curves of one of the two families: alpha for `true`, beta for `false`. -/
def circle (H : CurveSystem S m k) : Bool → Fin m → Set S
  | true => H.alpha
  | false => H.beta

/-- The union of one of the two families of curves. -/
def circleUnion (H : CurveSystem S m k) (a : Bool) : Set S := ⋃ i, H.circle a i

omit [TopologicalSpace S] in
theorem mem_crossings_iff {z : S} (a : Bool) :
    z ∈ H.crossings ↔ z ∈ H.circleUnion a ∧ z ∈ H.circleUnion !a := by
  cases a
  · exact and_comm
  · exact Iff.rfl

omit [TopologicalSpace S] in
theorem mem_complement_iff {z : S} (a : Bool) :
    z ∈ H.complement ↔ z ∉ H.circleUnion a ∧ z ∉ H.circleUnion !a := by
  cases a <;> simp [complement, circleUnion, circle, alphaUnion, betaUnion, and_comm]

omit [TopologicalSpace S] in
/-- A point on the curves is on a curve of one of the families. -/
theorem exists_circleUnion_of_notMem_complement {y : S} (hy : y ∉ H.complement) :
    ∃ a, y ∈ H.circleUnion a := by
  by_contra! h
  exact hy ((mem_complement_iff true).2 ⟨h true, h false⟩)

omit [TopologicalSpace S] in
theorem notMem_complement_of_crossing (p : H.crossings) : (p : S) ∉ H.complement :=
  fun h => ((mem_complement_iff true).1 h).1 ((mem_crossings_iff true).1 p.2).1

/-- The quadrant with the given signs along and across the axis of a family, the axis of beta
being turned to the horizontal one by a quarter turn. -/
def quad : Bool → Bool → Bool → Fin 4
  | true, true, true => 0
  | true, false, true => 1
  | true, false, false => 2
  | true, true, false => 3
  | false, true, true => 1
  | false, false, true => 2
  | false, false, false => 3
  | false, true, false => 0

/-- The quadrant on the other side of the axis of a family. -/
def flipSide : Bool → Fin 4 → Fin 4
  | true => ![3, 2, 1, 0]
  | false => ![1, 0, 3, 2]

theorem quad_not : ∀ a σ v, quad a σ (!v) = flipSide a (quad a σ v) := by decide

theorem quad_not_left : ∀ a σ v, quad a (!σ) v = flipSide (!a) (quad a σ v) := by decide

theorem exists_quad_eq : ∀ a q, ∃ σ v, quad a σ v = q := by decide

theorem quad_injective : ∀ a σ v σ' v', quad a σ v = quad a σ' v' → σ = σ' ∧ v = v' := by decide

theorem flipSide_flipSide : ∀ a q, flipSide a (flipSide a q) = q := by decide

theorem flipSide_comm : ∀ q, flipSide true (flipSide false q) = flipSide false (flipSide true q) :=
  by decide

theorem flipSide_ne : ∀ a q, flipSide a q ≠ q := by decide

/-- The parity of a quadrant changes across each axis. -/
theorem flipSide_mod_two : ∀ a q, (flipSide a q : Fin 4).val % 2 ≠ q.val % 2 := by decide

theorem isOpen_openQuadrant (q : Fin 4) : IsOpen (openQuadrant q) :=
  (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).mul continuous_const)).inter
    (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 1).mul continuous_const))

theorem eq_of_mem_openQuadrant {v : EuclideanSpace ℝ (Fin 2)} {q q' : Fin 4}
    (h : v ∈ openQuadrant q) (h' : v ∈ openQuadrant q') : q = q' := by
  obtain ⟨h0, h1⟩ := h
  obtain ⟨h0', h1'⟩ := h'
  fin_cases q <;> fin_cases q' <;> simp [quadrant] at h0 h1 h0' h1' ⊢ <;> linarith

theorem exists_mem_openQuadrant {v : EuclideanSpace ℝ (Fin 2)} (h0 : v 0 ≠ 0) (h1 : v 1 ≠ 0) :
    ∃ q, v ∈ openQuadrant q := by
  rcases lt_or_gt_of_ne h0 with h0 | h0 <;> rcases lt_or_gt_of_ne h1 with h1 | h1
  exacts [⟨2, by simp [openQuadrant, quadrant, h0, h1]⟩,
    ⟨1, by simp [openQuadrant, quadrant, h0, h1]⟩, ⟨3, by simp [openQuadrant, quadrant, h0, h1]⟩,
    ⟨0, by simp [openQuadrant, quadrant, h0, h1]⟩]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : ManifoldOrientation (𝓡 2) S}

/-- A dart: a crossing and one of its four quadrants. -/
abbrev Dart (H : CurveSystem S m k) := H.crossings × Fin 4

/-- The dart at the same crossing on the other side of the axis of a family. -/
def flipDart (H : CurveSystem S m k) (a : Bool) (d : H.Dart) : H.Dart := (d.1, flipSide a d.2)

/-- The crossing chart which numbers the quadrants at a crossing; it is the one used by
`cornerSum`. -/
noncomputable def dartChart (hT : H.IsTransverse o) (p : H.crossings) : H.CrossingChart o p :=
  (hT p p.2).some

/-- The region of a dart. -/
noncomputable def dartRegion (hT : H.IsTransverse o) (d : H.Dart) : H.Region :=
  ConnectedComponents.mk ⟨(dartChart hT d.1).chart.symm (quadrant d.2),
    (dartChart hT d.1).symm_mem_complement (by generalize d.2 = q; fin_cases q <;> simp [quadrant])
      (by generalize d.2 = q; fin_cases q <;> simp [quadrant])⟩

theorem quadrantMult_dartChart (hT : H.IsTransverse o) (φ : H.Chain) (d : H.Dart) :
    H.quadrantMult o (dartChart hT d.1) φ d.2 = φ (dartRegion hT d) := by
  rw [quadrantMult, mult, dif_pos]
  rfl

/-- The part of the quadrant of a dart in the chart lies in the region of the dart. -/
theorem mem_regionSet_dartRegion (hT : H.IsTransverse o) (d : H.Dart) {z : S}
    (hz : z ∈ (dartChart hT d.1).chart.source)
    (hq : (dartChart hT d.1).chart z ∈ openQuadrant d.2) :
    z ∈ H.regionSet (dartRegion hT d) := by
  set c := dartChart hT d.1
  have hne : ∀ v ∈ openQuadrant d.2, v 0 ≠ 0 ∧ v 1 ≠ 0 := fun v hv =>
    ⟨fun h => by simp [openQuadrant, h] at hv, fun h => by simp [openQuadrant, h] at hv⟩
  have hsub : c.chart.symm '' openQuadrant d.2 ⊆ H.complement := by
    rintro _ ⟨v, hv, rfl⟩
    exact c.symm_mem_complement (hne v hv).1 (hne v hv).2
  refine subset_regionSet_of_isPreconnected
    ((convex_openQuadrant d.2).isPreconnected.image _ c.continuous_symm.continuousOn) hsub
    ⟨_, quadrant_mem_openQuadrant d.2, rfl⟩ ?_ ⟨_, hq, c.chart.left_inv hz⟩
  exact mem_regionSet.2 ⟨_, rfl⟩

theorem cornerSum_regionChain [DecidableEq H.Region] (hT : H.IsTransverse o) (R : H.Region)
    (p : H.crossings) :
    H.cornerSum o (H.regionChain R) p =
      (Finset.univ.filter fun q => dartRegion hT (p, q) = R).card := by
  rw [cornerSum_eq (dartChart hT p), Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [quadrantMult_dartChart hT _ (p, q), regionChain]
  congr 1

/-- The balance at a crossing of a 2-chain without vertex boundary. -/
theorem sub_flipDart_eq (hT : H.IsTransverse o) {φ : H.Chain}
    (hφ : ∀ p ∈ H.crossings, H.alphaVertexBoundary o φ p = 0) (d : H.Dart) :
    φ (dartRegion hT d) - φ (dartRegion hT (H.flipDart true d)) =
      φ (dartRegion hT (H.flipDart false d)) -
        φ (dartRegion hT (H.flipDart true (H.flipDart false d))) := by
  obtain ⟨p, q⟩ := d
  have h := hφ p p.2
  rw [alphaVertexBoundary_eq (dartChart hT p), quadrantMult_dartChart hT φ (p, 0),
    quadrantMult_dartChart hT φ (p, 1), quadrantMult_dartChart hT φ (p, 2),
    quadrantMult_dartChart hT φ (p, 3)] at h
  fin_cases q <;> simp [flipDart, flipSide] <;> omega

end Canon.Floer.Heegaard.CurveSystem
