/-
Pointed Heegaard diagrams: first properties of crossing charts, polygons, nice diagrams and
admissible diagrams.
-/
import Canon.Lemmas.Manifold3.CrossingChart
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Pointed Heegaard diagrams: first properties

## Main results

* `Manifold3.isPointedHeegaardDiagram_one_iff`: a pointed Heegaard diagram with one basepoint is
  a Heegaard diagram whose circles cross transversally, with a basepoint off the circles.
* `Manifold3.not_isCrossingChart_self`: a set does not cross itself.
* `Manifold3.IsPolygonRegion.not_isCompact`, `Manifold3.IsPolygonRegion.eq_zero_of_inter_eq_empty`,
  `Manifold3.IsPolygonRegion.corners_eq`: a polygon is not compact, without crossings it has no
  corner, and its number of corners is determined by the region.
* `Manifold3.IsNiceDiagram.mono`, `Manifold3.IsAdmissibleDiagram.mono`: more basepoints keep a
  diagram nice and admissible.
* `Manifold3.not_isAdmissibleDiagram_empty`: without basepoints a diagram is not admissible.
* `Manifold3.IsAdmissibleDiagram.not_disjoint_upper_component`: in an admissible diagram every
  piece of the surface cut along the upper circles holds a basepoint.
-/

open Set Topology Metric

namespace Manifold3

/-! ### Sets of circles -/

section CircleSet

variable {M : Type*} {ι : Type*} {γ : ι → Circle → M}

theorem mem_circleSet {p : M} : p ∈ circleSet γ ↔ ∃ i u, γ i u = p := by
  simp [circleSet]

theorem circleSet_of_isEmpty [IsEmpty ι] (γ : ι → Circle → M) : circleSet γ = ∅ :=
  iUnion_of_empty _

theorem circleSet_eq_range_uncurry (γ : ι → Circle → M) :
    circleSet γ = range (Function.uncurry γ) := by
  ext p
  simp [circleSet]

end CircleSet

variable {M : Type*} [TopologicalSpace M]

/-! ### Connected components -/

/-- A set is connected as soon as one of its points lies in the component of every point. -/
theorem isConnected_of_forall_mem_connectedComponentIn {F : Set M} {y : M} (hy : y ∈ F)
    (h : ∀ x ∈ F, y ∈ connectedComponentIn F x) : IsConnected F := by
  have hF : connectedComponentIn F y = F := by
    refine Subset.antisymm (connectedComponentIn_subset F y) fun x hx => ?_
    rw [← connectedComponentIn_eq (h x hx)]
    exact mem_connectedComponentIn hx
  rw [← hF]
  exact isConnected_connectedComponentIn_iff.2 hy

/-- A connected component of a compact set is compact. -/
theorem isCompact_connectedComponentIn {F : Set M} (hF : IsCompact F) (y : M) :
    IsCompact (connectedComponentIn F y) := by
  by_cases hy : y ∈ F
  · have : CompactSpace F := isCompact_iff_compactSpace.1 hF
    rw [connectedComponentIn_eq_image hy]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  · rw [connectedComponentIn_eq_empty hy]
    exact isCompact_empty

/-! ### Crossing charts -/

section CrossingChart

variable {S A B : Set M} {p : M} {c : OpenPartialHomeomorph S ℂ}

theorem IsCrossingChart.target_eq (h : IsCrossingChart S A B p c) : c.target = ball 0 1 :=
  h.1

theorem IsCrossingChart.symm_zero (h : IsCrossingChart S A B p c) :
    ((c.symm 0 : S) : M) = p :=
  h.2.1

theorem IsCrossingChart.mem_lower_iff (h : IsCrossingChart S A B p c) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ((c.symm z : S) : M) ∈ A ↔ z.im = 0 :=
  (h.2.2 z hz).1

theorem IsCrossingChart.mem_upper_iff (h : IsCrossingChart S A B p c) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ((c.symm z : S) : M) ∈ B ↔ z.re = 0 :=
  (h.2.2 z hz).2

/-- The centre of a crossing chart is a point of the surface. -/
theorem IsCrossingChart.mem_surface (h : IsCrossingChart S A B p c) : p ∈ S :=
  h.symm_zero ▸ (c.symm 0).2

/-- The centre of a crossing chart is a point of the first set. -/
theorem IsCrossingChart.mem_lower (h : IsCrossingChart S A B p c) : p ∈ A := by
  rw [← h.symm_zero]
  exact (h.mem_lower_iff (mem_ball_self one_pos)).2 Complex.zero_im

/-- The centre of a crossing chart is a point of the second set. -/
theorem IsCrossingChart.mem_upper (h : IsCrossingChart S A B p c) : p ∈ B := by
  rw [← h.symm_zero]
  exact (h.mem_upper_iff (mem_ball_self one_pos)).2 Complex.zero_re

/-- A set does not cross itself: there is no crossing chart for a set and the same set. -/
theorem not_isCrossingChart_self : ¬ IsCrossingChart S A A p c := by
  intro h
  have hz : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real]
    norm_num
  have h1 := (h.mem_lower_iff hz).2 (Complex.ofReal_im _)
  have h2 := (h.mem_upper_iff hz).1 h1
  rw [Complex.ofReal_re] at h2
  norm_num at h2

/-- The quarter `0` of the unit disc: the first quadrant. -/
theorem mem_sector_zero_iff (z : ℂ) :
    z ∈ HeegaardFloer.sector 0 ↔ ‖z‖ < 1 ∧ 0 < z.re ∧ 0 < z.im := by
  simp [HeegaardFloer.sector]

/-- The quarter `1` of the unit disc: the second quadrant. -/
theorem mem_sector_one_iff (z : ℂ) :
    z ∈ HeegaardFloer.sector 1 ↔ ‖z‖ < 1 ∧ z.re < 0 ∧ 0 < z.im := by
  have : (1 : ZMod 4).val = 1 := rfl
  simp [HeegaardFloer.sector, this, and_comm]

/-- The quarter `2` of the unit disc: the third quadrant. -/
theorem mem_sector_two_iff (z : ℂ) :
    z ∈ HeegaardFloer.sector 2 ↔ ‖z‖ < 1 ∧ z.re < 0 ∧ z.im < 0 := by
  have : (2 : ZMod 4).val = 2 := rfl
  simp [HeegaardFloer.sector, this, pow_two]

/-- The quarter `3` of the unit disc: the fourth quadrant. -/
theorem mem_sector_three_iff (z : ℂ) :
    z ∈ HeegaardFloer.sector 3 ↔ ‖z‖ < 1 ∧ 0 < z.re ∧ z.im < 0 := by
  have : (3 : ZMod 4).val = 3 := rfl
  simp [HeegaardFloer.sector, this, pow_succ, and_comm]

/-- The inverse of a crossing chart maps a convex part of the unit disc whose image misses a set
`T` into one connected component of the surface without `T`. -/
theorem IsCrossingChart.mem_connectedComponentIn_of_convex (h : IsCrossingChart S A B p c)
    {D : Set ℂ} (hD : Convex ℝ D) (hDb : D ⊆ ball 0 1) {T : Set M}
    (hT : ∀ y ∈ D, ((c.symm y : S) : M) ∉ T) {z z' : ℂ} (hz : z ∈ D) (hz' : z' ∈ D) :
    ((c.symm z' : S) : M) ∈ connectedComponentIn (S \ T) (c.symm z : S) := by
  have hc : ContinuousOn (fun y => ((c.symm y : S) : M)) D :=
    continuous_subtype_val.comp_continuousOn
      (c.symm.continuousOn.mono (hDb.trans h.target_eq.symm.subset))
  have hpre : IsPreconnected ((fun y => ((c.symm y : S) : M)) '' D) := hD.isPreconnected.image _ hc
  have hsub : (fun y => ((c.symm y : S) : M)) '' D ⊆ S \ T := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(c.symm y).2, hT y hy⟩
  exact hpre.subset_connectedComponentIn (mem_image_of_mem _ hz) hsub (mem_image_of_mem _ hz')

/-- Two points of a crossing chart on the same side of the imaginary axis lie in one component
of the surface without the second set. -/
theorem IsCrossingChart.mem_connectedComponentIn_upper (h : IsCrossingChart S A B p c)
    {z z' : ℂ} (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1) (hre : 0 < z.re * z'.re) :
    ((c.symm z' : S) : M) ∈ connectedComponentIn (S \ B) (c.symm z : S) := by
  have hlin : IsLinearMap ℝ fun y : ℂ => y.re * z.re :=
    ⟨fun x y => by simp [add_mul], fun a x => by simp [mul_assoc]⟩
  have hz0 : z.re ≠ 0 := fun h0 => by simp [h0] at hre
  refine h.mem_connectedComponentIn_of_convex
    (D := ball (0 : ℂ) 1 ∩ {y : ℂ | 0 < y.re * z.re})
    ((convex_ball 0 1).inter (convex_halfSpace_gt hlin 0)) inter_subset_left (fun y hy hB => ?_)
    ⟨mem_ball_zero_iff.2 hz, mul_self_pos.2 hz0⟩
    ⟨mem_ball_zero_iff.2 hz', show 0 < z'.re * z.re by rw [mul_comm]; exact hre⟩
  have hy0 : y.re = 0 := (h.mem_upper_iff hy.1).1 hB
  have hy2 : 0 < y.re * z.re := hy.2
  simp [hy0] at hy2

/-- Two points of a crossing chart on the same side of the real axis lie in one component of
the surface without the first set. -/
theorem IsCrossingChart.mem_connectedComponentIn_lower (h : IsCrossingChart S A B p c)
    {z z' : ℂ} (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1) (him : 0 < z.im * z'.im) :
    ((c.symm z' : S) : M) ∈ connectedComponentIn (S \ A) (c.symm z : S) := by
  have hlin : IsLinearMap ℝ fun y : ℂ => y.im * z.im :=
    ⟨fun x y => by simp [add_mul], fun a x => by simp [mul_assoc]⟩
  have hz0 : z.im ≠ 0 := fun h0 => by simp [h0] at him
  refine h.mem_connectedComponentIn_of_convex
    (D := ball (0 : ℂ) 1 ∩ {y : ℂ | 0 < y.im * z.im})
    ((convex_ball 0 1).inter (convex_halfSpace_gt hlin 0)) inter_subset_left (fun y hy hA => ?_)
    ⟨mem_ball_zero_iff.2 hz, mul_self_pos.2 hz0⟩
    ⟨mem_ball_zero_iff.2 hz', show 0 < z'.im * z.im by rw [mul_comm]; exact him⟩
  have hy0 : y.im = 0 := (h.mem_lower_iff hy.1).1 hA
  have hy2 : 0 < y.im * z.im := hy.2
  simp [hy0] at hy2

end CrossingChart

/-! ### Pointed Heegaard diagrams -/

section Pointed

variable [T2Space M] {g k : ℕ} {H₁ H₂ : Set M}

/-- Without basepoints nothing is a pointed Heegaard diagram. -/
theorem not_isPointedHeegaardDiagram_zero {α β : Fin (g + 0 - 1) → Circle → M} {w : Fin 0 → M} :
    ¬ IsPointedHeegaardDiagram g 0 H₁ H₂ α β w :=
  fun h => lt_irrefl 0 h.basepoint_pos

/-- A pointed Heegaard diagram with one basepoint is a Heegaard diagram whose lower and upper
circles cross transversally, together with a point of the Heegaard surface off the circles. -/
theorem isPointedHeegaardDiagram_one_iff {α β : Fin g → Circle → M} {w : Fin 1 → M} :
    IsPointedHeegaardDiagram g 1 H₁ H₂ α β w ↔
      IsHeegaardDiagram g H₁ H₂ α β ∧
        (∀ p ∈ circleSet α ∩ circleSet β,
          ∃ c, IsCrossingChart (H₁ ∩ H₂) (circleSet α) (circleSet β) p c) ∧
        w 0 ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β) := by
  constructor
  · intro h
    have hw := h.basepoint_mem 0
    refine ⟨⟨h.isHeegaardSplitting, h.lower_isEmbedding, h.upper_isEmbedding, h.lower_subset,
      h.upper_subset, h.lower_disjoint, h.upper_disjoint, h.lower_bounds, h.upper_bounds, ?_, ?_⟩,
      h.transverse, hw⟩
    · refine isConnected_of_forall_mem_connectedComponentIn (y := w 0)
        ⟨hw.1, fun hA => hw.2 (Or.inl hA)⟩ fun x hx => ?_
      obtain ⟨i, hi, -⟩ := h.lower_component x hx
      rwa [Subsingleton.elim i 0] at hi
    · refine isConnected_of_forall_mem_connectedComponentIn (y := w 0)
        ⟨hw.1, fun hB => hw.2 (Or.inr hB)⟩ fun x hx => ?_
      obtain ⟨i, hi, -⟩ := h.upper_component x hx
      rwa [Subsingleton.elim i 0] at hi
  · rintro ⟨hD, ht, hw⟩
    refine ⟨hD.isHeegaardSplitting, hD.lower_isEmbedding, hD.upper_isEmbedding,
      hD.lower_subset, hD.upper_subset, hD.lower_disjoint, hD.upper_disjoint, hD.lower_bounds,
      hD.upper_bounds, ht, one_pos, Function.injective_of_subsingleton w, fun i => ?_,
      fun x hx => ?_, fun x hx => ?_⟩
    · rwa [Subsingleton.elim i 0]
    · refine ⟨0, ?_, fun j _ => Subsingleton.elim j 0⟩
      have hc : connectedComponentIn ((H₁ ∩ H₂) \ circleSet α) x = (H₁ ∩ H₂) \ circleSet α :=
        hD.lower_connected.isPreconnected.connectedComponentIn hx
      change w 0 ∈ connectedComponentIn ((H₁ ∩ H₂) \ circleSet α) x
      rw [hc]
      exact ⟨hw.1, fun hA => hw.2 (Or.inl hA)⟩
    · refine ⟨0, ?_, fun j _ => Subsingleton.elim j 0⟩
      have hc : connectedComponentIn ((H₁ ∩ H₂) \ circleSet β) x = (H₁ ∩ H₂) \ circleSet β :=
        hD.upper_connected.isPreconnected.connectedComponentIn hx
      change w 0 ∈ connectedComponentIn ((H₁ ∩ H₂) \ circleSet β) x
      rw [hc]
      exact ⟨hw.1, fun hB => hw.2 (Or.inr hB)⟩

/-- The circles of a pointed Heegaard diagram with one basepoint form a Heegaard diagram. -/
theorem IsPointedHeegaardDiagram.isHeegaardDiagram {α β : Fin g → Circle → M} {w : Fin 1 → M}
    (h : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w) : IsHeegaardDiagram g H₁ H₂ α β :=
  (isPointedHeegaardDiagram_one_iff.1 h).1

variable {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}

/-- The lower circles of a pointed Heegaard diagram cannot serve as its upper circles: a circle
does not cross itself transversally. -/
theorem not_isPointedHeegaardDiagram_self (hn : 0 < g + k - 1) :
    ¬ IsPointedHeegaardDiagram g k H₁ H₂ α α w := by
  intro h
  have hp : α ⟨0, hn⟩ 1 ∈ circleSet α := mem_circleSet.2 ⟨_, _, rfl⟩
  obtain ⟨c, hc⟩ := h.transverse _ ⟨hp, hp⟩
  exact not_isCrossingChart_self hc

/-- Two basepoints in one component of the surface without the lower circles are equal. -/
theorem IsPointedHeegaardDiagram.eq_of_mem_lower_component
    (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w) {x : M} (hx : x ∈ (H₁ ∩ H₂) \ circleSet α)
    {i j : Fin k} (hi : w i ∈ connectedComponentIn ((H₁ ∩ H₂) \ circleSet α) x)
    (hj : w j ∈ connectedComponentIn ((H₁ ∩ H₂) \ circleSet α) x) : i = j :=
  (h.lower_component x hx).unique hi hj

/-- With two basepoints or more, the lower circles of a pointed Heegaard diagram separate the
Heegaard surface. -/
theorem IsPointedHeegaardDiagram.not_isPreconnected_lower
    (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w) (hk : 2 ≤ k) :
    ¬ IsPreconnected ((H₁ ∩ H₂) \ circleSet α) := by
  intro hc
  have hmem : ∀ i, w i ∈ (H₁ ∩ H₂) \ circleSet α := fun i =>
    ⟨(h.basepoint_mem i).1, fun hA => (h.basepoint_mem i).2 (Or.inl hA)⟩
  have h01 : (⟨0, by omega⟩ : Fin k) = ⟨1, by omega⟩ :=
    h.eq_of_mem_lower_component (hmem ⟨0, by omega⟩)
      (by rw [hc.connectedComponentIn (hmem _)]; exact hmem _)
      (by rw [hc.connectedComponentIn (hmem _)]; exact hmem _)
  simp at h01

end Pointed

/-! ### Polygons -/

section Polygon

variable {S A B R : Set M} {n : ℕ}

/-- A polygon lies on the surface, off both sets. -/
theorem IsPolygonRegion.subset (h : IsPolygonRegion S A B n R) : R ⊆ S \ (A ∪ B) := by
  obtain ⟨⟨y, -, rfl⟩, -⟩ := h
  exact connectedComponentIn_subset _ _

/-- A polygon is connected. -/
theorem IsPolygonRegion.isConnected (h : IsPolygonRegion S A B n R) : IsConnected R := by
  obtain ⟨⟨y, hy, rfl⟩, -⟩ := h
  exact isConnected_connectedComponentIn_iff.2 hy

/-- The open unit disc is not compact. -/
theorem not_isCompact_ball_complex : ¬ IsCompact (ball (0 : ℂ) 1) := by
  intro h
  have h1 : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    simp
  rw [h.isClosed.closure_eq] at h1
  simp at h1

/-- A polygon is not compact: it is an open disc. -/
theorem IsPolygonRegion.not_isCompact (h : IsPolygonRegion S A B n R) : ¬ IsCompact R := by
  obtain ⟨-, ⟨e⟩, -⟩ := h
  intro hR
  have : CompactSpace R := isCompact_iff_compactSpace.1 hR
  have : CompactSpace (ball (0 : ℂ) 1) := e.compactSpace
  exact not_isCompact_ball_complex (isCompact_iff_compactSpace.2 this)

/-- The number of corners of a polygon is determined by the region: the count does not depend
on the crossing charts. -/
theorem IsPolygonRegion.corners_eq {m : ℕ} (h : IsPolygonRegion S A B n R)
    (h' : IsPolygonRegion S A B m R) : n = m := by
  obtain ⟨⟨y, -, hy⟩, -, c, hc, hn⟩ := h
  obtain ⟨-, -, c', hc', hm⟩ := h'
  have hnm := encard_corner_eq ⟨y, hy⟩ hc hc'
  rw [hn, hm] at hnm
  exact_mod_cast hnm

/-- Where the two sets do not meet there are no corners: every polygon has none. -/
theorem IsPolygonRegion.eq_zero_of_inter_eq_empty (h : IsPolygonRegion S A B n R)
    (hAB : A ∩ B = ∅) : n = 0 := by
  obtain ⟨-, -, c, -, hn⟩ := h
  have hE : IsEmpty (A ∩ B : Set M) := by
    rw [hAB]
    infer_instance
  rw [eq_empty_of_isEmpty {d : (A ∩ B : Set M) × ZMod 4 | HeegaardFloer.cornerSet (c d.1) d.2 ⊆ R},
    encard_empty] at hn
  exact_mod_cast hn.symm

/-- The plane without circles is a polygon without corners. -/
theorem isPolygonRegion_zero_univ_complex : IsPolygonRegion (univ : Set ℂ) ∅ ∅ 0 univ := by
  refine ⟨⟨0, by simp, ?_⟩, ⟨(Homeomorph.Set.univ ℂ).trans Homeomorph.unitBall⟩,
    fun p => p.2.1.elim, fun p => p.2.1.elim, ?_⟩
  · rw [union_empty, sdiff_empty,
      (convex_univ (𝕜 := ℝ) (E := ℂ)).isPreconnected.connectedComponentIn (mem_univ 0)]
  · have hE : IsEmpty ((∅ : Set ℂ) ∩ ∅ : Set ℂ) := ⟨fun p => p.2.1⟩
    rw [eq_empty_of_isEmpty {d : ((∅ : Set ℂ) ∩ ∅ : Set ℂ) × ZMod 4 | _}, encard_empty]
    rfl

end Polygon

/-! ### Nice diagrams -/

section Nice

variable {S b b' : Set M} {n : ℕ} {α β : Fin n → Circle → M}

/-- A nice diagram stays nice when basepoints are added. -/
theorem IsNiceDiagram.mono (h : IsNiceDiagram S α β b) (hb : b ⊆ b') : IsNiceDiagram S α β b' :=
  fun y hy hd => h y hy (hd.mono_right hb)

/-- A diagram all of whose regions contain a basepoint is nice. -/
theorem isNiceDiagram_of_forall_not_disjoint
    (h : ∀ y ∈ S \ (circleSet α ∪ circleSet β),
      ¬ Disjoint (connectedComponentIn (S \ (circleSet α ∪ circleSet β)) y) b) :
    IsNiceDiagram S α β b :=
  fun y hy hd => absurd hd (h y hy)

/-- In a nice diagram, a region without basepoints that is a polygon with `n` corners has two or
four corners. -/
theorem IsNiceDiagram.eq_two_or_eq_four (h : IsNiceDiagram S α β b) {m : ℕ} {R : Set M}
    (hR : IsPolygonRegion S (circleSet α) (circleSet β) m R) (hd : Disjoint R b) :
    m = 2 ∨ m = 4 := by
  obtain ⟨y, hy, rfl⟩ := hR.1
  rcases h y hy hd with h2 | h4
  · exact Or.inl (hR.corners_eq h2)
  · exact Or.inr (hR.corners_eq h4)

/-- In a nice diagram a region without basepoints is not compact. -/
theorem IsNiceDiagram.not_isCompact (h : IsNiceDiagram S α β b) {y : M}
    (hy : y ∈ S \ (circleSet α ∪ circleSet β))
    (hd : Disjoint (connectedComponentIn (S \ (circleSet α ∪ circleSet β)) y) b) :
    ¬ IsCompact (connectedComponentIn (S \ (circleSet α ∪ circleSet β)) y) := by
  rcases h y hy hd with h2 | h4
  · exact h2.not_isCompact
  · exact h4.not_isCompact

/-- In a nice diagram whose lower and upper circles do not meet, every region contains a
basepoint: a region without basepoint would be a polygon without corners. -/
theorem IsNiceDiagram.not_disjoint_of_inter_eq_empty (h : IsNiceDiagram S α β b)
    (hAB : circleSet α ∩ circleSet β = ∅) {y : M} (hy : y ∈ S \ (circleSet α ∪ circleSet β)) :
    ¬ Disjoint (connectedComponentIn (S \ (circleSet α ∪ circleSet β)) y) b := by
  intro hd
  rcases h y hy hd with h2 | h4
  · exact absurd (h2.eq_zero_of_inter_eq_empty hAB) (by norm_num)
  · exact absurd (h4.eq_zero_of_inter_eq_empty hAB) (by norm_num)

/-- Without circles, a connected surface with a basepoint on it is nice: its one region
contains the basepoint. -/
theorem isNiceDiagram_of_isPreconnected {α β : Fin 0 → Circle → M} (hS : IsPreconnected S)
    {w : M} (hw : w ∈ S) (hb : w ∈ b) : IsNiceDiagram S α β b := by
  refine isNiceDiagram_of_forall_not_disjoint fun y hy => not_disjoint_iff.2 ⟨w, ?_, hb⟩
  rw [circleSet_of_isEmpty, circleSet_of_isEmpty, union_empty, sdiff_empty] at hy ⊢
  rw [hS.connectedComponentIn hy]
  exact hw

/-- Without circles and without basepoints, a compact surface with a point is not nice: the
region of the point is compact, so it is no polygon. -/
theorem not_isNiceDiagram_empty_of_isCompact {α β : Fin 0 → Circle → M} (hS : IsCompact S)
    (hne : S.Nonempty) : ¬ IsNiceDiagram S α β ∅ := by
  obtain ⟨y, hy⟩ := hne
  intro h
  have hS' : S \ (circleSet α ∪ circleSet β) = S := by
    rw [circleSet_of_isEmpty, circleSet_of_isEmpty, union_empty, sdiff_empty]
  refine h.not_isCompact (hS'.symm ▸ hy) (disjoint_empty _) ?_
  rw [hS']
  exact isCompact_connectedComponentIn hS y

end Nice

/-! ### Admissible diagrams -/

section Admissible

variable {S A B b b' : Set M} {n : ℕ} {α β : Fin n → Circle → M}

/-- A periodic domain that avoids more basepoints avoids fewer. -/
theorem IsPeriodicDomain.mono {φ : M → ℤ} (h : IsPeriodicDomain S A B b' φ) (hb : b ⊆ b') :
    IsPeriodicDomain S A B b φ :=
  ⟨h.1, fun y hy => h.2.1 y (hb hy), h.2.2⟩

/-- The alternating sum over the four quarters at a crossing, written out. -/
theorem sum_neg_one_pow_mul_quarter (f : ZMod 4 → ℤ) :
    ∑ j : ZMod 4, (-1) ^ j.val * f j = f 0 - f 1 + f 2 - f 3 := by
  change ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) * f j = _
  rw [Fin.sum_univ_four]
  norm_num
  rfl

/-- The negative of a periodic domain is a periodic domain. -/
theorem IsPeriodicDomain.neg {φ : M → ℤ} (h : IsPeriodicDomain S A B b φ) :
    IsPeriodicDomain S A B b fun y => -φ y :=
  ⟨fun x hx y hy => congrArg Neg.neg (h.1 x hx y hy), fun y hy => neg_eq_zero.2 (h.2.1 y hy),
    fun p hp c hc q hq => by
      rw [sum_neg_one_pow_mul_quarter fun j => -φ (q j)]
      have h1 := h.2.2 p hp c hc q hq
      rw [sum_neg_one_pow_mul_quarter fun j => φ (q j)] at h1
      linarith⟩

/-- The sum of two periodic domains is a periodic domain; it avoids the basepoints at which
it vanishes. -/
theorem IsPeriodicDomain.add {f g : M → ℤ} (hf : IsPeriodicDomain S A B ∅ f)
    (hg : IsPeriodicDomain S A B ∅ g) (hb : ∀ y ∈ b, f y + g y = 0) :
    IsPeriodicDomain S A B b fun y => f y + g y :=
  ⟨fun x hx y hy => congrArg₂ (· + ·) (hf.1 x hx y hy) (hg.1 x hx y hy), hb,
    fun p hp c hc q hq => by
      rw [sum_neg_one_pow_mul_quarter fun j => f (q j) + g (q j)]
      have h1 := hf.2.2 p hp c hc q hq
      have h2 := hg.2.2 p hp c hc q hq
      rw [sum_neg_one_pow_mul_quarter fun j => f (q j)] at h1
      rw [sum_neg_one_pow_mul_quarter fun j => g (q j)] at h2
      linarith⟩

/-- A constant function is a periodic domain when there are no basepoints. -/
theorem isPeriodicDomain_const (m : ℤ) : IsPeriodicDomain S A B ∅ fun _ => m :=
  ⟨fun _ _ _ _ => rfl, fun _ hy => absurd hy (notMem_empty _), fun _ _ _ _ q _ => by
    rw [sum_neg_one_pow_mul_quarter fun j => m]
    ring⟩

/-- A function that is constant on the pieces of the surface cut along the second set alone,
and zero at the basepoints, is a periodic domain: its boundary consists of whole circles of the
second set. -/
theorem isPeriodicDomain_of_forall_upper_component {φ : M → ℤ}
    (hφ : ∀ x ∈ S \ B, ∀ y ∈ connectedComponentIn (S \ B) x, φ y = φ x)
    (hb : ∀ y ∈ b, φ y = 0) : IsPeriodicDomain S A B b φ := by
  refine ⟨fun x hx y hy => ?_, hb, fun p _ c hc q hq => ?_⟩
  · exact hφ x ⟨hx.1, fun h => hx.2 (Or.inr h)⟩ y
      (connectedComponentIn_mono x (sdiff_subset_sdiff_right subset_union_right) hy)
  · obtain ⟨z0, hz0, h0⟩ := hq 0
    obtain ⟨z1, hz1, h1⟩ := hq 1
    obtain ⟨z2, hz2, h2⟩ := hq 2
    obtain ⟨z3, hz3, h3⟩ := hq 3
    rw [mem_sector_zero_iff] at hz0
    rw [mem_sector_one_iff] at hz1
    rw [mem_sector_two_iff] at hz2
    rw [mem_sector_three_iff] at hz3
    have e03 : φ (q 3) = φ (q 0) := by
      rw [← h0, ← h3]
      exact hφ _ ⟨(c.symm z0).2, fun hB => hz0.2.1.ne' ((hc.mem_upper_iff
        (mem_ball_zero_iff.2 hz0.1)).1 hB)⟩ _
        (hc.mem_connectedComponentIn_upper hz0.1 hz3.1 (mul_pos hz0.2.1 hz3.2.1))
    have e12 : φ (q 2) = φ (q 1) := by
      rw [← h1, ← h2]
      exact hφ _ ⟨(c.symm z1).2, fun hB => hz1.2.1.ne ((hc.mem_upper_iff
        (mem_ball_zero_iff.2 hz1.1)).1 hB)⟩ _
        (hc.mem_connectedComponentIn_upper hz1.1 hz2.1 (mul_pos_of_neg_of_neg hz1.2.1 hz2.2.1))
    rw [sum_neg_one_pow_mul_quarter fun j => φ (q j), e03, e12]
    ring

/-- A function that is constant on the pieces of the surface cut along the first set alone, and
zero at the basepoints, is a periodic domain: its boundary consists of whole circles of the
first set. -/
theorem isPeriodicDomain_of_forall_lower_component {φ : M → ℤ}
    (hφ : ∀ x ∈ S \ A, ∀ y ∈ connectedComponentIn (S \ A) x, φ y = φ x)
    (hb : ∀ y ∈ b, φ y = 0) : IsPeriodicDomain S A B b φ := by
  refine ⟨fun x hx y hy => ?_, hb, fun p _ c hc q hq => ?_⟩
  · exact hφ x ⟨hx.1, fun h => hx.2 (Or.inl h)⟩ y
      (connectedComponentIn_mono x (sdiff_subset_sdiff_right subset_union_left) hy)
  · obtain ⟨z0, hz0, h0⟩ := hq 0
    obtain ⟨z1, hz1, h1⟩ := hq 1
    obtain ⟨z2, hz2, h2⟩ := hq 2
    obtain ⟨z3, hz3, h3⟩ := hq 3
    rw [mem_sector_zero_iff] at hz0
    rw [mem_sector_one_iff] at hz1
    rw [mem_sector_two_iff] at hz2
    rw [mem_sector_three_iff] at hz3
    have e01 : φ (q 1) = φ (q 0) := by
      rw [← h0, ← h1]
      exact hφ _ ⟨(c.symm z0).2, fun hA => hz0.2.2.ne' ((hc.mem_lower_iff
        (mem_ball_zero_iff.2 hz0.1)).1 hA)⟩ _
        (hc.mem_connectedComponentIn_lower hz0.1 hz1.1 (mul_pos hz0.2.2 hz1.2.2))
    have e23 : φ (q 3) = φ (q 2) := by
      rw [← h2, ← h3]
      exact hφ _ ⟨(c.symm z2).2, fun hA => hz2.2.2.ne ((hc.mem_lower_iff
        (mem_ball_zero_iff.2 hz2.1)).1 hA)⟩ _
        (hc.mem_connectedComponentIn_lower hz2.1 hz3.1 (mul_pos_of_neg_of_neg hz2.2.2 hz3.2.2))
    rw [sum_neg_one_pow_mul_quarter fun j => φ (q j), e01, e23]
    ring

/-- An admissible diagram stays admissible when basepoints are added. -/
theorem IsAdmissibleDiagram.mono (h : IsAdmissibleDiagram S α β b) (hb : b ⊆ b') :
    IsAdmissibleDiagram S α β b' :=
  fun φ hφ h0 => h φ (hφ.mono hb) h0

/-- A diagram all of whose regions contain a basepoint is admissible. -/
theorem isAdmissibleDiagram_of_forall_not_disjoint
    (h : ∀ y ∈ S \ (circleSet α ∪ circleSet β),
      ¬ Disjoint (connectedComponentIn (S \ (circleSet α ∪ circleSet β)) y) b) :
    IsAdmissibleDiagram S α β b := by
  intro φ hφ _ y hy
  obtain ⟨z, hz, hzb⟩ := not_disjoint_iff.1 (h y hy)
  rw [← hφ.1 y hy z hz]
  exact hφ.2.1 z hzb

/-- Without basepoints, a diagram with a point off the circles is not admissible: the whole
surface, every region taken once, is a periodic domain. -/
theorem not_isAdmissibleDiagram_empty {y : M} (hy : y ∈ S \ (circleSet α ∪ circleSet β)) :
    ¬ IsAdmissibleDiagram S α β ∅ := by
  intro h
  have h1 := h (fun _ => 1) (isPeriodicDomain_const 1) (fun _ _ => zero_le_one) y hy
  norm_num at h1

/-- The function that is `1` on a connected component and `0` elsewhere is constant on every
connected component. -/
theorem indicator_connectedComponentIn_eq {F : Set M} {y x x' : M}
    (hx' : x' ∈ connectedComponentIn F x) :
    (connectedComponentIn F y).indicator (fun _ => (1 : ℤ)) x' =
      (connectedComponentIn F y).indicator (fun _ => (1 : ℤ)) x := by
  have hxF : x ∈ F := by
    by_contra hx
    rw [connectedComponentIn_eq_empty hx] at hx'
    exact hx'
  have hiff : x' ∈ connectedComponentIn F y ↔ x ∈ connectedComponentIn F y := by
    constructor
    · intro h
      rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hx']
      exact mem_connectedComponentIn hxF
    · intro h
      rw [connectedComponentIn_eq h]
      exact hx'
  by_cases h : x ∈ connectedComponentIn F y
  · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h)]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (hiff.1 h')]

/-- In an admissible diagram, every piece of the surface cut along the upper circles alone that
has a point off the lower circles holds a basepoint: otherwise the piece is a periodic
domain. -/
theorem IsAdmissibleDiagram.not_disjoint_upper_component (h : IsAdmissibleDiagram S α β b)
    {y : M} (hy : y ∈ S \ (circleSet α ∪ circleSet β)) :
    ¬ Disjoint (connectedComponentIn (S \ circleSet β) y) b := by
  intro hd
  have hyB : y ∈ S \ circleSet β := ⟨hy.1, fun hB => hy.2 (Or.inr hB)⟩
  have h1 := h ((connectedComponentIn (S \ circleSet β) y).indicator fun _ => (1 : ℤ))
    (isPeriodicDomain_of_forall_upper_component
      (fun x _ x' hx' => indicator_connectedComponentIn_eq hx')
      fun z hz => indicator_of_notMem (fun hz' => disjoint_left.1 hd hz' hz) _)
    (fun z _ => indicator_nonneg (fun _ _ => zero_le_one) z) y hy
  rw [indicator_of_mem (mem_connectedComponentIn hyB)] at h1
  exact one_ne_zero h1

/-- In an admissible diagram, every piece of the surface cut along the lower circles alone that
has a point off the upper circles holds a basepoint. -/
theorem IsAdmissibleDiagram.not_disjoint_lower_component (h : IsAdmissibleDiagram S α β b)
    {y : M} (hy : y ∈ S \ (circleSet α ∪ circleSet β)) :
    ¬ Disjoint (connectedComponentIn (S \ circleSet α) y) b := by
  intro hd
  have hyA : y ∈ S \ circleSet α := ⟨hy.1, fun hA => hy.2 (Or.inl hA)⟩
  have h1 := h ((connectedComponentIn (S \ circleSet α) y).indicator fun _ => (1 : ℤ))
    (isPeriodicDomain_of_forall_lower_component
      (fun x _ x' hx' => indicator_connectedComponentIn_eq hx')
      fun z hz => indicator_of_notMem (fun hz' => disjoint_left.1 hd hz' hz) _)
    (fun z _ => indicator_nonneg (fun _ _ => zero_le_one) z) y hy
  rw [indicator_of_mem (mem_connectedComponentIn hyA)] at h1
  exact one_ne_zero h1

/-- In an admissible diagram whose lower circles miss the upper circles, every region holds a
basepoint: a region without basepoint, taken once, is a periodic domain. -/
theorem IsAdmissibleDiagram.not_disjoint_of_inter_eq_empty (h : IsAdmissibleDiagram S α β b)
    (hAB : circleSet α ∩ circleSet β = ∅) {y : M}
    (hy : y ∈ S \ (circleSet α ∪ circleSet β)) :
    ¬ Disjoint (connectedComponentIn (S \ (circleSet α ∪ circleSet β)) y) b := by
  intro hd
  have h1 := h ((connectedComponentIn (S \ (circleSet α ∪ circleSet β)) y).indicator
      fun _ => (1 : ℤ))
    ⟨fun x _ x' hx' => indicator_connectedComponentIn_eq hx',
      fun z hz => indicator_of_notMem (fun hz' => disjoint_left.1 hd hz' hz) _,
      fun p hp => absurd hp (by rw [hAB]; exact notMem_empty p)⟩
    (fun z _ => indicator_nonneg (fun _ _ => zero_le_one) z) y hy
  rw [indicator_of_mem (mem_connectedComponentIn hy)] at h1
  exact one_ne_zero h1

/-- A diagram is admissible exactly when every periodic domain that avoids the basepoints and is
not zero has a positive and a negative multiplicity. -/
theorem isAdmissibleDiagram_iff_exists_pos_and_neg :
    IsAdmissibleDiagram S α β b ↔
      ∀ φ : M → ℤ, IsPeriodicDomain S (circleSet α) (circleSet β) b φ →
        (∃ y ∈ S \ (circleSet α ∪ circleSet β), φ y ≠ 0) →
          (∃ y ∈ S \ (circleSet α ∪ circleSet β), 0 < φ y) ∧
            ∃ y ∈ S \ (circleSet α ∪ circleSet β), φ y < 0 := by
  constructor
  · intro h φ hφ ⟨y, hy, hne⟩
    have key : ∀ ψ : M → ℤ, IsPeriodicDomain S (circleSet α) (circleSet β) b ψ → ψ y ≠ 0 →
        ∃ x ∈ S \ (circleSet α ∪ circleSet β), ψ x < 0 := by
      intro ψ hψ hne'
      by_contra hcon
      exact hne' (h ψ hψ (fun x hx => not_lt.1 fun hlt => hcon ⟨x, hx, hlt⟩) y hy)
    obtain ⟨x, hx, hlt⟩ := key _ hφ.neg (neg_ne_zero.2 hne)
    exact ⟨⟨x, hx, neg_lt_zero.1 hlt⟩, key φ hφ hne⟩
  · intro h φ hφ h0 y hy
    by_contra hne
    obtain ⟨-, x, hx, hlt⟩ := h φ hφ ⟨y, hy, hne⟩
    exact absurd (h0 x hx) (not_le.2 hlt)

/-- Without circles, a connected surface with a basepoint on it is admissible. -/
theorem isAdmissibleDiagram_of_isPreconnected {α β : Fin 0 → Circle → M}
    (hS : IsPreconnected S) {w : M} (hw : w ∈ S) (hb : w ∈ b) : IsAdmissibleDiagram S α β b := by
  refine isAdmissibleDiagram_of_forall_not_disjoint fun y hy => not_disjoint_iff.2 ⟨w, ?_, hb⟩
  rw [circleSet_of_isEmpty, circleSet_of_isEmpty, union_empty, sdiff_empty] at hy ⊢
  rw [hS.connectedComponentIn hy]
  exact hw

end Admissible

end Manifold3
