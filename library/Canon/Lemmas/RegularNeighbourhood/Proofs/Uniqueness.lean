/-
Smooth regular neighbourhoods of one set are isotopic.
-/
import Canon.Lemmas.RegularNeighbourhood.NestedLevels
import Canon.Lemmas.RegularNeighbourhood.Proofs.ComponentProduct

/-!
# Uniqueness of smooth regular neighbourhoods

Two smooth regular neighbourhoods of one subset of three-space are isotopic.

Route: up to isotopy the second neighbourhood lies in the first one, and the region between them
deforms onto both boundary surfaces.  So each of its components is a product region, by the theorem
on regions that both of their boundary surfaces carry, and the products give the isotopy.

## Main results

* `ComparisonTheorems.RegularNeighbourhood.NestedLevels.isProductRegion_component`: the region between the
  neighbourhoods.
* `ComparisonTheorems.RegularNeighbourhood.isotopic_of_isSmoothRegularNeighbourhood`: two smooth regular
  neighbourhoods of one set of three-space are isotopic.
-/

open Function Manifold FurtherNotions Published3 Set Topology
open scoped ContDiff unitInterval

noncomputable section

namespace ComparisonTheorems.RegularNeighbourhood

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace NestedLevels

variable {ρ τ : E3 → ℝ} {b' a b c b₁ c₁ : ℝ} (h : NestedLevels ρ τ b' a b c b₁ c₁) {x₀ : E3}
  (hx₀ : ρ x₀ ≤ c ∧ b ≤ τ x₀)

include h

/-- The levels of a pair of nested levels do not meet. -/
theorem lt_of_left_eq {x : E3} (hx : ρ x = c) : b < τ x :=
  not_le.1 fun h' => (h.sub_three x h').ne hx

/-- The upper level is regular. -/
theorem fderiv_left_ne_zero {x : E3} (hx : ρ x = c) : fderiv ℝ ρ x ≠ 0 :=
  h.regular_left x ⟨h.lt_left.le.trans_eq hx.symm, hx.trans_le h.lt_left'.le⟩

/-- The lower level is regular. -/
theorem fderiv_right_ne_zero {x : E3} (hx : τ x = b) : fderiv ℝ τ x ≠ 0 :=
  h.regular_right x ⟨h.lt_right.le.trans_eq hx.symm, hx.trans_le h.lt_right'.le⟩

include hx₀

/-- The components of the region between the levels are open in it. -/
theorem exists_isOpen : ∃ O : Set E3, IsOpen O ∧
    ∀ x, x ∈ connectedComponentIn {x | ρ x ≤ c ∧ b ≤ τ x} x₀ ↔ x ∈ O ∧ ρ x ≤ c ∧ b ≤ τ x := by
  have hρ := h.contDiff_left
  have hτ := h.contDiff_right
  have hc : ∀ x : {x | ρ x ≤ c ∧ b ≤ τ x}, ∃ e : DomainChart (𝓡∂ 3) {x | ρ x ≤ c ∧ b ≤ τ x},
      (x : E3) ∈ e.source := fun x => by
    have hx : ρ x ≤ c ∧ b ≤ τ x := x.2
    rcases hx.1.lt_or_eq with h1 | h1
    · rcases hx.2.lt_or_eq with h2 | h2
      · exact DomainChart.exists_of_mem_interior finrank_euclideanSpace_fin
          (interior_maximal (fun y (hy : ρ y < c ∧ b < τ y) => And.intro hy.1.le hy.2.le)
            ((isOpen_lt hρ.continuous continuous_const).inter
              (isOpen_lt continuous_const hτ.continuous)) ⟨h1, h2⟩)
      · refine DomainChart.exists_of_regular finrank_euclideanSpace_fin
          (isOpen_lt hρ.continuous continuous_const) h1 (F := fun y => τ y - b)
          (hτ.sub contDiff_const).contDiffOn ?_ fun y hy =>
            (and_iff_right (le_of_lt hy)).trans sub_nonneg.symm
        rw [fderiv_sub_const]
        exact h.fderiv_right_ne_zero h2.symm
    · refine DomainChart.exists_of_regular finrank_euclideanSpace_fin
        (isOpen_lt continuous_const hτ.continuous) (h.lt_of_left_eq h1) (F := fun y => c - ρ y)
        (contDiff_const.sub hρ).contDiffOn ?_ fun y hy =>
          (and_iff_left (le_of_lt hy)).trans sub_nonneg.symm
      rw [fderiv_const_sub, neg_ne_zero]
      exact h.fderiv_left_ne_zero h1
  let _ := DomainChart.chartedSpace hc
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
    {x | ρ x ≤ c ∧ b ≤ τ x}
  obtain ⟨O, hO, hO'⟩ := isOpen_induced_iff.1
    (isOpen_connectedComponent (x := (⟨x₀, hx₀⟩ : {x | ρ x ≤ c ∧ b ≤ τ x})))
  refine ⟨O, hO, fun x => ?_⟩
  rw [connectedComponentIn_eq_image (show x₀ ∈ {x | ρ x ≤ c ∧ b ≤ τ x} from hx₀), ← hO',
    Subtype.image_preimage_coe, and_comm]
  rfl

/-- **Every component of the region between the levels is a product region.** -/
theorem isProductRegion_component :
    IsProductRegion (connectedComponentIn {x | ρ x ≤ c ∧ b ≤ τ x} x₀)
      (connectedComponentIn {x | ρ x ≤ c ∧ b ≤ τ x} x₀ ∩ ρ ⁻¹' {c})
      (connectedComponentIn {x | ρ x ≤ c ∧ b ≤ τ x} x₀ ∩ τ ⁻¹' {b}) := by
  obtain ⟨O, hO, hCO⟩ := h.exists_isOpen hx₀
  obtain ⟨hSc, hSb⟩ := h.left_component hx₀
  obtain ⟨hTc, hTb⟩ := h.right_component hx₀
  have hρ := h.contDiff_left
  have hτ := h.contDiff_right
  have hρc := hρ.continuous
  have hτc := hτ.continuous
  have hCc : IsConnected (connectedComponentIn {x | ρ x ≤ c ∧ b ≤ τ x} x₀) :=
    isConnected_connectedComponentIn_iff.2 hx₀
  set C := connectedComponentIn {x | ρ x ≤ c ∧ b ≤ τ x} x₀ with hCdef
  have hC : IsCompact C := by
    refine h.isCompact_left.of_isClosed_subset (isClosed_of_closure_subset
      (hCc.isPreconnected.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx₀)) (closure_minimal
          (connectedComponentIn_subset _ _) ((isClosed_le hρc continuous_const).inter
            (isClosed_le continuous_const hτc))))) fun x hx =>
      ((hCO x).1 hx).2.1.trans h.lt_left'.le
  have hS : ∀ p ∈ C ∩ ρ ⁻¹' {c}, p ∉ interior C := fun p hp hpC => by
    refine h.fderiv_left_ne_zero hp.2 (IsLocalMax.fderiv_eq_zero ?_)
    filter_upwards [isOpen_interior.mem_nhds hpC] with x hx
    exact ((hCO x).1 (interior_subset hx)).2.1.trans_eq (Eq.symm hp.2)
  have hT : ∀ p ∈ C ∩ τ ⁻¹' {b}, p ∉ interior C := fun p hp hpC => by
    refine h.fderiv_right_ne_zero hp.2 (IsLocalMin.fderiv_eq_zero ?_)
    filter_upwards [isOpen_interior.mem_nhds hpC] with x hx
    exact (le_of_eq hp.2).trans ((hCO x).1 (interior_subset hx)).2.2
  refine isProductRegion_of_bijective hC hCc ?_ ?_ inter_subset_left inter_subset_left
    (hC.inter_right (isClosed_singleton.preimage hρc)) hSc ?_
    (hC.inter_right (isClosed_singleton.preimage hτc)) hTc ?_ hSb hTb
  · rw [hC.isClosed.frontier_eq]
    refine Subset.antisymm (fun x hx => ?_) (union_subset (fun x hx => ⟨hx.1, hS x hx⟩)
      fun x hx => ⟨hx.1, hT x hx⟩)
    by_contra! hx'
    have h1 := (hCO x).1 hx.1
    refine hx.2 (interior_maximal (fun y (hy : y ∈ O ∧ ρ y < c ∧ b < τ y) => (hCO y).2
      ⟨hy.1, hy.2.1.le, hy.2.2.le⟩) (hO.inter ((isOpen_lt hρc continuous_const).inter
        (isOpen_lt continuous_const hτc))) ⟨h1.1, h1.2.1.lt_of_ne fun h2 => hx' (.inl ⟨hx.1, h2⟩),
          h1.2.2.lt_of_ne' fun h2 => hx' (.inr ⟨hx.1, h2⟩)⟩)
  · exact disjoint_left.2 fun x hx hx' => (h.lt_of_left_eq hx.2).ne' hx'.2
  · refine fun p hp => ⟨O ∩ {x | b < τ x}, fun x => ρ x - c,
      hO.inter (isOpen_lt continuous_const hτc), ⟨((hCO p).1 hp.1).1, h.lt_of_left_eq hp.2⟩,
      (hρ.sub contDiff_const).contDiffOn, fun x hx => ?_, ?_⟩
    · rw [sub_eq_zero]
      exact ⟨fun h' => h'.2, fun h' => ⟨(hCO x).2 ⟨hx.1, h'.le, le_of_lt hx.2⟩, h'⟩⟩
    · rw [fderiv_sub_const]
      exact h.fderiv_left_ne_zero hp.2
  · refine fun p hp => ⟨O ∩ {x | ρ x < c}, fun x => τ x - b,
      hO.inter (isOpen_lt hρc continuous_const), ⟨((hCO p).1 hp.1).1, h.sub_three p hp.2.le⟩,
      (hτ.sub contDiff_const).contDiffOn, fun x hx => ?_, ?_⟩
    · rw [sub_eq_zero]
      exact ⟨fun h' => h'.2, fun h' => ⟨(hCO x).2 ⟨hx.1, le_of_lt hx.2, h'.ge⟩, h'⟩⟩
    · rw [fderiv_sub_const]
      exact h.fderiv_right_ne_zero hp.2

end NestedLevels

/-- **Smooth regular neighbourhoods are unique.** Any two smooth regular neighbourhoods of one
subset of three-space are isotopic. -/
theorem isotopic_of_isSmoothRegularNeighbourhood_three {X N N' : Set E3}
    (h : Supplements.IsSmoothRegularNeighbourhood 3 X N)
    (h' : Supplements.IsSmoothRegularNeighbourhood 3 X N') :
    Surface.IsotopicWithCompactSupport N N' := by
  obtain ⟨ρ, τ, b', a, b, c, b₁, c₁, H, h1, h2⟩ := exists_nestedLevels h h'
  refine h1.symm.trans ((H.isotopic fun x hx => ?_).trans h2)
  obtain ⟨G, hG, hG0, hG1, hGr⟩ := H.isProductRegion_component hx
  exact ⟨G, hG.continuous, hG.injective, hG0, hGr, hG1⟩

/-- Any two smooth regular neighbourhoods of one tame subset of three-space are isotopic. -/
theorem isotopic_of_isSmoothRegularNeighbourhood {X N N' : Set E3}
    (h : Manifold3.IsSmoothRegularNeighbourhood X N)
    (h' : Manifold3.IsSmoothRegularNeighbourhood X N') :
    Surface.IsotopicWithCompactSupport N N' :=
  isotopic_of_isSmoothRegularNeighbourhood_three (isSmoothRegularNeighbourhood_three h)
    (isSmoothRegularNeighbourhood_three h')

end ComparisonTheorems.RegularNeighbourhood
