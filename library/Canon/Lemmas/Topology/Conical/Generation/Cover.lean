/-
Every open set of a second countable singular manifold is glued from basics.
-/
import Canon.Lemmas.Topology.Conical.Generation.Sphere

/-!
# Generation by basics

A second countable singular manifold is covered by the unit balls of countably many charts, so its
open sets are glued from basics when the open subsets of the ranges of these charts are.  The open
subsets of the range of a chart are, by induction on the rank of its link: off the cone-locus the
charts have links of smaller rank, and near it the tubes are glued from basics.

## Main results

* `Topology.ConicallySmoothStratifiedSpace.IsGluedFromBasics.of_isOpen`.
-/

open Set Filter

noncomputable section

namespace Topology.ConicallySmoothStratifiedSpace

open Conical

variable {X : ConicallySmoothStratifiedSpace} [SecondCountableTopology X.carrier]

/-- An open set is glued from basics if every point of it is the centre of a chart the open
subsets of whose range are. -/
theorem IsGluedFromBasics.of_centres {U : Set X.carrier} (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ τ ∈ X.charts, τ.map (0, OpenCone.apex) = x ∧
      ∀ V, IsOpen V → V ⊆ range τ.map → X.IsGluedFromBasics V) : X.IsGluedFromBasics U := by
  rcases eq_empty_or_nonempty U with rfl | hne
  · exact .empty
  choose τ hτ hx hgood using fun x : U => h x x.2
  let B : U → Set X.carrier := fun x =>
    (τ x).map '' {z | radialNorm (polarCoord z) < 1}
  have hB : ∀ x, IsOpen (B x) := fun x => (X.str.isOpenEmbedding_map (hτ x)).isOpenMap _
    (isOpen_lt (continuous_radialNorm.comp continuous_polarCoord) continuous_const)
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable B hB
  have hmem : ∀ x : U, x.1 ∈ ⋃ i ∈ T, B i := fun x => hTU.symm ▸ mem_iUnion.2 ⟨x,
    (0, OpenCone.apex), by simp [radialNorm, polarCoord], hx x⟩
  obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 (hmem ⟨_, hne.some_mem⟩)
  obtain ⟨s, rfl⟩ := hT.exists_eq_range ⟨i, hi⟩
  let A : ℕ → Set X.carrier := fun k => ⋃ j < k, B (s j)
  have hA : ∀ k V, IsOpen V → V ⊆ A k → X.IsGluedFromBasics V := by
    intro k
    induction k with
    | zero =>
      intro V _ hV
      rw [show V = ∅ from subset_empty_iff.1 (hV.trans (by simp [A]))]
      exact .empty
    | succ k ih =>
      intro V hV hVA
      refine .of_subset_union_ball (hτ (s k)) (hgood (s k)) ih hV (hVA.trans ?_)
      refine iUnion₂_subset fun j hj => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact subset_union_of_subset_left (fun x hx => mem_iUnion₂.2 ⟨j, hj, hx⟩) _
      · exact subset_union_right
  have hunion : U = ⋃ k, U ∩ A k := by
    refine Subset.antisymm (fun x hxU => ?_) (iUnion_subset fun k => inter_subset_left)
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := mem_iUnion₂.1 (hmem ⟨x, hxU⟩)
    exact mem_iUnion.2 ⟨j + 1, hxU, mem_iUnion₂.2 ⟨j, j.lt_succ_self, hj⟩⟩
  rw [hunion]
  refine .sequential _ (fun i j hij => inter_subset_inter_right U
    (biUnion_subset_biUnion_left fun a ha => lt_of_lt_of_le ha hij)) fun k =>
    hA k _ (hU.inter (isOpen_biUnion fun j _ => hB _)) inter_subset_right

/-- The open subsets of the range of a chart are glued from basics. -/
theorem IsGluedFromBasics.of_subset_range_chart
    {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hφ : φ ∈ X.charts)
    {U : Set X.carrier} (hU : IsOpen U) (hUφ : U ⊆ range φ.map) : X.IsGluedFromBasics U := by
  induction hm : φ.str.1 using WellFoundedLT.induction generalizing φ U with
  | _ m ih =>
  refine .of_subset_range hφ (fun V hV hVφ => .of_centres hV fun x hxV => ?_) hU hUφ
  obtain ⟨⟨p, c⟩, hc, rfl⟩ := hVφ hxV
  rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, y, ht, rfl⟩
  · exact absurd rfl hc
  obtain ⟨η, hη, v, rfl⟩ := φ.str.exists_locus_chart y
  obtain ⟨τ₀, hτ₀, hr₀, q, hq⟩ := X.str.exists_chart_off_locus hφ p ht hη v
  obtain ⟨τ, hτ, hr, h0, -⟩ := X.str.exists_chart_shrink hτ₀ q isOpen_univ trivial
  have hlt : τ.str.1 < m := by
    rw [hr, hr₀, ← hm]
    exact φ.str.rank_lt_of_mem hη
  exact ⟨τ, hτ, h0.trans hq, fun W hW hWτ => ih _ hlt hτ hW hWτ rfl⟩

/-- Every open set of a second countable singular manifold is glued from basics. -/
theorem IsGluedFromBasics.of_isOpen {U : Set X.carrier} (hU : IsOpen U) :
    X.IsGluedFromBasics U :=
  .of_centres hU fun x _ => by
    obtain ⟨τ₀, hτ₀, q, hq⟩ := X.str.exists_locus_chart x
    obtain ⟨τ, hτ, -, h0, -⟩ := X.str.exists_chart_shrink hτ₀ q isOpen_univ trivial
    exact ⟨τ, hτ, h0.trans hq, fun W hW hWτ => .of_subset_range_chart hτ hW hWτ⟩

end Topology.ConicallySmoothStratifiedSpace
