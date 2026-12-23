/-
The strata of top dimension are open and dense.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.OrientedStratified.SmoothStructure

/-!
# The strata of top dimension

In a stratified manifold without boundary of dimension `n` the union of the `n`-strata is open and
dense: this is invariance of domain, invariance of dimension and the theorem of Baire.

## Main results

* `OrientedStratified.Stratification.isOpen_stratum_self`
* `OrientedStratified.Stratification.dense_stratum_self`
-/

open Set Filter Topology SignedModel
open scoped Manifold

noncomputable section

universe u

namespace OrientedStratified

/-- A manifold with signed charts is locally Euclidean. -/
theorem exists_euclideanChart {j : ℕ} {Y : Type*} [TopologicalSpace Y]
    {G : StructureGroupoid (SignedModel (fullSpace j))} (a : MaximalAtlas G Y) (y : Y) :
    ∃ φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin j)), y ∈ φ.source := by
  obtain ⟨c, -, hy⟩ := a.exists_mem_source y
  exact ⟨c ≫ₕ sheet j (c y).1, hy, rfl⟩

/-- A manifold with signed charts is locally compact. -/
theorem locallyCompactSpace_of_atlas {j : ℕ} {Y : Type*} [TopologicalSpace Y]
    {G : StructureGroupoid (SignedModel (fullSpace j))} (a : MaximalAtlas G Y) :
    LocallyCompactSpace Y := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin j)) Y :=
    { atlas := univ
      chartAt := fun y => (exists_euclideanChart a y).choose
      mem_chart_source := fun y => (exists_euclideanChart a y).choose_spec
      chart_mem_atlas := fun _ => trivial }
  exact ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin j)) Y

namespace Stratification

variable {X : Type u} [TopologicalSpace X] {n : ℕ} (S : Stratification fullSpace n X)

/-- The strata of top dimension form an open set. -/
theorem isOpen_stratum_self : IsOpen (S.stratum n) := by
  have h := (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin n)) rfl
    continuous_id Function.injective_id (exists_euclideanChart (S.strataAtlas n))
    (exists_euclideanChart S.orientation) continuous_subtype_val
    Subtype.val_injective).isOpen_range
  rwa [Subtype.range_val] at h

/-- A stratum of lower dimension has no interior points. -/
theorem interior_stratum {j : ℕ} (hj : j < n) : _root_.interior (S.stratum j) = ∅ := by
  classical
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨φ, hφ⟩ := exists_euclideanChart (S.strataAtlas j) ⟨x, interior_subset hx⟩
  obtain ⟨ψ, hψ⟩ := exists_euclideanChart S.orientation x
  obtain ⟨G, hG, hGφ⟩ := isOpen_induced_iff.1 φ.open_source
  have hmem (y : S.stratum j) : y.1 ∈ G ↔ y ∈ φ.source := by rw [← hGφ]; rfl
  let V : Set X := _root_.interior (S.stratum j) ∩ G
  have hV : IsOpen V := isOpen_interior.inter hG
  have hVs (y) (hy : y ∈ V) : y ∈ S.stratum j := interior_subset hy.1
  let f : X → EuclideanSpace ℝ (Fin j) := fun y =>
    if hy : y ∈ S.stratum j then φ ⟨y, hy⟩ else 0
  have hf (y : S.stratum j) : f y = φ y := dif_pos y.2
  have hfc : ContinuousOn f V := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (φ.continuousOn.comp_continuous (f := fun y : V => (⟨y, hVs y y.2⟩ : S.stratum j))
      (by fun_prop) fun y => (hmem _).1 y.2.2).congr fun y => (hf ⟨y, hVs y y.2⟩).symm
  have hfi : InjOn f V := fun y hy z hz h => by
    have h1 : φ ⟨y, hVs y hy⟩ = φ ⟨z, hVs z hz⟩ := (hf ⟨y, hVs y hy⟩).symm.trans
      (h.trans (hf ⟨z, hVs z hz⟩))
    exact congrArg Subtype.val (φ.injOn ((hmem _).1 hy.2) ((hmem _).1 hz.2) h1)
  have h := Brouwer.finrank_le_of_continuousOn_injOn (ψ.isOpen_inter_preimage_symm hV)
    ⟨ψ x, ψ.map_source hψ, by
      rw [mem_preimage, ψ.left_inv hψ]
      exact ⟨hx, (hmem ⟨x, interior_subset hx⟩).2 hφ⟩⟩
    (hfc.comp (ψ.continuousOn_symm.mono inter_subset_left) fun v hv => hv.2)
    (hfi.comp (ψ.symm.injOn.mono inter_subset_left) fun v hv => hv.2)
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
  omega

/-- The strata of top dimension form a dense set. -/
theorem dense_stratum_self : Dense (S.stratum n) := by
  have := S.t2Space
  have := S.secondCountableTopology
  have := locallyCompactSpace_of_atlas S.orientation
  have (j : ℕ) := locallyCompactSpace_of_atlas (S.strataAtlas j)
  let K : Fin n × ℕ → Set X := fun q => Subtype.val '' compactCovering (S.stratum q.1) q.2
  have hK (q : Fin n × ℕ) : IsCompact (K q) :=
    (isCompact_compactCovering _ _).image continuous_subtype_val
  refine (dense_iInter_of_isOpen (f := fun q => (K q)ᶜ) (fun q => (hK q).isClosed.isOpen_compl)
    fun q => ?_).mono fun x hx => ?_
  · refine interior_eq_empty_iff_dense_compl.1 (subset_eq_empty (interior_mono ?_)
      (S.interior_stratum q.1.2))
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  · obtain ⟨j, hj⟩ := S.exists_mem_stratum x
    rcases lt_trichotomy j n with h | rfl | h
    · obtain ⟨m, hm⟩ := exists_mem_compactCovering (⟨x, hj⟩ : S.stratum j)
      exact absurd ⟨⟨x, hj⟩, hm, rfl⟩ (mem_iInter.1 hx (⟨j, h⟩, m))
    · exact hj
    · exact absurd (S.skeleton_top ▸ mem_univ x) (hj.2 n h)

end Stratification

end OrientedStratified
