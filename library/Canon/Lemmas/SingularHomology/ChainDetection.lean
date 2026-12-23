/-
Top-dimensional relative cycles of a manifold are detected at one point.
-/
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.SingularHomology.RelativeChainClass

/-!
# Detection of relative cycles at one point

Let `Y` be a Hausdorff space with charts in the open half space of `ℝⁿ`, a manifold without
boundary, and let `B` be a set whose complement is compact and preconnected. A singular
`n`-chain with boundary in `B` that is a boundary plus a chain avoiding one point outside `B` is
a boundary plus a chain in `B`.

## Main results

* `SingularSubdivision.exists_eq_sbdry_add_of_local`.
-/

universe u

noncomputable section

open AlgebraicTopology CategoryTheory Finsupp Set Topology

namespace SingularSubdivision

variable {Y : Type u} [TopologicalSpace Y] {n : ℕ}

/-- A nested pair of complements changes the class by the restriction. -/
theorem map_id_relativeClass {B B' : Set Y} (h : B ⊆ B') (z : SChain Y (n + 1))
    (hz : ∀ τ ∈ (sbdry Y n z).support, range τ ⊆ B) :
    (relativeHomology.map ℤ (ContinuousMap.id Y) (subset_univ B) (subset_univ B') (mapsTo_univ _ _)
      (fun _ hx => h hx : MapsTo (ContinuousMap.id Y) B B') (n + 1)).hom (relativeClass B z) =
        relativeClass B' z := by
  exact (map_relativeClass (ContinuousMap.id Y) (fun _ hx => h hx) z hz).trans (by rw [push_id])

/-- **A relative cycle that vanishes at one point vanishes.** -/
theorem exists_eq_sbdry_add_of_local [T2Space Y]
    (hY : ∀ y : Y, ∃ (U : Set Y) (φ : U → EuclideanHalfSpace (n + 1)),
      IsOpen U ∧ y ∈ U ∧ IsOpenEmbedding φ ∧ ∀ u, 0 < (φ u).1 0)
    {B : Set Y} (hK : IsCompact Bᶜ) (hconn : IsPreconnected Bᶜ) {x : Y}
    (hx : x ∉ B) (z : SChain Y (n + 1)) (hz : ∀ τ ∈ (sbdry Y n z).support, range τ ⊆ B)
    (hloc : ∃ (b : SChain Y (n + 2)) (e : SChain Y (n + 1)),
      z = sbdry Y (n + 1) b + e ∧ ∀ τ ∈ e.support, x ∉ range τ) :
    ∃ (b : SChain Y (n + 2)) (e : SChain Y (n + 1)),
      z = sbdry Y (n + 1) b + e ∧ ∀ τ ∈ e.support, range τ ⊆ B := by
  classical
  refine (relativeClass_eq_zero_iff z hz).1 ?_
  set C : Set Y := ⋃ τ ∈ (sbdry Y n z).support, range τ with hC
  have hCB : C ⊆ B := iUnion₂_subset hz
  have hCcl : IsClosed C :=
    ((sbdry Y n z).support.finite_toSet.isCompact_biUnion fun τ _ =>
      isCompact_range τ.continuous).isClosed
  have hzC : ∀ {A : Set Y}, Disjoint A C → ∀ τ ∈ (sbdry Y n z).support, range τ ⊆ Aᶜ :=
    fun hA τ hτ p hp hpA => Set.disjoint_left.1 hA hpA (mem_biUnion hτ hp)
  have hdis : ∀ {y : Y}, y ∉ C → Disjoint ({y} : Set Y) C := fun hy =>
    disjoint_singleton_left.2 hy
  -- the points at which the class vanishes
  let Z : Set Y := {y | y ∉ C ∧ relativeClass ({y}ᶜ : Set Y) z = 0}
  have hloc' : ∀ y ∉ C, ∃ A ∈ 𝓝 y, A ⊆ Cᶜ ∧ ∀ y' ∈ A, y' ∈ Z ↔ y ∈ Z := by
    intro y hy
    obtain ⟨U, φ, hU, hyU, hφ, hpos⟩ := hY y
    obtain ⟨A, hA, hAy, hAC⟩ :=
      exists_mem_chartConvexPieces_mem_nhds hU hφ ⟨y, hyU⟩ hCcl.isOpen_compl hy
    obtain ⟨K, hK', hKc, hKU, rfl⟩ := hA
    have hposK : ∀ p ∈ K, 0 < p.1 0 := fun p hp => by
      obtain ⟨u, rfl⟩ := hKU hp
      exact hpos u
    have hzA := hzC (disjoint_left.2 fun p hp => hAC hp)
    have key : ∀ p ∈ Subtype.val '' (φ ⁻¹' K),
        p ∈ Z ↔ relativeClass (Subtype.val '' (φ ⁻¹' K))ᶜ z = 0 := fun p hp => by
      have hiso : IsIso (homologyAlong.restrict ℤ (singleton_subset_iff.2 hp) (n + 1)) :=
        homologyAlong.isIso_restrict_singleton_of_convex_of_interior ℤ hU φ hφ hK' hKc hKU hposK
          hp (n + 1)
      have hmap := map_id_relativeClass (compl_subset_compl.2 (singleton_subset_iff.2 hp)) z hzA
      constructor
      · rintro ⟨-, h0⟩
        exact (ConcreteCategory.bijective_of_isIso
          (homologyAlong.restrict ℤ (singleton_subset_iff.2 hp) (n + 1))).1
            ((hmap.trans h0).trans (map_zero _).symm)
      · intro h0
        exact ⟨hAC hp, hmap.symm.trans ((congrArg _ h0).trans (map_zero _))⟩
    exact ⟨_, hAy, hAC, fun y' hy' => (key y' hy').trans (key y (mem_of_mem_nhds hAy)).symm⟩
  have hopen : IsOpen Z ∧ IsOpen (Cᶜ \ Z) := by
    constructor <;> refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    · obtain ⟨A, hA, -, h⟩ := hloc' y hy.1
      exact Filter.mem_of_superset hA fun y' hy' => (h y' hy').2 hy
    · obtain ⟨A, hA, hAC, h⟩ := hloc' y hy.1
      exact Filter.mem_of_superset hA fun y' hy' =>
        ⟨hAC hy', fun h' => hy.2 ((h y' hy').1 h')⟩
  have hBC : Bᶜ ⊆ Cᶜ := compl_subset_compl.2 hCB
  have hxZ : x ∈ Z := by
    obtain ⟨b, e, hbe, he⟩ := hloc
    refine ⟨fun h => hx (hCB h), (relativeClass_eq_zero_iff z
      (hzC (hdis fun h => hx (hCB h)))).2 ⟨b, e, hbe, fun τ hτ p hp hpx => ?_⟩⟩
    exact he τ hτ (mem_singleton_iff.1 hpx ▸ hp)
  have hall : Bᶜ ⊆ Z := hconn.subset_left_of_subset_union hopen.1 hopen.2
    disjoint_sdiff_right (fun y hy => by
      by_cases h : y ∈ Z
      · exact Or.inl h
      · exact Or.inr ⟨hBC hy, h⟩) ⟨x, hx, hxZ⟩
  have hdet := (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts ℤ
    (fun y => (hY y).imp fun U ⟨φ, hU, hy, hφ, _⟩ => ⟨φ, hU, hy, hφ⟩) hK).2
  have hBB : Bᶜᶜ = B := compl_compl B
  have hz' : ∀ τ ∈ (sbdry Y n z).support, range τ ⊆ Bᶜᶜ := hBB.symm ▸ hz
  have h0 : relativeClass Bᶜᶜ z = 0 := hdet _ fun y hy =>
    (map_id_relativeClass (compl_subset_compl.2 (singleton_subset_iff.2 hy)) z hz').trans
      (hall hy).2
  exact (relativeClass_eq_zero_iff z hz).2 (by
    obtain ⟨b, e, hbe, he⟩ := (relativeClass_eq_zero_iff z hz').1 h0
    exact ⟨b, e, hbe, fun τ hτ => hBB ▸ he τ hτ⟩)

end SingularSubdivision
