/-
The Euler characteristic of a compact surface and the number of its boundary circles.
-/
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.SingularHomology.DetectionGenerator
import Canon.Lemmas.SingularHomology.NoncompactVanishing
import Canon.Lemmas.TopManifold.EulerNonpos
import Canon.Surface.BoundaryComponents

/-!
# Euler characteristics and boundary circles

A connected compact surface with boundary has no homology in degree two, so its Euler characteristic
is at most one.  Hence a compact surface none of whose closed components has positive Euler
characteristic has at most as large an Euler characteristic as it has boundary circles.

## Main results

* `Surface.eulerCharacteristic_le_one_of_boundary`: connected surfaces with boundary.
* `Surface.eulerCharacteristic_le_numBoundaryComponents`: compact surfaces.
-/

open Set Topology AlgebraicTopology TopManifold
open scoped Manifold

noncomputable section

namespace Surface

/-- **A connected compact surface with boundary has no homology in degree two**, so its Euler
characteristic is one less the first Betti number. -/
theorem eulerCharacteristic_eq_one_sub_of_boundary (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] [CompactSpace Y] [ConnectedSpace Y]
    (hb : (boundary 2 Y).Nonempty) :
    eulerCharacteristic Y = 1 - ((bettiNumber 1 Y).toNat : ℤ) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) Y
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := Y)
  have hY (y : Y) : ∃ (U : Set Y) (φ : U → EuclideanHalfSpace 2),
      IsOpen U ∧ y ∈ U ∧ IsOpenEmbedding φ :=
    ⟨_, _, (chartAt _ y).open_source, mem_chart_source _ y, (chartAt _ y).isOpenEmbedding_restrict⟩
  obtain ⟨y, Φ, hy, h0⟩ := hb
  have h2' := subsingleton_homology_univ_of_boundary_point ℤ hY
    ⟨_, _, ⟨y, hy⟩, Φ.open_source, Φ.isOpenEmbedding_restrict, h0⟩
  let e : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)) ≃ₗ[ℤ]
      (singularChainComplexB ℤ (univ : Set Y)).homology 2 :=
    (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (Homeomorph.Set.univ Y)).symm
  have h2 : (bettiNumber 2 Y).toNat = 0 := by
    rw [toNat_bettiNumber_eq_finrank_of_linearEquiv e]
    exact Module.finrank_zero_of_subsingleton
  have h0' : (bettiNumber 0 Y).toNat = 1 := by
    rw [bettiNumber_zero_of_pathConnectedSpace, Cardinal.one_toNat]
  rw [eulerCharacteristic_eq_sum_range 3 fun n hn =>
    have := subsingleton_singularHomology_of_lt ℤ (n := 2) (fun y : Y => ⟨_, _,
      (chartAt (EuclideanHalfSpace 2) y).open_source, mem_chart_source _ y,
      (chartAt _ y).isOpenEmbedding_restrict⟩) hn (ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
    bettiNumber_eq_zero_of_subsingleton n _]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0', h2]
  norm_num
  ring

/-- **A connected compact surface with boundary has Euler characteristic at most one.** -/
theorem eulerCharacteristic_le_one_of_boundary (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] [CompactSpace Y] [ConnectedSpace Y]
    (hb : (boundary 2 Y).Nonempty) : eulerCharacteristic Y ≤ 1 := by
  rw [eulerCharacteristic_eq_one_sub_of_boundary Y hb]
  omega

/-- **The Euler characteristic and the boundary circles.**  If no closed component of a compact
surface has positive Euler characteristic, then the Euler characteristic of the surface is at most
the number of its boundary circles. -/
theorem eulerCharacteristic_le_numBoundaryComponents {F : Type} [TopologicalSpace F]
    [CompactSpace F] (hF : IsTopologicalManifold 2 F)
    (h : ∀ x : F, Disjoint (connectedComponent x) (boundary 2 F) →
      eulerCharacteristic ↥(connectedComponent x) ≤ 0) :
    eulerCharacteristic F ≤ numBoundaryComponents F := by
  classical
  have : T2Space F := hF.t2Space
  choose e he using hF.exists_halfSpace_chart
  let _ : ChartedSpace (EuclideanHalfSpace 2) F :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) F
  have hfin : Finite (ConnectedComponents F) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents F)
  have hB : IsClosed (boundary 2 F) :=
    isClosed_boundary_of_forall_exists_chart hF.exists_halfSpace_chart
  have : CompactSpace (boundary 2 F) := isCompact_iff_compactSpace.1 hB.isCompact
  choose b hb using fun x : boundary 2 F => exists_chart_boundary (n := 1) x
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (boundary 2 F) :=
    { atlas := range b, chartAt := b, mem_chart_source := hb, chart_mem_atlas := mem_range_self }
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) (boundary 2 F)
  have hfin' : Finite (ConnectedComponents (boundary 2 F)) := finite_of_compact_of_discrete
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_components (𝓡∂ 2) F
  let f := (continuous_subtype_val (p := (· ∈ boundary 2 F))).connectedComponentsMap
  have key (c : ConnectedComponents F) : eulerCharacteristic ↥(ConnectedComponents.mk ⁻¹' {c}) ≤
      if c ∈ range f then 1 else 0 := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    split_ifs with hc
    · obtain ⟨z, hz⟩ := hc
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe z
      have hyx : (y : F) ∈ connectedComponent x := by
        rw [← connectedComponents_preimage_singleton]
        exact hz
      let O : TopologicalSpace.Opens F := ⟨connectedComponent x, isOpen_connectedComponent⟩
      have : CompactSpace O := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
      have : ConnectedSpace O := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
      exact eulerCharacteristic_le_one_of_boundary O ⟨⟨y, hyx⟩,
        (mem_boundary_iff_of_isOpenEmbedding O.isOpenEmbedding' ⟨y, hyx⟩).1 y.2⟩
    · refine h x (disjoint_left.2 fun y hy hyb => hc ⟨.mk ⟨y, hyb⟩, ?_⟩)
      rw [← connectedComponents_preimage_singleton] at hy
      exact hy
  rw [eulerCharacteristic_eq_sum_components hN]
  refine (Finset.sum_le_sum fun c _ => key c).trans ?_
  rw [Finset.sum_boole, numBoundaryComponents]
  have h1 : (Finset.univ.filter (· ∈ range f)).card = Nat.card (range f) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h1]
  exact_mod_cast Finite.card_range_le f

end Surface
