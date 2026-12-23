import Canon.Geometry.Manifold.RiemannSurface.Bordered
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.SingularHomology.DetectionGenerator
import Canon.Lemmas.SingularHomology.EulerParts
import Canon.Lemmas.SingularHomology.NoncompactVanishing

/-!
# The Euler characteristic of a compact surface and its components

The homology of a connected compact surface vanishes above degree two, and in degree two it embeds
in the local homology at a point, so its Betti numbers in degrees zero and two are at most one.
Hence the Euler characteristic of a compact surface is at most twice the number of its components.

## Main results

* `StatementNotions.CurveArea.eulerCharacteristic_le_two`: connected surfaces.
* `StatementNotions.CurveArea.eulerCharacteristic_le_two_mul_card`: all compact surfaces.
-/

open AlgebraicTopology CategoryTheory Set Topology
open scoped Manifold

noncomputable section

namespace StatementNotions.CurveArea

/-- An open embedding into the half plane that misses its boundary is one into the plane. -/
theorem isOpenEmbedding_val_comp {U : Type*} [TopologicalSpace U] {φ : U → EuclideanHalfSpace 2}
    (hφ : IsOpenEmbedding φ) (h : ∀ y, (φ y).1 0 ≠ 0) : IsOpenEmbedding fun y => (φ y).1 := by
  obtain ⟨V, hV, hr⟩ := isOpen_induced_iff.1 hφ.isOpen_range
  refine ⟨IsEmbedding.subtypeVal.comp hφ.isEmbedding, ?_⟩
  rw [show range (fun y => (φ y).1) = V ∩ {v | 0 < v 0} from Set.ext fun v => ⟨?_, ?_⟩]
  · exact hV.inter (isOpen_lt continuous_const (by fun_prop))
  · rintro ⟨y, rfl⟩
    exact ⟨hr.ge ⟨y, rfl⟩, (φ y).2.lt_of_ne' (h y)⟩
  · rintro ⟨hv, h0⟩
    obtain ⟨y, hy⟩ := hr.le (show (⟨v, le_of_lt h0⟩ : EuclideanHalfSpace 2) ∈ _ from hv)
    exact ⟨y, congrArg Subtype.val hy⟩

section

variable (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y] [T2Space Y]
  [CompactSpace Y] [ConnectedSpace Y]

/-- The second Betti number of a connected compact surface is at most one. -/
theorem toNat_bettiNumber_two_le_one : (bettiNumber 2 Y).toNat ≤ 1 := by
  have hY (y : Y) : ∃ (U : Set Y) (φ : U → EuclideanHalfSpace 2),
      IsOpen U ∧ y ∈ U ∧ IsOpenEmbedding φ :=
    ⟨_, _, (chartAt _ y).open_source, mem_chart_source _ y, (chartAt _ y).isOpenEmbedding_restrict⟩
  let e : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)) ≃ₗ[ℤ]
      (singularChainComplexB ℤ (univ : Set Y)).homology 2 :=
    (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (Homeomorph.Set.univ Y)).symm
  rw [toNat_bettiNumber_eq_finrank_of_linearEquiv e]
  by_cases hb : ∃ (U : Set Y) (φ : U → EuclideanHalfSpace 2) (y : U),
      IsOpen U ∧ IsOpenEmbedding φ ∧ (φ y).1 0 = 0
  · have := subsingleton_homology_univ_of_boundary_point ℤ hY hb
    exact (Module.finrank_zero_of_subsingleton (R := ℤ)).le.trans zero_le_one
  · obtain ⟨x⟩ : Nonempty Y := inferInstance
    obtain ⟨U, φ, hU, hx, hφ⟩ := hY x
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    obtain ⟨μ, hμ⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ
      ((hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
        ((isOpenEmbedding_val_comp hφ fun y hy =>
          hb ⟨U, φ, y, hU, hφ, hy⟩).toOpenPartialHomeomorph _))
      (x := x) (by simpa using hx) finrank_euclideanSpace_fin
    let l : homologyAlong ℤ ({x} : Set Y) 2 ≃ₗ[ℤ] ℤ :=
      (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ μ) hμ).symm
    let f : (singularChainComplexB ℤ (univ : Set Y)).homology 2 →ₗ[ℤ]
        homologyAlong ℤ ({x} : Set Y) 2 :=
      (relativeHomology.fromAbsolute ℤ (univ : Set Y) {x}ᶜ (subset_univ _) 2).hom
    have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun z hz =>
      eq_zero_of_fromAbsolute_compl_singleton_eq_zero ℤ hY x z hz
    exact (LinearMap.finrank_le_finrank_of_injective (f := l.toLinearMap ∘ₗ f)
      (l.injective.comp hf)).trans (Module.finrank_self ℤ).le

/-- **The Euler characteristic of a connected compact surface is at most two.** -/
theorem eulerCharacteristic_le_two : eulerCharacteristic Y ≤ 2 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) Y
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := Y)
  rw [eulerCharacteristic_eq_sum_range 3 fun n hn =>
    have := subsingleton_singularHomology_of_lt ℤ (n := 2) (fun y : Y => ⟨_, _,
      (chartAt (EuclideanHalfSpace 2) y).open_source, mem_chart_source _ y,
      (chartAt _ y).isOpenEmbedding_restrict⟩) hn (ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
    bettiNumber_eq_zero_of_subsingleton n _]
  have h2 := toNat_bettiNumber_two_le_one Y
  have h0 : (bettiNumber 0 Y).toNat = 1 := by
    rw [bettiNumber_zero_of_pathConnectedSpace, Cardinal.one_toNat]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0]
  omega

end

/-- **The Euler characteristic of a compact surface is at most twice the number of its
components.** -/
theorem eulerCharacteristic_le_two_mul_card (S : Type) [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] :
    Finite (ConnectedComponents S) ∧
      eulerCharacteristic S ≤ 2 * Nat.card (ConnectedComponents S) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have hfin : Finite (ConnectedComponents S) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents S)
  have key (c : ConnectedComponents S) :
      (∃ N, IsHomologyFinite ↥(ConnectedComponents.mk ⁻¹' {c}) N) ∧
        eulerCharacteristic ↥(ConnectedComponents.mk ⁻¹' {c}) ≤ 2 := by
    have hc : IsClopen (ConnectedComponents.mk ⁻¹' {c}) :=
      (isClopen_discrete _).preimage ConnectedComponents.continuous_coe
    have hcc : IsConnected (ConnectedComponents.mk ⁻¹' {c}) := by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      rw [connectedComponents_preimage_singleton]
      exact isConnected_connectedComponent
    let O : TopologicalSpace.Opens S := ⟨_, hc.2⟩
    have : CompactSpace O := isCompact_iff_compactSpace.1 hc.1.isCompact
    have : ConnectedSpace O := isConnected_iff_connectedSpace.1 hcc
    exact ⟨exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) O, eulerCharacteristic_le_two O⟩
  choose N hN using fun c => (key c).1
  rw [eulerCharacteristic_eq_sum_components fun c =>
    (hN c).mono (Finset.le_sup (Finset.mem_univ c))]
  refine ⟨hfin, (Finset.sum_le_card_nsmul _ _ 2 fun c _ => (key c).2).trans ?_⟩
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_comm]

end StatementNotions.CurveArea
