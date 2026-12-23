/-
The action of an integral swirl at the rim of a filled hole.
-/
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BoundaryTwist
import Canon.Lemmas.StableMappingClass.Holed.FillingMap

/-!
# Swirls at the rim of a filled hole

An integral swirl about the disc of a filling conjugates the loops at the rim by the power of the
rim.

## Main results

* `StableMappingClass.DiscFilling.mapOfEq_swirl_rim`: the action at the rim.
* `StableMappingClass.DiscFilling.exists_rimCircle`: a parametrised rim.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open FundamentalGroup

noncomputable section

namespace StableMappingClass.DiscFilling

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] {o' : Manifold.Orientation (𝓡∂ 2) S'}
  {Φ : DiscFilling o o'} [T2Space S'] [CompactSpace S] {n : ℤ} {t : nearFixing o}

/-- The extension of a swirl is the swirl of the filled surface. -/
theorem extend_swirl_apply (ht : ∀ x, Φ.map ((t : S ≃ₜ S) x) = swirl Φ.disc n (Φ.map x))
    (y : S') : (Φ.extend t : S' ≃ₜ S') y = swirl Φ.disc n y := by
  by_cases hy : y ∈ range Φ.map
  · obtain ⟨x, rfl⟩ := hy
    rw [Φ.extend_map, ht]
  · rw [Φ.extend_of_notMem t hy]
    rw [Φ.range_map, notMem_compl_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [swirl_apply Φ.injective_disc, planeSwirl_intCast_of_le_two n
      ((mem_ball_zero_iff.1 hz).le.trans one_le_two)]

/-- **A swirl conjugates the loops at the rim by the power of the rim.** -/
theorem mapOfEq_swirl_rim (ht : ∀ x, Φ.map ((t : S ≃ₜ S) x) = swirl Φ.disc n (Φ.map x))
    (c : C(Circle, S)) (hc : ∀ z, Φ.map (c z) = Φ.disc (Surface.circlePlane z))
    (hfix : (t : S ≃ₜ S) (c 1) = c 1) (a : FundamentalGroup S (c 1)) :
    mapOfEq ((t : S ≃ₜ S) : C(S, S)) hfix a = circleClass c ^ n * a * (circleClass c ^ n)⁻¹ := by
  have hemb : IsOpenEmbedding Φ.disc := Φ.isOpenEmbedding_disc
  let e : S ≃ₜ ((Φ.disc '' ball 0 1)ᶜ : Set S') :=
    Φ.isClosedEmbedding_map.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr Φ.range_map)
  let i : C(S, ({Φ.disc 0}ᶜ : Set S')) :=
    (Canon.complBallToPunctured Φ.disc).comp (e : C(S, ((Φ.disc '' ball 0 1)ᶜ : Set S')))
  have hi : Injective (FundamentalGroup.map i (c 1)) := by
    intro x y hxy
    simp only [i, map_comp_apply] at hxy
    exact (map_homeomorph_bijective e (c 1)).1
      ((Canon.bijective_map_compl_image_ball hemb (e (c 1))).1 hxy)
  let T := puncturedHomeo (p := Φ.disc 0) (Φ.extend t : S' ≃ₜ S') (Φ.extend_centre t)
  have hTi : ∀ x, i ((t : S ≃ₜ S) x) = T (i x) := fun x =>
    Subtype.ext (Φ.extend_map t x).symm
  have hT1 : T (i (c 1)) = i (c 1) := (hTi _).symm.trans (congrArg i hfix)
  refine hi ?_
  rw [map_mapOfEq_of_semiconj i ((t : S ≃ₜ S) : C(S, S))
    (T : C(({Φ.disc 0}ᶜ : Set S'), ({Φ.disc 0}ᶜ : Set S'))) hTi hfix hT1 a]
  refine (mapOfEq_swirl hemb n _ (fun y => Φ.extend_swirl_apply ht y) (i.comp c) hc hT1
    (FundamentalGroup.map i (c 1) a)).trans ?_
  rw [map_mul, map_mul, map_inv, map_zpow]
  rfl

/-- A parametrised rim in the surface. -/
theorem exists_rimCircle (Φ : DiscFilling o o') :
    ∃ c : C(Circle, S), Injective c ∧ (∀ z, Φ.map (c z) = Φ.disc (Surface.circlePlane z)) ∧
      Φ.map '' range c = Φ.disc '' sphere 0 1 := by
  have hmem : ∀ z, Φ.disc (Surface.circlePlane z) ∈ range Φ.map := fun z =>
    image_subset_range _ _ (Φ.image_boundary.ge
      (Or.inr (mem_image_of_mem _ (by simp [Surface.norm_circlePlane]))))
  choose b hb using hmem
  have hbc : Continuous b := by
    rw [Φ.isClosedEmbedding_map.isInducing.continuous_iff,
      show Φ.map ∘ b = Φ.disc ∘ Surface.circlePlane from funext hb]
    exact Φ.contMDiff_disc.continuous.comp Surface.continuous_circlePlane
  refine ⟨⟨b, hbc⟩, fun u v huv => Surface.injective_circlePlane (Φ.injective_disc
    ((hb u).symm.trans ((congrArg Φ.map huv).trans (hb v)))), hb, ?_⟩
  show Φ.map '' range b = _
  rw [← range_comp, show Φ.map ∘ b = Φ.disc ∘ Surface.circlePlane from funext hb, range_comp,
    Surface.range_circlePlane]

end StableMappingClass.DiscFilling
