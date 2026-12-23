/-
The blow-up of configurations near a stratum of the compactification of Axelrod and Singer.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Central
import Canon.Lemmas.Manifold.CompactConfigurations.CloseUp
import Canon.Lemmas.Manifold.CompactConfigurations.Directions
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.BlowupPull
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.CornerCoordinates

/-!
# Blown-up configurations near a stratum

Let a closed three-manifold lie in a Euclidean space.  Near a point of a stratum of the
compactification of Axelrod and Singer the positions of distinct points and the normalised positions
of their clusters in the Euclidean space depend smoothly on the coordinates, up to the faces where
scales vanish.

## Main results

* `QuantisationTheory.BVBFV.exists_blowup_placement`
-/

open Function Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV _root_.Manifold Gauge.AxelrodSinger
  FurtherNotions.StratumCoordinates

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {m D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {ε : N → EuclideanSpace ℝ (Fin D)} {𝒮 : Finset (Finset (Fin m))}
  {x c : Fin m → N} {u : ↥𝒮 → Fin m → EuclideanSpace ℝ (Fin 3)} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Blown-up configurations near a stratum** are smooth functions of positions, screens and
scales, up to vanishing scales. -/
theorem exists_blowup_placement (h₁ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Injective ε) (h₃ : ∀ y, Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    (h : IsStratumPoint 𝒮 x u) (hc : ∀ i j, x i = x j → c i = c j)
    (hx : ∀ i, x i ∈ (extChartAt (𝓡 3) (c i)).source) {Q : X → StratumParameters 𝒮}
    (hQ : ContDiff ℝ ∞ Q) (hQF : ∀ z, h.screenFamily.IsCoordinates (Q z)) {z₀ : X}
    (hz : Q z₀ = (fun i => extChartAt (𝓡 3) (c i) (x i), u, 0)) :
    ∃ (B : X → BlowupSpace D m) (V : Set X), IsOpen V ∧ z₀ ∈ V ∧ ContDiffOn ℝ ∞ B V ∧
      ∀ z ∈ V, (∀ S, 0 < (Q z).2.2 S) →
        B z = blowupMap fun i => chartImmersion ε (c i) (placement (Q z) i) := by
  have htar : ∀ i, extChartAt (𝓡 3) (c i) (x i) ∈ (extChartAt (𝓡 3) (c i)).target := fun i =>
    (extChartAt (𝓡 3) (c i)).map_source (hx i)
  -- the points in the charts and in the Euclidean space
  let ψ : X → Fin m → EuclideanSpace ℝ (Fin 3) := fun z i => placement (Q z) i
  have hψ : ∀ i, ContDiff ℝ ∞ fun z => ψ z i := fun i => (contDiff_placement i).comp hQ
  have hψ0 : ∀ i, ψ z₀ i = extChartAt (𝓡 3) (c i) (x i) := fun i => by
    show placement (Q z₀) i = _
    rw [hz, placement_zero]
  let U₀ : Set X := ⋂ i, (fun z => ψ z i) ⁻¹' (extChartAt (𝓡 3) (c i)).target
  have hU₀ : IsOpen U₀ := isOpen_iInter_of_finite fun i =>
    (isOpen_extChartAt_target (c i)).preimage (hψ i).continuous
  have hz₀ : z₀ ∈ U₀ := mem_iInter.2 fun i => by
    rw [mem_preimage, hψ0]
    exact htar i
  let e : X → Fin m → EuclideanSpace ℝ (Fin D) := fun z i => chartImmersion ε (c i) (ψ z i)
  have he : ContDiffOn ℝ ∞ e U₀ := contDiffOn_pi.2 fun i =>
    (contDiffOn_chartImmersion h₁ (c i)).comp (hψ i).contDiffOn fun z hz => mem_iInter.1 hz i
  have he0 : ∀ i, e z₀ i = ε (x i) := fun i => by
    show chartImmersion ε (c i) (ψ z₀ i) = _
    rw [hψ0, chartImmersion, comp_apply, (extChartAt (𝓡 3) (c i)).left_inv (hx i)]
  have hS : ∀ S : Finset (Fin m), ∃ (U : Set X) (b : X → EuclideanSpace ℝ (Fin D)) (M : X → ℝ)
      (v : X → Fin m → EuclideanSpace ℝ (Fin D)), IsOpen U ∧ z₀ ∈ U ∧ ContDiffOn ℝ ∞ v U ∧
        (2 ≤ S.card → (∀ z ∈ U, ∀ i ∈ S, e z i = b z + M z • v z i) ∧
          (∀ z ∈ U, ∃ i ∈ S, ∃ j ∈ S, v z i ≠ v z j) ∧
            ∀ z, (∀ S, 0 < (Q z).2.2 S) → 0 < M z) := by
    intro S
    by_cases hS2 : 2 ≤ S.card
    swap
    · exact ⟨univ, 0, 0, 0, isOpen_univ, mem_univ _, contDiffOn_const, fun h => absurd h hS2⟩
    by_cases hSx : ∀ i ∈ S, ∀ j ∈ S, x i = x j
    · obtain ⟨T, hST, hmin⟩ := h.exists_smallest hS2 hSx
      obtain ⟨l, hl⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨i, hi, hil⟩ := h.exists_screen_ne hST hmin hS2 hl
      have hT : ∀ j ∈ S, c j = c l := fun j hj => hc j l (hSx j hj l hl)
      obtain ⟨H, W, hH, hW, hlW, hH1, hH2⟩ := exists_relativePosition
        (g := chartImmersion ε (c l)) (a := extChartAt (𝓡 3) (c l) (x l))
        (eventually_of_mem ((isOpen_extChartAt_target (c l)).mem_nhds (htar l)) fun v hv =>
          (contDiffOn_chartImmersion h₁ (c l)).contDiffAt
            ((isOpen_extChartAt_target (c l)).mem_nhds hv))
      let M : X → ℝ := fun z => scaleProduct (Q z).2.2 T
      let v : X → Fin m → EuclideanSpace ℝ (Fin D) := fun z j =>
        H (ψ z l, M z, closeUp T.1 (Q z) j - closeUp T.1 (Q z) l)
      have hv : ContDiff ℝ ∞ v := contDiff_pi.2 fun j => hH.comp ((hψ l).prodMk
        (((contDiff_scaleProduct T).comp hQ).prodMk
          (((contDiff_apply ℝ _ j).comp ((contDiff_closeUp T.1).comp hQ)).sub
            ((contDiff_apply ℝ _ l).comp ((contDiff_closeUp T.1).comp hQ)))))
      have hv0 : ∀ j, v z₀ j = fderiv ℝ (chartImmersion ε (c l)) (extChartAt (𝓡 3) (c l) (x l))
          (u T j - u T l) := fun j => by
        show H (ψ z₀ l, scaleProduct (Q z₀).2.2 T, _) = _
        rw [hψ0, hz, scaleProduct_zero, closeUp_zero, hH2 _ _ hlW]
      have hne : v z₀ i ≠ v z₀ l := by
        rw [hv0, hv0]
        exact fun h' => hil (sub_left_injective
          (injective_fderiv_chartImmersion h₁ h₃ _ (htar l) h'))
      refine ⟨(⋂ j ∈ S, (fun z => ψ z j) ⁻¹' W) ∩ {z | v z i ≠ v z l}, fun z => e z l, M, v,
        (isOpen_biInter_finset fun j _ => hW.preimage (hψ j).continuous).inter
          (isOpen_ne_fun (contDiff_pi.1 hv i).continuous (contDiff_pi.1 hv l).continuous),
            ⟨?_, hne⟩, hv.contDiffOn, fun _ => ⟨fun z hz j hj => ?_, fun z hz =>
              ⟨i, hi, l, hl, hz.2⟩, fun z hpos => ?_⟩⟩
      · refine mem_iInter₂.2 fun j hj => ?_
        rw [mem_preimage, hψ0, hT j hj, hSx j hj l hl]
        exact hlW
      · have hj' := mem_iInter₂.1 hz.1 j hj
        have hsplit : ψ z j = ψ z l + M z • (closeUp T.1 (Q z) j - closeUp T.1 (Q z) l) :=
          sub_eq_iff_eq_add'.1 (ScreenFamily.placement_sub_placement_of_mem (hQF z) T (hST hj)
            (hST hl))
        show chartImmersion ε (c j) (ψ z j) = _
        rw [mem_preimage, hsplit] at hj'
        rw [hT j hj, hsplit]
        exact hH1 _ _ _ (mem_iInter₂.1 hz.1 l hl) hj'
      · refine Finset.prod_pos fun R _ => ?_
        split_ifs
        exacts [hpos R, one_pos]
    · push Not at hSx
      obtain ⟨i, hi, j, hj, hij⟩ := hSx
      refine ⟨U₀ ∩ e ⁻¹' {p | p i ≠ p j}, 0, 1, e, he.continuousOn.isOpen_inter_preimage hU₀
        (isOpen_ne_fun (continuous_apply i) (continuous_apply j)), ⟨hz₀, ?_⟩,
          he.mono inter_subset_left, fun _ => ⟨fun z _ k _ => by simp, fun z hz =>
            ⟨i, hi, j, hj, hz.2⟩, fun _ _ => one_pos⟩⟩
      show e z₀ i ≠ e z₀ j
      rw [he0, he0]
      exact fun h' => hij (h₂ h')
  choose U b M v hU hzU hv hUS using hS
  have hU₁ : IsOpen (U₀ ∩ ⋂ S, U S) := hU₀.inter (isOpen_iInter_of_finite hU)
  have hUO : ∀ S, U₀ ∩ ⋂ S, U S ⊆ U S := fun S => inter_subset_right.trans (iInter_subset U S)
  obtain ⟨B, V, hV, hUV, hB, hBv⟩ := exists_blowupLift hU₁ Subset.rfl b M v
    (he.mono inter_subset_left) (fun S => (hv S).mono (hUO S))
    (fun S hS z hz => (hUS S hS).1 z (hUO S hz)) (fun S hS z hz => (hUS S hS).2.1 z (hUO S hz))
  exact ⟨B, U₀ ∩ ⋂ S, U S, hU₁, ⟨hz₀, mem_iInter.2 hzU⟩, hB.mono hUV, fun z hz hpos =>
    hBv z hz fun S hS => (hUS S hS).2.2 z hpos⟩

end QuantisationTheory.BVBFV

end
