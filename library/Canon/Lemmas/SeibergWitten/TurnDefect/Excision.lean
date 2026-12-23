/-
Excision of the parities of fields on two manifolds with a common piece.
-/
import Canon.Lemmas.SeibergWitten.TurnDefect.DefectExcision
import Canon.Lemmas.SeibergWitten.TurnDefect.DefectPath

/-!
# Excision of parities

Two closed framed manifolds have a common piece, and two pairs of unit fields correspond there and
each agree away from a compact set of the piece.  Then the products of the two parities agree, by
the excision of defects at the zero configurations.

## Main results

* `SeibergWitten.IsFrameOverlap.turnParity_mul_eq`: the excision.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Quaternion Manifold MeasureTheory Module SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [CompactSpace N]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [MeasurableSpace S]
  [BorelSpace S] [BoundarylessManifold I S] [T2Space S] [SigmaCompactSpace S]
  {e : Fin 3 → (y : M) → TangentSpace I y} {u : (y : M) → TangentSpace I y}
  {e' : Fin 3 → (y : N) → TangentSpace I y} {u' : (y : N) → TangentSpace I y}
  {f f' : Fin 3 → (x : S) → TangentSpace I x}
  {j : OpenPartialHomeomorph S M} {j' : OpenPartialHomeomorph S N}
  {hf' : IsLocalFrameOn I E ∞ f' univ}

namespace IsFrameOverlap

/-- **Excision.**  Two pairs of unit fields which correspond on a common piece, and each agree
away from a compact set of it, have products of parities which agree. -/
theorem turnParity_mul_eq (hE : finrank ℝ E = 3) (h : IsFrameOverlap hf' f e e' j j')
    (hf : IsLocalFrameOn I E ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hu : ContMDiff I I.tangent ∞ (fun y => (⟨y, u y⟩ : TangentBundle I M)) ∧ ∀ y, u y ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun y => (⟨y, u' y⟩ : TangentBundle I N)) ∧ ∀ y, u' y ≠ 0)
    (hdir : ∀ x, direction he u (j x) = frameMatrix hf' f x *ᵥ direction he' u' (j' x))
    {q₁ q₂ : M → Fin 3 → ℝ} {q₁' q₂' : N → Fin 3 → ℝ}
    (hq₁ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q₁) (hq₂ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q₂)
    (hq₁' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q₁') (hq₂' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q₂')
    (h₁ : ∀ y, q₁ y ⬝ᵥ q₁ y = 1) (h₂ : ∀ y, q₂ y ⬝ᵥ q₂ y = 1)
    (h₁' : ∀ y, q₁' y ⬝ᵥ q₁' y = 1) (h₂' : ∀ y, q₂' y ⬝ᵥ q₂' y = 1)
    (hqq₁ : ∀ x, q₁ (j x) = frameMatrix hf' f x *ᵥ q₁' (j' x))
    (hqq₂ : ∀ x, q₂ (j x) = frameMatrix hf' f x *ᵥ q₂' (j' x))
    {K : Set S} (hK : IsCompact K) (hKM : ∀ y ∉ j '' K, q₁ y = q₂ y)
    (hKN : ∀ y ∉ j' '' K, q₁' y = q₂' y) :
    turnParity hE he hu hq₁ * turnParity hE he hu hq₂ =
      turnParity hE he' hu' hq₁' * turnParity hE he' hu' hq₂' := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have := completeSpace_frameSobolevJets (V := V₈) he'
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace H S
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact H S
  obtain ⟨L, hL, hKL, -⟩ := exists_compact_between hK isOpen_univ (subset_univ _)
  obtain ⟨φ, hφ1, hφ0, hφb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) I
    hK.isClosed hKL
  have hsub : K ⊆ {x | φ x = 1} := fun x hx => hφ1.self_of_nhdsSet x hx
  obtain ⟨A, C, hA, hC, hcr, hpar, hJ₁, hJ₂⟩ := exists_defectPath hE he hu hq₁ h₁ hq₂ h₂
  obtain ⟨A', C', hA', hC', hcr', hpar', hJ₁', hJ₂'⟩ :=
    exists_defectPath hE he' hu' hq₁' h₁' hq₂' h₂'
  rw [← hpar, ← hpar']
  exact h.negOnePow_segmentFlow_eq_of_defects hf he he' hu hu' hdir hq₁ hq₂ hq₁' hq₂' h₁ h₁' h₂'
    hqq₁ hqq₂ φ.contMDiff (HasCompactSupport.intro hL hφ0)
    (fun x => abs_le.2 ⟨by linarith [(hφb x).1], (hφb x).2⟩)
    (fun y hy => image_mono hsub (by_contra fun h' => hy (hKM y h')))
    (fun y hy => image_mono hsub (by_contra fun h' => hy (hKN y h')))
    (ρ := fun _ => 0) (ρ' := fun _ => 0) (fun x _ => ⟨rfl, rfl⟩) hA hC hA' hC' one_pos
    (fun t _ => (hcr t).gapResolvent 1) (fun t _ => (hcr' t).gapResolvent 1) hJ₁ hJ₂ hJ₁' hJ₂'

end IsFrameOverlap

end SeibergWitten

end
