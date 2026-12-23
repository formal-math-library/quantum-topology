/-
Glueing data of the piece with cylindrical ends and long necks.
-/
import Canon.Lemmas.Manifold.FrameHodge.Operator
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.NeckFamily
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration

/-!
# Glueing the piece with cylindrical ends into long necks

The identifications and cut-offs of the capped necks are data of a glueing as soon as the
perturbations have the same components along the frames, and the sets where the cut-off is not
locally one leave every point.  The jet of a smooth reference, read on the piece, is that of its
restriction, the same for all necks, and it solves the equations where the cut-off is not one if
it does so in the middle half of the collar.

## Main results

* `SeibergWitten.Cylinder.IsCollar.exists_endGlueing`: the data.
* `SeibergWitten.Cylinder.ae_smoothJet_comp`: the reference read on the piece.
* `SeibergWitten.Cylinder.ae_seibergWittenAt_smoothJet`: its equation.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold Manifold.FrameHodge MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M} {τ : M → ℝ}

/-- **The glueing of the ends into long necks**: for every perturbation of a long neck with the
components of one on the piece, a glueing whose cut-off is one outside the middle half of the
collar and, near every compact set, in the end. -/
theorem IsCollar.exists_endGlueing [MeasurableSpace M] [BorelSpace M]
    (hU : IsCollar he u U τ) [Nonempty (endPiece hU)]
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) :
    ∃ (N₀ : ℝ) (j : ℝ → OpenPartialHomeomorph (endPiece hU) M) (δ : ℝ → ℝ)
      (χ : ℝ → endPiece hU → ℝ) (χ' ψ : ℝ → M → ℝ) (A : ℝ → Set (endPiece hU)),
      2 ≤ N₀ ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ n, N₀ ≤ n → ⇑(j n) = Subtype.val ∧
        (∀ (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
          (η' : (x : endPiece hU) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x ∈ (j n).source, ∀ k, η' x ![endFrame hU (k + 1) x, endFrame hU (k + 2) x] =
            η (x : M) ![stretchFrame U τ (cappedProfile n) e (k + 1) x,
              stretchFrame U τ (cappedProfile n) e (k + 2) x]) →
          IsGlueing (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile n))
            hU.isLocalFrameOn_endFrame u (fun y => (u (y : M) : E)) η η' (j n) (δ n) (χ n) (χ' n)
            (A n)) ∧
        IsSharedCutoff (stretchFrame U τ (cappedProfile n) e)
          (OpenPartialHomeomorph.ofSet U hU.isOpen) (δ n) (ψ n) (ψ n) ∧
        (∀ y, χ' n y ^ 2 + ψ n y ^ 2 = 1) ∧
        ∀ y, (y ∈ U → 1 / 4 ≤ |τ y|) → χ' n y = 1) ∧
      (∀ K, IsCompact K → ∀ᶠ n in atTop, ∀ x ∈ K, χ n =ᶠ[𝓝 x] fun _ => 1) ∧
      ∀ x, ∀ᶠ n in atTop, x ∉ A n := by
  obtain ⟨N₀, j, δ, χ, χ', ψ, hN, hδ, hj, hone⟩ := hU.exists_neckFamily
  refine ⟨N₀, j, δ, χ, χ', ψ, fun n => (interior {x | χ n x = 1})ᶜ, hN, hδ, fun n hn => ?_,
    hone, fun x => (hone {x} isCompact_singleton).mono
      fun n hn h => h (mem_interior_iff_mem_nhds.2 (hn x (mem_singleton x)))⟩
  obtain ⟨hj0, hid, hcut, hψ, hsq, hfar⟩ := hj n hn
  have hρ := isNeckProfile_cappedProfile n
  refine ⟨hj0, fun η η' hη => ⟨hid, hcut, hu, fun x _ => ?_, fun x hx k => ?_,
    isOpen_interior.measurableSet.compl, fun x _ hxA => ?_⟩, hψ, hsq, hfar⟩
  · rw [hU.direction_endFrame, hU.direction_stretchFrame hρ, hj0]
  · rw [hη x hx k, hj0]
  · have hev : χ n =ᶠ[𝓝 x] fun _ => (1 : ℝ) := mem_interior_iff_mem_nhds.1 (not_not.1 hxA)
    refine ⟨hev.self_of_nhds, fun i => ?_⟩
    unfold frameDeriv
    rw [hev.mfderiv_eq, mfderiv_const]
    rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {F : M → C₇}

/-- **The reference read on a piece**: it is the jet of the pulled back function. -/
theorem ae_smoothJet_comp {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I N] [SigmaCompactSpace N]
    {e' : Fin 3 → (x : N) → TangentSpace I x} {j : OpenPartialHomeomorph N M}
    (hj : IsFrameIdentification e' e j) (he : IsLocalFrameOn I E ∞ e univ)
    (hF : ContMDiff I 𝓘(ℝ, C₇) ∞ F) :
    ∀ᵐ x ∂frameVolume e', x ∈ j.source →
      (smoothJet he hF).1 (j x) = (F (j x), fun i => frameDeriv e' i (F ∘ j) x) := by
  filter_upwards [hj.ae_eq_comp (coeFn_smoothJet he hF)] with x hx hxs
  rw [hx hxs]
  exact Prod.ext rfl (funext fun i =>
    (hj.frameDeriv_comp hxs i (hF.mdifferentiableAt (by simp))).symm)

/-- **The reference solves the equations where the cut-off is not one**, if the function does so
in the middle half of the collar. -/
theorem ae_seibergWittenAt_smoothJet (he : IsLocalFrameOn I E ∞ e univ)
    (hF : ContMDiff I 𝓘(ℝ, C₇) ∞ F) {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {χ' : M → ℝ} (hfar : ∀ y, (y ∈ U → 1 / 4 ≤ |τ y|) → χ' y = 1)
    (hF0 : ∀ y ∈ U, |τ y| < 1 / 4 →
      seibergWittenAt he u η y (F y, fun i => frameDeriv e i F y) = 0) :
    ∀ᵐ y ∂frameVolume e, χ' y ≠ 1 →
      seibergWittenAt he u η y ((smoothJet he hF).1 y) = 0 := by
  filter_upwards [coeFn_smoothJet he hF] with y hy hne
  rw [hy]
  by_cases hyU : y ∈ U
  · exact hF0 y hyU (not_le.1 fun h => hne (hfar y fun _ => h))
  · exact absurd (hfar y fun h => absurd h hyU) hne

end SeibergWitten.Cylinder
