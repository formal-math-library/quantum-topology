/-
The configurations glued from tuples of monopoles of the pieces of a cut, on all long necks.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.NeckFamily
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.GluedConfiguration
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Reference

/-!
# The glued configurations of all tuples

The reference of a cut manifold with necks, the configurations of all tuples on the manifold with
the middle tori removed and one family of cut-offs give configurations on all long necks.

## Main definitions

* `SeibergWitten.TorsionSide.TorusCut.Neck.IsGluedTuples`: glued configurations of all tuples.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_glued_tuples`: the configurations.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Module Manifold Quaternion MeasureTheory TopologicalSpace

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  (N : C.Neck d)

/-- The glued configurations of all tuples of monopoles `p` of the pieces: the reference `R` of
the manifold, the configurations `F` with differences `D` to it on the manifold with the middle
tori removed, the cut-offs of the necks and the configurations `c` glued from `D`. -/
structure IsGluedTuples (h : C.IsMatched d r) [CompactSpace M.carrier]
    (p : ∀ a, (d a).Zero → EndSolution (d a).isFrame (d a).endField (d a).form (d a).reference)
    (R : M.carrier → C₇)
    (hR : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ R)
    (F : (∀ a, (d a).Zero) → endPiece (N.isCollar h) → C₇)
    (D : (∀ a, (d a).Zero) → Configuration (N.isCollar h).isLocalFrameOn_endFrame)
    (N₀ : ℝ) (j : ℝ → OpenPartialHomeomorph (endPiece (N.isCollar h)) M.carrier) (δ : ℝ → ℝ)
    (χ : ℝ → endPiece (N.isCollar h) → ℝ) (χ' ψ : ℝ → M.carrier → ℝ)
    (c : (∀ a, (d a).Zero) → ∀ a, Configuration
      ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))) : Prop where
  /-- The reference is constant on the collars. -/
  reference_eq : ∀ x ∈ C.seamRegion d 1, R x = (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0)
  /-- The configurations are smooth. -/
  contMDiff : ∀ z, ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ (F z)
  /-- On the pieces they are the monopoles in the frames of the necks. -/
  apply_pushed : ∀ z a x (hx : C.pushed d a x ∈ endPiece (N.isCollar h)), F z ⟨C.pushed d a x, hx⟩ =
      rotatedConfiguration (d a).isFrame (N.pieceFrame a) (p a (z a)).1.1
        (fun y => ((p a (z a)).1.2 y).1) (fun y => ((p a (z a)).1.2 y).2) x
  /-- The differences to the reference. -/
  jet_eq : ∀ z, ∀ᵐ x : endPiece (N.isCollar h) ∂frameVolume (endFrame (N.isCollar h)),
      (D z).1 x = (F z x - R (x : M.carrier), fun i =>
        frameDeriv (endFrame (N.isCollar h)) i (fun y => F z y - R (y : M.carrier)) x)
  /-- The derivatives of the cut-offs tend to zero. -/
  tendsto_bound : Tendsto δ atTop (𝓝 0)
  /-- The identifications and the cut-offs. -/
  cutoff : ∀ a, N₀ ≤ a → ⇑(j a) = Subtype.val ∧
      IsFrameIdentification (endFrame (N.isCollar h))
        (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame) (j a) ∧
      IsSharedCutoff
        (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)
        (j a) (δ a) (χ a) (χ' a) ∧
      IsSharedCutoff
        (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)
        (OpenPartialHomeomorph.ofSet (C.seamRegion d 1) (N.isCollar h).isOpen) (δ a) (ψ a)
        (ψ a) ∧
      (∀ y, χ' a y ^ 2 + ψ a y ^ 2 = 1) ∧
      ∀ y, (y ∈ C.seamRegion d 1 → 1 / 4 ≤ |C.seamHeight d y|) → χ' a y = 1
  /-- The cut-offs are one near compact sets in the end. -/
  eventually_one : ∀ K, IsCompact K → ∀ᶠ a in atTop, ∀ x ∈ K, χ a =ᶠ[𝓝 x] fun _ => 1
  /-- The glued configurations. -/
  isGlued : ∀ z a, N₀ ≤ a → IsGlued (j a) (χ' a) (Manifold.FrameHodge.smoothJet
      ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) hR) (D z)
        (c z a)

/-- **The glued configurations of all tuples**, with the reference and the cut-offs. -/
theorem exists_glued_tuples [Finite ι] [Nonempty ι] [∀ a, ConnectedSpace (P a).carrier]
    [CompactSpace M.carrier] (h : C.IsMatched d r)
    (p : ∀ a, (d a).Zero → EndSolution (d a).isFrame (d a).endField (d a).form (d a).reference)
    (hpdir : ∀ a z x, 1 < (d a).exhaustion x →
      direction (d a).isFrame (p a z).1.1 x = direction (d a).isFrame (d a).endField x) :
    ∃ R hR F D N₀ j δ χ χ' ψ c, N.IsGluedTuples h p R hR F D N₀ j δ χ χ' ψ c := by
  have hρ := fun a => isNeckProfile_cappedProfile a
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.carrier
  have : LocallyCompactSpace (endPiece (N.isCollar h)) :=
    (endPiece (N.isCollar h)).isOpen.locallyCompactSpace
  obtain ⟨R, hR, hRU, hRp⟩ := N.exists_reference h
  refine ⟨R, hR, ?_⟩
  obtain ⟨a₀⟩ := ‹Nonempty ι›
  obtain ⟨x₀⟩ : Nonempty (P a₀).carrier := inferInstance
  have : Nonempty (endPiece (N.isCollar h)) :=
    ⟨⟨_, N.pushed_mem_endPiece h (N.isCollar h) a₀ x₀⟩⟩
  choose F D hF hFp hD using fun z : ∀ a, (d a).Zero => N.exists_gluedConfiguration h
    (N.isCollar h) hR hRp (fun a => (p a (z a)).1.1) (fun a => (p a (z a)).2.1)
    (fun a => hpdir a _) (fun a => (p a (z a)).1.2) fun a => (p a (z a)).2.2
  obtain ⟨N₀, j, δ, χ, χ', ψ, -, hδ, hdata, hone⟩ := (N.isCollar h).exists_neckFamily
  have hc : ∀ (z : ∀ a, (d a).Zero) a,
      ∃ c : Configuration ((N.isCollar h).isLocalFrameOn_stretchFrame (hρ a)),
      N₀ ≤ a → IsGlued (j a) (χ' a) (Manifold.FrameHodge.smoothJet
        ((N.isCollar h).isLocalFrameOn_stretchFrame (hρ a)) hR) (D z) c := fun z a => by
    by_cases ha : N₀ ≤ a
    · obtain ⟨c, hc⟩ := exists_isGlued (hdata a ha).2.2.1 (hdata a ha).2.1
        (Manifold.FrameHodge.smoothJet
          ((N.isCollar h).isLocalFrameOn_stretchFrame (hρ a)) hR) (D z)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' ha⟩
  choose c hc using hc
  exact ⟨F, D, N₀, j, δ, χ, χ', ψ, c, hRU, hF, hFp, hD, hδ, hdata, hone, hc⟩

end SeibergWitten.TorsionSide.TorusCut.Neck

end
