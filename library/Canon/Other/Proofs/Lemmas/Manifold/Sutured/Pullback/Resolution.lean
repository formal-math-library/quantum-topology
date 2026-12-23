import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.CompetitorEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Resolution.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Resolution.Euler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Resolution.Normalise
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Resolution.Spheres

/-!
# Competitors in the children from a competitor and a sheet

A competitor and a sheet without spheres that cross transversally, with no disc in either with
rim on the other, resolve into competitors of all children of small width. Their Euler
characteristics add up to those of the competitor and the sheet.

Route: near the edge the competitor is made the suture function. Then the resolution
`cutGauge φ * g - μ * im φ`, `μ` a small profile of the height, has on the edge of a thin cut the
sign of the suture function of the cut. Above a small height its zeros are the level and the sheet
cut open along their crossing and joined across it; a sphere there would give a sphere or a
forbidden disc.

## Main results

* `Canon.Sutured.Piece.IsCompetitor.exists_resolution`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P : Piece N} {φ : N → ℂ} {g : N → ℝ}

/-- A transverse competitor and a sheet without spheres that have no disc pieces give competitors
in the children of total Euler characteristic at least the sum of theirs. -/
theorem IsCompetitor.exists_resolution (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hfree : SphereFree (P.sheet φ)) (hg : P.IsCompetitor g)
    (htr : ∀ x ∈ P.sheet φ, g x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, g y)) x))
    (hS : ∀ D : ℂ → N, IsDiscMap D → MapsTo D (closedBall 0 1) (P.sheet φ) →
      ∃ z ∈ sphere (0 : ℂ) 1, g (D z) ≠ 0)
    (hT : ∀ f : ℂ → N, IsDiscMap f → MapsTo f (closedBall 0 1) {x | 0 < P.height x ∧ g x = 0} →
      MapsTo f (ball 0 1) (P.sheet φ)ᶜ → ∃ z ∈ sphere (0 : ℂ) 1, f z ∉ P.sheet φ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (m : ℕ) (C : Fin m → Piece N),
      (∀ i, P.IsChildOfWidth φ δ (C i)) → Pairwise (Disjoint on fun i => (C i).side) →
      ⋃ i, (C i).side = {x | 0 ≤ P.cutHeight φ δ x} →
      ∃ h : Fin m → N → ℝ, (∀ i, (C i).IsCompetitor (h i)) ∧
        eulerCharacteristic ↥(P.side ∩ g ⁻¹' {0}) + eulerCharacteristic ↥(P.sheet φ) ≤
          ∑ i, eulerCharacteristic ↥((C i).side ∩ h i ⁻¹' {0}) := by
  obtain ⟨g', hg', htr', ⟨a, ha, hcol⟩, hχ, hS', hT'⟩ := hg.exists_normalised hN hφ htr hS hT
  obtain ⟨F⟩ := hg'.isSignedLevel.nonempty_crossingFrame hφ htr'
  obtain ⟨B, η, hη, hfine⟩ := F.exists_isFine
  obtain ⟨ε₀, hε₀, hε₀fine⟩ := hfine η ⟨hη, le_rfl⟩
  set ε := min ε₀ (a / 2)
  have hF := hε₀fine ε ⟨lt_min hε₀ (half_pos ha), min_le_left _ _⟩
  obtain ⟨w, -, hw⟩ := hφ.exists_isAdmissibleWidth one_pos
  filter_upwards [Ioc_mem_nhdsGT hw.1, hF.eventually_isSignedLevel_child hφ hg'.contMDiff
      (fun x _ hx => hcol x (hx.trans_lt ((min_le_right _ _).trans_lt (half_lt_self ha)))),
    hF.eventually_sphereFree_child hN hφ hg' hfree hS' hT',
    hF.eventually_hasEulerChar_cut hN hφ hg'.isSignedLevel] with δ hδ hsig hsph heul m C hC hd hU
  have hcomp : ∀ i, (C i).IsCompetitor (P.resolution φ g' ε) := fun i =>
    (hsig _ (hC i)).isCompetitor (hsph _ (hC i) (hsig _ (hC i)))
  refine ⟨fun _ => P.resolution φ g' ε, hcomp, le_of_eq ?_⟩
  rw [← IsCompetitor.eulerCharacteristic_iUnion hN hd hcomp, ← hχ,
    show (⋃ i, (C i).side ∩ P.resolution φ g' ε ⁻¹' {0}) =
      {x | 0 ≤ P.cutHeight φ δ x} ∩ P.resolution φ g' ε ⁻¹' {0} by rw [← iUnion_inter, hU],
    (heul (hw.mono hδ)).eulerCharacteristic_eq]

end Canon.Sutured.Piece

end
