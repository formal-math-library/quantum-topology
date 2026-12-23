/-
Star-shaped annuli on the upper sheet of the standard surface: links and isotopies.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.ModelAnnuli
import Canon.Lemmas.Skein.StarAnnuli

/-!
# Star-shaped annuli on the upper sheet

Annuli of the plane that are star-shaped about points `c i`, and lie in pairwise disjoint
star-shaped regions `a i < radius < b i` over which the standard surface of genus `g` has two
sheets, lift to the upper sheet.  The lifted annuli form a framed link of every open subset `U`
of `ℝ³` that contains the lifts of the regions, and two such families of annuli about the same
points and in the same regions give isotopic links of `U`: the radii of the one are moved to the
radii of the other along the rays from the points `c i`.

The round annuli of `Surface.StandardModel.AnnuliInRegion` are the case of constant radii
(`Skein.PlanarAnnuli.starAnnulus_const`).

## Main statements

* `Surface.StandardModel.exists_framedLink_opens_sheet_star`: the framed link of `U` on the
  lifted star-shaped annuli.
* `Surface.StandardModel.bandIsotopic_sheet_star`: two families of star-shaped annuli about the
  same points lift to links of `U` joined by an isotopy of bands.
* `Surface.StandardModel.bandIsotopic_holeAnnuli_of_star`: annuli star-shaped about the centres
  of the holes `0` and `1` are isotopic to the link `v` of the model.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand

variable {g n : ℕ} {c : Fin n → ℂ} {a b r₁ r₂ R₁ R₂ : Fin n → ℝ → ℝ}

/-- **Lifted star-shaped annuli as a framed link.**  Let the star-shaped regions
`a i < radius < b i` about the points `c i` lie in the region of the sheets, with their lifts
in the open subset `U` of `ℝ³`.  Then the lift to the upper sheet of the annuli between the
curves of polar radii `r₁ i < r₂ i` in these regions is the image of a framed link of `U`. -/
theorem exists_framedLink_opens_sheet_star (h : IsStarRegion c a b) (hr : IsStarRadii a b r₁ r₂)
    (hΩ : ∀ i s ρ, a i s < ρ → ρ < b i s → c i + (ρ : ℂ) * curve s ∈ sheetRegion g)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : ∀ i s ρ, a i s < ρ → ρ < b i s → sheet g 1 (c i + (ρ : ℂ) * curve s) ∈ U) :
    ∃ N : FramedLink (𝓡 3) U,
      Subtype.val '' (N : Set U) = sheet g 1 '' ⋃ i, starAnnulus (c i) (r₁ i) (r₂ i) := by
  have hmem : ∀ i p, ∃ ρ : ℝ, a i p.1 < ρ ∧ ρ < b i p.1 ∧
      starBand (c i) (a i) (b i) (r₁ i) (r₂ i) p = c i + (ρ : ℂ) * curve p.1 := fun i p =>
    exists_polarBand_sigmoidRadius_eq (c i) _ _ (h.lt i) p
  obtain ⟨N, hN⟩ := exists_framedLink_opens_sheet (g := g) (h.isBandFamily_starBand hr)
    (fun i p => by
      obtain ⟨ρ, h1, h2, e⟩ := hmem i p
      rw [e]
      exact hΩ i _ ρ h1 h2)
    (U := U) (fun i p => by
      obtain ⟨ρ, h1, h2, e⟩ := hmem i p
      rw [e]
      exact hU i _ ρ h1 h2)
  exact ⟨N, by rw [hN, h.bandSet_starBand hr]⟩

/-- **Star-shaped annuli about the same points lift to isotopic links.**  Let the star-shaped
regions `a i < radius < b i` about the points `c i` lie in the region of the sheets, with their
lifts in the open subset `U` of `ℝ³`.  Two framed links of `U` that are the lifts to the upper
sheet of annuli in these regions, between the curves of polar radii `r₁ i < r₂ i` for the one
and `R₁ i < R₂ i` for the other, are joined by an isotopy of bands of `U`. -/
theorem bandIsotopic_sheet_star (h : IsStarRegion c a b) (hr : IsStarRadii a b r₁ r₂)
    (hR : IsStarRadii a b R₁ R₂)
    (hΩ : ∀ i s ρ, a i s < ρ → ρ < b i s → c i + (ρ : ℂ) * curve s ∈ sheetRegion g)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : ∀ i s ρ, a i s < ρ → ρ < b i s → sheet g 1 (c i + (ρ : ℂ) * curve s) ∈ U)
    {N₀ N₁ : FramedLink (𝓡 3) U}
    (h0 : Subtype.val '' (N₀ : Set U) = sheet g 1 '' ⋃ i, starAnnulus (c i) (r₁ i) (r₂ i))
    (h1 : Subtype.val '' (N₁ : Set U) = sheet g 1 '' ⋃ i, starAnnulus (c i) (R₁ i) (R₂ i)) :
    N₀.BandIsotopic N₁ := by
  have hmem : ∀ u i p, ∃ ρ : ℝ, a i p.1 < ρ ∧ ρ < b i p.1 ∧
      starHomotopy (c i) (a i) (b i) (r₁ i) (r₂ i) (R₁ i) (R₂ i) u p =
        c i + (ρ : ℂ) * curve p.1 := fun u i p =>
    exists_starHomotopy_eq (c i) _ _ _ _ (h.lt i) u p
  refine bandIsotopic_sheet (g := g)
    (B := fun u i => starHomotopy (c i) (a i) (b i) (r₁ i) (r₂ i) (R₁ i) (R₂ i) u)
    (fun i => h.contDiff_starHomotopy hr hR i)
    (fun u hu => h.isBandFamily_starHomotopy hr hR hu) (fun u i p => ?_) (fun u i p => ?_) ?_ ?_
  · obtain ⟨ρ, h1, h2, e⟩ := hmem u i p
    rw [e]
    exact hΩ i _ ρ h1 h2
  · obtain ⟨ρ, h1, h2, e⟩ := hmem u i p
    rw [e]
    exact hU i _ ρ h1 h2
  · rw [h0]
    simp only [starHomotopy_zero]
    rw [h.bandSet_starBand hr]
  · rw [h1]
    simp only [starHomotopy_one]
    rw [h.bandSet_starBand hR]

/-! ### The links of the model -/

/-- The lift of a point of the region of the sheets lies in every set that contains the
standard surface. -/
theorem sheet_mem_of_standard_subset {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : Surface.standard g ⊆ U) {w : ℂ} (hw : w ∈ sheetRegion g) : sheet g 1 w ∈ U :=
  hU (sheet_mem_carrier (one_pow 2) (mem_sheetRegion.1 hw).le)

/-- **Annuli star-shaped about the centres of the holes `0` and `1` are isotopic to `v`.**  Let
`U` be an open subset of `ℝ³` containing the standard surface of genus `g`.  A framed link of
`U` that is the lift to the upper sheet of two annuli, star-shaped about the centres of the
holes `0` and `1` and lying in star-shaped regions `a i < radius < b i` of the region of the
sheets which also contain the round annuli of `v`, is joined by an isotopy of bands of `U` to
every framed link of `U` that is the lift of the round annuli of `v`. -/
theorem bandIsotopic_holeAnnuli_of_star {a b r₁ r₂ : Fin 2 → ℝ → ℝ}
    (h : IsStarRegion (fun i : Fin 2 => (holeCentre g i : ℂ)) a b) (hr : IsStarRadii a b r₁ r₂)
    (ha : ∀ i s, a i s < 6 / 5 * holeRadius g) (hb : ∀ i s, 7 / 5 * holeRadius g < b i s)
    (hΩ : ∀ i s ρ, a i s < ρ → ρ < b i s →
      (holeCentre g i : ℂ) + (ρ : ℂ) * curve s ∈ sheetRegion g)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : Surface.standard g ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {N N' : FramedLink (𝓡 3) U}
    (hN : Subtype.val '' (N : Set U) =
      sheet g 1 '' ⋃ i : Fin 2, starAnnulus (holeCentre g i : ℂ) (r₁ i) (r₂ i))
    (hN' : Subtype.val '' (N' : Set U) = sheet g 1 '' holeAnnuli g) : N.BandIsotopic N' := by
  have hg : 0 < holeRadius g := by
    have h1 := h.nonneg 0 0
    have h2 := ha 0 0
    linarith
  refine bandIsotopic_sheet_star h hr
    (isStarRadii_const (ρ₁ := fun _ => 6 / 5 * holeRadius g)
      (ρ₂ := fun _ => 7 / 5 * holeRadius g) ha (fun _ => by linarith) hb) hΩ
    (fun i s ρ h1 h2 => sheet_mem_of_standard_subset hU (hΩ i s ρ h1 h2)) hN ?_
  rw [hN', iUnion_starAnnulus_const _ fun _ => by positivity]
  rfl

end Surface.StandardModel
