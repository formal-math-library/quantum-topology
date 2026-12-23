/-
Helper lemmas for the infinite image of the quantum representations: the band of the three
annuli across the bridge which lies about the hole `1`, taken alone.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeTriple

/-!
# The far band of the bridge, alone

`Surface.StandardModel.exists_bridge_triple` carries the three round annuli `v₁`, `v₁'`, `v₂`
of the standard surface to three bands across the bridge, as one link.  An isotopy of a link
with three components says nothing about one of the components taken alone, so the same chain
of moves is run here for the third band by itself.

## Main results

* `Skein.PlanarAnnuli.IsStarRegion.comp_injective`, `Skein.PlanarAnnuli.IsStarRadii.comp`: a
  subfamily of star-shaped regions, and of radii in them.
* `Surface.StandardModel.isotopicB_bridge_far`: the framed link which is the third band of the
  bridge triple, the one about the hole `1`, is isotopic to the round annulus `v₂` alone.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Skein.PlanarAnnuli

variable {m n : ℕ} {c : Fin n → ℂ} {a b r₁ r₂ : Fin n → ℝ → ℝ}

/-- A subfamily of a family of star-shaped regions is a family of star-shaped regions. -/
theorem IsStarRegion.comp_injective (h : IsStarRegion c a b) {f : Fin m → Fin n}
    (hf : Injective f) : IsStarRegion (c ∘ f) (a ∘ f) (b ∘ f) where
  contDiff_lower i := h.contDiff_lower (f i)
  contDiff_upper i := h.contDiff_upper (f i)
  periodic_lower i := h.periodic_lower (f i)
  periodic_upper i := h.periodic_upper (f i)
  nonneg i := h.nonneg (f i)
  lt i := h.lt (f i)
  disjoint i j s s' ρ ρ' h1 h2 h1' h2' e := hf (h.disjoint (f i) (f j) s s' ρ ρ' h1 h2 h1' h2' e)

/-- A subfamily of a family of radii in star-shaped regions. -/
theorem IsStarRadii.comp (h : IsStarRadii a b r₁ r₂) (f : Fin m → Fin n) :
    IsStarRadii (a ∘ f) (b ∘ f) (r₁ ∘ f) (r₂ ∘ f) where
  contDiff_inner i := h.contDiff_inner (f i)
  contDiff_outer i := h.contDiff_outer (f i)
  periodic_inner i := h.periodic_inner (f i)
  periodic_outer i := h.periodic_outer (f i)
  lower_lt i := h.lower_lt (f i)
  lt i := h.lt (f i)
  lt_upper i := h.lt_upper (f i)

end Skein.PlanarAnnuli

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand

variable {g : ℕ}

/-- **The far band of the bridge, alone.**  Let `g ≥ 2`, let `U` be an open subset of `ℝ³`
containing the closed handlebody and let `0 < η ≤ 1/(100g)`.  The framed link of `U` which is
the lift to the upper sheet of the round annulus `v₂` about the hole `1` is isotopic to the
framed link which is the third band of `Surface.StandardModel.exists_bridge_triple`: the image
of the star-shaped annulus about the centre of the hole `1` between the two curves with a
straight side, under the map which rescales the columns of the plane by the column factor of
the bridge, lifts the plane to the level `1` and bends the central box. -/
theorem isotopicB_bridge_far (hg : 2 ≤ g) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / (100 * g))
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : {q | defect g q ≤ 0} ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {N S : FramedLink (𝓡 3) U}
    (hN : Subtype.val '' (N : Set U) = sheet g 1 '' holeAnnulus g 1 (6 / 5) (7 / 5))
    (hS : Subtype.val '' (S : Set U) =
      (fun z : ℂ => sheetChart g (boxBend g (1 / 2) 1
        (colScale (bridgeFactor g) 1 (z, tripleLevel g 2)))) ''
        starAnnulus (tripleCentre g 2)
          (bulge (tripleSide 2) (tripleInner g 2) (tripleNear g η 2))
          (bulge (tripleSide 2) (tripleOuter g 2) (tripleFar g η 2))) :
    N.IsotopicB S := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  have c3 : 1 / (100 * (g : ℝ)) = 3 / 100 * holeRadius g := by unfold holeRadius; field_simp
  rw [c3] at hη'
  -- the index of the far band
  set f : Fin 1 → Fin 3 := fun _ => 2
  have hfi : Injective f := fun i j _ => Subsingleton.elim i j
  -- the region of the triple, with the curve `M` of the second step
  have hMa : ∀ s : ℝ, 3 / 2 * holeRadius g ≤
      bulge 1 (3 / 2 * holeRadius g) (27 / 10 * holeRadius g) s := fun s =>
    le_bulge abs_one (by positivity) (by linarith) s
  have hMb : ∀ s : ℝ, bulge 1 (3 / 2 * holeRadius g) (27 / 10 * holeRadius g) s <
      bulge 1 (19 / 10 * holeRadius g) (31 / 10 * holeRadius g) s := fun s =>
    bulge_lt_bulge (by linarith) (by linarith) s
  have hreg := (isStarRegion_triple hg (contDiff_bulge 1 (3 / 2 * holeRadius g)
    (27 / 10 * holeRadius g)) (bulge_add_one _ _ _) hMa hMb).comp_injective hfi
  have hΩ : ∀ (i : Fin 1) (s ρ' : ℝ), _ → _ → _ := fun i s ρ' h1 h2 =>
    (tripleRegion_mem hg hMa hMb (f i) s ρ' h1 h2).1
  have hcol : ∀ (i : Fin 1) (s ρ' : ℝ), _ → _ → _ := fun i s ρ' h1 h2 =>
    (tripleRegion_mem hg hMa hMb (f i) s ρ' h1 h2).2
  have hUs : ∀ w : ℂ, w ∈ sheetRegion g → sheet g 1 w ∈ U := fun w hw =>
    sheetChart_mem_of_abs_le_one hU (p := (w, 1)) hw (by rw [abs_one])
  -- the round radii and the radii with a straight side
  have hr₀ : IsStarRadii
      (tripleLower g (bulge 1 (3 / 2 * holeRadius g) (27 / 10 * holeRadius g)) ∘ f)
      (tripleUpper g (bulge 1 (3 / 2 * holeRadius g) (27 / 10 * holeRadius g)) ∘ f)
      (fun _ _ => 6 / 5 * holeRadius g) fun _ _ => 7 / 5 * holeRadius g := by
    refine isStarRadii_const (fun i s => ?_) (fun i => ?_) (fun i s => ?_)
    · show 11 / 10 * holeRadius g < 6 / 5 * holeRadius g
      linarith
    · linarith
    · show 7 / 5 * holeRadius g < bulge (-1) (3 / 2 * holeRadius g) (27 / 10 * holeRadius g) s
      have := le_bulge (e := -1) (by rw [abs_neg, abs_one])
        (by positivity : (0 : ℝ) ≤ 3 / 2 * holeRadius g)
        (by linarith : 3 / 2 * holeRadius g ≤ 27 / 10 * holeRadius g) s
      linarith
  obtain ⟨hr₂, hfat⟩ := isStarRadii_triple_straight hg0 hη hη'
  have hr₂' := hr₂.comp f
  -- the round annulus as a star-shaped annulus
  have e1 : (sideCentre g (-1) : ℂ) = (holeCentre g 1 : ℂ) := by rw [sideCentre_neg_one hg0]
  have hN' : Subtype.val '' (N : Set U) = sheet g 1 '' ⋃ i : Fin 1,
      starAnnulus ((tripleCentre g ∘ f) i) (fun _ => 6 / 5 * holeRadius g)
        fun _ => 7 / 5 * holeRadius g := by
    have hU1 : (⋃ i : Fin 1, starAnnulus ((tripleCentre g ∘ f) i)
        (fun _ => 6 / 5 * holeRadius g) fun _ => 7 / 5 * holeRadius g) =
        starAnnulus (sideCentre g (-1) : ℂ) (fun _ => 6 / 5 * holeRadius g)
          fun _ => 7 / 5 * holeRadius g :=
      iUnion_const (ι := Fin 1) (starAnnulus (sideCentre g (-1) : ℂ)
        (fun _ => 6 / 5 * holeRadius g) fun _ => 7 / 5 * holeRadius g)
    rw [hN, hU1, starAnnulus_const _ (by positivity), e1]
    rfl
  -- the two moves
  obtain ⟨N₁, hN₁⟩ := exists_framedLink_opens_sheet_star hreg hr₂' hΩ (U := U)
    fun i s ρ' h1 h2 => hUs _ (hΩ i s ρ' h1 h2)
  have iso₁ : N.BandIsotopic N₁ := bandIsotopic_sheet_star hreg hr₀ hr₂' hΩ
    (fun i s ρ' h1 h2 => hUs _ (hΩ i s ρ' h1 h2)) hN' hN₁
  obtain ⟨K, β, -, hK, iso₂, hform⟩ := exists_bent_ring_link hg (κ := 1 / 2) (by norm_num) le_rfl
    (isColFactor_bridgeFactor hg0) hreg hr₂' (fun i s => hfat (f i) s) hΩ hcol
    (ℓ := tripleLevel g ∘ f) (fun _ => by show |(1 : ℝ)| ≤ 1; rw [abs_one]) hU hN₁
  -- the link `K` is the link `S`
  have hKS : K = S := by
    refine FramedLink.ext (Subtype.val_injective.image_injective ?_)
    have hU2 : (⋃ i, Skein.band β i) = Skein.band β default := iSup_unique _
    rw [hS, hK, bandSet_eq_iUnion, hU2, ← band_ringBand hr₂.lt 2]
    unfold Skein.band
    rw [image_image, image_image]
    exact image_congr fun p _ => hform default p
  rw [← hKS]
  exact Relation.EqvGen.trans _ _ _ iso₁.isotopic iso₂.isotopic

end Surface.StandardModel
