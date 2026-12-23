/-
The annulus `v₁` with a straight side is made round beside a fixed link.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeCollar

/-!
# The first band of the bridge triple as a spectator

The first band of `Surface.StandardModel.exists_bridge_triple` is the annulus `v₁` about the
hole `0` of the standard handlebody with a straight side across the bridge, at the bent level
`1`.  This file withdraws the straight side beside a fixed framed link: if the link does not meet
the region swept by the band, the link together with the band is isotopic to the link together
with the lift of the round annulus `v₁`.  From there
`Surface.StandardModel.isotopicB_union_holeAnnulus_of_collarRing`, read backwards, takes the
annulus to the ring in the collar of the handlebody.

## Main definitions and statements

* `Surface.StandardModel.innerSweep`: the region swept by the band, with
  `Surface.StandardModel.apply_zero_le_of_mem_innerSweep` (it lies to the left of the bridge)
  and `Surface.StandardModel.image_holeAnnulus_subset_innerSweep` (it contains the round
  annulus).
* `Surface.StandardModel.bandIsotopic_union_holeAnnulus_of_innerSweep`: the straight side is
  withdrawn.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand

variable {g : ℕ}

/-- The region swept by the first band of the bridge triple while its straight side is
withdrawn: the image of the region between the circle of radius `6/5 ρ` about the centre of the
hole `0` and the outer curve of the band, with a straight side at the distance `51/20 ρ + η`,
under the map which rescales the columns of the plane by the column factor of the bridge, lifts
the plane to the level `1` and bends the central box. -/
def innerSweep (g : ℕ) (η : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun z : ℂ => sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1 (z, 1)))) ''
    starAnnulus (tripleCentre g 0) (fun _ => 6 / 5 * holeRadius g)
      (bulge 1 (7 / 5 * holeRadius g) (51 / 20 * holeRadius g + η))

/-- The points of the region swept by the first band lie at least `9/20 ρ - η` to the left of
the point half-way between the holes `0` and `1`. -/
theorem apply_zero_le_of_mem_innerSweep (hg : 0 < g) {η : ℝ} (hη : 0 ≤ η)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ innerSweep g η) :
    q 0 ≤ neckCentre g - 9 / 20 * holeRadius g + η := by
  have hρ := holeRadius_pos hg
  obtain ⟨_, ⟨s, ρ', h1, h2, rfl⟩, rfl⟩ := hq
  have h3 := side_mul_re_sub_le (g := g) abs_one
    (by positivity : (0 : ℝ) ≤ 7 / 5 * holeRadius g) (by linarith) (s := s) (ρ' := ρ')
    (by linarith) h2
  have h4 : (sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
      (tripleCentre g 0 + (ρ' : ℂ) * curve s, 1)))) 0 =
      ((sideCentre g 1 : ℂ) + (ρ' : ℂ) * curve s).re := rfl
  rw [h4]
  unfold sideCentre at h3 ⊢
  linarith

/-- Over the round annulus `v₁` about the hole `0` the columns are not rescaled and the box is
not bent: the lift to the bent level `1` is the upper sheet. -/
theorem sheetChart_boxBend_colScale_of_mem_holeAnnulus (hg : 2 ≤ g) {w : ℂ}
    (hw : w ∈ holeAnnulus g 0 (6 / 5) (7 / 5)) :
    sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1 (w, 1))) = sheet g 1 w := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have h1 := le_abs_re_sub_of_mem_holeAnnulus hg0 (Or.inl rfl) hw
  have h2 : colScale (bridgeFactor g) 1 (w, 1) = (w, 1) := by
    refine Prod.ext (Complex.ext rfl ?_) rfl
    show w.im * colRate (bridgeFactor g) 1 w.re = w.im
    rw [colRate_of_eq_one ((isColFactor_bridgeFactor hg0).eq_one _ (by linarith)), mul_one]
  have h3 : bendWeight g w = 0 := by
    by_contra hcon
    have h4 := (abs_lt_of_bendWeight_ne_zero hg hcon).1
    have e4 : 1 / (4 * (g : ℝ)) = 3 / 4 * holeRadius g := by unfold holeRadius; field_simp
    rw [e4] at h4
    linarith
  rw [h2, boxBend_of_bendWeight_eq_zero (p := (w, 1)) h3]
  rfl

/-- The lift to the upper sheet of the round annulus `v₁` about the hole `0` lies in the region
swept by the first band of the bridge triple. -/
theorem image_holeAnnulus_subset_innerSweep (hg : 2 ≤ g) {η : ℝ} (hη : 0 ≤ η) :
    sheet g 1 '' holeAnnulus g 0 (6 / 5) (7 / 5) ⊆ innerSweep g η := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  rintro _ ⟨w, hw, rfl⟩
  have hw' : w ∈ starAnnulus (tripleCentre g 0) (fun _ => 6 / 5 * holeRadius g)
      fun _ => 7 / 5 * holeRadius g := by
    rw [starAnnulus_const _ (by positivity)]
    show 6 / 5 * holeRadius g ≤ ‖w - (sideCentre g 1 : ℂ)‖ ∧
      ‖w - (sideCentre g 1 : ℂ)‖ ≤ 7 / 5 * holeRadius g
    rw [sideCentre_one hg0]
    exact hw
  obtain ⟨s, ρ', h1, h2, rfl⟩ := hw'
  refine ⟨_, ⟨s, ρ', h1, h2.trans (le_bulge abs_one (by positivity) (by linarith) s), rfl⟩,
    ?_⟩
  exact sheetChart_boxBend_colScale_of_mem_holeAnnulus hg hw

/-- **The first band of the bridge triple is made round beside a fixed link.**  Let `F` be a
framed link of an open set `U` containing the closed handlebody which does not meet the region
swept by the first band.  The framed link which is `F` together with the first band of
`Surface.StandardModel.exists_bridge_triple` (the annulus `v₁` with a straight side, at the bent
level `1`) is joined by an isotopy of bands to `F` together with the lift of the round annulus
`v₁`. -/
theorem bandIsotopic_union_holeAnnulus_of_innerSweep (hg : 2 ≤ g) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / (100 * g)) {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : {q | defect g q ≤ 0} ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {F M₀ M₁ : FramedLink (𝓡 3) U}
    (hF : Disjoint (Subtype.val '' (F : Set U)) (innerSweep g η))
    (h0 : Subtype.val '' (M₀ : Set U) = Subtype.val '' (F : Set U) ∪
      (fun z : ℂ => sheetChart g (boxBend g (1 / 2) 1
        (colScale (bridgeFactor g) 1 (z, tripleLevel g 0)))) ''
        starAnnulus (tripleCentre g 0)
          (bulge (tripleSide 0) (tripleInner g 0) (tripleNear g η 0))
          (bulge (tripleSide 0) (tripleOuter g 0) (tripleFar g η 0)))
    (h1 : Subtype.val '' (M₁ : Set U) = Subtype.val '' (F : Set U) ∪
      sheet g 1 '' holeAnnulus g 0 (6 / 5) (7 / 5)) :
    M₀.BandIsotopic M₁ := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have c3 : 1 / (100 * (g : ℝ)) = 3 / 100 * holeRadius g := by unfold holeRadius; field_simp
  rw [c3] at hη'
  have hκ : (0 : ℝ) < 1 / 2 := by norm_num
  have hδ := isColFactor_bridgeFactor hg0
  have hχ0 := Real.smoothTransition.nonneg
  have hχ1 := Real.smoothTransition.le_one
  -- the two curves of the band, and the radii in between
  set b₁ : ℝ → ℝ := bulge 1 (6 / 5 * holeRadius g) (51 / 20 * holeRadius g - η) with hb₁
  set b₂ : ℝ → ℝ := bulge 1 (7 / 5 * holeRadius g) (51 / 20 * holeRadius g + η) with hb₂
  set R₁ : ℝ → ℝ → ℝ := fun u s => (1 - Real.smoothTransition u) * b₁ s +
    Real.smoothTransition u * (6 / 5 * holeRadius g) with hR₁
  set R₂ : ℝ → ℝ → ℝ := fun u s => (1 - Real.smoothTransition u) * b₂ s +
    Real.smoothTransition u * (7 / 5 * holeRadius g) with hR₂
  have hb₁ge : ∀ s, 6 / 5 * holeRadius g ≤ b₁ s := fun s =>
    le_bulge abs_one (by positivity) (by linarith) s
  have hb₂ge : ∀ s, 7 / 5 * holeRadius g ≤ b₂ s := fun s =>
    le_bulge abs_one (by positivity) (by linarith) s
  have hb₁₂ : ∀ s, b₁ s < b₂ s := fun s => bulge_lt_bulge (by linarith) (by linarith) s
  have hR₁ge : ∀ u s, 6 / 5 * holeRadius g ≤ R₁ u s := fun u s => by
    have h2 := hb₁ge s
    have h3 := hχ0 u
    have h4 := hχ1 u
    show 6 / 5 * holeRadius g ≤ (1 - Real.smoothTransition u) * b₁ s +
      Real.smoothTransition u * (6 / 5 * holeRadius g)
    nlinarith
  have hR₁₂ : ∀ u s, R₁ u s < R₂ u s := fun u s => by
    have h2 := hb₁₂ s
    have h3 := hχ0 u
    have h4 := hχ1 u
    show (1 - Real.smoothTransition u) * b₁ s + Real.smoothTransition u * (6 / 5 * holeRadius g) <
      (1 - Real.smoothTransition u) * b₂ s + Real.smoothTransition u * (7 / 5 * holeRadius g)
    rcases eq_or_lt_of_le h4 with h5 | h5
    · rw [h5]
      linarith
    · nlinarith
  have hR₂le : ∀ u s, R₂ u s ≤ b₂ s := fun u s => by
    have h2 := hb₂ge s
    have h3 := hχ0 u
    have h4 := hχ1 u
    show (1 - Real.smoothTransition u) * b₂ s +
      Real.smoothTransition u * (7 / 5 * holeRadius g) ≤ b₂ s
    nlinarith
  -- the region in which the bands stay
  set M : ℝ → ℝ := bulge 1 (3 / 2 * holeRadius g) (27 / 10 * holeRadius g) with hM
  have hMa : ∀ s : ℝ, 3 / 2 * holeRadius g ≤ M s := fun s =>
    le_bulge abs_one (by positivity) (by linarith) s
  have hMb : ∀ s : ℝ, M s < bulge 1 (19 / 10 * holeRadius g) (31 / 10 * holeRadius g) s :=
    fun s => bulge_lt_bulge (by linarith) (by linarith) s
  have hwide : ∀ u s, 11 / 10 * holeRadius g < R₁ u s - 3 / 10 * (R₂ u s - R₁ u s) ∧
      R₂ u s + 3 / 10 * (R₂ u s - R₁ u s) < M s := fun u s => by
    have h3 := hχ0 u
    have h4 := hχ1 u
    have e1 := bulge_sub_mul_sub 1 (6 / 5 * holeRadius g) (7 / 5 * holeRadius g)
      (51 / 20 * holeRadius g - η) (51 / 20 * holeRadius g + η) s
    have e2 := bulge_add_mul_sub 1 (6 / 5 * holeRadius g) (7 / 5 * holeRadius g)
      (51 / 20 * holeRadius g - η) (51 / 20 * holeRadius g + η) s
    have h5 : 57 / 50 * holeRadius g ≤ b₁ s - 3 / 10 * (b₂ s - b₁ s) := by
      rw [hb₁, hb₂, e1]
      exact le_trans (by linarith) (le_bulge abs_one (by linarith) (by linarith) s)
    have h6 : b₂ s + 3 / 10 * (b₂ s - b₁ s) < M s := by
      rw [hb₁, hb₂, e2]
      exact bulge_lt_bulge (by linarith) (by linarith) s
    have h7 := hMa s
    show 11 / 10 * holeRadius g < (1 - Real.smoothTransition u) * b₁ s +
        Real.smoothTransition u * (6 / 5 * holeRadius g) -
        3 / 10 * ((1 - Real.smoothTransition u) * b₂ s +
          Real.smoothTransition u * (7 / 5 * holeRadius g) -
          ((1 - Real.smoothTransition u) * b₁ s +
            Real.smoothTransition u * (6 / 5 * holeRadius g))) ∧
      (1 - Real.smoothTransition u) * b₂ s + Real.smoothTransition u * (7 / 5 * holeRadius g) +
        3 / 10 * ((1 - Real.smoothTransition u) * b₂ s +
          Real.smoothTransition u * (7 / 5 * holeRadius g) -
          ((1 - Real.smoothTransition u) * b₁ s +
            Real.smoothTransition u * (6 / 5 * holeRadius g))) < M s
    constructor
    · nlinarith
    · rcases eq_or_lt_of_le h4 with h8 | h8
      · rw [h8]
        linarith
      · nlinarith
  have hmem : ∀ u (p : ℝ × ℝ), ∃ ρ' : ℝ, 11 / 10 * holeRadius g < ρ' ∧ ρ' < M p.1 ∧
      ringBand (tripleCentre g 0) (R₁ u) (R₂ u) p =
        tripleCentre g 0 + (ρ' : ℂ) * curve p.1 := fun u p => by
    obtain ⟨h1, h2⟩ := ringRadius_mem (hR₁₂ u p.1).le p.2
    obtain ⟨h3, h4⟩ := hwide u p.1
    exact ⟨_, by linarith, by linarith, rfl⟩
  -- the family of bands
  set B : ℝ → ℝ × ℝ → ℂ × ℝ := fun u p => boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
    (levelBand (ringBand (tripleCentre g 0) (R₁ u) (R₂ u)) (fun _ => 1) p)) with hB
  have hb₁sm : ContDiff ℝ ∞ b₁ := contDiff_bulge _ _ _
  have hb₂sm : ContDiff ℝ ∞ b₂ := contDiff_bulge _ _ _
  have hBsm : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => B q.1 q.2 := by
    have hχ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hring := contDiff_ringBand_family (tripleCentre g 0)
      (R₁ := fun q => R₁ q.1 q.2) (R₂ := fun q => R₂ q.1 q.2)
      (((contDiff_const.sub hχ).mul (hb₁sm.comp contDiff_snd)).add (hχ.mul contDiff_const))
      (((contDiff_const.sub hχ).mul (hb₂sm.comp contDiff_snd)).add (hχ.mul contDiff_const))
    have hcol : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => colScale (bridgeFactor g) 1
        (levelBand (ringBand (tripleCentre g 0) (R₁ q.1) (R₂ q.1)) (fun _ => 1) q.2) :=
      hδ.contDiff_colScale.comp (contDiff_const.prodMk (hring.prodMk contDiff_const))
    exact (contDiff_boxBend hg (1 / 2)).comp (contDiff_const.prodMk hcol)
  have hband : ∀ u, IsBandFamily 𝓘(ℝ, ℂ × ℝ) fun _ : Fin 1 => B u := fun u =>
    isBandFamily_boxBend hg hκ (hδ.isBandFamily_colScale
      (isBandFamily_levelBand_const (ℓ := fun _ : Fin 1 => (1 : ℝ))
        (fun _ => isBandFamily_ringBand (tripleCentre g 0)
          ((contDiff_const.mul hb₁sm).add contDiff_const)
          ((contDiff_const.mul hb₂sm).add contDiff_const)
          (fun s => by
            show (1 - Real.smoothTransition u) * b₁ (s + 1) + _ = _
            rw [hb₁, bulge_add_one])
          (fun s => by
            show (1 - Real.smoothTransition u) * b₂ (s + 1) + _ = _
            rw [hb₂, bulge_add_one])
          (fun s => lt_of_lt_of_le (by positivity) (hR₁ge u s)) (hR₁₂ u))
        fun i j _ _ _ _ _ _ _ _ => Subsingleton.elim i j) 1) 1
  have hBΩ : ∀ u p, B u p ∈ sheetDomain g := fun u p => by
    obtain ⟨ρ', h1, h2, e⟩ := hmem u p
    obtain ⟨h3, h3'⟩ := tripleRegion_mem hg hMa hMb 0 p.1 ρ' h1 h2
    have h4 : levelBand (ringBand (tripleCentre g 0) (R₁ u) (R₂ u)) (fun _ => 1) p ∈
        sheetDomain g := by
      show ringBand (tripleCentre g 0) (R₁ u) (R₂ u) p ∈ sheetRegion g
      rw [e]
      exact h3
    have h5 := hδ.colScale_mem_sheetDomain hg 1 h4 (by
      show |(ringBand (tripleCentre g 0) (R₁ u) (R₂ u) p).im| ≤ 5 * holeRadius g
      rw [e]
      exact h3')
    rw [mem_sheetDomain] at h5 ⊢
    rw [hB]
    simp only [boxBend_fst]
    exact h5
  have hBU : ∀ u p, sheetChart g (B u p) ∈ U := fun u p =>
    sheetChart_mem_of_abs_le_one hU (hBΩ u p)
      (abs_boxBend_snd_le_one hg hκ le_rfl 1 (by
        show |(1 : ℝ)| ≤ 1
        rw [abs_one]))
  -- the sets swept out
  have hset : ∀ u, sheetChart g '' bandSet (fun _ : Fin 1 => B u) =
      (fun z : ℂ => sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1 (z, 1)))) ''
        starAnnulus (tripleCentre g 0) (R₁ u) (R₂ u) := fun u => by
    have e : (fun _ : Fin 1 => B u) = fun (i : Fin 1) p =>
        (fun z : ℂ => boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1 (z, 1)))
          (ringBand (tripleCentre g 0) (R₁ u) (R₂ u) p) := rfl
    rw [e, bandSet_comp (fun z : ℂ => boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1 (z, 1)))
      (fun _ : Fin 1 => ringBand (tripleCentre g 0) (R₁ u) (R₂ u)),
      bandSet_ringBand (c := fun _ : Fin 1 => tripleCentre g 0) (R₁ := fun _ => R₁ u)
        (R₂ := fun _ => R₂ u) (fun _ => hR₁₂ u), iUnion_const, image_image]
  have e0 : R₁ 0 = b₁ := by
    funext s
    show (1 - Real.smoothTransition 0) * b₁ s + Real.smoothTransition 0 * _ = b₁ s
    rw [Real.smoothTransition.zero]
    ring
  have e0' : R₂ 0 = b₂ := by
    funext s
    show (1 - Real.smoothTransition 0) * b₂ s + Real.smoothTransition 0 * _ = b₂ s
    rw [Real.smoothTransition.zero]
    ring
  have e1 : R₁ 1 = fun _ => 6 / 5 * holeRadius g := by
    funext s
    show (1 - Real.smoothTransition 1) * b₁ s + Real.smoothTransition 1 * _ = _
    rw [Real.smoothTransition.one]
    ring
  have e1' : R₂ 1 = fun _ => 7 / 5 * holeRadius g := by
    funext s
    show (1 - Real.smoothTransition 1) * b₂ s + Real.smoothTransition 1 * _ = _
    rw [Real.smoothTransition.one]
    ring
  refine bandIsotopic_union_sheetChart (F := F) hBsm (fun u _ => hband u) hBΩ hBU
    (fun u _ s t ht hmemF => ?_) ?_ ?_
  · obtain ⟨h2, h3⟩ := ringRadius_mem_Icc (hR₁₂ u s).le ht
    exact Set.disjoint_left.1 hF hmemF
      ⟨ringBand (tripleCentre g 0) (R₁ u) (R₂ u) (s, t),
        ⟨s, _, (hR₁ge u s).trans h2, h3.trans (hR₂le u s), rfl⟩, rfl⟩
  · rw [h0, hset 0, e0, e0']
    rfl
  · rw [h1, hset 1, e1, e1', starAnnulus_const _ (by positivity)]
    congr 1
    have e2 : {w : ℂ | 6 / 5 * holeRadius g ≤ ‖w - tripleCentre g 0‖ ∧
        ‖w - tripleCentre g 0‖ ≤ 7 / 5 * holeRadius g} = holeAnnulus g 0 (6 / 5) (7 / 5) := by
      show {w : ℂ | 6 / 5 * holeRadius g ≤ ‖w - (sideCentre g 1 : ℂ)‖ ∧
        ‖w - (sideCentre g 1 : ℂ)‖ ≤ 7 / 5 * holeRadius g} = _
      rw [sideCentre_one hg0]
      rfl
    rw [e2]
    exact (image_congr fun w hw => sheetChart_boxBend_colScale_of_mem_holeAnnulus hg hw).symm

end Surface.StandardModel
