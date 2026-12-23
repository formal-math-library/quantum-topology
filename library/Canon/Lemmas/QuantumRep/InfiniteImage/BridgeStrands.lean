/-
Straight strands across the bridge of the standard handlebody.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.StraightAnnuli

/-!
# Straight strands across the bridge

The annuli of the model on the standard surface which run round the hole `0` or the hole `1`
cross the bridge between the two holes.  This file moves them, by isotopies of bands in an open
set containing the closed handlebody, to bands which cross the chart of the bridge arm
(`Surface.StandardModel.bridgeChartSymm`) as straight strips with straight cross-sections, at
prescribed heights of the chart.

The annuli are first given a straight side in the plane (star-shaped annuli, in the file
`Canon.Lemmas.QuantumRep.InfiniteImage.StarAnnuli`).  Then, in one isotopy, their levels are
changed, the columns of the plane are rescaled (`Surface.StandardModel.colScale`), which makes
the cross-sections of the bands horizontal, and the central box is bent
(`Surface.StandardModel.boxBend`), which makes the chart straight.

## Main statements

* `Surface.StandardModel.exists_bent_ring_link`: the isotopy, for star-shaped annuli in general,
  with the formula of the bands of the new link.
* `Surface.StandardModel.exists_bent_straight_link`: for annuli with a straight side the new
  bands are straight strips in the chart of the bridge arm, and the link meets the chart in
  these strips only.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand

variable {g n : ℕ} {κ : ℝ} {δ : ℝ → ℝ}

/-- Over the straight box the chart point of the bend, read backwards: the point at the level
`ℓ` over `w`, after the bend, is the point of the plus chart with the coordinates
`(re w - x₀, im w, κ (ℓ - 1))`. -/
theorem sheetChart_boxBend_eq_plusChartSymm (hg : 2 ≤ g) {w : ℂ}
    (h1 : |w.re - neckCentre g| ≤ 1 / (5 * g)) (h2 : |w.im| ≤ 1 / (10 * g)) (ℓ : ℝ) :
    sheetChart g (boxBend g κ 1 (w, ℓ)) =
      plusChartSymm g !₂[w.re - neckCentre g, w.im, κ * (ℓ - 1)] := by
  obtain ⟨h0, hhalf, e5, -, e10, -, e3, e6⟩ := bend_consts hg
  have hqs : sheetChart g (boxBend g κ 1 (w, ℓ)) ∈ neckSlab g := by
    show |w.re - neckCentre g| < 1 / (3 * (g : ℝ))
    rw [e3]
    rw [e5] at h1
    linarith
  rw [← plusChart_sheetChart_boxBend hg h1 h2, plusChartSymm_plusChart hg (Or.inl hqs)]

/-- Over the straight box the point at the level `ℓ` over `w`, after the bend, is the point of
the chart of the bridge arm with the coordinates `(im w, κ (ℓ - 1), re w - x₀)`. -/
theorem sheetChart_boxBend_eq_bridgeChartSymm (hg : 2 ≤ g) {w : ℂ}
    (h1 : |w.re - neckCentre g| ≤ 1 / (5 * g)) (h2 : |w.im| ≤ 1 / (10 * g)) (ℓ : ℝ) :
    sheetChart g (boxBend g κ 1 (w, ℓ)) =
      bridgeChartSymm g !₂[w.im, κ * (ℓ - 1), w.re - neckCentre g] := by
  rw [sheetChart_boxBend_eq_plusChartSymm hg h1 h2]
  unfold bridgeChartSymm
  congr 1
  ext i
  fin_cases i
  · show w.re - neckCentre g = coordCycle.symm !₂[w.im, κ * (ℓ - 1), w.re - neckCentre g] 0
    rw [coordCycle_symm_apply_zero]
    rfl
  · show w.im = coordCycle.symm !₂[w.im, κ * (ℓ - 1), w.re - neckCentre g] 1
    rw [coordCycle_symm_apply_one]
    rfl
  · show κ * (ℓ - 1) = coordCycle.symm !₂[w.im, κ * (ℓ - 1), w.re - neckCentre g] 2
    rw [coordCycle_symm_apply_two]
    rfl

/-- The band with the index `i` of a family of ring bands is the star-shaped annulus between
its two curves. -/
theorem band_ringBand {c : Fin n → ℂ} {R₁ R₂ : Fin n → ℝ → ℝ} (hlt : ∀ i s, R₁ i s < R₂ i s)
    (i : Fin n) :
    Skein.band (fun i => ringBand (c i) (R₁ i) (R₂ i)) i =
      starAnnulus (c i) (R₁ i) (R₂ i) := by
  ext w
  constructor
  · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    obtain ⟨h1, h2⟩ := ringRadius_mem_Icc (hlt i s).le (abs_le.2 ht)
    exact ⟨s, _, h1, h2, rfl⟩
  · rintro ⟨s, ρ, h1, h2, rfl⟩
    have h3 : 0 < R₂ i s - R₁ i s := sub_pos.2 (hlt i s)
    have ht : |(2 * ρ - R₁ i s - R₂ i s) / (R₂ i s - R₁ i s)| ≤ 1 := by
      rw [abs_le, le_div_iff₀ h3, div_le_iff₀ h3]
      constructor <;> linarith
    refine ⟨(s, (2 * ρ - R₁ i s - R₂ i s) / (R₂ i s - R₁ i s)), ⟨mem_univ _, abs_le.1 ht⟩, ?_⟩
    show ringBand (c i) (R₁ i) (R₂ i) (s, _) = _
    rw [ringBand_apply, ringRadius_of_abs_le _ _ s ht]
    congr 3
    field_simp
    ring

/-- **Star-shaped annuli, straightened and bent.**  Let annuli between the curves with the polar
radii `R₁ i < R₂ i` about the points `c i` lie, with some room, in pairwise disjoint star-shaped
regions of the region of the sheets, of height at most `5 ρ`, and let `ℓ i` be levels between
`-1` and `1`.  Every framed link of an open set `U` containing the closed handlebody which is
the lift of the annuli to the upper sheet is joined by an isotopy of bands to a framed link `K`
swept out by the following bands: the ring bands of the annuli, with the columns of the plane
rescaled by the column factor `δ`, carried at the levels `ℓ i` and bent in the central box. -/
theorem exists_bent_ring_link (hg : 2 ≤ g) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2) (hδ : IsColFactor g δ)
    {c : Fin n → ℂ} {a b R₁ R₂ : Fin n → ℝ → ℝ} (h : IsStarRegion c a b)
    (hR : IsStarRadii a b R₁ R₂)
    (hfat : ∀ i s, a i s < R₁ i s - 3 / 10 * (R₂ i s - R₁ i s) ∧
      R₂ i s + 3 / 10 * (R₂ i s - R₁ i s) < b i s)
    (hΩ : ∀ i s ρ, a i s < ρ → ρ < b i s → c i + (ρ : ℂ) * curve s ∈ sheetRegion g)
    (hcol : ∀ i s ρ, a i s < ρ → ρ < b i s →
      |(c i + (ρ : ℂ) * curve s).im| ≤ 5 * holeRadius g)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i, |ℓ i| ≤ 1)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : {q | defect g q ≤ 0} ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {N : FramedLink (𝓡 3) U}
    (hN : Subtype.val '' (N : Set U) = sheet g 1 '' ⋃ i, starAnnulus (c i) (R₁ i) (R₂ i)) :
    ∃ (K : FramedLink (𝓡 3) U) (β : Fin n → ℝ × ℝ → U), IsBandFamily (𝓡 3) β ∧
      (K : Set U) = bandSet β ∧ N.BandIsotopic K ∧
      ∀ i p, (β i p : EuclideanSpace ℝ (Fin 3)) = sheetChart g (boxBend g κ 1
        (colScale δ 1 (ringBand (c i) (R₁ i) (R₂ i) p, ℓ i))) := by
  -- the ring bands stay in the regions
  have hmem : ∀ i (p : ℝ × ℝ), ∃ ρ : ℝ, a i p.1 < ρ ∧ ρ < b i p.1 ∧
      ringBand (c i) (R₁ i) (R₂ i) p = c i + (ρ : ℂ) * curve p.1 := fun i p => by
    obtain ⟨h1, h2⟩ := ringRadius_mem (hR.lt i p.1).le p.2
    obtain ⟨h3, h4⟩ := hfat i p.1
    exact ⟨_, by linarith, by linarith, rfl⟩
  have hsingle : ∀ i, IsBandFamily 𝓘(ℝ, ℂ) fun _ : Fin 1 => ringBand (c i) (R₁ i) (R₂ i) :=
    fun i => isBandFamily_ringBand (c i) (hR.contDiff_inner i) (hR.contDiff_outer i)
      (hR.periodic_inner i) (hR.periodic_outer i)
      (fun s => (h.nonneg i s).trans_lt (hR.lower_lt i s)) (hR.lt i)
  have hdisj : ∀ i j (p p' : ℝ × ℝ), ringBand (c i) (R₁ i) (R₂ i) p =
      ringBand (c j) (R₁ j) (R₂ j) p' → i = j := fun i j p p' e => by
    obtain ⟨ρ, h1, h2, e1⟩ := hmem i p
    obtain ⟨ρ', h1', h2', e1'⟩ := hmem j p'
    rw [e1, e1'] at e
    exact h.disjoint i j _ _ ρ ρ' h1 h2 h1' h2' e
  have hsm : ∀ i, ContDiff ℝ ∞ (ringBand (c i) (R₁ i) (R₂ i)) := fun i =>
    contDiff_ringBand (c i) (hR.contDiff_inner i) (hR.contDiff_outer i)
  -- the levels
  set lev : ℝ → Fin n → ℝ := fun u i => 1 - Real.smoothTransition u * (1 - ℓ i) with hlev
  have hlev1 : ∀ u i, |lev u i| ≤ 1 := fun u i => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    obtain ⟨h2, h3⟩ := abs_le.1 (hℓ i)
    rw [hlev, abs_le]
    constructor <;> nlinarith
  -- the family
  set B : ℝ → Fin n → ℝ × ℝ → ℂ × ℝ := fun u i p =>
    boxBend g κ u (colScale δ u (levelBand (ringBand (c i) (R₁ i) (R₂ i)) (fun _ => lev u i) p))
    with hB
  have hBsm : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => B q.1 i q.2 := fun i => by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        levelBand (ringBand (c i) (R₁ i) (R₂ i)) (fun _ => lev q.1 i) q.2 := by
      refine ((hsm i).comp contDiff_snd).prodMk ?_
      rw [hlev]
      exact contDiff_const.sub ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        contDiff_const)
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => colScale δ q.1
        (levelBand (ringBand (c i) (R₁ i) (R₂ i)) (fun _ => lev q.1 i) q.2) :=
      hδ.contDiff_colScale.comp (contDiff_fst.prodMk h1)
    exact (contDiff_boxBend hg κ).comp (contDiff_fst.prodMk h2)
  have hBband : ∀ u, IsBandFamily 𝓘(ℝ, ℂ × ℝ) (B u) := fun u =>
    isBandFamily_boxBend hg hκ (hδ.isBandFamily_colScale
      (isBandFamily_levelBand_const (ℓ := lev u) hsingle
        fun i j s t s' t' _ _ e _ => hdisj i j _ _ e) u) u
  have hBΩ : ∀ u i p, B u i p ∈ sheetDomain g := fun u i p => by
    obtain ⟨ρ, h1, h2, e⟩ := hmem i p
    have h3 : levelBand (ringBand (c i) (R₁ i) (R₂ i)) (fun _ => lev u i) p ∈ sheetDomain g := by
      show ringBand (c i) (R₁ i) (R₂ i) p ∈ sheetRegion g
      rw [e]
      exact hΩ i _ ρ h1 h2
    have h4 := hδ.colScale_mem_sheetDomain hg u h3 (by
      show |(ringBand (c i) (R₁ i) (R₂ i) p).im| ≤ 5 * holeRadius g
      rw [e]
      exact hcol i _ ρ h1 h2)
    rw [mem_sheetDomain] at h4 ⊢
    rw [hB]
    simp only [boxBend_fst]
    exact h4
  have hBU : ∀ u i p, sheetChart g (B u i p) ∈ U := fun u i p =>
    sheetChart_mem_of_abs_le_one hU (hBΩ u i p)
      (abs_boxBend_snd_le_one hg hκ hκ' u (hlev1 u i))
  -- the link
  set β : Fin n → ℝ × ℝ → U := fun i p => ⟨sheetChart g (B 1 i p), hBU 1 i p⟩ with hβ
  have hβband : IsBandFamily (𝓡 3) β :=
    IsBandFamily.of_subtype_val (U := U) (isBandFamily_sheetChart (hBband 1) (hBΩ 1))
  refine ⟨⟨bandSet β, n, β, hβband, rfl⟩, β, hβband, rfl, ?_, fun i p => ?_⟩
  · refine bandIsotopic_sheetChart (B := B) hBsm (fun u _ => hBband u) hBΩ hBU ?_ ?_
    · have h0 : B 0 = fun i => levelBand (ringBand (c i) (R₁ i) (R₂ i)) fun _ => 1 := by
        funext i p
        rw [hB]
        simp only [boxBend_zero, colScale_zero, hlev, Real.smoothTransition.zero, zero_mul,
          sub_zero]
      rw [hN, h0, image_sheetChart_bandSet_levelBand, bandSet_ringBand hR.lt]
    · show Subtype.val '' bandSet β = sheetChart g '' bandSet (B 1)
      rw [← bandSet_comp, ← bandSet_comp]
  · show sheetChart g (B 1 i p) = _
    rw [hB]
    simp only [hlev, Real.smoothTransition.one, one_mul, sub_sub_cancel]
    rfl

/-! ### The regions of the annuli with a straight side -/

/-- The distance in the direction of the bridge from the centre of the hole to a point inside
a curve with a straight side is at most the distance of the straight side. -/
theorem side_mul_re_sub_le {e rb db : ℝ} (he : |e| = 1) (h0 : 0 ≤ rb) (hrd : rb ≤ db) {s ρ' : ℝ}
    (h1 : 0 ≤ ρ') (h2 : ρ' ≤ bulge e rb db s) :
    e * (((sideCentre g e : ℂ) + (ρ' : ℂ) * curve s).re - sideCentre g e) ≤ db := by
  rw [re_add_mul_curve, add_sub_cancel_left]
  have h3 := bulge_mul_le he h0 hrd s
  rcases le_or_gt (e * Real.cos (2 * Real.pi * s)) 0 with hC | hC
  · nlinarith
  · nlinarith

/-- The points inside a curve with a straight side lie at most `31/7` times the distance of the
straight side from the real axis. -/
theorem abs_im_sideCentre_add_le {e rb db : ℝ} (h0 : 0 ≤ rb) (hrd : rb ≤ db) {s ρ' : ℝ}
    (h1 : 0 ≤ ρ') (h2 : ρ' ≤ bulge e rb db s) :
    |((sideCentre g e : ℂ) + (ρ' : ℂ) * curve s).im| ≤ 10 / 7 * db := by
  rw [im_add_mul_curve, abs_mul, abs_of_nonneg h1]
  have h3 := bulge_le (e := e) h0 hrd s
  have h4 := Real.abs_sin_le_one (2 * Real.pi * s)
  nlinarith [abs_nonneg (Real.sin (2 * Real.pi * s))]

/-- **The region inside a curve with a straight side.**  The points between the hole on the
side `e` and a curve round it with a straight side at most `31ρ/10` from the centre of the hole
lie in the region of the sheets. -/
theorem sideCentre_add_mem_sheetRegion (hg : 2 ≤ g) {e rb db : ℝ} (he : |e| = 1) (h0 : 0 ≤ rb)
    (hrb : rb ≤ 2 * holeRadius g) (hrd : rb ≤ db) (hdb : db ≤ 31 / 10 * holeRadius g)
    {s ρ' : ℝ} (h1 : holeRadius g < ρ') (h2 : ρ' < bulge e rb db s) :
    (sideCentre g e : ℂ) + (ρ' : ℂ) * curve s ∈ sheetRegion g := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have hee : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  rw [mem_sheetRegion]
  rcases le_or_gt ρ' (2 * holeRadius g) with h3 | h3
  · have hnorm : ∀ c : ℝ, ‖(c : ℂ) + (ρ' : ℂ) * curve s - (c : ℂ)‖ = ρ' := fun c =>
      norm_add_mul_curve_sub (c : ℂ) (hρ.le.trans h1.le) s
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 he with rfl | rfl
    · rw [sideCentre_one hg0]
      exact profile_pos_of_norm_sub_holeCentre (⟨0, hg0⟩ : Fin g) (by rw [hnorm]; exact h1)
        (by rw [hnorm]; exact h3)
    · rw [sideCentre_neg_one hg0]
      exact profile_pos_of_norm_sub_holeCentre (⟨1, hg⟩ : Fin g) (by rw [hnorm]; exact h1)
        (by rw [hnorm]; exact h3)
  · have hC : 7 / 10 < e * Real.cos (2 * Real.pi * s) := by
      by_contra hcon
      rw [not_lt] at hcon
      rw [bulge_of_le hcon] at h2
      linarith
    have h4 := side_mul_re_sub_le (g := g) he h0 hrd (hρ.le.trans h1.le) h2.le
    have h5 := abs_im_sideCentre_add_le (g := g) (e := e) h0 hrd (hρ.le.trans h1.le) h2.le
    have h6 : e * (((sideCentre g e : ℂ) + (ρ' : ℂ) * curve s).re - sideCentre g e) =
        ρ' * (e * Real.cos (2 * Real.pi * s)) := by
      rw [re_add_mul_curve, add_sub_cancel_left]
      ring
    have h7 : e * (((sideCentre g e : ℂ) + (ρ' : ℂ) * curve s).re - neckCentre g) =
        e * (((sideCentre g e : ℂ) + (ρ' : ℂ) * curve s).re - sideCentre g e) -
          3 * holeRadius g := by
      unfold sideCentre
      linear_combination (-(3 * holeRadius g)) * hee
    have h8 : |e * (((sideCentre g e : ℂ) + (ρ' : ℂ) * curve s).re - neckCentre g)| =
        |((sideCentre g e : ℂ) + (ρ' : ℂ) * curve s).re - neckCentre g| := by
      rw [abs_mul, he, one_mul]
    refine profile_pos_of_abs_sub_neckCentre_lt hg ?_ (by linarith)
    rw [← h8, h7, abs_lt]
    constructor
    · nlinarith
    · linarith

/-! ### The column factor of the bridge -/

/-- The column factor of the bridge: it is `2ρ / (3ρ + X)` on the columns `-ρ/2 ≤ X ≤ ρ/10` and
`2ρ / (3ρ - X)` on the columns `2ρ/5 ≤ X ≤ ρ/2`, where `X = x - x₀`; these are the distances
from the centres of the holes `0` and `1`. -/
def bridgeFactor (g : ℕ) (x : ℝ) : ℝ :=
  2 * holeRadius g / (2 * holeRadius g +
    twistCutoff (3 / 10 * holeRadius g) (2 / 5 * holeRadius g)
      (x - neckCentre g + 1 / 5 * holeRadius g) * (holeRadius g + (x - neckCentre g)) +
    twistCutoff (1 / 20 * holeRadius g) (3 / 20 * holeRadius g)
      (x - neckCentre g - 9 / 20 * holeRadius g) * (holeRadius g - (x - neckCentre g)))

/-- The bounds of the denominator of the column factor of the bridge. -/
theorem bridgeFactor_den_mem (hg : 0 < g) (x : ℝ) :
    2 * holeRadius g ≤ 2 * holeRadius g +
      twistCutoff (3 / 10 * holeRadius g) (2 / 5 * holeRadius g)
        (x - neckCentre g + 1 / 5 * holeRadius g) * (holeRadius g + (x - neckCentre g)) +
      twistCutoff (1 / 20 * holeRadius g) (3 / 20 * holeRadius g)
        (x - neckCentre g - 9 / 20 * holeRadius g) * (holeRadius g - (x - neckCentre g)) ∧
    2 * holeRadius g +
      twistCutoff (3 / 10 * holeRadius g) (2 / 5 * holeRadius g)
        (x - neckCentre g + 1 / 5 * holeRadius g) * (holeRadius g + (x - neckCentre g)) +
      twistCutoff (1 / 20 * holeRadius g) (3 / 20 * holeRadius g)
        (x - neckCentre g - 9 / 20 * holeRadius g) * (holeRadius g - (x - neckCentre g)) ≤
      4 * holeRadius g := by
  have hρ := holeRadius_pos hg
  set X := x - neckCentre g
  have hA : 0 ≤ twistCutoff (3 / 10 * holeRadius g) (2 / 5 * holeRadius g)
      (X + 1 / 5 * holeRadius g) * (holeRadius g + X) ∧
      twistCutoff (3 / 10 * holeRadius g) (2 / 5 * holeRadius g)
      (X + 1 / 5 * holeRadius g) * (holeRadius g + X) ≤ 6 / 5 * holeRadius g := by
    rcases le_or_gt (2 / 5 * holeRadius g) |X + 1 / 5 * holeRadius g| with h | h
    · rw [twistCutoff_of_le_abs (by positivity) (by linarith) h, zero_mul]
      exact ⟨le_rfl, by positivity⟩
    · obtain ⟨h1, h2⟩ := abs_lt.1 h
      have h3 := twistCutoff_nonneg (3 / 10 * holeRadius g) (2 / 5 * holeRadius g)
        (X + 1 / 5 * holeRadius g)
      have h4 := twistCutoff_le_one (3 / 10 * holeRadius g) (2 / 5 * holeRadius g)
        (X + 1 / 5 * holeRadius g)
      constructor <;> nlinarith
  have hB : 0 ≤ twistCutoff (1 / 20 * holeRadius g) (3 / 20 * holeRadius g)
      (X - 9 / 20 * holeRadius g) * (holeRadius g - X) ∧
      twistCutoff (1 / 20 * holeRadius g) (3 / 20 * holeRadius g)
      (X - 9 / 20 * holeRadius g) * (holeRadius g - X) ≤ 7 / 10 * holeRadius g := by
    rcases le_or_gt (3 / 20 * holeRadius g) |X - 9 / 20 * holeRadius g| with h | h
    · rw [twistCutoff_of_le_abs (by positivity) (by linarith) h, zero_mul]
      exact ⟨le_rfl, by positivity⟩
    · obtain ⟨h1, h2⟩ := abs_lt.1 h
      have h3 := twistCutoff_nonneg (1 / 20 * holeRadius g) (3 / 20 * holeRadius g)
        (X - 9 / 20 * holeRadius g)
      have h4 := twistCutoff_le_one (1 / 20 * holeRadius g) (3 / 20 * holeRadius g)
        (X - 9 / 20 * holeRadius g)
      constructor <;> nlinarith
  constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]

/-- The column factor of the bridge is a column factor. -/
theorem isColFactor_bridgeFactor (hg : 0 < g) : IsColFactor g (bridgeFactor g) where
  contDiff := by
    unfold bridgeFactor
    refine contDiff_const.div ?_ fun x => ?_
    · have hX : ContDiff ℝ ∞ fun x : ℝ => x - neckCentre g := contDiff_id.sub contDiff_const
      exact (contDiff_const.add (((contDiff_twistCutoff _ _).comp
        (hX.add contDiff_const)).mul (contDiff_const.add hX))).add
          (((contDiff_twistCutoff _ _).comp (hX.sub contDiff_const)).mul (contDiff_const.sub hX))
    · have := (bridgeFactor_den_mem hg x).1
      have hρ := holeRadius_pos hg
      exact ne_of_gt (by linarith)
  half_le x := by
    have hρ := holeRadius_pos hg
    obtain ⟨h1, h2⟩ := bridgeFactor_den_mem hg x
    unfold bridgeFactor
    rw [le_div_iff₀ (by linarith)]
    linarith
  le_one x := by
    have hρ := holeRadius_pos hg
    obtain ⟨h1, h2⟩ := bridgeFactor_den_mem hg x
    unfold bridgeFactor
    rw [div_le_one (by linarith)]
    exact h1
  eq_one x hx := by
    have hρ := holeRadius_pos hg
    have h1 : 2 / 5 * holeRadius g ≤ |x - neckCentre g + 1 / 5 * holeRadius g| := by
      rcases le_abs.1 hx with h | h
      · exact le_abs.2 (Or.inl (by linarith))
      · exact le_abs.2 (Or.inr (by linarith))
    have h2 : 3 / 20 * holeRadius g ≤ |x - neckCentre g - 9 / 20 * holeRadius g| := by
      rcases le_abs.1 hx with h | h
      · exact le_abs.2 (Or.inl (by linarith))
      · exact le_abs.2 (Or.inr (by linarith))
    unfold bridgeFactor
    rw [twistCutoff_of_le_abs (by positivity) (by linarith) h1,
      twistCutoff_of_le_abs (by positivity) (by linarith) h2, zero_mul, zero_mul, add_zero,
      add_zero, div_self (by positivity)]

/-- An annulus about the hole `0` with a straight side between `5ρ/2` and `31ρ/10` from the
centre of the hole is straightened by the column factor of the bridge. -/
theorem isStraightSide_bridgeFactor_one (hg : 0 < g) {r₁ r₂ d₁ d₂ : ℝ}
    (h1 : 6 / 5 * holeRadius g ≤ r₁) (h2 : r₁ < r₂) (h3 : r₂ ≤ d₁) (h4 : d₁ < d₂)
    (h5 : 5 / 2 * holeRadius g ≤ d₁) (h6 : d₂ ≤ 31 / 10 * holeRadius g) :
    IsStraightSide g (bridgeFactor g) 1 r₁ r₂ d₁ d₂ where
  abs_side := abs_one
  le_inner := h1
  inner_lt := h2
  outer_le := h3
  near_lt := h4
  le_near := by
    have hρ := holeRadius_pos hg
    linarith
  far_le := by
    have hρ := holeRadius_pos hg
    linarith
  factor_eq x hx1 hx2 := by
    have hρ := holeRadius_pos hg
    unfold sideCentre at hx1 hx2 ⊢
    have h7 : |x - neckCentre g + 1 / 5 * holeRadius g| ≤ 3 / 10 * holeRadius g := by
      rw [abs_le]
      constructor <;> linarith
    have h8 : 3 / 20 * holeRadius g ≤ |x - neckCentre g - 9 / 20 * holeRadius g| :=
      le_abs.2 (Or.inr (by linarith))
    unfold bridgeFactor
    rw [twistCutoff_of_abs_le (by positivity) (by linarith) h7,
      twistCutoff_of_le_abs (by positivity) (by linarith) h8]
    congr 1
    ring

/-- An annulus about the hole `1` with a straight side between `5ρ/2` and `13ρ/5` from the
centre of the hole is straightened by the column factor of the bridge. -/
theorem isStraightSide_bridgeFactor_neg_one (hg : 0 < g) {r₁ r₂ d₁ d₂ : ℝ}
    (h1 : 6 / 5 * holeRadius g ≤ r₁) (h2 : r₁ < r₂) (h3 : r₂ ≤ d₁) (h4 : d₁ < d₂)
    (h5 : 5 / 2 * holeRadius g ≤ d₁) (h6 : d₂ ≤ 13 / 5 * holeRadius g) :
    IsStraightSide g (bridgeFactor g) (-1) r₁ r₂ d₁ d₂ where
  abs_side := by rw [abs_neg, abs_one]
  le_inner := h1
  inner_lt := h2
  outer_le := h3
  near_lt := h4
  le_near := by
    have hρ := holeRadius_pos hg
    linarith
  far_le := by
    have hρ := holeRadius_pos hg
    linarith
  factor_eq x hx1 hx2 := by
    have hρ := holeRadius_pos hg
    unfold sideCentre at hx1 hx2 ⊢
    have h7 : |x - neckCentre g - 9 / 20 * holeRadius g| ≤ 1 / 20 * holeRadius g := by
      rw [abs_le]
      constructor <;> linarith
    have h8 : 2 / 5 * holeRadius g ≤ |x - neckCentre g + 1 / 5 * holeRadius g| :=
      le_abs.2 (Or.inl (by linarith))
    unfold bridgeFactor
    rw [twistCutoff_of_abs_le (by positivity) (by linarith) h7,
      twistCutoff_of_le_abs (by positivity) (by linarith) h8]
    congr 1
    ring

/-! ### Straight strands across the bridge -/

/-- The constants of the bridge in terms of the radius of the holes. -/
theorem bridge_consts (hg : 0 < g) :
    1 / (10 * (g : ℝ)) = 3 / 10 * holeRadius g ∧ 1 / (5 * (g : ℝ)) = 3 / 5 * holeRadius g ∧
      1 / (g : ℝ) = 3 * holeRadius g := by
  have hg0 : (0 : ℝ) < g := Nat.cast_pos.2 hg
  unfold holeRadius
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- **Straight strands across the bridge.**  In the situation of
`Surface.StandardModel.exists_bent_ring_link`, let the annuli with indices in the set `S` be
annuli with a straight side about the centres of the holes `0` and `1`, and let the regions of
the other annuli stay more than `3ρ/5` away from the real axis over the columns less than `3ρ`
from the point half-way between the holes.  Then the framed link `K` has the following bands.
A band with index in `S` runs straight through the chart of the bridge arm: where the cosine of
the angle to the direction of the bridge is at least `4/5` and the tangent at most `3/20` in
absolute value, its point with the parameters `(s, t)` has the chart coordinates
`(2ρ e tan (2πs), κ (ℓ - 1), e ((d₁ + d₂)/2 + t (d₂ - d₁)/2 - 3ρ))`.  And the part of the chart of
the bridge arm with first coordinate at most `1/(10g)` in absolute value meets `K` in these
strips only.  The last clause repeats the formula of all the bands. -/
theorem exists_bent_straight_link (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2) (hδ : IsColFactor g δ)
    {c : Fin n → ℂ} {a b R₁ R₂ : Fin n → ℝ → ℝ} (h : IsStarRegion c a b)
    (hR : IsStarRadii a b R₁ R₂)
    (hfat : ∀ i s, a i s < R₁ i s - 3 / 10 * (R₂ i s - R₁ i s) ∧
      R₂ i s + 3 / 10 * (R₂ i s - R₁ i s) < b i s)
    (hΩ : ∀ i s ρ, a i s < ρ → ρ < b i s → c i + (ρ : ℂ) * curve s ∈ sheetRegion g)
    (hcol : ∀ i s ρ, a i s < ρ → ρ < b i s →
      |(c i + (ρ : ℂ) * curve s).im| ≤ 5 * holeRadius g)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i, |ℓ i| ≤ 1) (S : Set (Fin n)) {e r₁ r₂ d₁ d₂ : Fin n → ℝ}
    (hside : ∀ i ∈ S, IsStraightSide g δ (e i) (r₁ i) (r₂ i) (d₁ i) (d₂ i))
    (hc : ∀ i ∈ S, c i = (sideCentre g (e i) : ℂ))
    (hR₁ : ∀ i ∈ S, R₁ i = bulge (e i) (r₁ i) (d₁ i))
    (hR₂ : ∀ i ∈ S, R₂ i = bulge (e i) (r₂ i) (d₂ i))
    (hfar : ∀ i ∉ S, ∀ s ρ, a i s < ρ → ρ < b i s →
      |(c i + (ρ : ℂ) * curve s).re - neckCentre g| < 3 * holeRadius g →
        3 / 5 * holeRadius g < |(c i + (ρ : ℂ) * curve s).im|)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : {q | defect g q ≤ 0} ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {N : FramedLink (𝓡 3) U}
    (hN : Subtype.val '' (N : Set U) = sheet g 1 '' ⋃ i, starAnnulus (c i) (R₁ i) (R₂ i)) :
    ∃ (K : FramedLink (𝓡 3) U) (β : Fin n → ℝ × ℝ → U), IsBandFamily (𝓡 3) β ∧
      (K : Set U) = bandSet β ∧ N.BandIsotopic K ∧
      (∀ i ∈ S, ∀ s t : ℝ, 4 / 5 ≤ e i * Real.cos (2 * Real.pi * s) →
        |Real.tan (2 * Real.pi * s)| ≤ 3 / 20 → |t| ≤ 1 →
        (β i (s, t) : EuclideanSpace ℝ (Fin 3)) = bridgeChartSymm g
          !₂[2 * holeRadius g * e i * Real.tan (2 * Real.pi * s), κ * (ℓ i - 1),
            e i * ((d₁ i + d₂ i) / 2 + t * ((d₂ i - d₁ i) / 2) - 3 * holeRadius g)]) ∧
      (∀ p ∈ twistBall (1 / (9 * g)) (4 + ε), |p 0| ≤ 1 / (10 * g) →
        (bridgeChartSymm g p ∈ Subtype.val '' (K : Set U) ↔
          ∃ i ∈ S, p 1 = κ * (ℓ i - 1) ∧ d₁ i ≤ e i * p 2 + 3 * holeRadius g ∧
            e i * p 2 + 3 * holeRadius g ≤ d₂ i)) ∧
      ∀ i p, (β i p : EuclideanSpace ℝ (Fin 3)) = sheetChart g (boxBend g κ 1
        (colScale δ 1 (ringBand (c i) (R₁ i) (R₂ i) p, ℓ i))) := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  obtain ⟨e10, e5, e1⟩ := bridge_consts hg0
  obtain ⟨K, β, hβ, hK, hiso, hform⟩ :=
    exists_bent_ring_link hg hκ hκ' hδ h hR hfat hΩ hcol hℓ hU hN
  -- the picture in sheet coordinates
  set T : Set (ℂ × ℝ) :=
    bandSet fun i p => colScale δ 1 (ringBand (c i) (R₁ i) (R₂ i) p, ℓ i) with hT
  have hKT : Subtype.val '' (K : Set U) = sheetChart g '' (boxBend g κ 1 '' T) := by
    rw [hK, ← bandSet_comp, hT, ← bandSet_comp, ← bandSet_comp]
    congr 1
    funext i p
    exact hform i p
  -- the bands outside `S` stay away from the bridge
  have hout : ∀ i ∉ S, ∀ s t : ℝ,
      |(colScale δ 1 (ringBand (c i) (R₁ i) (R₂ i) (s, t), ℓ i)).1.re - neckCentre g| <
        3 * holeRadius g →
      3 / 10 * holeRadius g <
        |(colScale δ 1 (ringBand (c i) (R₁ i) (R₂ i) (s, t), ℓ i)).1.im| := by
    intro i hi s t hx
    obtain ⟨h1, h2⟩ := ringRadius_mem (hR.lt i s).le t
    obtain ⟨h3, h4⟩ := hfat i s
    have h5 := hfar i hi s _ (by linarith) (by linarith) hx
    have h6 := hδ.half_le (ringBand (c i) (R₁ i) (R₂ i) (s, t)).re
    show _ < |(ringBand (c i) (R₁ i) (R₂ i) (s, t)).im * colRate δ 1 _|
    rw [colRate_one, abs_mul, abs_of_pos (by linarith : 0 < δ (ringBand (c i) (R₁ i) (R₂ i)
      (s, t)).re)]
    have h7 : 3 / 5 * holeRadius g < |(ringBand (c i) (R₁ i) (R₂ i) (s, t)).im| := h5
    nlinarith
  -- the picture over the bridge lies in the strips
  have hstrip : ∀ q ∈ T, |q.1.im| ≤ 3 / 10 * holeRadius g →
      |q.1.re - neckCentre g| < 3 * holeRadius g →
      ∃ i ∈ S, q.2 = ℓ i ∧ d₁ i ≤ e i * (q.1.re - sideCentre g (e i)) ∧
        e i * (q.1.re - sideCentre g (e i)) ≤ d₂ i := by
    rintro q ⟨i, s, t, ht, rfl⟩ hy hx
    by_cases hi : i ∈ S
    · have hq : colScale δ 1 (ringBand (sideCentre g (e i) : ℂ) (bulge (e i) (r₁ i) (d₁ i))
          (bulge (e i) (r₂ i) (d₂ i)) (s, t), ℓ i) =
          colScale δ 1 (ringBand (c i) (R₁ i) (R₂ i) (s, t), ℓ i) := by
        rw [hc i hi, hR₁ i hi, hR₂ i hi]
      exact ⟨i, hi, (hside i hi).mem_strip_of_colScale_ringBand hδ hg0 ht hq hy hx⟩
    · exact absurd hy (not_le.2 (hout i hi s t hx))
  have hsub : ∀ i ∈ S, ∀ x : ℝ, e i * (x - sideCentre g (e i)) =
      e i * (x - neckCentre g) + 3 * holeRadius g := fun i hi x => by
    unfold sideCentre
    linear_combination (3 * holeRadius g) * (hside i hi).side_mul_self
  refine ⟨K, β, hβ, hK, hiso, fun i hi s t hs htan ht => ?_, fun p hp hY => ?_, hform⟩
  · have hee := (hside i hi).side_mul_self
    rw [hform i (s, t), hc i hi, hR₁ i hi, hR₂ i hi, (hside i hi).colScale_ringBand hg0 hs ht]
    obtain ⟨ht1, ht2⟩ := abs_le.1 ht
    have hdd := (hside i hi).near_lt
    have hx1 : d₁ i ≤ e i * ((⟨sideCentre g (e i) + e i * ((d₁ i + d₂ i) / 2 +
        t * ((d₂ i - d₁ i) / 2)), 2 * holeRadius g * e i * Real.tan (2 * Real.pi * s)⟩ : ℂ).re -
        sideCentre g (e i)) := by
      show d₁ i ≤ e i * (sideCentre g (e i) + e i * ((d₁ i + d₂ i) / 2 +
        t * ((d₂ i - d₁ i) / 2)) - sideCentre g (e i))
      have : e i * (sideCentre g (e i) + e i * ((d₁ i + d₂ i) / 2 +
          t * ((d₂ i - d₁ i) / 2)) - sideCentre g (e i)) =
          (d₁ i + d₂ i) / 2 + t * ((d₂ i - d₁ i) / 2) := by
        linear_combination ((d₁ i + d₂ i) / 2 + t * ((d₂ i - d₁ i) / 2)) * hee
      rw [this]
      nlinarith
    have hx2 : e i * ((⟨sideCentre g (e i) + e i * ((d₁ i + d₂ i) / 2 +
        t * ((d₂ i - d₁ i) / 2)), 2 * holeRadius g * e i * Real.tan (2 * Real.pi * s)⟩ : ℂ).re -
        sideCentre g (e i)) ≤ d₂ i := by
      show e i * (sideCentre g (e i) + e i * ((d₁ i + d₂ i) / 2 +
        t * ((d₂ i - d₁ i) / 2)) - sideCentre g (e i)) ≤ d₂ i
      have : e i * (sideCentre g (e i) + e i * ((d₁ i + d₂ i) / 2 +
          t * ((d₂ i - d₁ i) / 2)) - sideCentre g (e i)) =
          (d₁ i + d₂ i) / 2 + t * ((d₂ i - d₁ i) / 2) := by
        linear_combination ((d₁ i + d₂ i) / 2 + t * ((d₂ i - d₁ i) / 2)) * hee
      rw [this]
      nlinarith
    have h1 := (hside i hi).abs_sub_neckCentre_le hx1 hx2
    have h2 : |(⟨sideCentre g (e i) + e i * ((d₁ i + d₂ i) / 2 + t * ((d₂ i - d₁ i) / 2)),
        2 * holeRadius g * e i * Real.tan (2 * Real.pi * s)⟩ : ℂ).im| ≤
        3 / 10 * holeRadius g := by
      show |2 * holeRadius g * e i * Real.tan (2 * Real.pi * s)| ≤ 3 / 10 * holeRadius g
      rw [abs_mul, abs_mul, (hside i hi).abs_side, mul_one, abs_of_pos (by positivity)]
      nlinarith
    have h3 : sideCentre g (e i) + e i * ((d₁ i + d₂ i) / 2 + t * ((d₂ i - d₁ i) / 2)) -
        neckCentre g = e i * ((d₁ i + d₂ i) / 2 + t * ((d₂ i - d₁ i) / 2) - 3 * holeRadius g) := by
      unfold sideCentre
      ring
    rw [sheetChart_boxBend_eq_bridgeChartSymm hg (by rw [e5]; exact h1) (by rw [e10]; exact h2)]
    show bridgeChartSymm g !₂[2 * holeRadius g * e i * Real.tan (2 * Real.pi * s), κ * (ℓ i - 1),
      sideCentre g (e i) + e i * ((d₁ i + d₂ i) / 2 + t * ((d₂ i - d₁ i) / 2)) -
        neckCentre g] = _
    rw [h3]
  · rw [hKT]
    have hS' : ∀ q ∈ T, |q.1.im| ≤ 1 / (10 * (g : ℝ)) → |q.1.re - neckCentre g| < 1 / (g : ℝ) →
        |q.1.re - neckCentre g| ≤ 1 / (5 * (g : ℝ)) := by
      intro q hq hy hx
      rw [e10] at hy
      rw [e1] at hx
      obtain ⟨i, hi, -, h1, h2⟩ := hstrip q hq hy hx
      rw [e5]
      exact (hside i hi).abs_sub_neckCentre_le h1 h2
    constructor
    · intro hmem
      have hX := abs_le_of_bridgeChartSymm_mem_image hg hε hε' hS' hp hY hmem
      have hq := (bridgeChartSymm_mem_image_boxBend_iff hg hκ hY hX).1 hmem
      obtain ⟨i, hi, h1, h2, h3⟩ := hstrip _ hq (by rw [← e10]; exact hY) (by
        show |neckCentre g + p 2 - neckCentre g| < 3 * holeRadius g
        rw [add_sub_cancel_left]
        rw [e5] at hX
        linarith)
      refine ⟨i, hi, ?_, ?_, ?_⟩
      · have h4 : 1 + p 1 / κ = ℓ i := h1
        rw [← h4]
        field_simp
        ring
      · have h5 := hsub i hi (neckCentre g + p 2)
        rw [add_sub_cancel_left] at h5
        rw [← h5]
        exact h2
      · have h5 := hsub i hi (neckCentre g + p 2)
        rw [add_sub_cancel_left] at h5
        rw [← h5]
        exact h3
    · rintro ⟨i, hi, h1, h2, h3⟩
      have h5 := hsub i hi (neckCentre g + p 2)
      rw [add_sub_cancel_left] at h5
      have h6 : d₁ i ≤ e i * ((⟨neckCentre g + p 2, p 0⟩ : ℂ).re - sideCentre g (e i)) := by
        show d₁ i ≤ e i * (neckCentre g + p 2 - sideCentre g (e i))
        rw [h5]
        exact h2
      have h7 : e i * ((⟨neckCentre g + p 2, p 0⟩ : ℂ).re - sideCentre g (e i)) ≤ d₂ i := by
        show e i * (neckCentre g + p 2 - sideCentre g (e i)) ≤ d₂ i
        rw [h5]
        exact h3
      have hX : |p 2| ≤ 1 / (5 * (g : ℝ)) := by
        have h8 := (hside i hi).abs_sub_neckCentre_le h6 h7
        rw [e5]
        have h9 : (⟨neckCentre g + p 2, p 0⟩ : ℂ).re - neckCentre g = p 2 := by
          show neckCentre g + p 2 - neckCentre g = p 2
          ring
        rwa [h9] at h8
      refine (bridgeChartSymm_mem_image_boxBend_iff hg hκ hY hX).2 ?_
      obtain ⟨s, t, ht, hst⟩ := (hside i hi).exists_colScale_ringBand_eq hg0
        (w := (⟨neckCentre g + p 2, p 0⟩ : ℂ)) (by rw [← e10]; exact hY) h6 h7 (ℓ i)
      have h10 : 1 + p 1 / κ = ℓ i := by
        rw [h1]
        field_simp
        ring
      rw [h10, ← hst]
      refine ⟨i, s, t, ht, ?_⟩
      show colScale δ 1 (ringBand (c i) (R₁ i) (R₂ i) (s, t), ℓ i) = _
      rw [hc i hi, hR₁ i hi, hR₂ i hi]

end Surface.StandardModel
