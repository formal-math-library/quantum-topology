/-
Helper lemmas for the infinite image of the quantum representations: the picture of the full
twist of three strands across the bridge in which the two outer strands are turned back.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgePair
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeAction
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeTriplePicture
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeCollar
import Canon.Lemmas.Skein.TwoStrand.Twist
import Canon.Lemmas.Skein.OpensSpectator
import Canon.Lemmas.Skein.TripleTwistCapsCyl

/-!
# The turn-backs of the two outer strands across the bridge

The full twist of the three strands across the bridge is a combination of five pictures
(`Skein.TripleTwist.IsTripleSetting.exists_mk_tripleTwist`).  In one of them the two outer
strands `out` and `far`, which belong to the annuli `v₁` and `v₂` about the holes `0` and `1`,
are turned back at the axis of the bridge arm, and the middle strand, which belongs to the
lowered annulus `v₁'`, runs straight below the turn-backs.  This file shows that the class of
this picture is the class of the lift of the annulus round both holes together with the
annulus `v₁`.

No planar isotopy of the turned-back pair is needed.  The two-strand twist relation, applied to
the two outer bands alone in a smaller neighbourhood of the handlebody, expresses the class of
the turned-back pair through the classes of the pair and of its image under the bridge twist;
the bridge twist on the annuli `v₁`, `v₂` (`Surface.StandardModel.map_bridgeTwist_mk_holeAnnuli`)
expresses the class of the lift of the annulus round both holes through the same two classes.
Since `A⁶ - A²` is a unit the two classes agree.

The middle band is a spectator of this computation: it is first moved into the collar between
the smaller neighbourhood and the given one, as a round ring above the hole `0`
(`Surface.StandardModel.isotopicB_union_collarRing_of_lowered`), and after the computation the
ring comes down to the annulus `v₁`
(`Surface.StandardModel.isotopicB_union_holeAnnulus_of_collarRing`).

## Main results

* `Surface.StandardModel.bridgeTurnBacks`: the two outer bands of the bridge triple with their
  strands across the bridge turned back, as a subset of `ℝ³`.
* `Surface.StandardModel.exists_mk_bridgeTurnBacks_eq`: it is a framed link of the neighbourhood
  of the handlebody with the class of the lift of the annulus round both holes.
* `Surface.StandardModel.picAxis_union_eq`: the picture with the turn-backs about the axis is,
  in `ℝ³`, the turned-back pair together with the middle band.
* `Surface.StandardModel.mk_eq_of_image_val_eq_picAxis`: the class of the link showing this
  picture is the class of the lift of the annulus round both holes and of the annulus `v₁`.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.TwoStrand

variable {g : ℕ} {ε : ℝ}

/-- The two outer bands of the bridge triple, of half-width `w` across the bridge, with their
strands across the bridge turned back: the part of the two bands outside the image under the
model chart of the bridge arm of the cylinder of half-length `δ` and radius `7/(40g)`, together
with the image of the turn-backs of the two strips. -/
def bridgeTurnBacks (g : ℕ) (w δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ((tripleBand g w 0 ∪ tripleBand g w 2) \ bridgeModelChart g '' cylinder δ (7 / (40 * g))) ∪
    bridgeModelChart g '' turnBacks (3 / (20 * g)) w (2 * w) δ

/-- **The turned-back pair is the annulus round both holes.**  Let `g ≥ 2`, let `A⁴ - 1` and
`A⁴ + 1` be units, `112 w ≤ 1/(20g)` and `1/(12g) < δ ≤ 1/(10g)`.  In the neighbourhood
`handleNbhd hg ε` of the standard handlebody the two outer bands of the bridge triple with
their strands across the bridge turned back form a framed link, and its class in the skein
module is the class of the lift to the upper sheet of the annulus round the holes `0` and
`1`. -/
theorem exists_mk_bridgeTurnBacks_eq (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {R : Type*} [CommRing R] (A : Rˣ) (hA₁ : IsUnit ((A : R) ^ 4 - 1))
    (hA₂ : IsUnit ((A : R) ^ 4 + 1)) {w δ : ℝ} (hw : 0 < w) (hw' : 112 * w ≤ 1 / (20 * g))
    (hδ : 1 / (12 * g) < δ) (hδ' : δ ≤ 1 / (10 * g))
    {Nu : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hNu : Subtype.val '' (Nu : Set (handleNbhd hg ε)) = sheet g 1 '' neckAnnulus g) :
    ∃ Le : FramedLink (𝓡 3) (handleNbhd hg ε),
      Subtype.val '' (Le : Set (handleNbhd hg ε)) = bridgeTurnBacks g w δ ∧
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A Le =
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A Nu := by
  classical
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  have hU0 : {q | defect g q ≤ 0} ⊆
      (handleNbhd hg ε : Set (EuclideanSpace ℝ (Fin 3))) :=
    defect_nonpos_subset_handleSet hg hε
  set s : ℝ := 1 / (20 * g) with hsdef
  have hs0 : 0 < s := by positivity
  have hw100 : w ≤ 1 / (100 * (g : ℝ)) := by
    have e : (1 : ℝ) / (100 * g) = s / 5 := by rw [hsdef]; field_simp; norm_num
    rw [e]
    linarith
  have e3 : 3 / (20 * (g : ℝ)) = 3 * s := by rw [hsdef]; ring
  have e7 : 7 / (40 * (g : ℝ)) = 7 / 2 * s := by rw [hsdef]; field_simp; norm_num
  have e12 : 1 / (12 * (g : ℝ)) = 5 / 3 * s := by rw [hsdef]; field_simp; norm_num
  have e5 : 1 / (5 * (g : ℝ)) = 4 * s := by rw [hsdef]; field_simp; norm_num
  set Z := twistBall (1 / (9 * (g : ℝ))) (4 + ε) with hZdef
  -- the three bands, their windows and their strips
  obtain ⟨β, hβ, hwin, hplane, -⟩ := exists_tripleBand_bands hg hε hε' hw hw100
    (U := handleNbhd hg ε) hU0
  obtain ⟨-, hdict⟩ := disjoint_tripleBand_and_mem_iff hg hε hε' hw hw100
  -- the pair of the outer bands
  have hι : Injective (![2, 0] : Fin 2 → Fin 3) := by decide
  set b : Fin 2 → ℝ × ℝ → handleNbhd hg ε := fun j => β (![2, 0] j) with hbdef
  have hb : IsBandFamily (𝓡 3) b := hβ.reindex hι
  set J : FramedLink (𝓡 3) (handleNbhd hg ε) := ⟨bandSet b, 2, b, hb, rfl⟩ with hJdef
  have hJb : (J : Set (handleNbhd hg ε)) = bandSet b := rfl
  have hJval : Subtype.val '' (J : Set (handleNbhd hg ε)) =
      tripleBand g w 0 ∪ tripleBand g w 2 := by
    rw [hJb, bandSet_eq_iUnion, image_iUnion, iUnion_fin_two_eq, union_comm, ← hplane 0,
      ← hplane 2]
    rfl
  -- the pair is isotopic to the two round annuli
  have hv := annuliInRegion_holeAnnuli hg
  obtain ⟨Nv, hNv⟩ := exists_framedLink_opens_sheet hv.isBandFamily_clampBand hv.clampBand_mem
    (U := handleNbhd hg ε) fun i p =>
      sheetChart_mem_of_abs_le_one hU0 (p := (_, 1)) (hv.clampBand_mem i p) (by rw [abs_one])
  rw [hv.bandSet_clampBand] at hNv
  have hNv' : Subtype.val '' (Nv : Set (handleNbhd hg ε)) = sheet g 1 '' holeAnnuli g := hNv
  have hJN : SkeinModule.mk
      ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A Nv =
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        R A J :=
    SkeinModule.mk_eq_of_isotopic _ R A (isotopicB_bridge_pair hg hw hw100 hU0 hNv' hJval)
  -- the cylinder and the straight pair
  have hcyl : cylinder δ (7 / (40 * g)) ⊆ Z :=
    cylinder_subset_twistBall hg hε hδ' (by positivity) (by rw [e7, e5]; linarith)
  have hP : straightPair (3 / (20 * g)) w δ ⊆ cylinder δ (7 / (40 * g)) :=
    straightPair_subset_cylinder (by rw [e3, e7]; linarith)
  -- the windows in the model chart
  have hx4 : ∀ t ∈ Icc (-δ) δ, |5 * g / 2 * t| ≤ 1 / 4 := by
    intro t ht
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5 * g / 2)]
    have h1 := mul_le_mul_of_nonneg_left ((abs_le.2 ht).trans hδ')
      (by positivity : (0 : ℝ) ≤ 5 * g / 2)
    have e : 5 * (g : ℝ) / 2 * (1 / (10 * g)) = 1 / 4 := by field_simp; norm_num
    linarith
  have hwin₁ : ∀ t ∈ Icc (-δ) δ, ∀ x ∈ Icc (-1 : ℝ) 1,
      (b 0 (0 + 5 * g / 2 * t, 1 * x) : EuclideanSpace ℝ (Fin 3)) =
        bridgeModelChart g (strip (3 / (20 * g)) w (t, x)) := by
    intro t ht x hx
    rw [zero_add, one_mul, bridgeModelChart_apply]
    show (β 2 (5 * g / 2 * t, x) : EuclideanSpace ℝ (Fin 3)) = _
    rw [hwin 2 _ _ (hx4 t ht) (abs_le.2 hx)]
    congr 1
    ext j
    fin_cases j
    · show 2 / (5 * (g : ℝ)) * (5 * g / 2 * t) = t
      field_simp
    · show (0 : ℝ) = -0
      rw [neg_zero]
    · rfl
  have hwin₂ : ∀ t ∈ Icc (-δ) δ, ∀ x ∈ Icc (-1 : ℝ) 1,
      (b 1 (0 + 5 * g / 2 * t, 1 * x) : EuclideanSpace ℝ (Fin 3)) =
        bridgeModelChart g (strip (-(3 / (20 * g))) w (t, x)) := by
    intro t ht x hx
    rw [zero_add, one_mul, bridgeModelChart_apply]
    show (β 0 (5 * g / 2 * t, x) : EuclideanSpace ℝ (Fin 3)) = _
    rw [hwin 0 _ _ (hx4 t ht) (abs_le.2 hx)]
    congr 1
    ext j
    fin_cases j
    · show 2 / (5 * (g : ℝ)) * (5 * g / 2 * t) = t
      field_simp
    · show (0 : ℝ) = -0
      rw [neg_zero]
    · rfl
  -- the dictionary of the pair in the model chart
  have hdictJ : ∀ m ∈ Z, |m 0| ≤ δ →
      (bridgeModelChart g m ∈ Subtype.val '' (J : Set (handleNbhd hg ε)) ↔
        m ∈ straightPair (3 / (20 * g)) w δ) := by
    intro m hm h0
    have hrot : !₂[m 0, -m 2, m 1] ∈ Z := by
      rw [← rotAxis_pi_div_two]
      exact rotAxis_mem_twistBall _ hm
    rw [bridgeModelChart_apply, hJval, mem_union, hdict 0 _ hrot (h0.trans hδ'),
      hdict 2 _ hrot (h0.trans hδ'), mem_straightPair, e3]
    show (-m 2 = 0 ∧ |m 1 - -(3 / (20 * g))| ≤ w) ∨ (-m 2 = 0 ∧ |m 1 - 3 / (20 * g)| ≤ w) ↔ _
    rw [neg_eq_zero, sub_neg_eq_add, e3]
    constructor
    · rintro (⟨h2, h1⟩ | ⟨h2, h1⟩)
      · obtain ⟨h3, h4⟩ := abs_le.1 h1
        refine ⟨h0, h2, ?_⟩
        rw [abs_of_nonpos (show m 1 ≤ 0 by linarith), abs_le]
        constructor <;> linarith
      · obtain ⟨h3, h4⟩ := abs_le.1 h1
        refine ⟨h0, h2, ?_⟩
        rw [abs_of_nonneg (show 0 ≤ m 1 by linarith), abs_le]
        constructor <;> linarith
    · rintro ⟨-, h2, h1⟩
      rcases le_total 0 (m 1) with hpos | hneg
      · rw [abs_of_nonneg hpos] at h1
        exact Or.inr ⟨h2, h1⟩
      · rw [abs_of_nonpos hneg] at h1
        obtain ⟨h3, h4⟩ := abs_le.1 h1
        refine Or.inl ⟨h2, ?_⟩
        rw [abs_le]
        constructor <;> linarith
  have hin := image_inter_bridgeModelChart_cylinder_of_dictionary (hg := hg)
    (K := (J : Set (handleNbhd hg ε))) hP fun p hp => hdictJ p (hcyl hp) hp.1
  -- the twisted pair
  have hT := (bridgeTwist hg hε hε').contMDiff
  have hTi := (bridgeTwist hg hε hε').injective
  have hTo := preserves_bridgeTwist hg hε hε'
  set LT : FramedLink (𝓡 3) (handleNbhd hg ε) := J.map (bridgeTwist hg hε hε') with hLTdef
  have hLT : (LT : Set (handleNbhd hg ε)) =
      bridgeTwist hg hε hε' '' (J : Set (handleNbhd hg ε)) :=
    FramedLink.coe_map hT hTi hTo J
  have hinT := image_bridgeTwist_inter_bridgeModelChart_cylinder_of_dictionary (hg := hg)
    (K := (J : Set (handleNbhd hg ε))) hε hε' hδ.le hcyl hP hdictJ
  have hout := image_diff_bridgeModelChart_cylinder_of_dictionary (hg := hg)
    (K := (J : Set (handleNbhd hg ε))) hε hε' hδ.le hcyl hP hdictJ
  rw [← hLT] at hinT hout
  -- the two-strand twist relation
  obtain ⟨Le, n', β', -, -, hcar, -, hmk⟩ := SkeinModule.exists_mk_twistedPair_eq_opens
    (handleNbhd hg ε) R A hA₁ hA₂ (isOpen_twistBall _ _) (contDiffOn_bridgeModelChart hg hε hε')
    (mapsTo_bridgeModelChart hg hε hε')
    (fun p hp => det_fderiv_bridgeModelChart_pos hg hε hε' hp) (injOn_bridgeModelChart hg hε hε')
    (h := 3 / (20 * g)) (w := w) (a := 1 / (12 * g)) (μ := 2 * w) (δ := δ)
    (ρ := 7 / (40 * g)) hw (by rw [e3]; linarith) (by rw [e3, e7]; linarith) (by positivity) hδ
    (by positivity) le_rfl (by rw [e3]; linarith) (by rw [e12] at hδ; linarith) hcyl hb hJb
    (i₁ := 0) (i₂ := 1) (t₁ := 0) (c₁ := 5 * g / 2) (e₁ := 1) (t₂ := 0) (c₂ := 5 * g / 2)
    (e₂ := 1) (by positivity) abs_one (by positivity) abs_one hwin₁ hwin₂
    (fun h => absurd h (by decide)) hin hinT hout
  -- the two expressions of the class of the twisted pair
  have hI3 := map_bridgeTwist_mk_holeAnnuli hg hε hε' A hA₁ hA₂ hNu hNv'
  rw [hJN, SkeinModule.map_mk hT hTi hTo J, hmk] at hI3
  have hu : IsUnit ((A : R) ^ 6 - (A : R) ^ 2) := by
    have e : (A : R) ^ 6 - (A : R) ^ 2 = (A : R) ^ 2 * ((A : R) ^ 4 - 1) := by ring
    rw [e]
    exact ((A.isUnit).pow 2).mul hA₁
  refine ⟨Le, ?_, hu.smul_left_cancel.1 ?_⟩
  · rw [hcar, hJval]
    rfl
  · simp only [Units.val_pow_eq_pow_val] at hI3
    exact add_left_cancel hI3

/-- The part of the bent level `1` over the points of the region of the sheets at the distance
at least `6/5 ρ` from the centre of the hole `0`. -/
def bentLevel (g : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  sheetChart g '' (boxBend g (1 / 2) 1 '' {p : ℂ × ℝ | p.1 ∈ sheetRegion g ∧ p.2 = 1 ∧
    6 / 5 * holeRadius g ≤ ‖p.1 - (holeCentre g 0 : ℂ)‖})

/-- The two outer bands of the bridge triple lie on the bent level `1`, at the distance at
least `6/5 ρ` from the centre of the hole `0`. -/
theorem tripleBand_subset_bentLevel (hg : 2 ≤ g) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / (100 * g)) {i : Fin 3} (hi : i ≠ 1) : tripleBand g η i ⊆ bentLevel g := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have c3 : 1 / (100 * (g : ℝ)) = 3 / 100 * holeRadius g := by unfold holeRadius; field_simp
  rw [c3] at hη'
  have hM₂a : ∀ s : ℝ, 3 / 2 * holeRadius g ≤
      bulge 1 (3 / 2 * holeRadius g) (27 / 10 * holeRadius g) s := fun s =>
    le_bulge abs_one (by positivity) (by linarith) s
  have hM₂b : ∀ s : ℝ, bulge 1 (3 / 2 * holeRadius g) (27 / 10 * holeRadius g) s <
      bulge 1 (19 / 10 * holeRadius g) (31 / 10 * holeRadius g) s := fun s =>
    bulge_lt_bulge (by linarith) (by linarith) s
  obtain ⟨hr₂, -⟩ := isStarRadii_triple_straight hg0 hη hη'
  rintro _ ⟨z, ⟨s, ρ', h1, h2, rfl⟩, rfl⟩
  obtain ⟨hzΩ, hzim⟩ := tripleRegion_mem hg hM₂a hM₂b i s ρ'
    ((hr₂.lower_lt i s).trans_le h1) (h2.trans_lt (hr₂.lt_upper i s))
  have hℓ : tripleLevel g i = 1 := by
    fin_cases i
    · rfl
    · exact absurd rfl hi
    · rfl
  have hcol := (isColFactor_bridgeFactor hg0).colScale_mem_sheetDomain hg 1
    (p := (tripleCentre g i + (ρ' : ℂ) * curve s, tripleLevel g i)) hzΩ hzim
  refine ⟨_, ⟨colScale (bridgeFactor g) 1 (tripleCentre g i + (ρ' : ℂ) * curve s,
    tripleLevel g i), ⟨hcol, hℓ, ?_⟩, rfl⟩, rfl⟩
  have hlow := (hr₂.lower_lt i s).trans_le h1
  -- the distance from the centre of the hole `0` is at least the distance of the columns
  have hre : ∀ (z : ℂ) (ℓ : ℝ), z.re - holeCentre g 0 ≤
      ‖(colScale (bridgeFactor g) 1 (z, ℓ)).1 - (holeCentre g 0 : ℂ)‖ := by
    intro z ℓ
    have h := Complex.abs_re_le_norm ((colScale (bridgeFactor g) 1 (z, ℓ)).1 -
      (holeCentre g 0 : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re, colScale_fst_re] at h
    exact (le_abs_self _).trans h
  fin_cases i
  · have h3 : (11 : ℝ) / 10 * holeRadius g < ρ' := hlow
    have h1' : bulge 1 (6 / 5 * holeRadius g) (51 / 20 * holeRadius g - η) s ≤ ρ' := h1
    show 6 / 5 * holeRadius g ≤ ‖(colScale (bridgeFactor g) 1
      ((sideCentre g 1 : ℂ) + (ρ' : ℂ) * curve s, tripleLevel g 0)).1 - (holeCentre g 0 : ℂ)‖
    rcases le_or_gt (holeRadius g)
      |((sideCentre g 1 : ℂ) + (ρ' : ℂ) * curve s).re - neckCentre g| with h | h
    · have e : (colScale (bridgeFactor g) 1
          ((sideCentre g 1 : ℂ) + (ρ' : ℂ) * curve s, tripleLevel g 0)).1 =
          (sideCentre g 1 : ℂ) + (ρ' : ℂ) * curve s := by
        apply Complex.ext
        · rfl
        · show ((sideCentre g 1 : ℂ) + (ρ' : ℂ) * curve s).im * colRate (bridgeFactor g) 1
            ((sideCentre g 1 : ℂ) + (ρ' : ℂ) * curve s).re = _
          rw [colRate_of_eq_one ((isColFactor_bridgeFactor hg0).eq_one _ h), mul_one]
      rw [e, ← sideCentre_one hg0, norm_add_mul_curve_sub _ (by linarith)]
      exact (le_bulge abs_one (by positivity) (by linarith) s).trans h1'
    · have h4 := hre ((sideCentre g 1 : ℂ) + (ρ' : ℂ) * curve s) (tripleLevel g 0)
      rw [holeCentre_zero hg0] at h4 ⊢
      linarith [(abs_lt.1 h).1]
  · exact absurd rfl hi
  · have h3 : (11 : ℝ) / 10 * holeRadius g < ρ' := hlow
    have h2' : ρ' ≤ bulge (-1) (7 / 5 * holeRadius g) (51 / 20 * holeRadius g + η) s := h2
    show 6 / 5 * holeRadius g ≤ ‖(colScale (bridgeFactor g) 1
      ((sideCentre g (-1) : ℂ) + (ρ' : ℂ) * curve s, tripleLevel g 2)).1 -
        (holeCentre g 0 : ℂ)‖
    have h4 := hre ((sideCentre g (-1) : ℂ) + (ρ' : ℂ) * curve s) (tripleLevel g 2)
    have h5 := side_mul_re_sub_le (g := g) (e := -1) (by rw [abs_neg, abs_one])
      (by positivity : (0 : ℝ) ≤ 7 / 5 * holeRadius g) (by linarith) (by linarith) h2'
    have e : sideCentre g (-1) = neckCentre g + 3 * holeRadius g := by
      unfold sideCentre
      ring
    rw [holeCentre_zero hg0] at h4 ⊢
    linarith

/-- The turn-backs of the two outer strands across the bridge lie on the bent level `1`, at the
distance at least `6/5 ρ` from the centre of the hole `0`. -/
theorem image_turnBacks_subset_bentLevel (hg : 2 ≤ g) {w δ : ℝ} (hw : 0 < w)
    (hw' : 112 * w ≤ 1 / (20 * g)) (hδ' : δ ≤ 1 / (10 * g)) :
    bridgeModelChart g '' turnBacks (3 / (20 * g)) w (2 * w) δ ⊆ bentLevel g := by
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  set s : ℝ := 1 / (20 * g) with hsdef
  have hs0 : 0 < s := by positivity
  have e3 : 3 / (20 * (g : ℝ)) = 3 * s := by rw [hsdef]; ring
  have e5 : 1 / (5 * (g : ℝ)) = 4 * s := by rw [hsdef]; field_simp; norm_num
  have e10 : 1 / (10 * (g : ℝ)) = 2 * s := by rw [hsdef]; field_simp; norm_num
  have e6 : 1 / (6 * (g : ℝ)) = 10 / 3 * s := by rw [hsdef]; field_simp; norm_num
  have eρ : holeRadius g = 20 / 3 * s := by rw [hsdef]; unfold holeRadius; field_simp
  have e3g : 1 / (3 * (g : ℝ)) = 20 / 3 * s := by rw [hsdef]; field_simp
  rintro _ ⟨m, hm, rfl⟩
  obtain ⟨h2, -, h0, h1⟩ := turnBacks_subset (by positivity) le_rfl (by rw [e3]; linarith) hm
  rw [e3] at h1
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  have hre : |(⟨neckCentre g + m 1, m 0⟩ : ℂ).re - neckCentre g| ≤ 1 / (5 * g) := by
    show |neckCentre g + m 1 - neckCentre g| ≤ _
    rw [add_sub_cancel_left, e5]
    exact h1.trans (by linarith)
  have him : |(⟨neckCentre g + m 1, m 0⟩ : ℂ).im| ≤ 1 / (10 * g) := h0.trans hδ'
  refine ⟨_, ⟨((⟨neckCentre g + m 1, m 0⟩ : ℂ), 1), ⟨?_, rfl, ?_⟩, rfl⟩, ?_⟩
  · exact mem_sheetRegion.2 (profile_pos_of_mem_centre hg
      (lt_of_le_of_lt hre (by rw [e5, e3g]; linarith)) (him.trans (by rw [e10, e6]; linarith)))
  · show 6 / 5 * holeRadius g ≤ ‖(⟨neckCentre g + m 1, m 0⟩ : ℂ) - (holeCentre g 0 : ℂ)‖
    have h := Complex.abs_re_le_norm ((⟨neckCentre g + m 1, m 0⟩ : ℂ) - (holeCentre g 0 : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h
    have h' : neckCentre g + m 1 - holeCentre g 0 ≤ _ := (le_abs_self _).trans h
    have e0 := holeCentre_zero hg0
    linarith
  · rw [sheetChart_boxBend_eq_bridgeModelChart hg (by norm_num) hre him 1]
    congr 1
    ext j
    fin_cases j
    · rfl
    · show neckCentre g + m 1 - neckCentre g = m 1
      ring
    · show -(1 / 2 * ((1 : ℝ) - 1)) = m 2
      rw [h2]
      ring

/-- The turned-back pair lies on the bent level `1`, at the distance at least `6/5 ρ` from the
centre of the hole `0`. -/
theorem bridgeTurnBacks_subset_bentLevel (hg : 2 ≤ g) {w δ : ℝ} (hw : 0 < w)
    (hw' : 112 * w ≤ 1 / (20 * g)) (hδ' : δ ≤ 1 / (10 * g)) :
    bridgeTurnBacks g w δ ⊆ bentLevel g := by
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 (by omega)
  have hw100 : w ≤ 1 / (100 * (g : ℝ)) := by
    have e : (1 : ℝ) / (100 * g) = 1 / (20 * g) / 5 := by field_simp; norm_num
    have hs0 : (0 : ℝ) < 1 / (20 * g) := by positivity
    rw [e]
    linarith
  exact union_subset (sdiff_subset.trans (union_subset
    (tripleBand_subset_bentLevel hg hw hw100 (by decide))
    (tripleBand_subset_bentLevel hg hw hw100 (by decide))))
    (image_turnBacks_subset_bentLevel hg hw hw' hδ')

/-- The points of the bent level `1` are images of points of the level `1` under the bend. -/
theorem bentLevel_subset (g : ℕ) : bentLevel g ⊆
    sheetChart g '' (boxBend g (1 / 2) 1 '' {p : ℂ × ℝ | p.1 ∈ sheetRegion g ∧ p.2 = 1}) :=
  image_mono (image_mono fun _ hp => ⟨hp.1, hp.2.1⟩)

/-- The shadow in the plane of a point of the part of the bent level `1` is at the distance at
least `6/5 ρ` from the centre of the hole `0`. -/
theorem le_norm_planeProj_sub_of_mem_bentLevel {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ bentLevel g) : 6 / 5 * holeRadius g ≤ ‖planeProj q - (holeCentre g 0 : ℂ)‖ := by
  obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hq
  rw [planeProj_sheetChart, boxBend_fst]
  exact hp.2.2

/-- **The picture with the turn-backs about the axis, in `ℝ³`.**  The three bands of the bridge
triple outside the image under the model chart of the bridge arm of the solid cylinder of
radius `16/(20g)` over the heights `[-δ, δ]`, together with the image of the picture of the
full twist in which the strips `out` and `far` are turned back, form the turned-back pair of
the outer bands together with the middle band. -/
theorem picAxis_union_eq (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g)) {w δ : ℝ}
    (hw : 0 < w) (hw' : 112 * w ≤ 1 / (20 * g)) (hδ' : δ ≤ 1 / (10 * g)) :
    ((⋃ i, tripleBand g w i) \
        bridgeModelChart g '' StripTube.cyl (Icc (-δ) δ) (16 * (1 / (20 * g)))) ∪
      bridgeModelChart g '' TripleTwist.picAxis (1 / (20 * g)) w δ =
      bridgeTurnBacks g w δ ∪ tripleBand g w 1 := by
  classical
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  set s : ℝ := 1 / (20 * g) with hsdef
  have hs0 : 0 < s := by positivity
  have hs1 : 16 * s ≤ 1 := by
    rw [hsdef, mul_one_div, div_le_one (by positivity)]
    linarith
  have hw100 : w ≤ 1 / (100 * (g : ℝ)) := by
    have e : (1 : ℝ) / (100 * g) = s / 5 := by rw [hsdef]; field_simp; norm_num
    rw [e]
    linarith
  have e3 : 3 / (20 * (g : ℝ)) = 3 * s := by rw [hsdef]; ring
  have e4 : 1 / (5 * (g : ℝ)) = 4 * s := by rw [hsdef]; field_simp; norm_num
  have e7 : 7 / (40 * (g : ℝ)) = 7 * s / 2 := by rw [hsdef]; field_simp; norm_num
  set Z := twistBall (1 / (9 * (g : ℝ))) (4 + ε) with hZdef
  -- the cylinders, the tube and the turn-backs
  rw [StripTube.cyl_Icc_eq_cylinder δ (by positivity : (0 : ℝ) ≤ 16 * s)]
  have hC16Z : cylinder δ (16 * s) ⊆ Z :=
    cylinder_subset_twistBall_of_le_one hg hε hδ' (by positivity) hs1
  have hC7 : cylinder δ (7 / (40 * g)) ⊆ cylinder δ (16 * s) :=
    cylinder_subset_cylinder le_rfl (by
      rw [e7, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      linarith)
  have htb : turnBacks (3 / (20 * g)) w (2 * w) δ ⊆ cylinder δ (7 / (40 * g)) :=
    turnBacks_subset_cylinder (by positivity) le_rfl (by rw [e3]; linarith)
      (by rw [e3, e7]; linarith)
  have hpic : TripleTwist.picAxis s w δ ⊆ cylinder δ (16 * s) := by
    rw [← StripTube.cyl_Icc_eq_cylinder δ (by positivity : (0 : ℝ) ≤ 16 * s)]
    exact TripleTwist.picAxis_subset_cyl hs0 hw (by linarith)
  have hcap : TripleTwist.capAxis s w δ = turnBacks (3 / (20 * g)) w (2 * w) δ := by
    have hid : StripTube.aff 0 0 1 = id := funext fun p => by
      rw [StripTube.ext_iff]
      exact ⟨by simp, by simp⟩
    rw [TripleTwist.capAxis, hid, image_id, e3]
  have htube : TripleTwist.tubeAxis s δ = cylinder δ (7 / (40 * g)) := by
    rw [e7, StripTube.cylinder_eq_cyl δ (by positivity : (0 : ℝ) ≤ 7 * s / 2)]
    ext p
    simp only [TripleTwist.tubeAxis, StripTube.mem_ctube, sub_zero]
    rfl
  -- the dictionary of the bands in the model chart
  obtain ⟨-, hdict⟩ := disjoint_tripleBand_and_mem_iff hg hε hε' hw hw100
  have hD : ∀ m ∈ cylinder δ (16 * s), ∀ i, (bridgeModelChart g m ∈ tripleBand g w i ↔
      -m 2 = tripleDepth g i ∧ |m 1 - triplePlace g i| ≤ w) := by
    intro m hm i
    have hrot : !₂[m 0, -m 2, m 1] ∈ Z := by
      rw [← rotAxis_pi_div_two]
      exact rotAxis_mem_twistBall _ (hC16Z hm)
    rw [bridgeModelChart_apply]
    exact hdict i _ hrot (hm.1.trans hδ')
  have himg : ∀ m ∈ cylinder δ (16 * s), ∀ S ⊆ cylinder δ (16 * s),
      (bridgeModelChart g m ∈ bridgeModelChart g '' S ↔ m ∈ S) := fun m hm S hS =>
    ((injOn_bridgeModelChart hg hε hε').mono hC16Z).mem_image_iff hS hm
  ext q
  by_cases hq : q ∈ bridgeModelChart g '' cylinder δ (16 * s)
  · obtain ⟨m, hm, rfl⟩ := hq
    have h0 : bridgeModelChart g m ∈ tripleBand g w 0 ↔ m 2 = 0 ∧ |m 1 + 3 * s| ≤ w := by
      rw [hD m hm 0]
      show -m 2 = 0 ∧ |m 1 - -(3 / (20 * g))| ≤ w ↔ _
      rw [neg_eq_zero, sub_neg_eq_add, e3]
    have h1 : bridgeModelChart g m ∈ tripleBand g w 1 ↔ m 2 = 4 * s ∧ |m 1| ≤ w := by
      rw [hD m hm 1]
      show -m 2 = -(1 / (5 * g)) ∧ |m 1 - 0| ≤ w ↔ _
      rw [neg_inj, sub_zero, e4]
    have h2 : bridgeModelChart g m ∈ tripleBand g w 2 ↔ m 2 = 0 ∧ |m 1 - 3 * s| ≤ w := by
      rw [hD m hm 2]
      show -m 2 = 0 ∧ |m 1 - 3 / (20 * g)| ≤ w ↔ _
      rw [neg_eq_zero, e3]
    have hP := mem_triPic_pos_iff (s := s) (δ := δ) hw (p := m)
    have hA := himg m hm _ hpic
    have hB := himg m hm _ hC7
    have hT := himg m hm _ (htb.trans hC7)
    have hin : bridgeModelChart g m ∈ bridgeModelChart g '' cylinder δ (16 * s) :=
      mem_image_of_mem _ hm
    have h17 : m 2 = 4 * s → m ∉ cylinder δ (7 / (40 * g)) := by
      rintro h ⟨-, h'⟩
      rw [e7, h] at h'
      nlinarith [sq_nonneg (m 1)]
    have hm0 : |m 0| ≤ δ := hm.1
    have hL : bridgeModelChart g m ∈ ((⋃ i, tripleBand g w i) \
          bridgeModelChart g '' cylinder δ (16 * s)) ∪
        bridgeModelChart g '' TripleTwist.picAxis s w δ ↔ m ∈ TripleTwist.picAxis s w δ := by
      rw [mem_union, hA]
      exact or_iff_right fun h => h.2 hin
    have hR : bridgeModelChart g m ∈ bridgeTurnBacks g w δ ∪ tripleBand g w 1 ↔
        ((((m 2 = 0 ∧ |m 1 + 3 * s| ≤ w) ∨ (m 2 = 0 ∧ |m 1 - 3 * s| ≤ w)) ∧
          m ∉ cylinder δ (7 / (40 * g))) ∨ m ∈ turnBacks (3 / (20 * g)) w (2 * w) δ) ∨
          (m 2 = 4 * s ∧ |m 1| ≤ w) := by
      rw [mem_union, h1, bridgeTurnBacks, mem_union, mem_sdiff, mem_union, h0, h2, hB, hT]
    have hpicm : m ∈ TripleTwist.picAxis s w δ ↔
        ((|m 0| ≤ δ ∧ ((m 2 = 0 ∧ |m 1 + 3 * s| ≤ w) ∨ (m 2 = 0 ∧ |m 1 - 3 * s| ≤ w) ∨
          (m 2 = 4 * s ∧ |m 1| ≤ w))) ∧ m ∉ cylinder δ (7 / (40 * g))) ∨
          m ∈ turnBacks (3 / (20 * g)) w (2 * w) δ := by
      rw [TripleTwist.picAxis, mem_union, mem_sdiff, hcap, htube, hP]
    refine (hL.trans (hpicm.trans ?_)).trans hR.symm
    constructor
    · rintro (⟨⟨-, h | h | h⟩, hc⟩ | h)
      · exact Or.inl (Or.inl ⟨Or.inl h, hc⟩)
      · exact Or.inl (Or.inl ⟨Or.inr h, hc⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · rintro ((⟨h | h, hc⟩ | h) | h)
      · exact Or.inl ⟨⟨hm0, Or.inl h⟩, hc⟩
      · exact Or.inl ⟨⟨hm0, Or.inr (Or.inl h)⟩, hc⟩
      · exact Or.inr h
      · exact Or.inl ⟨⟨hm0, Or.inr (Or.inr h)⟩, h17 h.1⟩
  · have hA : q ∉ bridgeModelChart g '' TripleTwist.picAxis s w δ := fun h =>
      hq (image_mono hpic h)
    have hB : q ∉ bridgeModelChart g '' cylinder δ (7 / (40 * g)) := fun h =>
      hq (image_mono hC7 h)
    have hT : q ∉ bridgeModelChart g '' turnBacks (3 / (20 * g)) w (2 * w) δ := fun h =>
      hq (image_mono (htb.trans hC7) h)
    simp only [bridgeTurnBacks, mem_union, mem_sdiff, mem_iUnion, hq, hA, hB, hT,
      not_false_eq_true, and_true, or_false]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inr hi
      · exact Or.inl (Or.inr hi)
    · rintro ((h | h) | h)
      exacts [⟨0, h⟩, ⟨2, h⟩, ⟨1, h⟩]

/-- **The turned-back pair with the middle band.**  Let `g ≥ 2`, let `A⁴ - 1` and `A⁴ + 1` be
units, `112 w ≤ 1/(20g)` and `1/(12g) < δ ≤ 1/(10g)`.  A framed link of the neighbourhood
`handleNbhd hg ε` of the standard handlebody which is the turned-back pair of the outer bands of
the bridge triple together with the middle band has the class of the lift to the upper sheet
of the annulus round the holes `0` and `1` together with the annulus `v₁` about the hole
`0`. -/
theorem mk_eq_of_image_eq_bridgeTurnBacks_union (hg : 2 ≤ g) (hε : 0 < ε)
    (hε' : ε ≤ 1 / (3 * g)) {R : Type*} [CommRing R] (A : Rˣ) (hA₁ : IsUnit ((A : R) ^ 4 - 1))
    (hA₂ : IsUnit ((A : R) ^ 4 + 1)) {w δ : ℝ} (hw : 0 < w) (hw' : 112 * w ≤ 1 / (20 * g))
    (hδ : 1 / (12 * g) < δ) (hδ' : δ ≤ 1 / (10 * g))
    {K₅ N₀ : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hK₅ : Subtype.val '' (K₅ : Set (handleNbhd hg ε)) =
      bridgeTurnBacks g w δ ∪ tripleBand g w 1)
    (hN₀ : Subtype.val '' (N₀ : Set (handleNbhd hg ε)) =
      sheet g 1 '' (neckAnnulus g ∪ holeAnnulus g 0 (6 / 5) (7 / 5))) :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A K₅ =
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        R A N₀ := by
  classical
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  have hρ := holeRadius_pos hg0
  have hw100 : w ≤ 1 / (100 * (g : ℝ)) := by
    have e : (1 : ℝ) / (100 * g) = 1 / (20 * g) / 5 := by field_simp; norm_num
    have hs0 : (0 : ℝ) < 1 / (20 * g) := by positivity
    rw [e]
    linarith
  have hε2 : 0 < ε / 2 := by positivity
  have hε2' : ε / 2 ≤ 1 / (3 * g) := by linarith
  -- the smaller neighbourhood
  have hVU : handleNbhd hg (ε / 2) ≤ handleNbhd hg ε := fun q hq => by
    have h1 : defect g q < ε / 2 * handleWeight g q := hq
    have h2 := handleWeight_pos hg q
    show defect g q < ε * handleWeight g q
    nlinarith
  have hV0 : {q | defect g q ≤ 0} ⊆
      (handleNbhd hg (ε / 2) : Set (EuclideanSpace ℝ (Fin 3))) :=
    defect_nonpos_subset_handleSet hg hε2
  -- the annulus round both holes, in the smaller neighbourhood
  have hu := annuliInRegion_neckAnnulus hg
  obtain ⟨Nu, hNu⟩ := exists_framedLink_opens_sheet hu.isBandFamily_clampBand hu.clampBand_mem
    (U := handleNbhd hg (ε / 2)) fun i p =>
      sheetChart_mem_of_abs_le_one hV0 (p := (_, 1)) (hu.clampBand_mem i p) (by rw [abs_one])
  rw [hu.bandSet_clampBand] at hNu
  have hNu' : Subtype.val '' (Nu : Set (handleNbhd hg (ε / 2))) = sheet g 1 '' neckAnnulus g := by
    refine hNu.trans (congrArg (fun T => sheet g 1 '' T) ?_)
    ext z
    simp only [neckAnnulus, mem_ofPred_eq, exists_const]
  -- the turned-back pair, in the smaller neighbourhood
  obtain ⟨Le, hLe, hmk⟩ := exists_mk_bridgeTurnBacks_eq hg hε2 hε2' A hA₁ hA₂ hw hw' hδ hδ' hNu'
  -- the ring in the collar between the two neighbourhoods
  obtain ⟨S, hS⟩ := exists_framedLink_collarRing hg hε2.le (U := handleNbhd hg ε)
    (collarRing_subset_handleSet hg hε2.le (by linarith))
  have hdS : Disjoint (handleNbhd hg (ε / 2) : Set (EuclideanSpace ℝ (Fin 3)))
      (Subtype.val '' (S : Set (handleNbhd hg ε))) := by
    rw [hS]
    exact disjoint_handleSet_collarRing hg hε2.le
  obtain ⟨Me, hMe⟩ := FramedLink.exists_union_of_le hVU Le S hdS
  obtain ⟨Mu, hMu⟩ := FramedLink.exists_union_of_le hVU Nu S hdS
  have hmkM := SkeinModule.mk_union_eq_of_mk_eq (Manifold.Orientation.euclidean 3) hVU S hdS
    hmk hMe hMu
  -- the two links as links of the larger neighbourhood
  obtain ⟨Fe, hFe⟩ := Le.exists_opens_of_image_subset (V := handleNbhd hg ε) (by
    rintro _ ⟨q, -, rfl⟩
    exact hVU q.2)
  obtain ⟨Fu, hFu⟩ := Nu.exists_opens_of_image_subset (V := handleNbhd hg ε) (by
    rintro _ ⟨q, -, rfl⟩
    exact hVU q.2)
  rw [hLe] at hFe
  rw [hNu'] at hFu
  -- the middle band goes to the collar beside the turned-back pair
  have iso₁ : K₅.IsotopicB Me :=
    isotopicB_union_collarRing_of_lowered hg hε2 (by linarith) hw hw100
      (U := handleNbhd hg ε) subset_rfl (F := Fe)
      (by
        rw [hFe]
        exact (bridgeTurnBacks_subset_bentLevel hg hw hw' hδ').trans (bentLevel_subset g))
      (fun q hq => le_norm_planeProj_sub_of_mem_bentLevel
        (bridgeTurnBacks_subset_bentLevel hg hw hw' hδ' (hFe ▸ hq)))
      (by rw [hK₅, hFe]; rfl) (by rw [hMe, hFe, hLe, hS])
  -- the ring comes down to the annulus about the hole beside the annulus round both holes
  have iso₂ : Mu.IsotopicB N₀ :=
    isotopicB_union_holeAnnulus_of_collarRing hg hε2 (by linarith)
      (U := handleNbhd hg ε) subset_rfl (F := Fu)
      (by
        rw [hFu]
        rintro _ ⟨z, ⟨hz, -⟩, rfl⟩
        rw [planeProj_sheet]
        have h1 := norm_sub_le_norm_sub_add_norm_sub z (holeCentre g 0 : ℂ) (neckCentre g : ℂ)
        have e : ‖(holeCentre g 0 : ℂ) - (neckCentre g : ℂ)‖ = 3 * holeRadius g := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, holeCentre_zero hg0,
            sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
        linarith)
      (by rw [hMu, hFu, hNu', hS]) (by rw [hN₀, hFu, image_union])
  rw [SkeinModule.mk_eq_of_isotopic _ R A iso₁, hmkM, SkeinModule.mk_eq_of_isotopic _ R A iso₂]

/-- **The link with the turn-backs about the axis is `u ∪ v₁`.**  Let `K₅` be a framed link of
the neighbourhood of the handlebody which, outside the image of the cylinder of the model chart
of the bridge arm, is the three bands of the bridge triple and, inside, shows the picture in
which the strips `out` and `far` are turned back.  If `A⁴ - 1` and `A⁴ + 1` are units, the
class of `K₅` is the class of the lift `N₀` of the annulus round both holes and of the annulus
`v₁` about the hole `0`. -/
theorem mk_eq_of_image_val_eq_picAxis (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {w δ : ℝ} (hw : 0 < w) (hwa : 560 * w ≤ 3 * (1 / (12 * g)))
    (hδ : 1 / (12 * g) < δ) (hδ' : δ ≤ 1 / (10 * g))
    {K₅ N₀ : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hK₅ : Subtype.val '' (K₅ : Set (handleNbhd hg ε)) =
      ((⋃ i, tripleBand g w i) \
          bridgeModelChart g '' StripTube.cyl (Icc (-δ) δ) (16 * (1 / (20 * g)))) ∪
        bridgeModelChart g '' TripleTwist.picAxis (1 / (20 * g)) w δ)
    (hN₀ : Subtype.val '' (N₀ : Set (handleNbhd hg ε)) =
      sheet g 1 '' (neckAnnulus g ∪ holeAnnulus g 0 (6 / 5) (7 / 5)))
    {R : Type*} [CommRing R] (A : Rˣ) (hA₁ : IsUnit ((A : R) ^ 4 - 1))
    (hA₂ : IsUnit ((A : R) ^ 4 + 1)) :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A K₅ =
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        R A N₀ := by
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 (by omega)
  have hw' : 112 * w ≤ 1 / (20 * g) := by
    have e : 3 * (1 / (12 * (g : ℝ))) = 5 * (1 / (20 * g)) := by field_simp; norm_num
    rw [e] at hwa
    linarith
  exact mk_eq_of_image_eq_bridgeTurnBacks_union hg hε hε' A hA₁ hA₂ hw hw' hδ hδ'
    (hK₅.trans (picAxis_union_eq hg hε hε' hw hw' hδ')) hN₀

end Surface.StandardModel
