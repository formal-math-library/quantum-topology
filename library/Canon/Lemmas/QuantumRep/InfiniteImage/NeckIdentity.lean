/-
The neck twist on the link `u` of the standard model: the neck identity.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BlockNeck
import Canon.Lemmas.QuantumRep.InfiniteImage.NeckAction
import Canon.Lemmas.QuantumRep.InfiniteImage.NeckCapsIsotopy
import Canon.Lemmas.QuantumRep.InfiniteImage.NeckDumbbellBox
import Canon.Lemmas.QuantumRep.InfiniteImage.NeckDumbbellIsotopy
import Canon.Lemmas.QuantumRep.InfiniteImage.NeckDumbbellWindows
import Canon.Lemmas.QuantumRep.InfiniteImage.StarAnnuli
import Canon.Lemmas.Skein.TwoStrand.Twist

/-!
# The neck identity

The neck twist of the neighbourhood of the standard handlebody of genus `g ≥ 2` is the full
twist of the neck between the holes `0` and `1`.  The link `u`, the lift of the annulus round
these two holes, crosses the neck in two parallel strands, and the relation for a full twist of
two parallel bands in the Kauffman bracket skein module expresses the class of the twisted link
by the class of `u` and the class of the link in which the two strands are cut and closed by
turn-backs on both sides of the neck.  The latter is isotopic to the link `v`, the lift of two
annuli about the two holes, so that for `A⁴ - 1` and `A⁴ + 1` units the neck twist acts by

`[u] ↦ A⁸ [u] + (A⁶ - A²) [v]`.

This file proves this identity, also in the presence of further components which the twist does
not move, and with it the action of the neck twist on the three links of the block.

The planar pictures are the dumbbell `Surface.StandardModel.neckDumbbell` of `u`, which crosses
the neck in two straight strips, and the capped dumbbell `Surface.StandardModel.neckCapped`.

## Main statements

* `Surface.StandardModel.map_neckTwist_mk_eq_turnBacks`: the relation for a planar picture with
  two horizontal strips across the neck and the picture with the turn-backs.
* `Surface.StandardModel.map_neckTwist_mk_eq_of_mk_eq`: the same for links recognised as these
  pictures in a skein module of an open subset.
* `Surface.StandardModel.map_neckTwist_mk_union_eq`: the neck identity with a spectator.
* `Surface.StandardModel.map_neckTwist_mk_block_of_isUnit`: the neck twist on the three links
  of the block.
* `Surface.StandardModel.map_neckTwist_mk_neckAnnulus`: the neck identity.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.TwoStrand

variable {g n : ℕ} {ε : ℝ} {K : Fin n → ℝ × ℝ → ℂ}

/-- **The neck twist on a picture with two horizontal strips.**  Let `K` be a family of bands of
the region of the sheets, further than `3/2 ρ` from the centre of the hole `0`, which crosses
the strip `|x - x₀| ≤ δ` in the two horizontal strips `||y| - h| ≤ w`, parametrised affinely as
lengthwise windows of the bands `i₁` and `i₂` and, if both lie on one band, showing the same
side; let `Ke` be a family of bands of the same region which sweeps out `K` with its part over
`|x - x₀| ≤ δ` replaced by the turn-backs.  Let `V` be an open subset of the neighbourhood of
the handlebody containing the points of the handlebody further than `3/2 ρ` from the vertical
line through the centre of the hole `0`, and `S` a framed link of the neighbourhood which meets
neither `V` nor the support of the neck twist.  If `A⁴ - 1` and `A⁴ + 1` are units, the neck
twist sends the class of the lift of `K` with `S` added to `A⁸` times itself plus `A⁶ - A²`
times the class of the lift of `Ke` with `S` added. -/
theorem map_neckTwist_mk_eq_turnBacks (hg : 2 ≤ g) (hε : 0 < ε) {R : Type*} [CommRing R]
    (A : Rˣ) (hA₁ : IsUnit ((A : R) ^ 4 - 1)) (hA₂ : IsUnit ((A : R) ^ 4 + 1))
    {h w δ ρ μ : ℝ} (hw : 0 < w) (hwh : w < h)
    (hρ : h + w < ρ) (hρ' : ρ ≤ 1 / (10 * g)) (hδ : δ ≤ 1 / (5 * g)) (hδ' : 1 / (6 * g) < δ)
    (hμ : 0 < μ) (hμw : μ ≤ 2 * w) (hμh : 40 * μ ≤ h) (hμδ : 35 * μ ≤ δ)
    {V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} (hVU : V ≤ handleNbhd hg ε)
    (hV : {q | defect g q ≤ 0 ∧
      3 / 2 * holeRadius g < ‖planeProj q - (holeCentre g 0 : ℂ)‖} ⊆
        (V : Set (EuclideanSpace ℝ (Fin 3))))
    {S : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hS : Disjoint (V : Set (EuclideanSpace ℝ (Fin 3)))
      (Subtype.val '' (S : Set (handleNbhd hg ε))))
    (hSB : Disjoint (neckBand g) (Subtype.val '' (S : Set (handleNbhd hg ε))))
    (hK : IsBandFamily 𝓘(ℝ, ℂ) K) (hΩ : ∀ i p, K i p ∈ sheetRegion g)
    (hoff : ∀ i p, 3 / 2 * holeRadius g < ‖K i p - (holeCentre g 0 : ℂ)‖)
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (he₁ : |e₁| = 1) (hc₂ : c₂ ≠ 0)
    (he₂ : |e₂| = 1)
    (hwin₁ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      K i₁ (t₁ + c₁ * t, e₁ * s) = ⟨neckCentre g + t, h + w * s⟩)
    (hwin₂ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      K i₂ (t₂ + c₂ * t, e₂ * s) = ⟨neckCentre g + t, -h + w * s⟩)
    (hside : i₁ = i₂ → 0 < c₁ * e₁ * (c₂ * e₂))
    (hbox : ∀ z ∈ bandSet K, |z.re - neckCentre g| ≤ δ → |(|z.im|) - h| ≤ w)
    {m : ℕ} {Ke : Fin m → ℝ × ℝ → ℂ} (hKe : IsBandFamily 𝓘(ℝ, ℂ) Ke)
    (hΩe : ∀ i p, Ke i p ∈ sheetRegion g)
    (hoffe : ∀ i p, 3 / 2 * holeRadius g < ‖Ke i p - (holeCentre g 0 : ℂ)‖)
    (hKeK : bandSet Ke = bandSet K \ {z | |z.re - neckCentre g| ≤ δ} ∪
      (fun p : EuclideanSpace ℝ (Fin 3) => (⟨neckCentre g + p 0, p 1⟩ : ℂ)) ''
        turnBacks h w μ δ)
    {N₀ N₁ : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hN₀ : Subtype.val '' (N₀ : Set (handleNbhd hg ε)) =
      sheet g 1 '' bandSet K ∪ Subtype.val '' (S : Set (handleNbhd hg ε)))
    (hN₁ : Subtype.val '' (N₁ : Set (handleNbhd hg ε)) =
      sheet g 1 '' bandSet Ke ∪ Subtype.val '' (S : Set (handleNbhd hg ε))) :
    SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
        (neckTwist hg hε)
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A N₀) =
      ((A ^ 8 : Rˣ) : R) • SkeinModule.mk
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A N₀ +
        (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) • SkeinModule.mk
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A N₁ := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  refine map_neckTwist_mk_eq_of_bandSet_eq hg hε A hw hwh hρ.le hρ' hδ hδ'.le hμ hμw
    (by linarith) hVU hV hS hSB hK hΩ hoff he₁ he₂ hwin₁ hwin₂ hbox ?_ hKe hΩe hoffe hKeK hN₀ hN₁
  intro L LT β hβ hL hw1 hw2 hin hinT hout
  obtain ⟨Le, n', β', -, -, hLe, -, hmk⟩ :=
    SkeinModule.exists_mk_twistedPair_eq_opens V R A hA₁ hA₂
      (isOpen_twistBall (1 / (4 * (g : ℝ))) 4) (contDiffOn_plusChartSymm_twistBall hg 4)
      (mapsTo_plusChartSymm_twistBall hg hV)
      (fun p hp => det_fderiv_plusChartSymm_pos hg (Or.inl (twistBall_subset_neckImage hg 4 hp)))
      (injOn_plusChartSymm_twistBall hg 4) hw hwh hρ (by positivity) hδ' hμ hμw hμh hμδ
      (cylinder_subset_twistBall_neck hg hδ (by linarith) hρ') hβ hL hc₁ he₁ hc₂ he₂ hw1 hw2
      hside hin hinT hout
  exact ⟨Le, hLe, hmk⟩

/-- **The neck twist on links recognised as a picture with two horizontal strips.**  Under the
hypotheses of `Surface.StandardModel.map_neckTwist_mk_eq_turnBacks` on the planar pictures `K`
and `Ke`, the open subset `V` and the spectator `S`, let `Lu` and `Lv` be framed links of `V`
such that `Lu` has the class of the lift of `K` and the lift of `Ke` has the class of `Lv` in
the skein module of `V`.  Then the neck twist sends the class of `Lu` with `S` added to `A⁸`
times itself plus `A⁶ - A²` times the class of `Lv` with `S` added. -/
theorem map_neckTwist_mk_eq_of_mk_eq (hg : 2 ≤ g) (hε : 0 < ε) {R : Type*} [CommRing R]
    (A : Rˣ) (hA₁ : IsUnit ((A : R) ^ 4 - 1)) (hA₂ : IsUnit ((A : R) ^ 4 + 1))
    {h w δ ρ μ : ℝ} (hw : 0 < w) (hwh : w < h)
    (hρ : h + w < ρ) (hρ' : ρ ≤ 1 / (10 * g)) (hδ : δ ≤ 1 / (5 * g)) (hδ' : 1 / (6 * g) < δ)
    (hμ : 0 < μ) (hμw : μ ≤ 2 * w) (hμh : 40 * μ ≤ h) (hμδ : 35 * μ ≤ δ)
    {V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} (hVU : V ≤ handleNbhd hg ε)
    (hV : {q | defect g q ≤ 0 ∧
      3 / 2 * holeRadius g < ‖planeProj q - (holeCentre g 0 : ℂ)‖} ⊆
        (V : Set (EuclideanSpace ℝ (Fin 3))))
    {S : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hS : Disjoint (V : Set (EuclideanSpace ℝ (Fin 3)))
      (Subtype.val '' (S : Set (handleNbhd hg ε))))
    (hSB : Disjoint (neckBand g) (Subtype.val '' (S : Set (handleNbhd hg ε))))
    (hK : IsBandFamily 𝓘(ℝ, ℂ) K) (hΩ : ∀ i p, K i p ∈ sheetRegion g)
    (hoff : ∀ i p, 3 / 2 * holeRadius g < ‖K i p - (holeCentre g 0 : ℂ)‖)
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (he₁ : |e₁| = 1) (hc₂ : c₂ ≠ 0)
    (he₂ : |e₂| = 1)
    (hwin₁ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      K i₁ (t₁ + c₁ * t, e₁ * s) = ⟨neckCentre g + t, h + w * s⟩)
    (hwin₂ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      K i₂ (t₂ + c₂ * t, e₂ * s) = ⟨neckCentre g + t, -h + w * s⟩)
    (hside : i₁ = i₂ → 0 < c₁ * e₁ * (c₂ * e₂))
    (hbox : ∀ z ∈ bandSet K, |z.re - neckCentre g| ≤ δ → |(|z.im|) - h| ≤ w)
    {m : ℕ} {Ke : Fin m → ℝ × ℝ → ℂ} (hKe : IsBandFamily 𝓘(ℝ, ℂ) Ke)
    (hΩe : ∀ i p, Ke i p ∈ sheetRegion g)
    (hoffe : ∀ i p, 3 / 2 * holeRadius g < ‖Ke i p - (holeCentre g 0 : ℂ)‖)
    (hKeK : bandSet Ke = bandSet K \ {z | |z.re - neckCentre g| ≤ δ} ∪
      (fun p : EuclideanSpace ℝ (Fin 3) => (⟨neckCentre g + p 0, p 1⟩ : ℂ)) ''
        turnBacks h w μ δ)
    {Lu Lv : FramedLink (𝓡 3) V}
    (hu : ∀ Nk : FramedLink (𝓡 3) V,
      Subtype.val '' (Nk : Set V) = sheet g 1 '' bandSet K →
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens V) R A Lu =
          SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens V) R A Nk)
    (hv : ∀ Ne : FramedLink (𝓡 3) V,
      Subtype.val '' (Ne : Set V) = sheet g 1 '' bandSet Ke →
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens V) R A Ne =
          SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens V) R A Lv)
    {N₀ N₁ : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hN₀ : Subtype.val '' (N₀ : Set (handleNbhd hg ε)) =
      Subtype.val '' (Lu : Set V) ∪ Subtype.val '' (S : Set (handleNbhd hg ε)))
    (hN₁ : Subtype.val '' (N₁ : Set (handleNbhd hg ε)) =
      Subtype.val '' (Lv : Set V) ∪ Subtype.val '' (S : Set (handleNbhd hg ε))) :
    SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
        (neckTwist hg hε)
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A N₀) =
      ((A ^ 8 : Rˣ) : R) • SkeinModule.mk
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A N₀ +
        (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) • SkeinModule.mk
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A N₁ := by
  -- the lifts of the two pictures as framed links of `V`, and with the spectator
  have hlift : ∀ {k : ℕ} {J : Fin k → ℝ × ℝ → ℂ}, IsBandFamily 𝓘(ℝ, ℂ) J →
      (∀ i p, J i p ∈ sheetRegion g) →
      (∀ i p, 3 / 2 * holeRadius g < ‖J i p - (holeCentre g 0 : ℂ)‖) →
      ∃ N : FramedLink (𝓡 3) V, Subtype.val '' (N : Set V) = sheet g 1 '' bandSet J := by
    intro k J hJ hJΩ hJoff
    obtain ⟨N, hN⟩ := exists_framedLink_opens_sheetChart (g := g)
      (isBandFamily_levelBand_of_isBandFamily hJ 1) (fun i p => hJΩ i p) (U := V)
      fun i p => sheetChart_mem_of_lt_norm hV (p := (J i p, 1)) (hJΩ i p)
        (by show |(1 : ℝ)| ≤ 1; rw [abs_one]) (hJoff i p)
    exact ⟨N, hN.trans (image_sheetChart_bandSet_levelBand g J 1)⟩
  obtain ⟨Nk, hNk⟩ := hlift hK hΩ hoff
  obtain ⟨Ne, hNe⟩ := hlift hKe hΩe hoffe
  obtain ⟨M₀, hM₀⟩ := FramedLink.exists_union_of_le hVU Nk S hS
  obtain ⟨M₁, hM₁⟩ := FramedLink.exists_union_of_le hVU Ne S hS
  rw [SkeinModule.mk_union_eq_of_mk_eq (Manifold.Orientation.euclidean 3) hVU S hS
      (hu Nk hNk) hN₀ hM₀,
    ← SkeinModule.mk_union_eq_of_mk_eq (Manifold.Orientation.euclidean 3) hVU S hS
      (hv Ne hNe) hM₁ hN₁]
  exact map_neckTwist_mk_eq_turnBacks hg hε A hA₁ hA₂ hw hwh hρ hρ' hδ hδ' hμ hμw hμh hμδ hVU
    hV hS hSB hK hΩ hoff hc₁ he₁ hc₂ he₂ hwin₁ hwin₂ hside hbox hKe hΩe hoffe hKeK
    (hNk ▸ hM₀) (hNe ▸ hM₁)

/-! ### The neck identity -/

/-- The numbers of the dumbbell satisfy the inequalities of the two-strand relation. -/
private theorem dumbbell_consts (hg : 2 ≤ g) :
    (0 : ℝ) < 1 / (1600 * g) ∧ (1 : ℝ) / (1600 * g) < 1 / (20 * g) ∧
      (1 : ℝ) / (20 * g) + 1 / (1600 * g) < 1 / (10 * g) ∧ (1 : ℝ) / (6 * g) < 1 / (5 * g) ∧
      (0 : ℝ) < 1 / (800 * g) ∧ (1 : ℝ) / (800 * g) ≤ 2 * (1 / (1600 * g)) ∧
      40 * ((1 : ℝ) / (800 * g)) ≤ 1 / (20 * g) ∧ 35 * ((1 : ℝ) / (800 * g)) ≤ 1 / (5 * g) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have e1 : (1 : ℝ) / (1600 * g) = 1 / g / 1600 := by field_simp
  have e2 : (1 : ℝ) / (20 * g) = 1 / g / 20 := by field_simp
  have e3 : (1 : ℝ) / (10 * g) = 1 / g / 10 := by field_simp
  have e4 : (1 : ℝ) / (6 * g) = 1 / g / 6 := by field_simp
  have e5 : (1 : ℝ) / (5 * g) = 1 / g / 5 := by field_simp
  have e6 : (1 : ℝ) / (800 * g) = 1 / g / 800 := by field_simp
  have h0 : (0 : ℝ) < 1 / g := by positivity
  rw [e1, e2, e3, e4, e5, e6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **The neck identity with a spectator.**  Let `V` be an open subset of the neighbourhood of
the standard handlebody containing the points of the handlebody further than `3/2 ρ` from the
vertical line through the centre of the hole `0`, and `S` a framed link of the neighbourhood
which meets neither `V` nor the support of the neck twist.  Let `Lu` be the framed link of `V`
which is the lift of the annulus round the holes `0` and `1`, and `Lv` the lift of the annuli
between `8/5 ρ` and `9/5 ρ` about the hole `0` and between `6/5 ρ` and `7/5 ρ` about the
hole `1`.  If `A⁴ - 1` and `A⁴ + 1` are units, the neck twist sends the class of `Lu` with `S`
added to `A⁸` times itself plus `A⁶ - A²` times the class of `Lv` with `S` added. -/
theorem map_neckTwist_mk_union_eq (hg : 2 ≤ g) (hε : 0 < ε) {R : Type*} [CommRing R] (A : Rˣ)
    (hA₁ : IsUnit ((A : R) ^ 4 - 1)) (hA₂ : IsUnit ((A : R) ^ 4 + 1))
    {V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} (hVU : V ≤ handleNbhd hg ε)
    (hV : {q | defect g q ≤ 0 ∧
      3 / 2 * holeRadius g < ‖planeProj q - (holeCentre g 0 : ℂ)‖} ⊆
        (V : Set (EuclideanSpace ℝ (Fin 3))))
    {S : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hS : Disjoint (V : Set (EuclideanSpace ℝ (Fin 3)))
      (Subtype.val '' (S : Set (handleNbhd hg ε))))
    (hSB : Disjoint (neckBand g) (Subtype.val '' (S : Set (handleNbhd hg ε))))
    {Lu Lv : FramedLink (𝓡 3) V}
    (hLu : Subtype.val '' (Lu : Set V) = sheet g 1 '' neckAnnulus g)
    (hLv : Subtype.val '' (Lv : Set V) =
      sheet g 1 '' (holeAnnulus g 0 (8 / 5) (9 / 5) ∪ holeAnnulus g 1 (6 / 5) (7 / 5)))
    {N₀ N₁ : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hN₀ : Subtype.val '' (N₀ : Set (handleNbhd hg ε)) =
      Subtype.val '' (Lu : Set V) ∪ Subtype.val '' (S : Set (handleNbhd hg ε)))
    (hN₁ : Subtype.val '' (N₁ : Set (handleNbhd hg ε)) =
      Subtype.val '' (Lv : Set V) ∪ Subtype.val '' (S : Set (handleNbhd hg ε))) :
    SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
        (neckTwist hg hε)
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A N₀) =
      ((A ^ 8 : Rˣ) : R) • SkeinModule.mk
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A N₀ +
        (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) • SkeinModule.mk
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A N₁ := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := dumbbell_consts hg
  obtain ⟨K, t₁, c₁, e₁, t₂, c₂, e₂, hK, hKset, hΩ, hoff, hc₁, he₁, hc₂, he₂, hside, hwin₁,
    hwin₂⟩ := exists_bands_neckDumbbell hg
  obtain ⟨Ke, hKe, hKeset, hΩe, hoffe⟩ := exists_bands_neckCapped hg
  refine map_neckTwist_mk_eq_of_mk_eq hg hε A hA₁ hA₂ c1 c2 c3 le_rfl le_rfl c4 c5 c6 c7 c8 hVU
    hV hS hSB hK hΩ hoff hc₁ he₁ hc₂ he₂ hwin₁ hwin₂
    (fun _ => hside) (fun z hz => abs_abs_im_sub_le_of_mem_neckDumbbell hg (hKset ▸ hz)) hKe hΩe
    hoffe (by rw [hKeset, hKset]; rfl) (fun Nk hNk => ?_) (fun Ne hNe => ?_) hN₀ hN₁
  · exact SkeinModule.mk_eq_of_isotopic _ R A
      (isotopicB_neckAnnulus_neckDumbbell hg hV hLu (hKset ▸ hNk))
  · exact SkeinModule.mk_eq_of_isotopic _ R A
      (isotopicB_neckCapped_holeAnnulus hg hV (hKeset ▸ hNe) hLv)

/-- **The neck twist on the first link of the block.**  If `A⁴ - 1` and `A⁴ + 1` are units, the
homomorphism induced by the neck twist sends the class of the link `u ∪ v₁` to `A⁸` times this
class plus `A⁶ - A²` times the class of the link `v₁ ∪ v₁' ∪ v₂`: here `u` is the lift of the
annulus round the holes `0` and `1`, `v₁` and `v₁'` the lifts of the annuli between `6/5 ρ` and
`7/5 ρ` and between `8/5 ρ` and `9/5 ρ` about the hole `0`, and `v₂` the lift of the annulus
between `6/5 ρ` and `7/5 ρ` about the hole `1`. -/
theorem map_neckTwist_mk_blockZero (hg : 2 ≤ g) (hε : 0 < ε) {R : Type*} [CommRing R] (A : Rˣ)
    (hA₁ : IsUnit ((A : R) ^ 4 - 1)) (hA₂ : IsUnit ((A : R) ^ 4 + 1))
    {N₀ N₁ : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (h0 : Subtype.val '' (N₀ : Set (handleNbhd hg ε)) =
      sheet g 1 '' (neckAnnulus g ∪ holeAnnulus g 0 (6 / 5) (7 / 5)))
    (h1 : Subtype.val '' (N₁ : Set (handleNbhd hg ε)) =
      sheet g 1 '' (holeAnnulus g 0 (6 / 5) (7 / 5) ∪ holeAnnulus g 0 (8 / 5) (9 / 5) ∪
        holeAnnulus g 1 (6 / 5) (7 / 5))) :
    SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
        (neckTwist hg hε)
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A N₀) =
      (A : R) ^ 8 • SkeinModule.mk
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A N₀ +
        ((A : R) ^ 6 - (A : R) ^ 2) • SkeinModule.mk
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A N₁ := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  -- the open subset: the neighbourhood minus the closed solid cylinder of radius `3/2 ρ`
  obtain ⟨V, hVU, hV, hVd⟩ : ∃ V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)),
      V ≤ handleNbhd hg ε ∧
      {q | defect g q ≤ 0 ∧ 3 / 2 * holeRadius g < ‖planeProj q - (holeCentre g 0 : ℂ)‖} ⊆
        (V : Set (EuclideanSpace ℝ (Fin 3))) ∧
      Disjoint (V : Set (EuclideanSpace ℝ (Fin 3)))
        (sheet g 1 '' holeAnnulus g 0 (6 / 5) (7 / 5)) := by
    refine ⟨handleNbhd hg ε ⊓
      ⟨{q | 3 / 2 * holeRadius g < ‖planeProj q - (holeCentre g 0 : ℂ)‖},
        isOpen_lt continuous_const (contDiff_planeProj.continuous.sub continuous_const).norm⟩,
      inf_le_left, fun q hq => ⟨defect_nonpos_subset_handleSet hg hε hq.1, hq.2⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨-, hq⟩ ⟨w, hw, rfl⟩
    have hq' : 3 / 2 * holeRadius g < ‖planeProj (sheet g 1 w) - (holeCentre g 0 : ℂ)‖ := hq
    rw [planeProj_sheet] at hq'
    have h := hw.2
    linarith
  obtain ⟨S, hS⟩ := exists_framedLink_holeAnnulus_zero hg hε
  obtain ⟨Lu, Lv, hLu, hLv⟩ := exists_neck_links_of_subset hg hε hV
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val]
  refine map_neckTwist_mk_union_eq hg hε A hA₁ hA₂ hVU hV (hS ▸ hVd) ?_ hLu hLv ?_ ?_
  · rw [hS, Set.disjoint_left]
    rintro _ hq ⟨w, hw, rfl⟩
    exact sheet_notMem_neckBand_of_mem_holeAnnulus hg0 (Or.inl rfl) (by norm_num) 1 hw hq
  · rw [h0, hLu, hS, image_union]
  · rw [h1, hLv, hS, ← image_union]
    congr 1
    ext w
    simp only [mem_union]
    tauto

/-- **The neck twist on the three-dimensional block.**  If `A⁴ - 1` and `A⁴ + 1` are units, the
homomorphism induced by the neck twist acts on the classes of the three links `u ∪ v₁`,
`v₁ ∪ v₁' ∪ v₂`, `v₂` of the block by the matrix with the columns `(A⁸, A⁶ - A², 0)`,
`(0, 1, 0)`, `(0, 0, 1)`. -/
theorem map_neckTwist_mk_block_of_isUnit (hg : 2 ≤ g) (hε : 0 < ε) {R : Type*} [CommRing R]
    (A : Rˣ) (hA₁ : IsUnit ((A : R) ^ 4 - 1)) (hA₂ : IsUnit ((A : R) ^ 4 + 1))
    {N : Fin 3 → FramedLink (𝓡 3) (handleNbhd hg ε)}
    (h0 : Subtype.val '' (N 0 : Set (handleNbhd hg ε)) =
      sheet g 1 '' (neckAnnulus g ∪ holeAnnulus g 0 (6 / 5) (7 / 5)))
    (h1 : Subtype.val '' (N 1 : Set (handleNbhd hg ε)) =
      sheet g 1 '' (holeAnnulus g 0 (6 / 5) (7 / 5) ∪ holeAnnulus g 0 (8 / 5) (9 / 5) ∪
        holeAnnulus g 1 (6 / 5) (7 / 5)))
    (h2 : Subtype.val '' (N 2 : Set (handleNbhd hg ε)) =
      sheet g 1 '' holeAnnulus g 1 (6 / 5) (7 / 5)) (i : Fin 3) :
    SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
        (neckTwist hg hε)
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A (N i)) =
      ∑ k, (!![(A : R) ^ 8, 0, 0; (A : R) ^ 6 - (A : R) ^ 2, 1, 0; 0, 0, 1] :
          Matrix (Fin 3) (Fin 3) R) k i •
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A (N k) := by
  have e0 := map_neckTwist_mk_blockZero hg hε A hA₁ hA₂ h0 h1
  have e1 := map_neckTwist_mk_threeAnnuli hg hε R A h1
  have e2 := map_neckTwist_mk_holeAnnulus hg hε R A (Or.inr rfl) (by norm_num) h2
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rw [Fin.sum_univ_three]
  rcases hi with rfl | rfl | rfl
  · rw [e0]
    simp
  · rw [e1]
    simp
  · rw [e2]
    simp

/-- The lift of the annuli between `8/5 ρ` and `9/5 ρ` about the hole `0` and between `6/5 ρ`
and `7/5 ρ` about the hole `1` is joined to the lift of the annuli of `v` by an isotopy of
bands, in every open subset of `ℝ³` containing the standard surface. -/
theorem bandIsotopic_holeAnnulus_holeAnnuli (hg : 2 ≤ g)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : Surface.standard g ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {N N' : FramedLink (𝓡 3) U}
    (hN : Subtype.val '' (N : Set U) =
      sheet g 1 '' (holeAnnulus g 0 (8 / 5) (9 / 5) ∪ holeAnnulus g 1 (6 / 5) (7 / 5)))
    (hN' : Subtype.val '' (N' : Set U) = sheet g 1 '' holeAnnuli g) : N.BandIsotopic N' := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have hc : (holeCentre g 1 : ℂ) - (holeCentre g 0 : ℂ) = ((6 * holeRadius g : ℝ) : ℂ) := by
    rw [holeCentre_zero hg0, holeCentre_one hg0]
    push_cast
    ring
  have hreg : PlanarAnnuli.IsStarRegion (fun i : Fin 2 => (holeCentre g i : ℂ))
      (fun _ _ => holeRadius g) fun _ _ => 2 * holeRadius g := by
    refine PlanarAnnuli.isStarRegion_const (fun _ => hρ.le) (fun _ => by linarith)
      fun i j z hi1 hi2 hj1 hj2 => ?_
    by_contra hij
    have key : ‖(holeCentre g 1 : ℂ) - (holeCentre g 0 : ℂ)‖ < 4 * holeRadius g := by
      have htri := norm_sub_le (z - (holeCentre g 0 : ℂ)) (z - (holeCentre g 1 : ℂ))
      rw [sub_sub_sub_cancel_left] at htri
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · have h0 : ‖z - (holeCentre g 0 : ℂ)‖ < 2 * holeRadius g := hi2
        have h1 : ‖z - (holeCentre g 1 : ℂ)‖ < 2 * holeRadius g := hj2
        linarith
      · have h0 : ‖z - (holeCentre g 0 : ℂ)‖ < 2 * holeRadius g := hj2
        have h1 : ‖z - (holeCentre g 1 : ℂ)‖ < 2 * holeRadius g := hi2
        linarith
      · exact absurd rfl hij
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at key
    linarith
  refine bandIsotopic_holeAnnuli_of_star hreg
    (PlanarAnnuli.isStarRadii_const (ρ₁ := fun i : Fin 2 => ![8 / 5, 6 / 5] i * holeRadius g)
      (ρ₂ := fun i : Fin 2 => ![9 / 5, 7 / 5] i * holeRadius g)
      (fun i _ => by fin_cases i <;> simp <;> nlinarith)
      (fun i => by fin_cases i <;> simp <;> nlinarith)
      (fun i _ => by fin_cases i <;> simp <;> nlinarith))
    (fun _ _ => by linarith) (fun _ _ => by linarith) (fun i s ρ h1 h2 => ?_) hU ?_ hN'
  · refine mem_sheetRegion.2 (profile_pos_of_norm_sub_holeCentre (⟨i, by omega⟩ : Fin g) ?_ ?_)
    · rw [PlanarAnnuli.norm_add_mul_curve_sub _ (hρ.le.trans h1.le)]
      exact h1
    · rw [PlanarAnnuli.norm_add_mul_curve_sub _ (hρ.le.trans h1.le)]
      exact h2.le
  · rw [hN, PlanarAnnuli.iUnion_starAnnulus_const _ fun i => by
      fin_cases i <;> simp <;> positivity]
    congr 1
    ext w
    simp only [holeAnnulus, mem_union, mem_ofPred_eq, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rfl

/-- **The neck identity.**  If `A⁴ - 1` and `A⁴ + 1` are units, the homomorphism induced by the
neck twist on the Kauffman bracket skein module of the neighbourhood of the standard handlebody
sends the class of the link `u`, the lift of the annulus round the holes `0` and `1`, to `A⁸`
times this class plus `A⁶ - A²` times the class of the link `v`, the lift of the annuli about
the holes `0` and `1`. -/
theorem map_neckTwist_mk_neckAnnulus (hg : 2 ≤ g) (hε : 0 < ε) {R : Type*} [CommRing R]
    (A : Rˣ) (hA₁ : IsUnit ((A : R) ^ 4 - 1)) (hA₂ : IsUnit ((A : R) ^ 4 + 1))
    {Nu Nv : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hNu : Subtype.val '' (Nu : Set (handleNbhd hg ε)) = sheet g 1 '' neckAnnulus g)
    (hNv : Subtype.val '' (Nv : Set (handleNbhd hg ε)) = sheet g 1 '' holeAnnuli g) :
    SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
        (neckTwist hg hε)
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A Nu) =
      (A : R) ^ 8 • SkeinModule.mk
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A Nu +
        ((A : R) ^ 6 - (A : R) ^ 2) • SkeinModule.mk
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A Nv := by
  have hV : {q | defect g q ≤ 0 ∧
      3 / 2 * holeRadius g < ‖planeProj q - (holeCentre g 0 : ℂ)‖} ⊆
        (handleNbhd hg ε : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun q hq => defect_nonpos_subset_handleSet hg hε hq.1
  obtain ⟨-, Lv, -, hLv⟩ := exists_neck_links_of_subset hg hε hV
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← SkeinModule.mk_eq_of_isotopic _ R A (bandIsotopic_holeAnnulus_holeAnnuli hg
      (standard_subset_handleSet hg hε) hLv hNv).isotopic]
  exact map_neckTwist_mk_union_eq hg hε A hA₁ hA₂ le_rfl hV
    (S := (∅ : FramedLink (𝓡 3) (handleNbhd hg ε))) (by simp) (by simp) hNu hLv (by simp)
    (by simp)

end Surface.StandardModel
