/-
The neck twist on a planar picture with two strands across the neck.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.NeckPassage
import Canon.Lemmas.Skein.OpensSpectator

/-!
# The neck twist on a picture with two horizontal strips

Let `K` be a planar picture in the region of the sheets which crosses the strip `|x - x₀| ≤ δ`
about the neck in the two horizontal strips `||y| - h| ≤ w` and stays further than `3/2 ρ` from
the centre of the hole `0`.  Its lift to the upper sheet is a framed link of every open subset
`V` of the neighbourhood of the standard handlebody which contains the points of the handlebody
further than `3/2 ρ` from the vertical line through that centre.  The neck twist carries the
lift to a framed link of `V` again, and the relation for a full twist of two parallel bands,
read in the chart of the neck arm, expresses its class through the classes of the lift and of
the picture with the turn-backs.  A framed link `S` of the neighbourhood outside `V` and outside
the support of the twist is a spectator: the identity holds for the links with `S` added.

## Main statements

* `Surface.StandardModel.exists_map_neckTwist_mk_eq`: the identity
  `F_a [K ∪ S] = A⁸ [K ∪ S] + (A⁶ - A²) [K_e ∪ S]`, from the two-strand relation in the chart.
* `Surface.StandardModel.map_neckTwist_mk_eq_of_bandSet_eq`: the same for a planar picture
  `K_e` of the turn-backs.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.TwoStrand

variable {g n : ℕ} {ε κ : ℝ} {K : Fin n → ℝ × ℝ → ℂ}

/-- The image in `ℝ³` of the image of a set under the neck twist. -/
theorem image_val_image_neckTwist (hg : 2 ≤ g) (hε : 0 < ε) (X : Set (handleNbhd hg ε)) :
    Subtype.val '' (neckTwist hg hε '' X) =
      armTwist (neckCore g ε) (plusChart g) (plusChartSymm g) (1 / (6 * g)) ''
        (Subtype.val '' X) := by
  rw [image_image, image_image]
  rfl

/-- **The neck twist on a picture with two horizontal strips.**  Let `K` be a family of bands of
the region of the sheets, further than `3/2 ρ` from the centre of the hole `0`, which crosses
the strip `|x - x₀| ≤ δ` in the two horizontal strips `||y| - h| ≤ w`, parametrised affinely as
lengthwise windows of the bands `i₁` and `i₂`.  Let `V` be an open subset of the neighbourhood
of the handlebody containing the points of the handlebody further than `3/2 ρ` from the vertical
line through the centre of the hole `0`, and `S` a framed link of the neighbourhood which meets
neither `V` nor the support of the neck twist.  Suppose the two-strand relation with the
turn-backs `Skein.TwoStrand.turnBacks h w μ δ` holds in `V` in the chart of the neck arm: for
framed links `L`, `LT` of `V` which meet the image of the model cylinder in the images of the
straight and of the twisted pair and agree outside, `L` having a band family with the two strips
as windows, there is a framed link `Le` which is `L` outside the image of the cylinder and the
image of the turn-backs inside, with `[LT] = A⁸ [L] + (A⁶ - A²) [Le]`.  Then there is a framed
link `Le` of `V`, the bend of the lift of the planar set obtained from `K` by replacing its part
over `|x - x₀| ≤ δ` by the turn-backs, such that the neck twist sends the class of the lift of
`K` with `S` added to `A⁸` times itself plus `A⁶ - A²` times the class of `Le` with `S`
added. -/
theorem exists_map_neckTwist_mk_eq (hg : 2 ≤ g) (hε : 0 < ε) {R : Type*} [CommRing R] (A : Rˣ)
    (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2) {h w δ ρ μ : ℝ} (hw : 0 < w) (hwh : w < h)
    (hρ : h + w ≤ ρ) (hρ' : ρ ≤ 1 / (10 * g)) (hδ : δ ≤ 1 / (5 * g)) (hδ' : 1 / (6 * g) ≤ δ)
    (hμ : 0 < μ) (hμw : μ ≤ 2 * w) (hμh : 9 * μ ≤ h)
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
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hwin₁ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      K i₁ (t₁ + c₁ * t, e₁ * s) = ⟨neckCentre g + t, h + w * s⟩)
    (hwin₂ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      K i₂ (t₂ + c₂ * t, e₂ * s) = ⟨neckCentre g + t, -h + w * s⟩)
    (hbox : ∀ z ∈ bandSet K, |z.re - neckCentre g| ≤ δ → |(|z.im|) - h| ≤ w)
    (hrel : ∀ (L LT : FramedLink (𝓡 3) V) (β : Fin n → ℝ × ℝ → V), IsBandFamily (𝓡 3) β →
      (L : Set V) = bandSet β →
      (∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
        (β i₁ (t₁ + c₁ * t, e₁ * s) : EuclideanSpace ℝ (Fin 3)) =
          plusChartSymm g (strip h w (t, s))) →
      (∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
        (β i₂ (t₂ + c₂ * t, e₂ * s) : EuclideanSpace ℝ (Fin 3)) =
          plusChartSymm g (strip (-h) w (t, s))) →
      Subtype.val '' (L : Set V) ∩ plusChartSymm g '' cylinder δ ρ =
        plusChartSymm g '' straightPair h w δ →
      Subtype.val '' (LT : Set V) ∩ plusChartSymm g '' cylinder δ ρ =
        plusChartSymm g '' twistedPair h w (1 / (6 * g)) δ →
      Subtype.val '' (L : Set V) \ plusChartSymm g '' cylinder δ ρ =
        Subtype.val '' (LT : Set V) \ plusChartSymm g '' cylinder δ ρ →
      ∃ Le : FramedLink (𝓡 3) V,
        Subtype.val '' (Le : Set V) =
          Subtype.val '' (L : Set V) \ plusChartSymm g '' cylinder δ ρ ∪
            plusChartSymm g '' turnBacks h w μ δ ∧
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens V) R A LT =
          ((A ^ 8 : Rˣ) : R) •
              SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens V) R A L +
            (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) •
              SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens V) R A Le)
    {N₀ : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hN₀ : Subtype.val '' (N₀ : Set (handleNbhd hg ε)) =
      sheet g 1 '' bandSet K ∪ Subtype.val '' (S : Set (handleNbhd hg ε))) :
    ∃ Le : FramedLink (𝓡 3) V,
      Subtype.val '' (Le : Set V) =
        sheetChart g '' (boxBend g κ 1 '' ((fun z : ℂ => (z, (1 : ℝ))) ''
          (bandSet K \ {z | |z.re - neckCentre g| ≤ δ} ∪
            (fun p : EuclideanSpace ℝ (Fin 3) => (⟨neckCentre g + p 0, p 1⟩ : ℂ)) ''
              turnBacks h w μ δ))) ∧
      ∀ N₁ : FramedLink (𝓡 3) (handleNbhd hg ε),
        Subtype.val '' (N₁ : Set (handleNbhd hg ε)) =
          Subtype.val '' (Le : Set V) ∪ Subtype.val '' (S : Set (handleNbhd hg ε)) →
        SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
            ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
            (neckTwist hg hε)
            (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
              R A N₀) =
          ((A ^ 8 : Rˣ) : R) • SkeinModule.mk
              ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A N₀ +
            (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) • SkeinModule.mk
              ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A N₁ := by
  have harm := isTwistArm_neck hg hε
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ10 : h + w ≤ 1 / (10 * (g : ℝ)) := hρ.trans hρ'
  -- the picture in sheet coordinates and its bend
  set bl : Fin n → ℝ × ℝ → ℂ × ℝ := fun i => levelBand (K i) fun _ => 1
  have hb : IsBandFamily 𝓘(ℝ, ℂ × ℝ) bl := isBandFamily_levelBand_of_isBandFamily hK 1
  have hbΩ : ∀ i p, bl i p ∈ sheetDomain g := fun i p => hΩ i p
  have hlev : ∀ i p, |(bl i p).2| ≤ 1 := fun i p => by
    show |(1 : ℝ)| ≤ 1
    rw [abs_one]
  have hbV : ∀ i p, ∀ ℓ : ℝ, |ℓ| ≤ 1 → sheetChart g ((bl i p).1, ℓ) ∈ V := fun i p ℓ hℓ =>
    sheetChart_mem_of_lt_norm hV (p := ((bl i p).1, ℓ)) (hΩ i p) hℓ (hoff i p)
  have hβV : ∀ i p, sheetChart g (boxBend g κ 1 (bl i p)) ∈ V := fun i p =>
    hbV i p _ (abs_boxBend_snd_le_one hg hκ hκ' 1 (hlev i p))
  set β : Fin n → ℝ × ℝ → V := fun i p => ⟨sheetChart g (boxBend g κ 1 (bl i p)), hβV i p⟩
  have hβ : IsBandFamily (𝓡 3) β :=
    IsBandFamily.of_subtype_val
      (isBandFamily_sheetChart (isBandFamily_boxBend hg hκ hb 1) fun i p => hbΩ i p)
  set L : FramedLink (𝓡 3) V := ⟨bandSet β, n, β, hβ, rfl⟩
  have hLβ : (L : Set V) = bandSet β := rfl
  have hLval : Subtype.val '' (L : Set V) = sheetChart g '' (boxBend g κ 1 '' bandSet bl) := by
    rw [hLβ, ← bandSet_comp Subtype.val β, ← bandSet_comp (boxBend g κ 1) bl,
      ← bandSet_comp (sheetChart g)]
  -- the two strips
  have hSt : ∀ q ∈ bandSet bl, |q.1.re - neckCentre g| ≤ δ →
      q.2 = 1 ∧ |(|q.1.im|) - h| ≤ w := by
    rintro _ ⟨i, σ, t, ht, rfl⟩ h1
    exact ⟨rfl, hbox _ ⟨i, σ, t, ht, rfl⟩ h1⟩
  have hSt' : ∀ z : ℂ, |z.re - neckCentre g| ≤ δ → |(|z.im|) - h| ≤ w →
      (z, 1) ∈ bandSet bl := by
    intro z hz1 hz2
    rcases le_total 0 z.im with hpos | hneg
    · rw [abs_of_nonneg hpos] at hz2
      have hs : (z.im - h) / w ∈ Icc (-1 : ℝ) 1 := by
        rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hw, div_le_one hw]
        exact hz2
      refine ⟨i₁, t₁ + c₁ * (z.re - neckCentre g), e₁ * ((z.im - h) / w), ?_, ?_⟩
      · rw [abs_mul, he₁, one_mul]
        exact abs_le.2 hs
      · show (K i₁ (t₁ + c₁ * (z.re - neckCentre g), e₁ * ((z.im - h) / w)), (1 : ℝ)) = (z, 1)
        rw [hwin₁ _ (abs_le.1 hz1) _ hs]
        refine Prod.ext (Complex.ext ?_ ?_) rfl
        · show neckCentre g + (z.re - neckCentre g) = z.re
          ring
        · show h + w * ((z.im - h) / w) = z.im
          field_simp
          ring
    · rw [abs_of_nonpos hneg] at hz2
      have hs : (z.im + h) / w ∈ Icc (-1 : ℝ) 1 := by
        rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hw, div_le_one hw]
        rwa [show z.im + h = -(-z.im - h) by ring, abs_neg]
      refine ⟨i₂, t₂ + c₂ * (z.re - neckCentre g), e₂ * ((z.im + h) / w), ?_, ?_⟩
      · rw [abs_mul, he₂, one_mul]
        exact abs_le.2 hs
      · show (K i₂ (t₂ + c₂ * (z.re - neckCentre g), e₂ * ((z.im + h) / w)), (1 : ℝ)) = (z, 1)
        rw [hwin₂ _ (abs_le.1 hz1) _ hs]
        refine Prod.ext (Complex.ext ?_ ?_) rfl
        · show neckCentre g + (z.re - neckCentre g) = z.re
          ring
        · show -h + w * ((z.im + h) / w) = z.im
          field_simp
          ring
  -- the windows of the bent bands
  have hwin₁' : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      (β i₁ (t₁ + c₁ * t, e₁ * s) : EuclideanSpace ℝ (Fin 3)) =
        plusChartSymm g (strip h w (t, s)) := by
    intro t ht s hs
    show sheetChart g (boxBend g κ 1 (K i₁ (t₁ + c₁ * t, e₁ * s), (1 : ℝ))) = _
    rw [hwin₁ t ht s hs]
    refine sheetChart_boxBend_eq_plusChartSymm_strip hg ((abs_le.2 ht).trans hδ) ?_
    rw [abs_le]
    constructor <;> nlinarith [hs.1, hs.2, hρ10]
  have hwin₂' : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      (β i₂ (t₂ + c₂ * t, e₂ * s) : EuclideanSpace ℝ (Fin 3)) =
        plusChartSymm g (strip (-h) w (t, s)) := by
    intro t ht s hs
    show sheetChart g (boxBend g κ 1 (K i₂ (t₂ + c₂ * t, e₂ * s), (1 : ℝ))) = _
    rw [hwin₂ t ht s hs]
    refine sheetChart_boxBend_eq_plusChartSymm_strip hg ((abs_le.2 ht).trans hδ) ?_
    rw [abs_le]
    constructor <;> nlinarith [hs.1, hs.2, hρ10]
  -- the twisted link is a link of `V`
  have hT := (neckTwist hg hε).contMDiff
  have hTi := (neckTwist hg hε).injective
  have hTo := preserves_neckTwist hg hε
  have hcyl : cylinder δ ρ ⊆ twistBall (1 / (4 * (g : ℝ))) 4 :=
    cylinder_subset_twistBall_neck hg hδ hρ0 hρ'
  have hTV : armTwist (neckCore g ε) (plusChart g) (plusChartSymm g) (1 / (6 * g)) ''
      (Subtype.val '' (L : Set V)) ⊆ (V : Set (EuclideanSpace ℝ (Fin 3))) := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxB : x ∈ neckBand g
    · rw [hLval] at hx
      obtain ⟨p, hp, rfl⟩ := mem_image_straightPair_of_mem_neckBand hg hρ hρ' hδ hδ' hSt hx hxB
      have hpc := straightPair_subset_cylinder hρ hp
      have hpZ := hcyl hpc
      rw [armTwist_plusChartSymm hg hε ⟨hpZ.1, hpZ.2.trans (by linarith)⟩]
      exact mapsTo_plusChartSymm_twistBall hg hV
        (hcyl ((axisTwist_mem_cylinder_iff _).2 hpc))
    · rw [harm.armTwist_of_notMem hxB]
      obtain ⟨q, -, rfl⟩ := hx
      exact q.2
  obtain ⟨LU, hLU⟩ := FramedLink.exists_union_of_le hVU L
    (∅ : FramedLink (𝓡 3) (handleNbhd hg ε)) (by simp)
  rw [FramedLink.coe_empty, image_empty, union_empty] at hLU
  obtain ⟨LT, hLT⟩ := (LU.map (neckTwist hg hε)).exists_opens_of_image_subset (V := V) (by
    rw [FramedLink.coe_map hT hTi hTo, image_val_image_neckTwist, hLU]
    exact hTV)
  rw [FramedLink.coe_map hT hTi hTo, image_val_image_neckTwist, hLU] at hLT
  -- the three set conditions
  have hin := image_inter_plusChartSymm_cylinder hg hκ hw hwh hρ hρ' hδ hSt hSt'
  rw [← hLval] at hin
  have hinT := image_armTwist_inter_plusChartSymm_cylinder hg hε hκ hw hwh hρ hρ' hδ hδ' hSt
    hSt'
  rw [← hLval, ← hLT] at hinT
  have hout := image_diff_plusChartSymm_cylinder (κ := κ) hg hε hρ hρ0 hρ' hδ hδ' hSt
  rw [← hLval, ← hLT] at hout
  obtain ⟨Le, hLe, hmk⟩ := hrel L LT β hβ hLβ hwin₁' hwin₂' hin hinT hout
  refine ⟨Le, ?_, fun N₁ hN₁ => ?_⟩
  · rw [hLe, hLval, image_diff_union_plusChartSymm_turnBacks hg hρ hρ' hδ hμ hμw hμh hSt,
      bandSet_levelBand_const]
    congr 2
    rw [image_union, image_image]
    congr 1
    ext q
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hq⟩
      exact ⟨z, ⟨hz, hq⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hq⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, hq⟩
  · -- the spectator
    obtain ⟨W, hW⟩ := SkeinModule.exists_linearMap_mk_union_of_le (R := R) (A := A)
      (Manifold.Orientation.euclidean 3) hVU S hS
    obtain ⟨Nk, hNk⟩ := exists_framedLink_opens_sheetChart (g := g) hb hbΩ (U := V)
      fun i p => hbV i p _ (hlev i p)
    have hNL : SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens V) R A Nk =
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens V) R A L :=
      SkeinModule.mk_eq_of_isotopic _ R A
        (bandIsotopic_boxBend_of_forall_mem hg hκ hκ' hb hbΩ hlev hbV hNk hLval).isotopic
    obtain ⟨KL, hKL⟩ := FramedLink.exists_union_of_le hVU L S hS
    have hfix : armTwist (neckCore g ε) (plusChart g) (plusChartSymm g) (1 / (6 * g)) ''
        (Subtype.val '' (S : Set (handleNbhd hg ε))) =
        Subtype.val '' (S : Set (handleNbhd hg ε)) := by
      have h1 : ∀ x ∈ Subtype.val '' (S : Set (handleNbhd hg ε)),
          armTwist (neckCore g ε) (plusChart g) (plusChartSymm g) (1 / (6 * g)) x = x :=
        fun x hx => harm.armTwist_of_notMem fun hxB => Set.disjoint_left.1 hSB hxB hx
      rw [image_congr h1, image_id']
    have hKT : Subtype.val '' ((KL.map (neckTwist hg hε) :
        FramedLink (𝓡 3) (handleNbhd hg ε)) : Set (handleNbhd hg ε)) =
        Subtype.val '' (LT : Set V) ∪ Subtype.val '' (S : Set (handleNbhd hg ε)) := by
      rw [FramedLink.coe_map hT hTi hTo, image_val_image_neckTwist, hKL, image_union, hfix,
        hLT]
    have h0 : SkeinModule.mk
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A N₀ =
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A KL := by
      rw [← hW L KL hKL, ← hNL]
      refine (hW Nk N₀ ?_).symm
      rw [hN₀, hNk, image_sheetChart_bandSet_levelBand]
    rw [h0, SkeinModule.map_mk hT hTi hTo, ← hW LT _ hKT, hmk, map_add, map_smul, map_smul,
      hW L KL hKL, hW Le N₁ hN₁]

/-- **The neck twist on a picture with two horizontal strips, in planar terms.**  Under the
hypotheses of `Surface.StandardModel.exists_map_neckTwist_mk_eq`, let `Ke` be a family of bands
of the region of the sheets, further than `3/2 ρ` from the centre of the hole `0`, which sweeps
out the picture `K` with its part over `|x - x₀| ≤ δ` replaced by the turn-backs.  Then the
neck twist sends the class of the lift of `K` with `S` added to `A⁸` times itself plus
`A⁶ - A²` times the class of the lift of `Ke` with `S` added. -/
theorem map_neckTwist_mk_eq_of_bandSet_eq (hg : 2 ≤ g) (hε : 0 < ε) {R : Type*} [CommRing R]
    (A : Rˣ) {h w δ ρ μ : ℝ} (hw : 0 < w) (hwh : w < h)
    (hρ : h + w ≤ ρ) (hρ' : ρ ≤ 1 / (10 * g)) (hδ : δ ≤ 1 / (5 * g)) (hδ' : 1 / (6 * g) ≤ δ)
    (hμ : 0 < μ) (hμw : μ ≤ 2 * w) (hμh : 9 * μ ≤ h)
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
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hwin₁ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      K i₁ (t₁ + c₁ * t, e₁ * s) = ⟨neckCentre g + t, h + w * s⟩)
    (hwin₂ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      K i₂ (t₂ + c₂ * t, e₂ * s) = ⟨neckCentre g + t, -h + w * s⟩)
    (hbox : ∀ z ∈ bandSet K, |z.re - neckCentre g| ≤ δ → |(|z.im|) - h| ≤ w)
    (hrel : ∀ (L LT : FramedLink (𝓡 3) V) (β : Fin n → ℝ × ℝ → V), IsBandFamily (𝓡 3) β →
      (L : Set V) = bandSet β →
      (∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
        (β i₁ (t₁ + c₁ * t, e₁ * s) : EuclideanSpace ℝ (Fin 3)) =
          plusChartSymm g (strip h w (t, s))) →
      (∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
        (β i₂ (t₂ + c₂ * t, e₂ * s) : EuclideanSpace ℝ (Fin 3)) =
          plusChartSymm g (strip (-h) w (t, s))) →
      Subtype.val '' (L : Set V) ∩ plusChartSymm g '' cylinder δ ρ =
        plusChartSymm g '' straightPair h w δ →
      Subtype.val '' (LT : Set V) ∩ plusChartSymm g '' cylinder δ ρ =
        plusChartSymm g '' twistedPair h w (1 / (6 * g)) δ →
      Subtype.val '' (L : Set V) \ plusChartSymm g '' cylinder δ ρ =
        Subtype.val '' (LT : Set V) \ plusChartSymm g '' cylinder δ ρ →
      ∃ Le : FramedLink (𝓡 3) V,
        Subtype.val '' (Le : Set V) =
          Subtype.val '' (L : Set V) \ plusChartSymm g '' cylinder δ ρ ∪
            plusChartSymm g '' turnBacks h w μ δ ∧
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens V) R A LT =
          ((A ^ 8 : Rˣ) : R) •
              SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens V) R A L +
            (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) •
              SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens V) R A Le)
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
  obtain ⟨Le, hLe, hmap⟩ := exists_map_neckTwist_mk_eq (κ := 1 / 2) hg hε A (by norm_num)
    le_rfl hw hwh hρ hρ' hδ hδ' hμ hμw hμh hVU hV hS hSB hK hΩ hoff he₁ he₂ hwin₁ hwin₂ hbox
    hrel hN₀
  rw [← hKeK] at hLe
  obtain ⟨N₁', hN₁'⟩ := FramedLink.exists_union_of_le hVU Le S hS
  rw [hmap N₁' hN₁']
  -- the lift of `Ke` as a framed link of `V`, and the unbend
  have hbe := isBandFamily_levelBand_of_isBandFamily hKe 1
  have hlev : ∀ i p, |((fun i => levelBand (Ke i) fun _ => (1 : ℝ)) i p).2| ≤ 1 := fun i p => by
    show |(1 : ℝ)| ≤ 1
    rw [abs_one]
  have hbeV : ∀ i p, ∀ ℓ : ℝ, |ℓ| ≤ 1 →
      sheetChart g (((fun i => levelBand (Ke i) fun _ => (1 : ℝ)) i p).1, ℓ) ∈ V :=
    fun i p ℓ hℓ => sheetChart_mem_of_lt_norm hV (p := (Ke i p, ℓ)) (hΩe i p) hℓ (hoffe i p)
  obtain ⟨Nke, hNke⟩ := exists_framedLink_opens_sheetChart (g := g) hbe (fun i p => hΩe i p)
    (U := V) fun i p => hbeV i p _ (hlev i p)
  have hiso : Nke.BandIsotopic Le :=
    bandIsotopic_boxBend_of_forall_mem hg (by norm_num) le_rfl hbe (fun i p => hΩe i p) hlev
      hbeV hNke (by rw [hLe, bandSet_levelBand_const])
  rw [SkeinModule.mk_union_eq_of_mk_eq (Manifold.Orientation.euclidean 3) hVU S hS
    (SkeinModule.mk_eq_of_isotopic _ R A hiso.isotopic).symm hN₁'
    (by rw [hN₁, hNke, image_sheetChart_bandSet_levelBand])]

end Surface.StandardModel
