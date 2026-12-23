/-
A spectator ring in the collar of the standard handlebody.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgePair
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.OpensRestrict

/-!
# A ring in the collar of the handlebody

The neighbourhood `Surface.StandardModel.handleSet g ε` of the standard handlebody of genus `g`
is the set where the defect is less than `ε` times the handle weight.  In sheet coordinates the
points where the defect is exactly `ε` times the weight form the graph of a level above the
upper sheet, and the round annulus between the radii `21/20 ρ` and `23/20 ρ` about the centre of
the hole `0`, carried at this level, is a ring which lies in the neighbourhood at every larger
`ε` and outside the neighbourhood at `ε`: a spectator for the links of the smaller
neighbourhood.

## Main definitions and statements

* `Surface.StandardModel.collarLevel`, `Surface.StandardModel.collarRing`: the level and the
  ring; `Surface.StandardModel.collarRing_subset_handleSet`,
  `Surface.StandardModel.disjoint_handleSet_collarRing`,
  `Surface.StandardModel.exists_framedLink_collarRing`.
* `Surface.StandardModel.bandIsotopic_union_sheetChart`: a band which moves in sheet coordinates
  beside a fixed framed link, without meeting it, gives an isotopy of bands.
* `Surface.StandardModel.isotopicB_union_holeAnnulus_of_collarRing`: beside a framed link whose
  shadow stays away from the hole `0`, the ring in the collar is isotopic to the lift to the
  upper sheet of the round annulus between the radii `6/5 ρ` and `7/5 ρ` about the hole.
* `Surface.StandardModel.isotopicB_union_collarRing_of_bulge`: an annulus with a straight side
  about the hole `0`, rescaled, carried at a level of `[0, 1]` and bent, is isotopic to the ring
  in the collar beside a framed link which it does not meet while it shrinks to the round ring
  and which has no shadow near the hole.
* `Surface.StandardModel.isotopicB_union_collarRing_of_band`,
  `Surface.StandardModel.isotopicB_union_collarRing_of_lowered`: the same for the two bands about
  the hole `0` of the bridge triple.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand

variable {g : ℕ}

/-- The level above the point `z` of the region of the sheets at which the defect is `ε` times
the handle weight. -/
def collarLevel (g : ℕ) (ε : ℝ) (z : ℂ) : ℝ :=
  Real.sqrt (1 + ε * handleWeight g (sheetChart g (z, 0)) / profile g z.re z.im)

/-- The ring in the collar: the round annulus between the radii `21/20 ρ` and `23/20 ρ` about
the centre of the hole `0`, carried at the collar level. -/
def collarRing (g : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun z : ℂ => sheetChart g (z, collarLevel g ε z)) '' holeAnnulus g 0 (21 / 20) (23 / 20)

/-- The quantity under the root of the collar level is at least `1`. -/
theorem one_le_collar_arg (hg : 2 ≤ g) {ε : ℝ} (hε : 0 ≤ ε) {z : ℂ} (hz : z ∈ sheetRegion g) :
    1 ≤ 1 + ε * handleWeight g (sheetChart g (z, 0)) / profile g z.re z.im :=
  le_add_of_nonneg_right
    (div_nonneg (mul_nonneg hε (handleWeight_pos hg _).le) (mem_sheetRegion.1 hz).le)

/-- The collar level is at least `1`. -/
theorem one_le_collarLevel (hg : 2 ≤ g) {ε : ℝ} (hε : 0 ≤ ε) {z : ℂ} (hz : z ∈ sheetRegion g) :
    1 ≤ collarLevel g ε z :=
  Real.one_le_sqrt.2 (one_le_collar_arg hg hε hz)

/-- The square of the collar level. -/
theorem collarLevel_sq (hg : 2 ≤ g) {ε : ℝ} (hε : 0 ≤ ε) {z : ℂ} (hz : z ∈ sheetRegion g) :
    collarLevel g ε z ^ 2 =
      1 + ε * handleWeight g (sheetChart g (z, 0)) / profile g z.re z.im :=
  Real.sq_sqrt (zero_le_one.trans (one_le_collar_arg hg hε hz))

/-- The handle weight at a point of the chart depends on the point of the plane only. -/
theorem handleWeight_sheetChart (g : ℕ) (z : ℂ) (ℓ ℓ' : ℝ) :
    handleWeight g (sheetChart g (z, ℓ)) = handleWeight g (sheetChart g (z, ℓ')) :=
  handleWeight_congr rfl rfl

/-- **The defect below the collar level.**  At a level between `0` and the collar level at `ε`
the defect is at most `ε` times the handle weight. -/
theorem defect_sheetChart_le_of_le_collarLevel (hg : 2 ≤ g) {ε : ℝ} (hε : 0 ≤ ε) {z : ℂ}
    (hz : z ∈ sheetRegion g) {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ collarLevel g ε z) :
    defect g (sheetChart g (z, ℓ)) ≤ ε * handleWeight g (sheetChart g (z, ℓ)) := by
  have hP : 0 < profile g z.re z.im := mem_sheetRegion.1 hz
  rw [defect_sheetChart (p := (z, ℓ)) hz, handleWeight_sheetChart g z ℓ 0]
  have h2 : ℓ ^ 2 ≤ collarLevel g ε z ^ 2 := pow_le_pow_left₀ h0 h1 2
  rw [collarLevel_sq hg hε hz] at h2
  have h3 : ε * handleWeight g (sheetChart g (z, 0)) / profile g z.re z.im *
      profile g z.re z.im = ε * handleWeight g (sheetChart g (z, 0)) :=
    div_mul_cancel₀ _ hP.ne'
  show (ℓ ^ 2 - 1) * profile g z.re z.im ≤ _
  nlinarith

/-- At the collar level at `ε` the defect is `ε` times the handle weight. -/
theorem defect_sheetChart_collarLevel (hg : 2 ≤ g) {ε : ℝ} (hε : 0 ≤ ε) {z : ℂ}
    (hz : z ∈ sheetRegion g) :
    defect g (sheetChart g (z, collarLevel g ε z)) =
      ε * handleWeight g (sheetChart g (z, collarLevel g ε z)) := by
  have hP : 0 < profile g z.re z.im := mem_sheetRegion.1 hz
  rw [defect_sheetChart (p := (z, collarLevel g ε z)) hz, handleWeight_sheetChart g z _ 0]
  show (collarLevel g ε z ^ 2 - 1) * profile g z.re z.im = _
  rw [collarLevel_sq hg hε hz, add_sub_cancel_left, div_mul_cancel₀ _ hP.ne']

/-- The collar level is smooth on the region of the sheets. -/
theorem contDiffOn_collarLevel (hg : 2 ≤ g) {ε : ℝ} (hε : 0 ≤ ε) :
    ContDiffOn ℝ ∞ (collarLevel g ε) (sheetRegion g : Set ℂ) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : ℂ => sheetChart g (z, 0)) (sheetRegion g : Set ℂ) :=
    (contDiffOn_sheetChart g).comp (contDiff_id.prodMk contDiff_const).contDiffOn fun z hz => hz
  have h2 : ContDiffOn ℝ ∞ (fun z : ℂ => handleWeight g (sheetChart g (z, 0)))
      (sheetRegion g : Set ℂ) :=
    (contDiff_handleWeight hg).comp_contDiffOn h1
  have h3 : ContDiffOn ℝ ∞ (fun z : ℂ => profile g z.re z.im) (sheetRegion g : Set ℂ) :=
    (contDiff_profile_complex g).contDiffOn
  refine ContDiffOn.sqrt (contDiffOn_const.add ((contDiffOn_const.mul h2).div h3
    fun z hz => (mem_sheetRegion.1 hz).ne')) fun z hz => ?_
  exact ne_of_gt (lt_of_lt_of_le one_pos (one_le_collar_arg hg hε hz))

/-- The points at the distance more than `ρ` and at most `2ρ` from the centre of the hole `0`
lie in the region of the sheets. -/
theorem mem_sheetRegion_of_norm_sub_holeCentre_zero (hg : 2 ≤ g) {z : ℂ}
    (h1 : holeRadius g < ‖z - (holeCentre g 0 : ℂ)‖)
    (h2 : ‖z - (holeCentre g 0 : ℂ)‖ ≤ 2 * holeRadius g) : z ∈ sheetRegion g :=
  mem_sheetRegion.2 (profile_pos_of_norm_sub_holeCentre (⟨0, by omega⟩ : Fin g) h1 h2)

/-- The annulus of the ring in the collar lies in the region of the sheets. -/
theorem holeAnnulus_collar_subset (hg : 2 ≤ g) :
    holeAnnulus g 0 (21 / 20) (23 / 20) ⊆ (sheetRegion g : Set ℂ) := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  rintro z ⟨h1, h2⟩
  exact mem_sheetRegion_of_norm_sub_holeCentre_zero hg (by linarith) (by linarith)

/-- The ring in the collar at `ε'` lies in the neighbourhood at every larger `ε`. -/
theorem collarRing_subset_handleSet (hg : 2 ≤ g) {ε ε' : ℝ} (hε' : 0 ≤ ε') (h : ε' < ε) :
    collarRing g ε' ⊆ handleSet g ε := by
  rintro _ ⟨z, hz, rfl⟩
  have hz' := holeAnnulus_collar_subset hg hz
  show defect g _ < ε * handleWeight g _
  rw [defect_sheetChart_collarLevel hg hε' hz']
  exact mul_lt_mul_of_pos_right h (handleWeight_pos hg _)

/-- The ring in the collar at `ε'` does not meet the neighbourhood at `ε'`. -/
theorem disjoint_handleSet_collarRing (hg : 2 ≤ g) {ε' : ℝ} (hε' : 0 ≤ ε') :
    Disjoint (handleSet g ε') (collarRing g ε') := by
  rw [Set.disjoint_left]
  rintro _ hq ⟨z, hz, rfl⟩
  have hz' := holeAnnulus_collar_subset hg hz
  have h1 : defect g (sheetChart g (z, collarLevel g ε' z)) <
      ε' * handleWeight g (sheetChart g (z, collarLevel g ε' z)) := hq
  rw [defect_sheetChart_collarLevel hg hε' hz'] at h1
  exact lt_irrefl _ h1


/-! ### A moving band beside a fixed link -/

/-- **A band beside a fixed link.**  Let `F` be a framed link of the open subset `U` of `ℝ³`
and `b₀` a band of the region of sheet coordinates, carried by the chart into `U`, which does
not meet `F`.  Then `F` together with the band is a framed link of `U`. -/
theorem exists_framedLink_union_sheetChart
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} (F : FramedLink (𝓡 3) U)
    {b₀ : ℝ × ℝ → ℂ × ℝ} (hb₀ : IsBandFamily 𝓘(ℝ, ℂ × ℝ) fun _ : Fin 1 => b₀)
    (hΩ : ∀ p, b₀ p ∈ sheetDomain g) (hU : ∀ p, sheetChart g (b₀ p) ∈ U)
    (hd : ∀ s t, |t| ≤ 1 → sheetChart g (b₀ (s, t)) ∉ Subtype.val '' (F : Set U)) :
    ∃ M : FramedLink (𝓡 3) U, Subtype.val '' (M : Set U) =
      Subtype.val '' (F : Set U) ∪ sheetChart g '' bandSet fun _ : Fin 1 => b₀ := by
  obtain ⟨n, b, hb, hbU, hF⟩ := F.exists_bands_subtype_val
  have hd' : Disjoint (bandSet b) (bandSet fun (_ : Fin 1) p => sheetChart g (b₀ p)) := by
    rw [Set.disjoint_left, ← hF]
    rintro x hx ⟨_, s, t, ht, rfl⟩
    exact hd s t ht hx
  obtain ⟨M, hM⟩ := FramedLink.exists_of_forall_mem_opens (U := U)
    (hb.append (isBandFamily_sheetChart hb₀ fun _ => hΩ) hd') fun i p => by
      induction i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact hbU i p
      | right j => rw [Fin.append_right]; exact hU p
  exact ⟨M, by rw [hM, bandSet_append, hF, ← bandSet_comp]⟩

/-- **A moving band beside a fixed link.**  Let `F` be a framed link of the open subset `U` of
`ℝ³` and `B u` a smooth one-parameter family of bands of the region of sheet coordinates, carried
by the chart into `U`, which for the times `u` of `[0, 1]` do not meet `F`.  The framed links of
`U` which are `F` together with the band at the time `0` and `F` together with the band at the
time `1` are joined by an isotopy of bands. -/
theorem bandIsotopic_union_sheetChart {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {F M₀ M₁ : FramedLink (𝓡 3) U} {B : ℝ → ℝ × ℝ → ℂ × ℝ}
    (hB : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => B p.1 p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily 𝓘(ℝ, ℂ × ℝ) fun _ : Fin 1 => B u)
    (hΩ : ∀ u p, B u p ∈ sheetDomain g) (hU : ∀ u p, sheetChart g (B u p) ∈ U)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t| ≤ 1 →
      sheetChart g (B u (s, t)) ∉ Subtype.val '' (F : Set U))
    (h0 : Subtype.val '' (M₀ : Set U) =
      Subtype.val '' (F : Set U) ∪ sheetChart g '' bandSet fun _ : Fin 1 => B 0)
    (h1 : Subtype.val '' (M₁ : Set U) =
      Subtype.val '' (F : Set U) ∪ sheetChart g '' bandSet fun _ : Fin 1 => B 1) :
    M₀.BandIsotopic M₁ := by
  obtain ⟨n, b, hb, hbU, hF⟩ := F.exists_bands_subtype_val
  refine FramedLink.bandIsotopic_of_forall_mem_opens
    (F := fun u => Fin.append b fun (_ : Fin 1) p => sheetChart g (B u p)) (fun i => ?_)
    (fun u hu => ?_) (fun u i p => ?_) ?_ ?_
  · induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact (hb.1 i).comp (contMDiff_iff_contDiff.2 contDiff_snd)
    | right j =>
      simp only [Fin.append_right]
      exact ((contDiffOn_sheetChart g).comp_contDiff hB fun p => hΩ p.1 p.2).contMDiff
  · refine hb.append (isBandFamily_sheetChart (hband u hu) fun _ => hΩ u) ?_
    rw [Set.disjoint_left, ← hF]
    rintro x hx ⟨_, s, t, ht, rfl⟩
    exact hd u hu s t ht hx
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hbU i p
    | right j => rw [Fin.append_right]; exact hU u p
  · rw [h0, bandSet_append, hF, ← bandSet_comp]
  · rw [h1, bandSet_append, hF, ← bandSet_comp]

/-! ### Ring bands at levels -/

/-- A band of the plane carried at a smooth level of period `1` is a band of the space of sheet
coordinates. -/
theorem isBandFamily_levelBand_single {b : ℝ × ℝ → ℂ}
    (hb : IsBandFamily 𝓘(ℝ, ℂ) fun _ : Fin 1 => b) {ℓ : ℝ × ℝ → ℝ} (hℓ : ContDiff ℝ ∞ ℓ)
    (hℓper : ∀ s t, ℓ (s + 1, t) = ℓ (s, t)) :
    IsBandFamily 𝓘(ℝ, ℂ × ℝ) fun _ : Fin 1 => levelBand b ℓ := by
  refine isBandFamily_levelBand (b := fun _ : Fin 1 => b) (ℓ := fun _ => ℓ)
    (fun _ => contMDiff_iff_contDiff.1 (hb.1 0)) (fun _ => hℓ) (fun _ => hb.2.1 0)
    (fun _ => hℓper) (fun _ s t ht => ?_) (fun i j s t s' t' ht ht' h _ => ?_)
  · have h := hb.2.2.1 0 s t ht
    rwa [mfderiv_eq_fderiv] at h
  · exact ⟨Subsingleton.elim i j, (hb.2.2.2.1 0 0 s t s' t' ht ht' h).2⟩

/-- The chart carries the set swept out by a band of the plane at a level which is a function
of the point of the plane to the graph of the level over the set swept out in the plane. -/
theorem image_sheetChart_bandSet_levelBand_comp (g : ℕ) (b : ℝ × ℝ → ℂ) (L : ℂ → ℝ) :
    sheetChart g '' bandSet (fun _ : Fin 1 => levelBand b fun p => L (b p)) =
      (fun z : ℂ => sheetChart g (z, L z)) '' bandSet fun _ : Fin 1 => b := by
  ext q
  constructor
  · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨b (s, t), ⟨i, s, t, ht, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨levelBand b (fun p => L (b p)) (s, t), ⟨i, s, t, ht, rfl⟩, rfl⟩

/-- The ring band between two circles about a point sweeps out the round annulus. -/
theorem bandSet_ringBand_const (c : ℂ) {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (h : r₁ < r₂) :
    bandSet (fun _ : Fin 1 => ringBand c (fun _ => r₁) fun _ => r₂) =
      {w | r₁ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r₂} := by
  rw [bandSet_ringBand (c := fun _ : Fin 1 => c) (R₁ := fun _ _ => r₁) (R₂ := fun _ _ => r₂)
    fun _ _ => h, iUnion_const, starAnnulus_const c h0]

/-- The distance from the centre to a point of a ring band is the absolute value of its
radius. -/
theorem norm_ringBand_sub (c : ℂ) (r₁ r₂ : ℝ → ℝ) (p : ℝ × ℝ) :
    ‖ringBand c r₁ r₂ p - c‖ = |ringRadius r₁ r₂ p| :=
  norm_polarBand_sub c _ p

/-- A ring band whose radii depend smoothly on a parameter is smooth in the parameter and the
point. -/
theorem contDiff_ringBand_family (c : ℂ) {R₁ R₂ : ℝ × ℝ → ℝ} (h₁ : ContDiff ℝ ∞ R₁)
    (h₂ : ContDiff ℝ ∞ R₂) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      ringBand c (fun s => R₁ (q.1, s)) (fun s => R₂ (q.1, s)) q.2 := by
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => R₁ (q.1, q.2.1) := h₁.comp hs
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => R₂ (q.1, q.2.1) := h₂.comp hs
  have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ringClamp q.2.2 :=
    contDiff_ringClamp.comp (contDiff_snd.comp contDiff_snd)
  have h4 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      (R₁ (q.1, q.2.1) + R₂ (q.1, q.2.1)) / 2 +
        ringClamp q.2.2 * ((R₂ (q.1, q.2.1) - R₁ (q.1, q.2.1)) / 2) :=
    ((h1.add h2).div_const 2).add (h3.mul ((h2.sub h1).div_const 2))
  exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp h4).mul
    (contDiff_curve.comp (contDiff_fst.comp contDiff_snd)))

/-- The ring bands between circles about the centre of the hole `0` whose radii stay, with
room, between `ρ` and `2ρ` lie in the region of the sheets. -/
theorem ringBand_const_mem_sheetRegion (hg : 2 ≤ g) {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂)
    (h1 : holeRadius g < r₁ - 3 / 10 * (r₂ - r₁))
    (h2 : r₂ + 3 / 10 * (r₂ - r₁) ≤ 2 * holeRadius g) (p : ℝ × ℝ) :
    ringBand (holeCentre g 0 : ℂ) (fun _ => r₁) (fun _ => r₂) p ∈ sheetRegion g := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  obtain ⟨h3, h4⟩ := ringRadius_mem (r₁ := fun _ => r₁) (r₂ := fun _ => r₂) (s := p.1) h12 p.2
  have h5 : ‖ringBand (holeCentre g 0 : ℂ) (fun _ => r₁) (fun _ => r₂) p -
      (holeCentre g 0 : ℂ)‖ = ringRadius (fun _ => r₁) (fun _ => r₂) p := by
    rw [norm_ringBand_sub, abs_of_pos (by linarith)]
  exact mem_sheetRegion_of_norm_sub_holeCentre_zero hg (by rw [h5]; linarith)
    (by rw [h5]; linarith)

/-- The ring in the collar is a framed link of every open set containing it. -/
theorem exists_framedLink_collarRing (hg : 2 ≤ g) {ε' : ℝ} (hε' : 0 ≤ ε')
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : collarRing g ε' ⊆ (U : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ S : FramedLink (𝓡 3) U, Subtype.val '' (S : Set U) = collarRing g ε' := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  set b : ℝ × ℝ → ℂ := ringBand (holeCentre g 0 : ℂ) (fun _ => 21 / 20 * holeRadius g)
    fun _ => 23 / 20 * holeRadius g with hb
  have hbΩ : ∀ p, b p ∈ sheetRegion g :=
    ringBand_const_mem_sheetRegion hg (by linarith) (by linarith) (by linarith)
  have hband : IsBandFamily 𝓘(ℝ, ℂ) fun _ : Fin 1 => b :=
    isBandFamily_ringBand _ contDiff_const contDiff_const (fun _ => rfl) (fun _ => rfl)
      (fun _ => by positivity) fun _ => by linarith
  have hbsm : ContDiff ℝ ∞ b := contDiff_ringBand _ contDiff_const contDiff_const
  have hlev : IsBandFamily 𝓘(ℝ, ℂ × ℝ) fun _ : Fin 1 =>
      levelBand b fun p => collarLevel g ε' (b p) :=
    isBandFamily_levelBand_single hband
      ((contDiffOn_collarLevel hg hε').comp_contDiff hbsm hbΩ)
      fun s t => congrArg (collarLevel g ε') (hband.2.1 0 s t)
  have hset : sheetChart g '' bandSet (fun _ : Fin 1 =>
      levelBand b fun p => collarLevel g ε' (b p)) = collarRing g ε' := by
    rw [image_sheetChart_bandSet_levelBand_comp, hb,
      bandSet_ringBand_const _ (by positivity) (by linarith)]
    rfl
  obtain ⟨b', hb', hbb'⟩ := (isBandFamily_sheetChart hlev fun _ p => hbΩ p).exists_opens
    (U := U) fun i s t ht => hU (by
      rw [← hset]
      exact ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩)
  exact ⟨⟨bandSet b', 1, b', hb', rfl⟩, by
    rw [← hset, ← bandSet_comp]
    exact image_val_bandSet hbb'⟩

/-! ### The ring comes down to the annulus about the hole -/

/-- The shadow in the plane of a point of the chart is its point of the plane. -/
theorem planeProj_sheetChart (g : ℕ) (p : ℂ × ℝ) : planeProj (sheetChart g p) = p.1 :=
  planeProj_sheet g p.2 p.1

/-- **The ring in the collar comes down to the annulus about the hole.**  Let `F` be a framed
link of an open set `U` containing the neighbourhood `handleSet g ε` whose shadow in the plane
stays at least `3/2 ρ` away from the centre of the hole `0`.  The framed link which is `F`
together with the ring in the collar at `ε' < ε` is isotopic to `F` together with the lift to
the upper sheet of the round annulus `v₁` about the hole `0`. -/
theorem isotopicB_union_holeAnnulus_of_collarRing (hg : 2 ≤ g) {ε ε' : ℝ} (hε' : 0 < ε')
    (hεε : ε' < ε) {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : handleSet g ε ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {F M₀ M₁ : FramedLink (𝓡 3) U}
    (hF : ∀ q ∈ Subtype.val '' (F : Set U),
      3 / 2 * holeRadius g ≤ ‖planeProj q - (holeCentre g 0 : ℂ)‖)
    (h0 : Subtype.val '' (M₀ : Set U) = Subtype.val '' (F : Set U) ∪ collarRing g ε')
    (h1 : Subtype.val '' (M₁ : Set U) = Subtype.val '' (F : Set U) ∪
      sheet g 1 '' holeAnnulus g 0 (6 / 5) (7 / 5)) :
    M₀.IsotopicB M₁ := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  have hχ0 : ∀ u, 0 ≤ Real.smoothTransition u := Real.smoothTransition.nonneg
  have hχ1 : ∀ u, Real.smoothTransition u ≤ 1 := Real.smoothTransition.le_one
  -- the radii and the bands
  set r₁ : ℝ → ℝ := fun u => (1 - Real.smoothTransition u) * (21 / 20 * holeRadius g) +
    Real.smoothTransition u * (6 / 5 * holeRadius g) with hr₁
  set r₂ : ℝ → ℝ := fun u => (1 - Real.smoothTransition u) * (23 / 20 * holeRadius g) +
    Real.smoothTransition u * (7 / 5 * holeRadius g) with hr₂
  set b : ℝ → ℝ × ℝ → ℂ := fun u =>
    ringBand (holeCentre g 0 : ℂ) (fun _ => r₁ u) fun _ => r₂ u with hb
  set B : ℝ → ℝ × ℝ → ℂ × ℝ := fun u => levelBand (b u) fun p =>
    (1 - Real.smoothTransition u) * collarLevel g ε' (b u p) + Real.smoothTransition u with hB
  have hr12 : ∀ u, r₁ u < r₂ u := fun u => by
    simp only [hr₁, hr₂]
    nlinarith [hχ0 u, hχ1 u]
  have hr0 : ∀ u, 0 < r₁ u := fun u => by
    simp only [hr₁]
    nlinarith [hχ0 u, hχ1 u]
  have hr2 : ∀ u, r₂ u ≤ 7 / 5 * holeRadius g := fun u => by
    simp only [hr₂]
    nlinarith [hχ0 u, hχ1 u]
  have hbΩ : ∀ u p, b u p ∈ sheetRegion g := fun u p =>
    ringBand_const_mem_sheetRegion hg (hr12 u).le
      (by simp only [hr₁, hr₂]; nlinarith [hχ0 u, hχ1 u])
      (by simp only [hr₁, hr₂]; nlinarith [hχ0 u, hχ1 u]) p
  have hrsm : ∀ a c : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (1 - Real.smoothTransition q.1) * a + Real.smoothTransition q.1 * c := fun a c =>
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      contDiff_const).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)
  have hbsm : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => b q.1 q.2 :=
    contDiff_ringBand_family (holeCentre g 0 : ℂ) (R₁ := fun q => r₁ q.1) (R₂ := fun q => r₂ q.1)
      (hrsm _ _) (hrsm _ _)
  have hbsm' : ∀ u, ContDiff ℝ ∞ (b u) := fun u =>
    contDiff_ringBand _ contDiff_const contDiff_const
  have hbband : ∀ u, IsBandFamily 𝓘(ℝ, ℂ) fun _ : Fin 1 => b u := fun u =>
    isBandFamily_ringBand _ contDiff_const contDiff_const (fun _ => rfl) (fun _ => rfl)
      (fun _ => hr0 u) fun _ => hr12 u
  have hlev1 : ∀ u p, 1 ≤ collarLevel g ε' (b u p) := fun u p =>
    one_le_collarLevel hg hε'.le (hbΩ u p)
  refine (bandIsotopic_union_sheetChart (g := g) (F := F) (B := B) ?_ (fun u _ => ?_)
    (fun u p => hbΩ u p) (fun u p => hU ?_) (fun u _ s t ht hq => ?_) ?_ ?_).isotopic
  · have hχ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Real.smoothTransition q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact hbsm.prodMk (((contDiff_const.sub hχ).mul
      ((contDiffOn_collarLevel hg hε'.le).comp_contDiff hbsm fun q => hbΩ q.1 q.2)).add hχ)
  · exact isBandFamily_levelBand_single (hbband u)
      ((contDiff_const.mul ((contDiffOn_collarLevel hg hε'.le).comp_contDiff (hbsm' u)
        (hbΩ u))).add contDiff_const)
      fun s t => by
        have h2 : b u (s + 1, t) = b u (s, t) := (hbband u).2.1 0 s t
        rw [h2]
  · have h2 := hlev1 u p
    have h3 := defect_sheetChart_le_of_le_collarLevel hg hε'.le (hbΩ u p)
      (ℓ := (1 - Real.smoothTransition u) * collarLevel g ε' (b u p) + Real.smoothTransition u)
      (by nlinarith [hχ0 u, hχ1 u]) (by nlinarith [hχ0 u, hχ1 u])
    exact lt_of_le_of_lt h3 (mul_lt_mul_of_pos_right hεε (handleWeight_pos hg _))
  · have h2 := hF _ hq
    rw [planeProj_sheetChart] at h2
    have h3 : ‖b u (s, t) - (holeCentre g 0 : ℂ)‖ ≤ r₂ u := by
      obtain ⟨h4, h5⟩ := ringRadius_mem_Icc (r₁ := fun _ => r₁ u) (r₂ := fun _ => r₂ u) (s := s)
        (hr12 u).le ht
      rw [hb, norm_ringBand_sub, abs_of_pos (by linarith [hr0 u])]
      exact h5
    have h4 := hr2 u
    have h5 : ‖(B u (s, t)).1 - (holeCentre g 0 : ℂ)‖ = ‖b u (s, t) - (holeCentre g 0 : ℂ)‖ :=
      rfl
    linarith
  · have hB0 : B 0 = levelBand (ringBand (holeCentre g 0 : ℂ) (fun _ => 21 / 20 * holeRadius g)
        fun _ => 23 / 20 * holeRadius g) fun p => collarLevel g ε'
          (ringBand (holeCentre g 0 : ℂ) (fun _ => 21 / 20 * holeRadius g)
            (fun _ => 23 / 20 * holeRadius g) p) := by
      simp only [hB, hb, hr₁, hr₂, Real.smoothTransition.zero, sub_zero, one_mul, zero_mul,
        add_zero]
    rw [h0, hB0, image_sheetChart_bandSet_levelBand_comp,
      bandSet_ringBand_const _ (by positivity) (by linarith)]
    rfl
  · have hB1 : B 1 = levelBand (ringBand (holeCentre g 0 : ℂ) (fun _ => 6 / 5 * holeRadius g)
        fun _ => 7 / 5 * holeRadius g) fun _ => 1 := by
      simp only [hB, hb, hr₁, hr₂, Real.smoothTransition.one, sub_self, one_mul, zero_mul,
        zero_add]
    rw [h1, hB1, image_sheetChart_bandSet_levelBand g
      (fun _ : Fin 1 => ringBand (holeCentre g 0 : ℂ) (fun _ => 6 / 5 * holeRadius g)
        fun _ => 7 / 5 * holeRadius g) 1,
      bandSet_ringBand_const _ (by positivity) (by linarith)]
    rfl

/-! ### A band with a straight side goes to the collar -/

/-- Where the column factor is `1` the columns are not rescaled. -/
theorem colScale_of_eq_one {δ : ℝ → ℝ} {p : ℂ × ℝ} (h : δ p.1.re = 1) (u : ℝ) :
    colScale δ u p = p := by
  refine Prod.ext (Complex.ext rfl ?_) rfl
  show p.1.im * colRate δ u p.1.re = p.1.im
  rw [colRate_of_eq_one h, mul_one]

/-- The points at most `2ρ` from the centre of the hole `0` are at least `ρ` from the column
half-way between the holes `0` and `1`. -/
theorem le_abs_re_sub_neckCentre_of_norm_le (hg : 0 < g) {z : ℂ}
    (h : ‖z - (holeCentre g 0 : ℂ)‖ ≤ 2 * holeRadius g) :
    holeRadius g ≤ |z.re - neckCentre g| := by
  have h1 : |z.re - holeCentre g 0| ≤ ‖z - (holeCentre g 0 : ℂ)‖ := by
    simpa using Complex.abs_re_le_norm (z - (holeCentre g 0 : ℂ))
  have h2 := holeCentre_zero hg
  obtain ⟨h3, h4⟩ := abs_le.1 (h1.trans h)
  exact le_abs.2 (Or.inr (by linarith))

/-- Over the points at most `2ρ` from the centre of the hole `0` the rescaling of the columns by
a column factor and the bend of the central box are the identity. -/
theorem boxBend_colScale_of_norm_le (hg : 2 ≤ g) {δ : ℝ → ℝ} (hδ : IsColFactor g δ) {z : ℂ}
    (h : ‖z - (holeCentre g 0 : ℂ)‖ ≤ 2 * holeRadius g) (κ u v ℓ : ℝ) :
    boxBend g κ u (colScale δ v (z, ℓ)) = (z, ℓ) := by
  have h1 := le_abs_re_sub_neckCentre_of_norm_le (by omega : 0 < g) h
  rw [colScale_of_eq_one (hδ.eq_one _ h1)]
  refine boxBend_of_bendWeight_eq_zero ?_
  by_contra hcon
  obtain ⟨h2, -⟩ := abs_lt_of_bendWeight_ne_zero hg hcon
  have h3 : 1 / (4 * (g : ℝ)) ≤ holeRadius g := by
    have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
    unfold holeRadius
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h4 : |z.re - neckCentre g| < 1 / (4 * (g : ℝ)) := h2
  linarith

/-- **A band with a straight side goes to the collar.**  Let `F` be a framed link of an open
set `U` containing the neighbourhood `handleSet g ε`, and consider the annulus about the centre
of the hole `0` between the curves with straight sides `bulge 1 r₁ d₁` and `bulge 1 r₂ d₂`, with
the columns of the plane rescaled by the column factor of the bridge, carried at the level `ℓ`
of `[0, 1]` and bent in the central box.  If `F` does not meet the band of the same kind between
the circle of radius `21/20 ρ` and the outer curve, and the shadow of `F` in the plane stays at
least `6/5 ρ` away from the centre of the hole, then `F` together with the annulus is isotopic
to `F` together with the ring in the collar at `ε' < ε`. -/
theorem isotopicB_union_collarRing_of_bulge (hg : 2 ≤ g) {ε ε' : ℝ} (hε' : 0 < ε')
    (hεε : ε' < ε) {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : handleSet g ε ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {F M₀ M₁ : FramedLink (𝓡 3) U} {r₁ r₂ d₁ d₂ ℓ : ℝ}
    (hr₁ : 6 / 5 * holeRadius g ≤ r₁) (hr : r₁ < r₂) (hr₂ : r₂ ≤ 9 / 5 * holeRadius g)
    (hd₁ : 5 / 2 * holeRadius g ≤ d₁) (hd : d₁ < d₂)
    (hd₂ : d₂ + 3 / 10 * (d₂ - d₁) < 31 / 10 * holeRadius g) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hF₁ : Disjoint (Subtype.val '' (F : Set U))
      ((fun z : ℂ => sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1 (z, ℓ)))) ''
        starAnnulus (holeCentre g 0 : ℂ) (fun _ => 21 / 20 * holeRadius g) (bulge 1 r₂ d₂)))
    (hF₂ : ∀ q ∈ Subtype.val '' (F : Set U),
      6 / 5 * holeRadius g ≤ ‖planeProj q - (holeCentre g 0 : ℂ)‖)
    (h0 : Subtype.val '' (M₀ : Set U) = Subtype.val '' (F : Set U) ∪
      (fun z : ℂ => sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1 (z, ℓ)))) ''
        starAnnulus (holeCentre g 0 : ℂ) (bulge 1 r₁ d₁) (bulge 1 r₂ d₂))
    (h1 : Subtype.val '' (M₁ : Set U) = Subtype.val '' (F : Set U) ∪ collarRing g ε') :
    M₀.IsotopicB M₁ := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have hδ := isColFactor_bridgeFactor hg0
  have hκ : (0 : ℝ) < 1 / 2 := by norm_num
  have hχ0 : ∀ u, 0 ≤ Real.smoothTransition u := Real.smoothTransition.nonneg
  have hχ1 : ∀ u, Real.smoothTransition u ≤ 1 := Real.smoothTransition.le_one
  have hU' : {q | defect g q ≤ 0} ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))) :=
    (defect_nonpos_subset_handleSet hg (hε'.trans hεε)).trans hU
  have hc : (holeCentre g 0 : ℂ) = (sideCentre g 1 : ℂ) := by rw [sideCentre_one hg0]
  -- the curves
  have hA1 : ∀ s, r₁ ≤ bulge 1 r₁ d₁ s := fun s =>
    le_bulge abs_one (by linarith) (by linarith) s
  have hA2 : ∀ s, bulge 1 r₁ d₁ s < bulge 1 r₂ d₂ s := fun s => bulge_lt_bulge hr hd s
  have hA3 : ∀ s, r₁ - 3 / 10 * (r₂ - r₁) ≤
      bulge 1 r₁ d₁ s - 3 / 10 * (bulge 1 r₂ d₂ s - bulge 1 r₁ d₁ s) := fun s => by
    rw [bulge_sub_mul_sub]
    exact le_bulge abs_one (by linarith) (by linarith) s
  have hA4 : ∀ s, bulge 1 r₂ d₂ s + 3 / 10 * (bulge 1 r₂ d₂ s - bulge 1 r₁ d₁ s) <
      bulge 1 (2 * holeRadius g) (31 / 10 * holeRadius g) s := fun s => by
    rw [bulge_add_mul_sub]
    exact bulge_lt_bulge (by linarith) hd₂ s
  have hA5 : ∀ s, 2 * holeRadius g ≤ bulge 1 (2 * holeRadius g) (31 / 10 * holeRadius g) s :=
    fun s => le_bulge abs_one (by positivity) (by linarith) s
  have hA6 : ∀ s, r₂ ≤ bulge 1 r₂ d₂ s := fun s =>
    le_bulge abs_one (by linarith) (by linarith) s
  -- the radii of the moving band
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ → ℝ → ℝ, ∀ u s, R₁ u s =
      (1 - Real.smoothTransition u) * bulge 1 r₁ d₁ s +
        Real.smoothTransition u * (21 / 20 * holeRadius g) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : ℝ → ℝ → ℝ, ∀ u s, R₂ u s =
      (1 - Real.smoothTransition u) * bulge 1 r₂ d₂ s +
        Real.smoothTransition u * (23 / 20 * holeRadius g) := ⟨_, fun _ _ => rfl⟩
  have hconv : ∀ (u x y m : ℝ), m ≤ x → m ≤ y →
      m ≤ (1 - Real.smoothTransition u) * x + Real.smoothTransition u * y := fun u x y m hx hy => by
    nlinarith [mul_nonneg (sub_nonneg.2 (hχ1 u)) (sub_nonneg.2 hx),
      mul_nonneg (hχ0 u) (sub_nonneg.2 hy)]
  have hconv' : ∀ (u x y m : ℝ), x ≤ m → y ≤ m →
      (1 - Real.smoothTransition u) * x + Real.smoothTransition u * y ≤ m := fun u x y m hx hy => by
    nlinarith [mul_nonneg (sub_nonneg.2 (hχ1 u)) (sub_nonneg.2 hx),
      mul_nonneg (hχ0 u) (sub_nonneg.2 hy)]
  have hconvlt : ∀ (u x y m : ℝ), x < m → y < m →
      (1 - Real.smoothTransition u) * x + Real.smoothTransition u * y < m := fun u x y m hx hy => by
    rcases eq_or_lt_of_le (hχ0 u) with h | h
    · rw [← h]
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 (hχ1 u)) (sub_nonneg.2 hx.le),
        mul_pos h (sub_pos.2 hy)]
  have hR0 : ∀ u s, 21 / 20 * holeRadius g ≤ R₁ u s := fun u s => by
    rw [hR₁]
    exact hconv u _ _ _ (by linarith [hA1 s]) le_rfl
  have hR12 : ∀ u s, R₁ u s < R₂ u s := fun u s => by
    have h2 := hconvlt u (bulge 1 r₁ d₁ s - bulge 1 r₂ d₂ s)
      (21 / 20 * holeRadius g - 23 / 20 * holeRadius g) 0 (by linarith [hA2 s]) (by linarith)
    rw [hR₁, hR₂]
    linarith
  have hRlow : ∀ u s, holeRadius g < R₁ u s - 3 / 10 * (R₂ u s - R₁ u s) := fun u s => by
    have h2 := hconv u (bulge 1 r₁ d₁ s - 3 / 10 * (bulge 1 r₂ d₂ s - bulge 1 r₁ d₁ s))
      (21 / 20 * holeRadius g - 3 / 10 * (23 / 20 * holeRadius g - 21 / 20 * holeRadius g))
      (51 / 50 * holeRadius g) (by linarith [hA3 s]) (by linarith)
    rw [hR₁, hR₂]
    linarith
  have hRup : ∀ u s, R₂ u s + 3 / 10 * (R₂ u s - R₁ u s) <
      bulge 1 (2 * holeRadius g) (31 / 10 * holeRadius g) s := fun u s => by
    have h2 := hconvlt u (bulge 1 r₂ d₂ s + 3 / 10 * (bulge 1 r₂ d₂ s - bulge 1 r₁ d₁ s))
      (23 / 20 * holeRadius g + 3 / 10 * (23 / 20 * holeRadius g - 21 / 20 * holeRadius g))
      _ (hA4 s) (by linarith [hA5 s])
    rw [hR₁, hR₂]
    linarith
  have hRle : ∀ u s, R₂ u s ≤ bulge 1 r₂ d₂ s := fun u s => by
    rw [hR₂]
    exact hconv' u _ _ _ le_rfl (by linarith [hA6 s])
  have hχsm : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hR₁sm : ContDiff ℝ ∞ fun q : ℝ × ℝ => R₁ q.1 q.2 := by
    simp only [hR₁]
    exact ((contDiff_const.sub hχsm).mul ((contDiff_bulge 1 r₁ d₁).comp contDiff_snd)).add
      (hχsm.mul contDiff_const)
  have hR₂sm : ContDiff ℝ ∞ fun q : ℝ × ℝ => R₂ q.1 q.2 := by
    simp only [hR₂]
    exact ((contDiff_const.sub hχsm).mul ((contDiff_bulge 1 r₂ d₂).comp contDiff_snd)).add
      (hχsm.mul contDiff_const)
  have hR₁sm' : ∀ u, ContDiff ℝ ∞ (R₁ u) := fun u =>
    hR₁sm.comp (contDiff_const.prodMk contDiff_id)
  have hR₂sm' : ∀ u, ContDiff ℝ ∞ (R₂ u) := fun u =>
    hR₂sm.comp (contDiff_const.prodMk contDiff_id)
  have hR₁per : ∀ u s, R₁ u (s + 1) = R₁ u s := fun u s => by
    rw [hR₁, hR₁, bulge_add_one]
  have hR₂per : ∀ u s, R₂ u (s + 1) = R₂ u s := fun u s => by
    rw [hR₂, hR₂, bulge_add_one]
  -- the moving band in the plane
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ × ℝ → ℂ, ∀ u,
      b u = ringBand (holeCentre g 0 : ℂ) (R₁ u) (R₂ u) := ⟨_, fun _ => rfl⟩
  have hbsm : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => b q.1 q.2 := by
    simp only [hb]
    exact contDiff_ringBand_family (holeCentre g 0 : ℂ) (R₁ := fun q => R₁ q.1 q.2)
      (R₂ := fun q => R₂ q.1 q.2) hR₁sm hR₂sm
  have hbband : ∀ u, IsBandFamily 𝓘(ℝ, ℂ) fun _ : Fin 1 => b u := fun u => by
    rw [hb]
    exact isBandFamily_ringBand _ (hR₁sm' u) (hR₂sm' u) (hR₁per u) (hR₂per u)
      (fun s => lt_of_lt_of_le (by positivity) (hR0 u s)) (hR12 u)
  have hbmem : ∀ u (p : ℝ × ℝ), ∃ ρ' : ℝ, holeRadius g < ρ' ∧
      ρ' < bulge 1 (2 * holeRadius g) (31 / 10 * holeRadius g) p.1 ∧
      b u p = (sideCentre g 1 : ℂ) + (ρ' : ℂ) * curve p.1 := fun u p => by
    obtain ⟨h2, h3⟩ := ringRadius_mem (hR12 u p.1).le p.2
    refine ⟨_, by linarith [hRlow u p.1], by linarith [hRup u p.1], ?_⟩
    rw [hb, ringBand_apply, hc]
  have hbΩ : ∀ u p, b u p ∈ sheetRegion g := fun u p => by
    obtain ⟨ρ', h2, h3, e⟩ := hbmem u p
    rw [e]
    exact sideCentre_add_mem_sheetRegion hg abs_one (by positivity) le_rfl (by linarith) le_rfl
      h2 h3
  have hbim : ∀ u p, |(b u p).im| ≤ 5 * holeRadius g := fun u p => by
    obtain ⟨ρ', h2, h3, e⟩ := hbmem u p
    rw [e]
    have h4 := abs_im_sideCentre_add_le (g := g) (e := 1)
      (by positivity : (0 : ℝ) ≤ 2 * holeRadius g) (by linarith) (hρ.le.trans h2.le) h3.le
    linarith
  -- the first phase: the radii shrink
  obtain ⟨Ba, hBa⟩ : ∃ Ba : ℝ → ℝ × ℝ → ℂ × ℝ, ∀ u p, Ba u p =
      boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1 (levelBand (b u) (fun _ => ℓ) p)) :=
    ⟨_, fun _ _ => rfl⟩
  have hBasm : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Ba q.1 q.2 := by
    simp only [hBa]
    exact (contDiff_boxBend hg (1 / 2)).comp (contDiff_const.prodMk
      (hδ.contDiff_colScale.comp (contDiff_const.prodMk (hbsm.prodMk contDiff_const))))
  have hBaband : ∀ u, IsBandFamily 𝓘(ℝ, ℂ × ℝ) fun _ : Fin 1 => Ba u := fun u => by
    have h2 := isBandFamily_boxBend hg hκ (hδ.isBandFamily_colScale
      (isBandFamily_levelBand_const (b := fun _ : Fin 1 => b u) (ℓ := fun _ => ℓ)
        (fun _ => hbband u) fun i j _ _ _ _ _ _ _ _ => Subsingleton.elim i j) 1) 1
    have h3 : (fun _ : Fin 1 => Ba u) = fun (_ : Fin 1) p => boxBend g (1 / 2) 1
        (colScale (bridgeFactor g) 1 (levelBand (b u) (fun _ => ℓ) p)) := by
      funext _ p
      exact hBa u p
    rw [h3]
    exact h2
  have hBaΩ : ∀ u p, Ba u p ∈ sheetDomain g := fun u p => by
    have h2 : levelBand (b u) (fun _ => ℓ) p ∈ sheetDomain g := hbΩ u p
    have h3 := hδ.colScale_mem_sheetDomain hg 1 h2 (hbim u p)
    rw [mem_sheetDomain] at h3 ⊢
    rw [hBa]
    simp only [boxBend_fst]
    exact h3
  have hBaU : ∀ u p, sheetChart g (Ba u p) ∈ U := fun u p => by
    have h2 := hBaΩ u p
    rw [hBa] at h2 ⊢
    exact sheetChart_mem_of_abs_le_one hU' h2 (abs_boxBend_snd_le_one hg hκ le_rfl 1
      (show |ℓ| ≤ 1 from abs_le.2 ⟨by linarith, hℓ1⟩))
  have hBad : ∀ u s t, |t| ≤ 1 → sheetChart g (Ba u (s, t)) ∉ Subtype.val '' (F : Set U) :=
    fun u s t ht hq => by
      refine Set.disjoint_left.1 hF₁ hq ⟨b u (s, t), ?_, by rw [hBa]; rfl⟩
      obtain ⟨h2, h3⟩ := ringRadius_mem_Icc (hR12 u s).le ht
      refine ⟨s, ringRadius (R₁ u) (R₂ u) (s, t), (hR0 u s).trans h2, h3.trans (hRle u s), ?_⟩
      rw [hb, ringBand_apply]
  -- the round ring at the level of the band
  obtain ⟨bR, hbR⟩ : ∃ bR : ℝ × ℝ → ℂ, bR = ringBand (holeCentre g 0 : ℂ)
      (fun _ => 21 / 20 * holeRadius g) fun _ => 23 / 20 * holeRadius g := ⟨_, rfl⟩
  have hbRΩ : ∀ p, bR p ∈ sheetRegion g := fun p => by
    rw [hbR]
    exact ringBand_const_mem_sheetRegion hg (by linarith) (by linarith) (by linarith) p
  have hbRsm : ContDiff ℝ ∞ bR := by
    rw [hbR]
    exact contDiff_ringBand _ contDiff_const contDiff_const
  have hbRband : IsBandFamily 𝓘(ℝ, ℂ) fun _ : Fin 1 => bR := by
    rw [hbR]
    exact isBandFamily_ringBand _ contDiff_const contDiff_const (fun _ => rfl) (fun _ => rfl)
      (fun _ => by positivity) fun _ => by linarith
  have hbRnorm : ∀ p, ‖bR p - (holeCentre g 0 : ℂ)‖ ≤ 2 * holeRadius g := fun p => by
    obtain ⟨h2, h3⟩ := ringRadius_mem (r₁ := fun _ => 21 / 20 * holeRadius g)
      (r₂ := fun _ => 23 / 20 * holeRadius g) (s := p.1) (by linarith) p.2
    rw [hbR, norm_ringBand_sub, abs_of_pos (by linarith)]
    linarith
  have hb1 : b 1 = bR := by
    rw [hb, hbR]
    congr 1
    · funext s
      rw [hR₁, Real.smoothTransition.one]
      ring
    · funext s
      rw [hR₂, Real.smoothTransition.one]
      ring
  have hBa1 : Ba 1 = levelBand bR fun _ => ℓ := by
    funext p
    rw [hBa, hb1]
    exact boxBend_colScale_of_norm_le hg hδ (hbRnorm p) _ _ _ _
  -- the link in the middle
  obtain ⟨Mm, hMm⟩ := exists_framedLink_union_sheetChart (g := g) F (hBaband 1) (hBaΩ 1)
    (hBaU 1) (hBad 1)
  have hstep1 : M₀.BandIsotopic Mm := by
    refine bandIsotopic_union_sheetChart (g := g) (F := F) (B := Ba) hBasm (fun u _ => hBaband u)
      hBaΩ hBaU (fun u _ => hBad u) ?_ hMm
    have hb0 : b 0 = ringBand (holeCentre g 0 : ℂ) (bulge 1 r₁ d₁) (bulge 1 r₂ d₂) := by
      rw [hb]
      congr 1
      · funext s
        rw [hR₁, Real.smoothTransition.zero]
        ring
      · funext s
        rw [hR₂, Real.smoothTransition.zero]
        ring
    have hset : bandSet (fun _ : Fin 1 => Ba 0) =
        (fun z : ℂ => boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1 (z, ℓ))) ''
          starAnnulus (holeCentre g 0 : ℂ) (bulge 1 r₁ d₁) (bulge 1 r₂ d₂) := by
      have h2 : (fun _ : Fin 1 => Ba 0) = fun (i : Fin 1) p =>
          (fun z : ℂ => boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1 (z, ℓ)))
            ((fun _ : Fin 1 => ringBand (holeCentre g 0 : ℂ) (bulge 1 r₁ d₁) (bulge 1 r₂ d₂))
              i p) := by
        funext _ p
        rw [hBa, hb0]
        rfl
      rw [h2, bandSet_comp (fun z : ℂ => boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1 (z, ℓ)))
        fun _ : Fin 1 => ringBand (holeCentre g 0 : ℂ) (bulge 1 r₁ d₁) (bulge 1 r₂ d₂),
        bandSet_ringBand (c := fun _ : Fin 1 => (holeCentre g 0 : ℂ))
        (R₁ := fun _ => bulge 1 r₁ d₁) (R₂ := fun _ => bulge 1 r₂ d₂) fun _ => hA2, iUnion_const]
    rw [h0, hset, image_image]
  -- the second phase: the ring is raised to the collar
  obtain ⟨Bb, hBb⟩ : ∃ Bb : ℝ → ℝ × ℝ → ℂ × ℝ, ∀ u, Bb u = levelBand bR fun p =>
      (1 - Real.smoothTransition u) * ℓ + Real.smoothTransition u * collarLevel g ε' (bR p) :=
    ⟨_, fun _ => rfl⟩
  have hstep2 : Mm.BandIsotopic M₁ := by
    refine bandIsotopic_union_sheetChart (g := g) (F := F) (B := Bb) ?_ (fun u _ => ?_)
      (fun u p => ?_) (fun u p => hU ?_) (fun u _ s t ht hq => ?_) ?_ ?_
    · have hχ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Real.smoothTransition q.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => bR q.2 := hbRsm.comp contDiff_snd
      simp only [hBb]
      exact h2.prodMk (((contDiff_const.sub hχ).mul contDiff_const).add (hχ.mul
        ((contDiffOn_collarLevel hg hε'.le).comp_contDiff h2 fun q => hbRΩ q.2)))
    · rw [hBb]
      exact isBandFamily_levelBand_single hbRband
        (contDiff_const.add (contDiff_const.mul
          ((contDiffOn_collarLevel hg hε'.le).comp_contDiff hbRsm hbRΩ)))
        fun s t => by
          have h2 : bR (s + 1, t) = bR (s, t) := hbRband.2.1 0 s t
          rw [h2]
    · rw [hBb]
      exact hbRΩ p
    · have h2 := one_le_collarLevel hg hε'.le (hbRΩ p)
      have h3 := defect_sheetChart_le_of_le_collarLevel hg hε'.le (hbRΩ p)
        (ℓ := (1 - Real.smoothTransition u) * ℓ +
          Real.smoothTransition u * collarLevel g ε' (bR p))
        (hconv u _ _ _ hℓ0 (by linarith)) (hconv' u _ _ _ (by linarith) le_rfl)
      rw [hBb]
      exact lt_of_le_of_lt h3 (mul_lt_mul_of_pos_right hεε (handleWeight_pos hg _))
    · have h2 := hF₂ _ hq
      rw [planeProj_sheetChart, hBb] at h2
      have h3 : ‖bR (s, t) - (holeCentre g 0 : ℂ)‖ ≤ 23 / 20 * holeRadius g := by
        obtain ⟨h4, h5⟩ := ringRadius_mem_Icc (r₁ := fun _ => 21 / 20 * holeRadius g)
          (r₂ := fun _ => 23 / 20 * holeRadius g) (s := s) (by linarith) ht
        rw [hbR, norm_ringBand_sub, abs_of_pos (by linarith)]
        exact h5
      have h4 : ‖(levelBand bR (fun p => (1 - Real.smoothTransition u) * ℓ +
          Real.smoothTransition u * collarLevel g ε' (bR p)) (s, t)).1 -
          (holeCentre g 0 : ℂ)‖ = ‖bR (s, t) - (holeCentre g 0 : ℂ)‖ := rfl
      linarith
    · have h2 : Bb 0 = Ba 1 := by
        rw [hBa1, hBb]
        simp only [Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
      rw [hMm, h2]
    · have h2 : Bb 1 = levelBand bR fun p => collarLevel g ε' (bR p) := by
        rw [hBb]
        simp only [Real.smoothTransition.one, sub_self, one_mul, zero_mul, zero_add]
      rw [h1, h2, image_sheetChart_bandSet_levelBand_comp, hbR,
        bandSet_ringBand_const _ (by positivity) (by linarith)]
      rfl
  exact Relation.EqvGen.trans _ _ _ hstep1.isotopic hstep2.isotopic


/-- The points between a circle of radius more than `ρ` about the centre of the hole `0` and a
curve with a straight side at less than `31/10 ρ` lie in the region of the sheets, at most `5ρ`
from the real axis and not beyond the straight side. -/
theorem mem_sheetRegion_of_mem_starAnnulus_bulge (hg : 2 ≤ g) {r d : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 2 * holeRadius g) (hrd : r ≤ d) (hd : d < 31 / 10 * holeRadius g) {a : ℝ → ℝ}
    (ha : ∀ s, holeRadius g < a s) {z : ℂ}
    (hz : z ∈ starAnnulus (holeCentre g 0 : ℂ) a (bulge 1 r d)) :
    z ∈ sheetRegion g ∧ |z.im| ≤ 5 * holeRadius g ∧ z.re ≤ holeCentre g 0 + d := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  obtain ⟨s, ρ', h1, h2, rfl⟩ := hz
  have h3 : holeRadius g < ρ' := (ha s).trans_le h1
  rw [← sideCentre_one hg0]
  refine ⟨sideCentre_add_mem_sheetRegion hg abs_one (by positivity) le_rfl (by linarith) le_rfl
    h3 (h2.trans_lt (bulge_lt_bulge hr hd s)), ?_, ?_⟩
  · have h4 := abs_im_sideCentre_add_le (g := g) (e := 1) hr0 hrd (hρ.le.trans h3.le) h2
    linarith
  · have h4 := side_mul_re_sub_le (g := g) abs_one hr0 hrd (hρ.le.trans h3.le) h2
    linarith

/-- **A band of the bridge triple about the hole `0` goes to the collar.**  Let `F` be a framed
link of an open set `U` containing the neighbourhood `handleSet g ε`, and `i` the index of one
of the two bands of `Surface.StandardModel.exists_bridge_triple` about the hole `0`.  If `F`
does not meet the band of the same kind between the circle of radius `21/20 ρ` and the outer
curve of the band `i`, at the level of the band `i`, and the shadow of `F` in the plane stays at
least `6/5 ρ` away from the centre of the hole `0`, then `F` together with the band `i` is
isotopic to `F` together with the ring in the collar at `ε' < ε`. -/
theorem isotopicB_union_collarRing_of_band (hg : 2 ≤ g) {ε ε' η : ℝ} (hε' : 0 < ε')
    (hεε : ε' < ε) (hη : 0 < η) (hη' : η ≤ 1 / (100 * g))
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : handleSet g ε ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {F M₀ M₁ : FramedLink (𝓡 3) U} {i : Fin 3} (hi : i ≠ 2)
    (hF₁ : Disjoint (Subtype.val '' (F : Set U))
      ((fun z : ℂ => sheetChart g (boxBend g (1 / 2) 1
        (colScale (bridgeFactor g) 1 (z, tripleLevel g i)))) ''
        starAnnulus (tripleCentre g i) (fun _ => 21 / 20 * holeRadius g)
          (bulge (tripleSide i) (tripleOuter g i) (tripleFar g η i))))
    (hF₂ : ∀ q ∈ Subtype.val '' (F : Set U),
      6 / 5 * holeRadius g ≤ ‖planeProj q - (holeCentre g 0 : ℂ)‖)
    (h0 : Subtype.val '' (M₀ : Set U) = Subtype.val '' (F : Set U) ∪ tripleBand g η i)
    (h1 : Subtype.val '' (M₁ : Set U) = Subtype.val '' (F : Set U) ∪ collarRing g ε') :
    M₀.IsotopicB M₁ := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have c3 : 1 / (100 * (g : ℝ)) = 3 / 100 * holeRadius g := by unfold holeRadius; field_simp
  rw [c3] at hη'
  have hρ6 : holeRadius g ≤ 1 / 6 := by
    have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
    unfold holeRadius
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hc : (sideCentre g 1 : ℂ) = (holeCentre g 0 : ℂ) := by rw [sideCentre_one hg0]
  obtain ⟨e1, e2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :
      tripleCentre g i = (holeCentre g 0 : ℂ) ∧ tripleSide i = 1 ∧
      6 / 5 * holeRadius g ≤ tripleInner g i ∧ tripleInner g i < tripleOuter g i ∧
      tripleOuter g i ≤ 9 / 5 * holeRadius g ∧ 5 / 2 * holeRadius g ≤ tripleNear g η i ∧
      tripleNear g η i < tripleFar g η i ∧
      tripleFar g η i + 3 / 10 * (tripleFar g η i - tripleNear g η i) <
        31 / 10 * holeRadius g ∧
      0 ≤ tripleLevel g i ∧ tripleLevel g i ≤ 1 := by
    fin_cases i
    · refine ⟨hc, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show 6 / 5 * holeRadius g ≤ 6 / 5 * holeRadius g
        exact le_rfl
      · show 6 / 5 * holeRadius g < 7 / 5 * holeRadius g
        linarith
      · show 7 / 5 * holeRadius g ≤ 9 / 5 * holeRadius g
        linarith
      · show 5 / 2 * holeRadius g ≤ 51 / 20 * holeRadius g - η
        linarith
      · show 51 / 20 * holeRadius g - η < 51 / 20 * holeRadius g + η
        linarith
      · show 51 / 20 * holeRadius g + η + 3 / 10 * (51 / 20 * holeRadius g + η -
          (51 / 20 * holeRadius g - η)) < 31 / 10 * holeRadius g
        linarith
      · show (0 : ℝ) ≤ 1
        exact zero_le_one
      · show (1 : ℝ) ≤ 1
        exact le_rfl
    · refine ⟨hc, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show 6 / 5 * holeRadius g ≤ 8 / 5 * holeRadius g
        linarith
      · show 8 / 5 * holeRadius g < 9 / 5 * holeRadius g
        linarith
      · show 9 / 5 * holeRadius g ≤ 9 / 5 * holeRadius g
        exact le_rfl
      · show 5 / 2 * holeRadius g ≤ 3 * holeRadius g - η
        linarith
      · show 3 * holeRadius g - η < 3 * holeRadius g + η
        linarith
      · show 3 * holeRadius g + η + 3 / 10 * (3 * holeRadius g + η -
          (3 * holeRadius g - η)) < 31 / 10 * holeRadius g
        linarith
      · show 0 ≤ 1 - 6 / 5 * holeRadius g
        linarith
      · show 1 - 6 / 5 * holeRadius g ≤ 1
        linarith
    · exact absurd rfl hi
  unfold tripleBand at h0
  rw [e1, e2] at hF₁ h0
  exact isotopicB_union_collarRing_of_bulge hg hε' hεε hU h3 h4 h5 h6 h7 h8 h9 h10 hF₁ hF₂ h0 h1

/-- **The lowered band goes to the collar.**  Let `F` be a framed link of an open set `U`
containing the neighbourhood `handleSet g ε` which lies on the bent level `1` and whose shadow
in the plane stays at least `6/5 ρ` away from the centre of the hole `0`.  The framed link which
is `F` together with the middle band of `Surface.StandardModel.exists_bridge_triple` (the
lowered annulus with a straight side about the hole `0`) is isotopic to `F` together with the
ring in the collar at `ε' < ε`. -/
theorem isotopicB_union_collarRing_of_lowered (hg : 2 ≤ g) {ε ε' η : ℝ} (hε' : 0 < ε')
    (hεε : ε' < ε) (hη : 0 < η) (hη' : η ≤ 1 / (100 * g))
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : handleSet g ε ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {F M₀ M₁ : FramedLink (𝓡 3) U}
    (hF₁ : Subtype.val '' (F : Set U) ⊆
      sheetChart g '' (boxBend g (1 / 2) 1 '' {p : ℂ × ℝ | p.1 ∈ sheetRegion g ∧ p.2 = 1}))
    (hF₂ : ∀ q ∈ Subtype.val '' (F : Set U),
      6 / 5 * holeRadius g ≤ ‖planeProj q - (holeCentre g 0 : ℂ)‖)
    (h0 : Subtype.val '' (M₀ : Set U) = Subtype.val '' (F : Set U) ∪
      (fun z : ℂ => sheetChart g (boxBend g (1 / 2) 1
        (colScale (bridgeFactor g) 1 (z, tripleLevel g 1)))) ''
        starAnnulus (tripleCentre g 1)
          (bulge (tripleSide 1) (tripleInner g 1) (tripleNear g η 1))
          (bulge (tripleSide 1) (tripleOuter g 1) (tripleFar g η 1)))
    (h1 : Subtype.val '' (M₁ : Set U) = Subtype.val '' (F : Set U) ∪ collarRing g ε') :
    M₀.IsotopicB M₁ := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have hδ := isColFactor_bridgeFactor hg0
  have c3 : 1 / (100 * (g : ℝ)) = 3 / 100 * holeRadius g := by unfold holeRadius; field_simp
  refine isotopicB_union_collarRing_of_band hg hε' hεε hη hη' hU (i := 1) (by decide) ?_ hF₂
    h0 h1
  rw [Set.disjoint_left]
  rintro q hq ⟨z, hz, hzq⟩
  obtain ⟨_, ⟨⟨w, ℓ'⟩, ⟨hw, rfl⟩, rfl⟩, hwq⟩ := hF₁ hq
  have hz' : z ∈ starAnnulus (holeCentre g 0 : ℂ) (fun _ => 21 / 20 * holeRadius g)
      (bulge 1 (9 / 5 * holeRadius g) (3 * holeRadius g + η)) := by
    have hc : tripleCentre g 1 = (holeCentre g 0 : ℂ) := by
      show (sideCentre g 1 : ℂ) = _
      rw [sideCentre_one hg0]
    rw [hc] at hz
    exact hz
  rw [c3] at hη'
  obtain ⟨hz1, hz2, -⟩ := mem_sheetRegion_of_mem_starAnnulus_bulge hg (by positivity)
    (by linarith) (by linarith) (by linarith) (fun _ => by linarith) hz'
  have hmem : boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1 (z, tripleLevel g 1)) ∈
      sheetDomain g := by
    have h2 := hδ.colScale_mem_sheetDomain hg 1 (p := (z, tripleLevel g 1)) hz1 hz2
    rw [mem_sheetDomain] at h2 ⊢
    simp only [boxBend_fst]
    exact h2
  have hmem' : boxBend g (1 / 2) 1 (w, 1) ∈ sheetDomain g := hw
  have h3 := injective_boxBend hg (by norm_num : (0 : ℝ) < 1 / 2) 1
    (injOn_sheetChart g hmem hmem' (hzq.trans hwq.symm))
  have h4 : tripleLevel g 1 = 1 := congrArg Prod.snd h3
  have h5 : tripleLevel g 1 = 1 - 6 / 5 * holeRadius g := rfl
  linarith

end Surface.StandardModel
