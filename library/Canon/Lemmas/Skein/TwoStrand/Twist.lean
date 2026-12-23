/-
The two-strand twist lemma in link form.
-/
import Canon.Lemmas.Skein.TwoStrand.PairTaper
import Canon.Lemmas.Skein.TwoStrand.PairMove
import Canon.Lemmas.Skein.TwoStrand.PairFront
import Canon.Lemmas.Skein.TwoStrand.PairBall
import Canon.Lemmas.Skein.TwoStrand.CapLink
import Canon.Lemmas.Skein.TwoStrand.CoresModel
import Canon.Lemmas.Skein.TwoStrand.PairCores
import Canon.Lemmas.Skein.TwoStrand.NormalForm
import Canon.Lemmas.Skein.ChartOfDet
import Canon.Lemmas.Skein.ChartScale
import Canon.Lemmas.Skein.CrossingFlip
import Canon.Lemmas.Skein.ModuleLift

/-!
# The two-strand twist lemma

A full twist of two parallel bands of a framed link of an open subset `U` of `ℝ³` is resolved
in the Kauffman bracket skein module: `[LT] = A⁸ [L] + (A⁶ - A²) [Le]`, where `L` runs through
a cylinder as the straight pair, `LT` as the twisted pair and `Le` as the turn-backs.

## Main results

* `Skein.SkeinModule.exists_mk_twistedPair_eq_opens`: the link with the turn-backs exists, with
  a family of bands in which the windows of the bands of `L` away from the twist persist, and
  the relation holds.
* `Skein.SkeinModule.exists_mk_twistedPair_eq_opens_cores`: the same, with the cores of the
  bands of the link with the turn-backs.
* `Skein.TwoStrand.exists_pinchedPictures`: the link and the twisted link are isotopic to
  links which cross the chart in the pinched pair, flat and turned by
  `Skein.TwoStrand.halfTurns`.
* `Skein.SkeinModule.exists_mk_twistedPair_eq_opens_of_pos`: the lemma for windows which show
  the upper side.

## Route

The two bands are made thin near the middle of the cylinder (`Skein.TwoStrand.exists_pairTaper`)
and moved towards the axis there (`Skein.TwoStrand.exists_pairMove`), the full turn being
re-timed into two half turns, so that in the coordinates of a small cube the two links are the
straight pair of the standard ball and its twist by `Skein.TwoStrand.halfTurns`.  The twisted
pair is `A⁶` times the orbit picture (`Skein.SkeinModule.mk_axisTwist_halfTurns_eq_opens`), and
the orbit picture is resolved by the skein relation at its two crossings
(`Skein.SkeinModule.mk_orbitPair_eq_opens`), the link with the turn-backs coming with its bands
from `Skein.TwoStrand.exists_capLink_cores`.
-/

open Set Function
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace TwoStrand

open StripTube

/-! ### Angles -/

/-- Outside the heights `|y| ≤ δ`, `a < δ`, the twist angle is a multiple of a full turn. -/
theorem exp_twistAngle_of_notMem {a δ y : ℝ} (ha : 0 < a) (haδ : a < δ)
    (hy : y ∉ Icc (-δ) δ) : exp ((Surface.twistAngle a y : ℝ) * I) = 1 := by
  rcases lt_or_ge y (-δ) with h | h
  · rw [Surface.twistAngle_of_le ha (by linarith)]
    simp
  · have h2 : δ < y := not_le.1 fun h' => hy ⟨h, h'⟩
    rw [Surface.twistAngle_of_ge ha (by linarith)]
    push_cast
    exact Complex.exp_two_pi_mul_I

/-- Outside the heights `|y| ≤ δ`, where `a < δ` and `9 μ ≤ δ`, the two half turns over the
heights `|y| ≤ 9 μ` and the full turn over the heights `|y| ≤ a` have the same angle. -/
theorem halfTurns_div_eq_twistAngle {a μ δ y : ℝ} (ha : 0 < a) (haδ : a < δ) (hμ : 0 < μ)
    (hμδ : 9 * μ ≤ δ) (hy : y ∉ Icc (-δ) δ) :
    halfTurns (y / (8 * μ)) = Surface.twistAngle a y := by
  have h8 : 0 < 8 * μ := by positivity
  rcases lt_or_ge y (-δ) with h | h
  · rw [Surface.twistAngle_of_le ha (by linarith), halfTurns_of_le]
    rw [div_le_iff₀ h8]
    linarith
  · have h2 : δ < y := not_le.1 fun h' => hy ⟨h, h'⟩
    rw [Surface.twistAngle_of_ge ha (by linarith), halfTurns_of_ge]
    rw [le_div_iff₀ h8]
    linarith

/-- For `9 μ ≤ |y|` the two half turns over the heights `|y| ≤ 9 μ` are a multiple of a full
turn. -/
theorem exp_halfTurns_div {μ y : ℝ} (hμ : 0 < μ) (hy : 9 * μ ≤ |y|) :
    exp ((halfTurns (y / (8 * μ)) : ℝ) * I) = 1 := by
  have h8 : 0 < 8 * μ := by positivity
  rcases le_abs.1 hy with h | h
  · rw [halfTurns_of_ge]
    · push_cast
      exact Complex.exp_two_pi_mul_I
    · rw [le_div_iff₀ h8]
      linarith
  · rw [halfTurns_of_le]
    · simp
    · rw [div_le_iff₀ h8]
      linarith

/-! ### The normal forms of the link and of the twisted link -/

section Pictures

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {c : EuclideanSpace ℝ (Fin 3) → M} {c' : M → EuclideanSpace ℝ (Fin 3)}
  {Z : Set (EuclideanSpace ℝ (Fin 3))} {n : ℕ} {δ ρ : ℝ} {b : Fin n → ℝ × ℝ → M}
  {ι : Fin 2 → Fin n} {τ κ e : Fin 2 → ℝ}

/-- **The pinched pictures.**  Let the family of bands `b` of the framed link `L` cross the
chart in the straight pair, and let the framed link `LT` differ from `L` by the full twist of
the pair.  Then `L` is isotopic to a link with bands `b₀` crossing the chart in the pinched
pair, and `LT` to a link with bands `bT` crossing the chart in the pinched pair turned by two
half turns over the heights `|y| ≤ 9 μ`; the bands `b₀` agree with `b` outside the image of
the cylinder of half-length `34 μ`, the cores of `b₀` outside the image of the cylinder are
cores of `b`, and all three families sweep out the same set outside the image of the
cylinder. -/
theorem exists_pinchedPictures [T2Space M] {h w a μ : ℝ} (hw : 0 < w) (hwh : w < h)
    (hρ : h + w < ρ) (ha : 0 < a) (haδ : a < δ) (hμ : 0 < μ) (hμw : μ ≤ 2 * w)
    (hμh : 40 * μ ≤ h) (hμδ : 35 * μ ≤ δ)
    (P : IsPairPicture c δ ρ b ι τ κ e (pairCentre (fun _ => h) 0) (pairWidth (fun _ => w) 0))
    (hb : IsBandFamily IM b) (hc : IsChartOn IM c c' Z) (hZ : cyl (Icc (-δ) δ) ρ ⊆ Z)
    {L LT : FramedLink IM M} (hL : (L : Set M) = bandSet b)
    (hinT : (LT : Set M) ∩ c '' cyl (Icc (-δ) δ) ρ =
      c '' pairStrips (fun _ => h) (fun _ => w) (Surface.twistAngle a) δ)
    (houtT : (LT : Set M) \ c '' cyl (Icc (-δ) δ) ρ = (L : Set M) \ c '' cyl (Icc (-δ) δ) ρ) :
    ∃ b₀ bT : Fin n → ℝ × ℝ → M, IsBandFamily IM b₀ ∧ IsBandFamily IM bT ∧
      IsPairPicture c δ ρ b₀ ι τ κ e (pairCentre (pinch h μ) 0) (pairWidth (taper w μ) 0) ∧
      IsPairPicture c δ ρ bT ι τ κ e (pairCentre (pinch h μ) fun y => halfTurns (y / (8 * μ)))
        (pairWidth (taper w μ) fun y => halfTurns (y / (8 * μ))) ∧
      (∀ i s t, |t| ≤ 1 → b i (s, t) ∉ c '' cyl (Icc (-(34 * μ)) (34 * μ)) ρ →
        b₀ i (s, t) = b i (s, t)) ∧
      (∀ i s, b₀ i (s, 0) ∉ c '' cyl (Icc (-δ) δ) ρ → b₀ i (s, 0) = b i (s, 0)) ∧
      bandSet b₀ \ c '' cyl (Icc (-δ) δ) ρ = bandSet b \ c '' cyl (Icc (-δ) δ) ρ ∧
      bandSet bT \ c '' cyl (Icc (-δ) δ) ρ = bandSet b \ c '' cyl (Icc (-δ) δ) ρ ∧
      (∀ L₀ : FramedLink IM M, (L₀ : Set M) = bandSet b₀ → L.IsotopicB L₀) ∧
      ∀ LT₀ : FramedLink IM M, (LT₀ : Set M) = bandSet bT → LT.IsotopicB LT₀ := by
  have hμ34 : 34 * μ < δ := by linarith
  obtain ⟨w₁, w₂, h1, h12, hww₁, hw₂h, hw₂ρ⟩ :
      ∃ w₁ w₂ : ℝ, 0 < w₁ ∧ w₁ < w₂ ∧ w < w₁ ∧ w₂ ≤ h ∧ h + w₂ ≤ ρ := by
    have hm : w < min h (ρ - h) := lt_min hwh (by linarith)
    exact ⟨(w + min h (ρ - h)) / 2, min h (ρ - h), by linarith, by linarith, by linarith,
      min_le_left _ _, by linarith [min_le_right h (ρ - h)]⟩
  have hz : ContDiff ℝ ∞ (0 : ℝ → ℝ) := contDiff_const
  have hconst : ContDiff ℝ ∞ fun _ : ℝ => h := contDiff_const
  have htw : ∀ y, 0 ≤ taper w μ y ∧ taper w μ y < w₁ := fun y =>
    ⟨by linarith [le_taper hμw y], (taper_le hμw y).trans_lt hww₁⟩
  have htp : ∀ y, taper w μ y < pinch h μ y := fun y => by
    rcases le_or_gt |y| (33 * μ) with hy | hy
    · rw [taper_of_abs_le hμ hy]
      linarith [le_pinch (by linarith : 8 * μ ≤ h) y]
    · rw [pinch_of_le_abs hμ hy.le]
      exact (taper_le hμw y).trans_lt hwh
  have hpρ : ∀ y, pinch h μ y + w₂ ≤ ρ := fun y => by
    linarith [pinch_le (by linarith : 8 * μ ≤ h) y]
  have habs : ∀ {x y : ℝ}, y ∉ Icc (-x) x → x < |y| := fun hy =>
    not_le.1 fun hle => hy (abs_le.1 hle)
  -- the link
  obtain ⟨b₁, hb₁, P₁, hid₁, hdiff₁, hcore₁, hiso₁⟩ :=
    exists_pairTaper P hb hc hZ hw hμ hμw hμ34
  obtain ⟨b₀, hb₀, Q₀, hid₀, hdiff₀, hrev₀, hiso₀⟩ := exists_pairMove P₁ hb₁ hc hZ hconst hz
    (contDiff_pinch h μ) hz h1 h12 (fun y _ => htw y) (fun _ _ => hw₂h) (fun _ _ => hw₂ρ)
    (fun y _ => htp y) (fun y _ => hpρ y) hμ34.le
    (fun y hy => ⟨pinch_of_le_abs hμ (by linarith [habs hy]), by simp⟩)
  -- the twisted link
  obtain ⟨βT, hβT, PT, -, hdiffT, -, -⟩ := exists_pairMove P hb hc hZ hconst hz hconst
    (Surface.contDiff_twistAngle a) h1 h12 (fun _ _ => ⟨hw.le, hww₁⟩) (fun _ _ => hw₂h)
    (fun _ _ => hw₂ρ) (fun _ _ => hwh) (fun _ _ => hw₂ρ) le_rfl
    (fun y hy => ⟨rfl, by
      rw [show (Surface.twistAngle a y - (0 : ℝ → ℝ) y : ℝ) = Surface.twistAngle a y by simp]
      exact exp_twistAngle_of_notMem ha haδ hy⟩)
  have hLT : (LT : Set M) = bandSet βT := by
    rw [← inter_union_sdiff (LT : Set M) (c '' cyl (Icc (-δ) δ) ρ),
      ← inter_union_sdiff (bandSet βT) (c '' cyl (Icc (-δ) δ) ρ), hinT, houtT, hL, hdiffT,
      PT.inter]
    rfl
  obtain ⟨βT₁, hβT₁, PT₁, -, hdiffT₁, -, hisoT₁⟩ :=
    exists_pairTaper PT hβT hc hZ hw hμ hμw hμ34
  have hhalf : ContDiff ℝ ∞ fun y : ℝ => halfTurns (y / (8 * μ)) :=
    contDiff_halfTurns.comp (contDiff_id.div_const _)
  obtain ⟨bT, hbT, QT, -, hdiffT₀, -, hisoT₀⟩ := exists_pairMove
    (Θ := fun y => halfTurns (y / (8 * μ))) PT₁ hβT₁ hc hZ hconst
    (Surface.contDiff_twistAngle a) (contDiff_pinch h μ) hhalf h1 h12 (fun y _ => htw y)
    (fun _ _ => hw₂h) (fun _ _ => hw₂ρ) (fun y _ => htp y) (fun y _ => hpρ y) le_rfl
    (fun y hy => ⟨pinch_of_le_abs hμ (by linarith [habs hy]), by
      rw [halfTurns_div_eq_twistAngle ha haδ hμ (by linarith) hy]
      simp⟩)
  have := L.isManifold
  refine ⟨b₀, bT, hb₀, hbT, Q₀, QT, fun i s t ht hx => ?_,
    fun i s hx => (hrev₀ i (s, 0) hx).trans (hcore₁ i s), hdiff₀.trans hdiff₁,
    hdiffT₀.trans (hdiffT₁.trans hdiffT), fun L₀ hL₀ => ?_, fun LT₀ hLT₀ => ?_⟩
  · have h1' := hid₁ i s t ht hx
    rw [hid₀ i (s, t) (by rw [h1']; exact hx), h1']
  · exact Relation.EqvGen.trans _ ⟨bandSet b₁, n, b₁, hb₁, rfl⟩ _
      (hiso₁ L _ hL rfl).isotopic ((hiso₀ fun _ _ => rfl) _ L₀ rfl hL₀).isotopic
  · exact Relation.EqvGen.trans _ ⟨bandSet βT₁, n, βT₁, hβT₁, rfl⟩ _
      (hisoT₁ LT _ hLT rfl).isotopic
      ((hisoT₀ fun y hy => halfTurns_div_eq_twistAngle ha haδ hμ (by linarith) hy) _ LT₀ rfl
        hLT₀).isotopic

omit [TopologicalSpace M] in
/-- **Windows in affine form.**  If every lengthwise piece of a band of `b` outside the set `S`
is a lengthwise piece of a band of `b'`, run through in a way which keeps the side of the
band, then every window `(t, s) ↦ b i (t₀ + c₀ t, e s)` of `b` outside `S` is a window of
`b'`, with the same relation between the direction and the side. -/
theorem exists_window_of_forall_piece {n' : ℕ} {b' : Fin n' → ℝ × ℝ → M} {S : Set M}
    (hpers : ∀ i α β, α ≤ β → (∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, b i (s, t) ∉ S) →
      ∃ i' a w e, w ≠ 0 ∧ |e| = 1 ∧ 0 < w * e ∧
        ∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, b' i' (a + w * s, e * t) = b i (s, t))
    (i : Fin n) (t₀ c₀ e τ₁ τ₂ : ℝ) (hc₀ : c₀ ≠ 0) (he : |e| = 1) (hτ : τ₁ ≤ τ₂)
    (hwin : ∀ t ∈ Icc τ₁ τ₂, ∀ s ∈ Icc (-1 : ℝ) 1, b i (t₀ + c₀ * t, e * s) ∉ S) :
    ∃ (i' : Fin n') (t₀' c₀' e' : ℝ), c₀' ≠ 0 ∧ |e'| = 1 ∧
      (∀ t ∈ Icc τ₁ τ₂, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' i' (t₀' + c₀' * t, e' * s) = b i (t₀ + c₀ * t, e * s)) ∧
      0 < c₀' * e' * (c₀ * e) := by
  have hee : e * e = 1 := by
    rcases abs_eq (zero_le_one' ℝ) |>.1 he with h | h <;> rw [h] <;> norm_num
  have hmem : ∀ s ∈ Icc (-1 : ℝ) 1, e * s ∈ Icc (-1 : ℝ) 1 := fun s hs =>
    abs_le.1 (by rw [abs_mul, he, one_mul]; exact abs_le.2 hs)
  -- the interval of the parameters along the band
  obtain ⟨α, β, hαβ, hsub, hsup⟩ : ∃ α β : ℝ, α ≤ β ∧
      (∀ t ∈ Icc τ₁ τ₂, t₀ + c₀ * t ∈ Icc α β) ∧
      ∀ s ∈ Icc α β, ∃ t ∈ Icc τ₁ τ₂, s = t₀ + c₀ * t := by
    rcases lt_or_gt_of_ne hc₀ with hneg | hpos
    · refine ⟨t₀ + c₀ * τ₂, t₀ + c₀ * τ₁, by nlinarith, fun t ht => ⟨by nlinarith [ht.2],
        by nlinarith [ht.1]⟩, fun s hs => ⟨(s - t₀) / c₀, ⟨?_, ?_⟩, by field_simp; ring⟩⟩
      · rw [le_div_iff_of_neg hneg]
        linarith [hs.2]
      · rw [div_le_iff_of_neg hneg]
        linarith [hs.1]
    · refine ⟨t₀ + c₀ * τ₁, t₀ + c₀ * τ₂, by nlinarith, fun t ht => ⟨by nlinarith [ht.1],
        by nlinarith [ht.2]⟩, fun s hs => ⟨(s - t₀) / c₀, ⟨?_, ?_⟩, by field_simp; ring⟩⟩
      · rw [le_div_iff₀ hpos]
        linarith [hs.1]
      · rw [div_le_iff₀ hpos]
        linarith [hs.2]
  obtain ⟨i', a, w, e'', hw, he'', hpos, hwin'⟩ := hpers i α β hαβ fun s hs t ht => by
    obtain ⟨t₁, ht₁, rfl⟩ := hsup s hs
    have h1 := hwin t₁ ht₁ (e * t) (hmem t ht)
    rwa [← mul_assoc, hee, one_mul] at h1
  refine ⟨i', a + w * t₀, w * c₀, e'' * e, mul_ne_zero hw hc₀, by rw [abs_mul, he'', he, one_mul],
    fun t ht s hs => ?_, ?_⟩
  · rw [← hwin' (t₀ + c₀ * t) (hsub t ht) (e * s) (hmem s hs)]
    congr 2 <;> ring
  · have h1 : 0 < (c₀ * e) ^ 2 := by
      have : c₀ * e ≠ 0 := mul_ne_zero hc₀ fun h0 => by rw [h0] at hee; norm_num at hee
      positivity
    have h2 : w * c₀ * (e'' * e) * (c₀ * e) = w * e'' * (c₀ * e) ^ 2 := by ring
    rw [h2]
    positivity

end Pictures

end TwoStrand

open TwoStrand StripTube

/-- **The two-strand twist lemma, for windows which show the upper side.**  The statement of
`Skein.SkeinModule.exists_mk_twistedPair_eq_opens` for a pair of windows with `0 < c₁ e₁` and
`0 < c₂ e₂`; then every window of `β` outside the image of the cylinder of half-length `34 μ`
is a window of the bands of the link with the turn-backs, with the same relation between the
direction and the side, and the cores of these bands are the cores of `β` outside the image of
the cylinder together with the image of the centre lines of the turn-backs. -/
theorem SkeinModule.exists_mk_twistedPair_eq_opens_of_pos
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (R : Type*) [CommRing R] (A : Rˣ)
    (hA₁ : IsUnit ((A : R) ^ 4 - 1)) (hA₂ : IsUnit ((A : R) ^ 4 + 1))
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiffOn ℝ ∞ χ Z)
    (hχU : MapsTo χ Z (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z)
    {h w a μ δ ρ : ℝ} (hw : 0 < w) (hwh : w < h) (hρ : h + w < ρ) (ha : 0 < a) (haδ : a < δ)
    (hμ : 0 < μ) (hμw : μ ≤ 2 * w) (hμh : 40 * μ ≤ h) (hμδ : 35 * μ ≤ δ)
    (hcyl : cylinder δ ρ ⊆ Z)
    {L LT : FramedLink (𝓡 3) U} {n : ℕ} {β : Fin n → ℝ × ℝ → U} (hβ : IsBandFamily (𝓡 3) β)
    (hL : (L : Set U) = bandSet β)
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (he₁ : |e₁| = 1) (hc₂ : c₂ ≠ 0)
    (he₂ : |e₂| = 1) (hup₁ : 0 < c₁ * e₁) (hup₂ : 0 < c₂ * e₂)
    (hwin₁ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      (β i₁ (t₁ + c₁ * t, e₁ * s) : EuclideanSpace ℝ (Fin 3)) = χ (TwoStrand.strip h w (t, s)))
    (hwin₂ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      (β i₂ (t₂ + c₂ * t, e₂ * s) : EuclideanSpace ℝ (Fin 3)) =
        χ (TwoStrand.strip (-h) w (t, s)))
    (hin : Subtype.val '' (L : Set U) ∩ χ '' cylinder δ ρ = χ '' straightPair h w δ)
    (hinT : Subtype.val '' (LT : Set U) ∩ χ '' cylinder δ ρ = χ '' twistedPair h w a δ)
    (hout : Subtype.val '' (L : Set U) \ χ '' cylinder δ ρ =
      Subtype.val '' (LT : Set U) \ χ '' cylinder δ ρ) :
    ∃ (Le : FramedLink (𝓡 3) U) (n' : ℕ) (β' : Fin n' → ℝ × ℝ → U), IsBandFamily (𝓡 3) β' ∧
      (Le : Set U) = bandSet β' ∧
      Subtype.val '' (Le : Set U) =
        (Subtype.val '' (L : Set U) \ χ '' cylinder δ ρ) ∪ χ '' turnBacks h w μ δ ∧
      (∀ (i : Fin n) (t₀ c₀ e τ₁ τ₂ : ℝ), c₀ ≠ 0 → |e| = 1 → τ₁ ≤ τ₂ →
        (∀ t ∈ Icc τ₁ τ₂, ∀ s ∈ Icc (-1 : ℝ) 1,
          (β i (t₀ + c₀ * t, e * s) : EuclideanSpace ℝ (Fin 3)) ∉ χ '' cylinder (34 * μ) ρ) →
        ∃ (i' : Fin n') (t₀' c₀' e' : ℝ), c₀' ≠ 0 ∧ |e'| = 1 ∧
          (∀ t ∈ Icc τ₁ τ₂, ∀ s ∈ Icc (-1 : ℝ) 1,
            β' i' (t₀' + c₀' * t, e' * s) = β i (t₀ + c₀ * t, e * s)) ∧
          0 < c₀' * e' * (c₀ * e)) ∧
      (∀ x : U, (∃ i s, β' i (s, 0) = x) ↔
        ((∃ i s, β i (s, 0) = x) ∧ (x : EuclideanSpace ℝ (Fin 3)) ∉ χ '' cylinder δ ρ) ∨
          (x : EuclideanSpace ℝ (Fin 3)) ∈ χ '' turnBackCores h μ δ) ∧
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A LT =
        ((A ^ 8 : Rˣ) : R) •
            SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L +
          (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) •
            SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A Le := by
  classical
  have hρ0 : 0 ≤ ρ := by linarith
  have h8 : 0 < 8 * μ := by positivity
  have hne : Z.Nonempty := ⟨0, hcyl ⟨by simpa using (by linarith : 0 ≤ δ), by
    simpa using sq_nonneg ρ⟩⟩
  obtain ⟨c, c', hcχ, hc, -⟩ := IsChartOn.exists_of_contDiffOn_opens U hZ hne hχ hχU hχdet hχi
  have hcylZ : cyl (Icc (-δ) δ) ρ ⊆ Z := by
    rw [← cylinder_eq_cyl hρ0]
    exact hcyl
  have hcyl34 : cyl (Icc (-(34 * μ)) (34 * μ)) ρ ⊆ Z := by
    rw [← cylinder_eq_cyl hρ0]
    exact (cylinder_subset_cylinder (by linarith) le_rfl).trans hcyl
  have hcube : ∀ {p : EuclideanSpace ℝ (Fin 3)}, p ∈ standardBall →
      (8 * μ) • p ∈ cyl (Icc (-(34 * μ)) (34 * μ)) ρ := fun {p} hp =>
    smul_standardBall_subset_cyl hμ (by linarith) (by linarith) ⟨p, hp, rfl⟩
  -- the pictures
  have P : IsPairPicture c δ ρ β ![i₁, i₂] ![t₁, t₂] ![c₁, c₂] ![e₁, e₂]
      (pairCentre (fun _ => h) 0) (pairWidth (fun _ => w) 0) :=
    isPairPicture_straightPair hcχ hw hwh hρ.le hcyl hc₁ he₁ hc₂ he₂ hwin₁ hwin₂
      (by rw [← hL]; exact hin)
  have hinT' : (LT : Set U) ∩ c '' cyl (Icc (-δ) δ) ρ =
      c '' pairStrips (fun _ => h) (fun _ => w) (Surface.twistAngle a) δ := by
    rw [inter_image_eq_iff_val hcχ hcylZ, ← cylinder_eq_cyl hρ0,
      ← twistedPair_eq_pairStrips hw hwh]
    · exact hinT
    · rw [← twistedPair_eq_pairStrips hw hwh]
      exact (twistedPair_subset_cylinder a hρ.le).trans hcyl
  have houtT' : (LT : Set U) \ c '' cyl (Icc (-δ) δ) ρ =
      (L : Set U) \ c '' cyl (Icc (-δ) δ) ρ := by
    apply Subtype.val_injective.image_injective
    rw [val_image_diff_image hcχ hcylZ, val_image_diff_image hcχ hcylZ, ← cylinder_eq_cyl hρ0]
    exact hout.symm
  obtain ⟨b₀, bT, hb₀, hbT, Q₀, QT, hid, hrev, hdiff₀, hdiffT, hiso, hisoT⟩ :=
    exists_pinchedPictures hw hwh hρ ha haδ hμ hμw hμh hμδ P hβ hc hcylZ hL hinT' houtT'
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : FramedLink (𝓡 3) U, (L₀ : Set U) = bandSet b₀ :=
    ⟨⟨bandSet b₀, n, b₀, hb₀, rfl⟩, rfl⟩
  obtain ⟨LT₀, hLT₀⟩ : ∃ LT₀ : FramedLink (𝓡 3) U, (LT₀ : Set U) = bandSet bT :=
    ⟨⟨bandSet bT, n, bT, hbT, rfl⟩, rfl⟩
  have hmk := SkeinModule.mk_eq_of_isotopic ((Manifold.Orientation.euclidean 3).restrictOpens U)
    R A (hiso L₀ hL₀)
  have hmkT := SkeinModule.mk_eq_of_isotopic
    ((Manifold.Orientation.euclidean 3).restrictOpens U) R A (hisoT LT₀ hLT₀)
  -- the coordinates of the cube
  obtain ⟨hZ', hχ', hχU', hχdet', hχi'⟩ :=
    chart_comp_smul hZ hχ hχU hχdet hχi (r := 8 * μ) h8
  have hball : standardBall ⊆ (fun p : EuclideanSpace ℝ (Fin 3) => (8 * μ) • p) ⁻¹' Z :=
    fun p hp => hcyl34 (hcube hp)
  obtain ⟨hwin₁', hwin₂'⟩ := window_pinch hcχ hμ (by linarith : 24 * μ ≤ δ) hρ0 hcyl Q₀
  obtain ⟨hin₀, hout₀⟩ := val_image_bandSet_pinch hcχ hc.injOn hμ hμw hwh hμh
    (by linarith : 24 * μ ≤ δ) (by linarith : 34 * μ ≤ ρ) hcyl Q₀ (fun y _ => by simp)
  obtain ⟨hinT₀, houtT₀⟩ := val_image_bandSet_pinch hcχ hc.injOn hμ hμw hwh hμh
    (by linarith : 24 * μ ≤ δ) (by linarith : 34 * μ ≤ ρ) hcyl QT
    (fun y hy => exp_halfTurns_div hμ (by linarith))
  have hin₀' : Subtype.val '' (L₀ : Set U) ∩ (fun p => χ ((8 * μ) • p)) '' standardBall =
      (fun p => χ ((8 * μ) • p)) '' straightPair 1 (1 / 16) 3 := by
    rw [hL₀, hin₀]
    congr 1
    conv_rhs => rw [← image_id (straightPair 1 (1 / 16) 3)]
    exact image_congr fun p _ => Surface.axisTwist_of_eq_zero rfl
  have hinT₀' : Subtype.val '' (LT₀ : Set U) ∩ (fun p => χ ((8 * μ) • p)) '' standardBall =
      (fun p => χ ((8 * μ) • p)) '' (Surface.axisTwist halfTurns '' straightPair 1 (1 / 16) 3) := by
    rw [hLT₀, hinT₀]
    have hfun : (fun u => halfTurns (8 * μ * u / (8 * μ))) = halfTurns :=
      funext fun u => by rw [mul_div_cancel_left₀ _ h8.ne']
    rw [hfun]
  have hdiffeq : Subtype.val '' bandSet bT \ χ '' cylinder δ ρ =
      Subtype.val '' bandSet b₀ \ χ '' cylinder δ ρ := by
    rw [cylinder_eq_cyl hρ0, ← val_image_diff_image hcχ hcylZ, ← val_image_diff_image hcχ hcylZ,
      hdiffT, hdiff₀]
  have houtT₀' : Subtype.val '' (LT₀ : Set U) \ (fun p => χ ((8 * μ) • p)) '' standardBall =
      Subtype.val '' (L₀ : Set U) \ (fun p => χ ((8 * μ) • p)) '' standardBall := by
    rw [hLT₀, hL₀, houtT₀, hout₀, hdiffeq]
  have hc₁' : c₁ * (8 * μ) ≠ 0 := mul_ne_zero hc₁ h8.ne'
  have hc₂' : c₂ * (8 * μ) ≠ 0 := mul_ne_zero hc₂ h8.ne'
  have hup₁' : 0 < c₁ * (8 * μ) * e₁ := by nlinarith
  have hup₂' : 0 < c₂ * (8 * μ) * e₂ := by nlinarith
  -- the normal form, the orbit picture and the turn-backs
  obtain ⟨LO, hinO, houtO⟩ := exists_framedLink_orbitPair U hZ' hχ' hχU' hχdet' hχi' hball hb₀
    hL₀ hc₁' he₁ hc₂' he₂ hwin₁' hwin₂' hin₀'
  have hN := SkeinModule.mk_axisTwist_halfTurns_eq_opens U R A hZ' hχ' hχU' hχdet' hχi' hball
    hb₀ hL₀ hc₁' he₁ hc₂' he₂ hwin₁' hwin₂' hin₀' hinT₀' houtT₀' hinO houtO
  obtain ⟨Le, n', b', hb', hLe, hLe', hpers, hcores'⟩ := exists_capLink_cores U hZ' hχ' hχU'
    hχdet' hχi' hball hb₀ hL₀ hc₁' he₁ hc₂' he₂ hup₁' hup₂' hwin₁' hwin₂' hin₀'
  have hcap : (fun p => χ ((8 * μ) • p)) '' capPair ⊆ (fun p => χ ((8 * μ) • p)) '' standardBall :=
    image_mono capPair_subset_standardBall
  have hine : Subtype.val '' (Le : Set U) ∩ (fun p => χ ((8 * μ) • p)) '' standardBall =
      (fun p => χ ((8 * μ) • p)) '' capPair := by
    rw [hLe', union_inter_distrib_right, sdiff_inter_self, empty_union, inter_eq_left.2 hcap]
  have houte : Subtype.val '' (L₀ : Set U) \ (fun p => χ ((8 * μ) • p)) '' standardBall =
      Subtype.val '' (Le : Set U) \ (fun p => χ ((8 * μ) • p)) '' standardBall := by
    rw [hLe', union_sdiff_distrib, sdiff_sdiff, union_self, sdiff_eq_empty.2 hcap, union_empty]
  have hC := SkeinModule.mk_orbitPair_eq_opens U R A hA₁ hA₂ hZ' hχ' hχU' hχdet' hχi' hball hb₀
    hL₀ hc₁' he₁ hc₂' he₂ hwin₁' hwin₂' (fun _ => mul_pos hup₁' hup₂') hin₀' hinO houtO.symm
    hine houte
  refine ⟨Le, n', b', hb', hLe, ?_, fun i t₀ c₀ e τ₁ τ₂ hc₀ he hτ hwin => ?_, fun x => ?_, ?_⟩
  · -- the carrier
    have h1 : Subtype.val '' bandSet b₀ \ χ '' cylinder δ ρ =
        Subtype.val '' (L : Set U) \ χ '' cylinder δ ρ := by
      rw [cylinder_eq_cyl hρ0, ← val_image_diff_image hcχ hcylZ, hdiff₀,
        val_image_diff_image hcχ hcylZ, hL]
    rw [hLe', hL₀, hout₀, h1, turnBacks_eq_union' hμ (by linarith : 24 * μ ≤ δ), image_union,
      ← image_image χ (fun p => (8 * μ) • p) capPair, union_assoc,
      union_comm (χ '' _) (χ '' _)]
  · -- the windows
    have hkey : ∀ t ∈ Icc τ₁ τ₂, ∀ s ∈ Icc (-1 : ℝ) 1,
        b₀ i (t₀ + c₀ * t, e * s) = β i (t₀ + c₀ * t, e * s) ∧
          (β i (t₀ + c₀ * t, e * s) : EuclideanSpace ℝ (Fin 3)) ∉
            (fun p => χ ((8 * μ) • p)) '' standardBall := by
      intro t ht s hs
      have hx := hwin t ht s hs
      rw [cylinder_eq_cyl hρ0] at hx
      have hes : |e * s| ≤ 1 := by
        rw [abs_mul, he, one_mul]
        exact abs_le.2 hs
      refine ⟨hid i _ _ hes fun hmem => hx ((mem_image_iff_val hcχ hcyl34).1 hmem), ?_⟩
      rintro ⟨p, hp, hpe⟩
      exact hx ⟨(8 * μ) • p, hcube hp, hpe⟩
    obtain ⟨i', t₀', c₀', e', hc₀', he', hwin', hpos⟩ := exists_window_of_forall_piece
      (S := Subtype.val ⁻¹' ((fun p => χ ((8 * μ) • p)) '' standardBall)) hpers i t₀ c₀ e τ₁ τ₂
      hc₀ he hτ fun t ht s hs => by
        rw [(hkey t ht s hs).1]
        exact (hkey t ht s hs).2
    exact ⟨i', t₀', c₀', e', hc₀', he', fun t ht s hs =>
      (hwin' t ht s hs).trans (hkey t ht s hs).1, hpos⟩
  · -- the cores
    have hsub34 : cyl (Icc (-(34 * μ)) (34 * μ)) ρ ⊆ cyl (Icc (-δ) δ) ρ := fun p hp =>
      ⟨Icc_subset_Icc (by linarith) (by linarith) hp.1, hp.2⟩
    have hpc : pairCores (pinch h μ) 0 δ ⊆ cyl (Icc (-δ) δ) ρ := fun p hp => by
      obtain ⟨hJ, k, hk⟩ := hp
      have := Q₀.centre_mem_cyl k hJ
      rwa [← hk, pt_cx] at this
    have hcor : {x : U | ∃ i s, b₀ i (s, 0) = x} ∩ c '' cyl (Icc (-δ) δ) ρ =
        c '' pairCores (pinch h μ) 0 δ := Q₀.cores_inter hb₀
    rw [hcores' x, turnBackCores_eq_union hμ (by linarith : 24 * μ ≤ δ),
      ← pairCores_pinch_diff hμ (by linarith : 8 * μ ≤ h), image_union, mem_union,
      image_image]
    constructor
    · rintro (⟨⟨i, s, rfl⟩, hx⟩ | hx)
      · by_cases hxc : b₀ i (s, 0) ∈ c '' cyl (Icc (-δ) δ) ρ
        · have h1 : b₀ i (s, 0) ∈ c '' pairCores (pinch h μ) 0 δ := by
            rw [← hcor]
            exact ⟨⟨i, s, rfl⟩, hxc⟩
          obtain ⟨p, hp, hpe⟩ := h1
          have hpχ : χ p = (b₀ i (s, 0) : EuclideanSpace ℝ (Fin 3)) := by
            rw [← hpe]
            exact (hcχ p (hcylZ (hpc hp))).symm
          refine Or.inr (Or.inr ⟨p, ⟨hp, ?_⟩, hpχ⟩)
          rintro ⟨p', hp', rfl⟩
          exact hx ⟨p', hp', hpχ⟩
        · refine Or.inl ⟨⟨i, s, (hrev i s hxc).symm⟩, ?_⟩
          rw [cylinder_eq_cyl hρ0]
          exact fun hmem => hxc ((mem_image_iff_val hcχ hcylZ).2 hmem)
      · exact Or.inr (Or.inl hx)
    · rintro (⟨⟨i, s, rfl⟩, hx⟩ | hx | ⟨p, ⟨hp, hpb⟩, hpe⟩)
      · rw [cylinder_eq_cyl hρ0] at hx
        have hx34 : β i (s, 0) ∉ c '' cyl (Icc (-(34 * μ)) (34 * μ)) ρ := fun hmem =>
          hx ((mem_image_iff_val hcχ hcylZ).1 (image_mono hsub34 hmem))
        refine Or.inl ⟨⟨i, s, hid i s 0 (by simp) hx34⟩, ?_⟩
        rintro ⟨p, hp, hpe⟩
        exact hx ⟨(8 * μ) • p, hsub34 (hcube hp), hpe⟩
      · exact Or.inr hx
      · have hxc : x = c p :=
          Subtype.val_injective (by rw [hcχ p (hcylZ (hpc hp))]; exact hpe.symm)
        have h1 : c p ∈ {x : U | ∃ i s, b₀ i (s, 0) = x} ∩ c '' cyl (Icc (-δ) δ) ρ := by
          rw [hcor]
          exact ⟨p, hp, rfl⟩
        obtain ⟨i, s, his⟩ := h1.1
        refine Or.inl ⟨⟨i, s, his.trans hxc.symm⟩, ?_⟩
        rintro ⟨p', hp', hpe'⟩
        exact hpb ⟨p', hp', hχi (hcyl34 (hcube hp')) (hcylZ (hpc hp)) (hpe'.trans hpe.symm)⟩
  · -- the relation
    rw [hmkT, hN, hC, ← hmk, smul_add, smul_smul, smul_smul]
    congr 2
    · rw [← Units.val_mul, ← pow_add]
    · rw [mul_sub, mul_one, ← Units.val_mul]
      congr 2
      rw [mul_inv_eq_iff_eq_mul, ← pow_add]

/-- (L2), existential form, with the cores of the bands.  `χ` is a chart on the open
`Z ⊇ cylinder δ ρ` with values in `U`; `L` has the band family `β` whose bands `i₁`, `i₂` run
through the cylinder as the two straight strips (lengthwise windows); if both strips lie on one
band they show the same side; `LT` is `L` with the straight pair replaced by the twisted pair.
Then the link `Le` with the turn-backs `turnBacks h w μ δ` exists, with a band family `β'` in
which every lengthwise window of `β` outside `χ '' cylinder (34 μ) ρ` is a lengthwise window
(with the stated relation of the orientations) and whose cores are the cores of `β` outside
`χ '' cylinder δ ρ` together with the image of the centre lines `turnBackCores h μ δ` of the
turn-backs, and `[LT] = A⁸ [L] + (A⁶ - A²) [Le]`. -/
theorem SkeinModule.exists_mk_twistedPair_eq_opens_cores
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (R : Type*) [CommRing R] (A : Rˣ)
    (hA₁ : IsUnit ((A : R) ^ 4 - 1)) (hA₂ : IsUnit ((A : R) ^ 4 + 1))
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiffOn ℝ ∞ χ Z)
    (hχU : MapsTo χ Z (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z)
    {h w a μ δ ρ : ℝ} (hw : 0 < w) (hwh : w < h) (hρ : h + w < ρ) (ha : 0 < a) (haδ : a < δ)
    (hμ : 0 < μ) (hμw : μ ≤ 2 * w) (hμh : 40 * μ ≤ h) (hμδ : 35 * μ ≤ δ)
    (hcyl : cylinder δ ρ ⊆ Z)
    {L LT : FramedLink (𝓡 3) U} {n : ℕ} {β : Fin n → ℝ × ℝ → U} (hβ : IsBandFamily (𝓡 3) β)
    (hL : (L : Set U) = bandSet β)
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (he₁ : |e₁| = 1) (hc₂ : c₂ ≠ 0)
    (he₂ : |e₂| = 1)
    (hwin₁ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      (β i₁ (t₁ + c₁ * t, e₁ * s) : EuclideanSpace ℝ (Fin 3)) = χ (TwoStrand.strip h w (t, s)))
    (hwin₂ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      (β i₂ (t₂ + c₂ * t, e₂ * s) : EuclideanSpace ℝ (Fin 3)) =
        χ (TwoStrand.strip (-h) w (t, s)))
    (hside : i₁ = i₂ → 0 < c₁ * e₁ * (c₂ * e₂))
    (hin : Subtype.val '' (L : Set U) ∩ χ '' cylinder δ ρ = χ '' straightPair h w δ)
    (hinT : Subtype.val '' (LT : Set U) ∩ χ '' cylinder δ ρ = χ '' twistedPair h w a δ)
    (hout : Subtype.val '' (L : Set U) \ χ '' cylinder δ ρ =
      Subtype.val '' (LT : Set U) \ χ '' cylinder δ ρ) :
    ∃ (Le : FramedLink (𝓡 3) U) (n' : ℕ) (β' : Fin n' → ℝ × ℝ → U), IsBandFamily (𝓡 3) β' ∧
      (Le : Set U) = bandSet β' ∧
      Subtype.val '' (Le : Set U) =
        (Subtype.val '' (L : Set U) \ χ '' cylinder δ ρ) ∪ χ '' turnBacks h w μ δ ∧
      (∀ (i : Fin n) (t₀ c₀ e τ₁ τ₂ : ℝ), c₀ ≠ 0 → |e| = 1 → τ₁ ≤ τ₂ →
        (∀ t ∈ Icc τ₁ τ₂, ∀ s ∈ Icc (-1 : ℝ) 1,
          (β i (t₀ + c₀ * t, e * s) : EuclideanSpace ℝ (Fin 3)) ∉ χ '' cylinder (34 * μ) ρ) →
        ∃ (i' : Fin n') (t₀' c₀' e' : ℝ), c₀' ≠ 0 ∧ |e'| = 1 ∧
          (∀ t ∈ Icc τ₁ τ₂, ∀ s ∈ Icc (-1 : ℝ) 1,
            β' i' (t₀' + c₀' * t, e' * s) = β i (t₀ + c₀ * t, e * s)) ∧
          0 < c₀' * e' * (c₀ * e) *
            (if i = i₁ then c₁ * e₁ else if i = i₂ then c₂ * e₂ else 1)) ∧
      (∀ x : U, (∃ i s, β' i (s, 0) = x) ↔
        ((∃ i s, β i (s, 0) = x) ∧ (x : EuclideanSpace ℝ (Fin 3)) ∉ χ '' cylinder δ ρ) ∨
          (x : EuclideanSpace ℝ (Fin 3)) ∈ χ '' turnBackCores h μ δ) ∧
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A LT =
        ((A ^ 8 : Rˣ) : R) •
            SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L +
          (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) •
            SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A Le := by
  classical
  -- the side that each band shows in its window
  obtain ⟨X, hX⟩ : ∃ X : Fin n → ℝ,
      X = fun i => if i = i₁ then c₁ * e₁ else if i = i₂ then c₂ * e₂ else 1 := ⟨_, rfl⟩
  have he₁0 : e₁ ≠ 0 := by
    rintro rfl
    simp at he₁
  have he₂0 : e₂ ≠ 0 := by
    rintro rfl
    simp at he₂
  have hX₁ : X i₁ = c₁ * e₁ := by
    rw [hX]
    exact if_pos rfl
  have hX₂ : speedSign (X i₂) = speedSign (c₂ * e₂) := by
    by_cases h12 : i₂ = i₁
    · have h1 : X i₂ = c₁ * e₁ := by
        rw [hX]
        exact if_pos h12
      rw [h1]
      exact speedSign_eq_of_mul_pos (hside h12.symm)
    · have h1 : X i₂ = c₂ * e₂ := by
        rw [hX]
        show (if i₂ = i₁ then c₁ * e₁ else if i₂ = i₂ then c₂ * e₂ else 1) = _
        rw [if_neg h12, if_pos rfl]
      rw [h1]
  have hX0 : ∀ i, X i ≠ 0 := fun i => by
    rw [hX]
    show (if i = i₁ then c₁ * e₁ else if i = i₂ then c₂ * e₂ else 1) ≠ 0
    split_ifs
    · exact mul_ne_zero hc₁ he₁0
    · exact mul_ne_zero hc₂ he₂0
    · exact one_ne_zero
  -- turn over the bands that show the lower side
  have hd : ∀ i, speedSign (X i) = 1 ∨ speedSign (X i) = -1 := fun i => speedSign_eq_or _
  have hdd : ∀ i, speedSign (X i) * speedSign (X i) = 1 := fun i => speedSign_mul_self _
  have hdabs : ∀ i, |speedSign (X i)| = 1 := fun i => by
    rcases hd i with h | h <;> rw [h] <;> simp
  have hdpos : ∀ x : ℝ, x ≠ 0 → 0 < speedSign x * x := fun x hx => by
    have h1 := speedSign_mul_abs x
    have h2 := speedSign_mul_self x
    have h3 : speedSign x * x = |x| := by
      calc speedSign x * x = speedSign x * (speedSign x * |x|) := by rw [h1]
        _ = |x| := by rw [← mul_assoc, h2, one_mul]
    rw [h3]
    exact abs_pos.2 hx
  have hflip : ∀ (i : Fin n) (a b : ℝ),
      ((1 : ℝ) * a, speedSign (X i) * (speedSign (X i) * b)) = (a, b) := fun i a b => by
    rw [one_mul, ← mul_assoc, hdd, one_mul]
  have hβ₀ := hβ.mulSigns (ε := fun _ => 1) (δ := fun i => speedSign (X i))
    (fun _ => Or.inl rfl) hd
  have hset := bandSet_mulSigns β (ε := fun _ => 1) (δ := fun i => speedSign (X i))
    (fun _ => Or.inl rfl) hd
  have habs₁ : |speedSign (X i₁) * e₁| = 1 := by rw [abs_mul, hdabs, he₁, one_mul]
  have habs₂ : |speedSign (X i₂) * e₂| = 1 := by rw [abs_mul, hdabs, he₂, one_mul]
  have hup₁ : 0 < c₁ * (speedSign (X i₁) * e₁) := by
    rw [hX₁]
    calc (0 : ℝ) < speedSign (c₁ * e₁) * (c₁ * e₁) := hdpos _ (mul_ne_zero hc₁ he₁0)
      _ = c₁ * (speedSign (c₁ * e₁) * e₁) := by ring
  have hup₂ : 0 < c₂ * (speedSign (X i₂) * e₂) := by
    rw [hX₂]
    calc (0 : ℝ) < speedSign (c₂ * e₂) * (c₂ * e₂) := hdpos _ (mul_ne_zero hc₂ he₂0)
      _ = c₂ * (speedSign (c₂ * e₂) * e₂) := by ring
  have hwin₁' : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      ((fun i (p : ℝ × ℝ) => β i ((1 : ℝ) * p.1, speedSign (X i) * p.2)) i₁
        (t₁ + c₁ * t, speedSign (X i₁) * e₁ * s) : EuclideanSpace ℝ (Fin 3)) =
        χ (TwoStrand.strip h w (t, s)) := fun t ht s hs => by
    show (β i₁ ((1 : ℝ) * (t₁ + c₁ * t), speedSign (X i₁) * (speedSign (X i₁) * e₁ * s)) :
      EuclideanSpace ℝ (Fin 3)) = _
    rw [mul_assoc, hflip]
    exact hwin₁ t ht s hs
  have hwin₂' : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      ((fun i (p : ℝ × ℝ) => β i ((1 : ℝ) * p.1, speedSign (X i) * p.2)) i₂
        (t₂ + c₂ * t, speedSign (X i₂) * e₂ * s) : EuclideanSpace ℝ (Fin 3)) =
        χ (TwoStrand.strip (-h) w (t, s)) := fun t ht s hs => by
    show (β i₂ ((1 : ℝ) * (t₂ + c₂ * t), speedSign (X i₂) * (speedSign (X i₂) * e₂ * s)) :
      EuclideanSpace ℝ (Fin 3)) = _
    rw [mul_assoc, hflip]
    exact hwin₂ t ht s hs
  obtain ⟨Le, n', β', hβ', hLe, hcar, hpers, hcores, hmk⟩ :=
    SkeinModule.exists_mk_twistedPair_eq_opens_of_pos U R A hA₁ hA₂ hZ hχ hχU hχdet hχi hw hwh
      hρ ha haδ hμ hμw hμh hμδ hcyl hβ₀ (hL.trans hset.symm) hc₁ habs₁ hc₂ habs₂ hup₁ hup₂
      hwin₁' hwin₂' hin hinT hout
  -- turning a band over does not move its core
  have hcore₀ : ∀ x : U,
      (∃ i s, (fun i (p : ℝ × ℝ) => β i ((1 : ℝ) * p.1, speedSign (X i) * p.2)) i (s, 0) = x) ↔
        ∃ i s, β i (s, 0) = x := fun x => by
    simp only [one_mul, mul_zero]
  refine ⟨Le, n', β', hβ', hLe, hcar, ?_, fun x => (hcores x).trans (by rw [hcore₀ x]), hmk⟩
  -- the windows of `β` are windows of the turned family, with the side changed by the sign
  intro i t₀ c₀ e τ₁ τ₂ hc₀ he hτ hnot
  obtain ⟨i', t₀', c₀', e', hc₀', he', hwin, hpos⟩ :=
    hpers i t₀ c₀ (speedSign (X i) * e) τ₁ τ₂ hc₀ (by rw [abs_mul, hdabs, he, one_mul]) hτ
      (fun t ht s hs => by
        show (β i ((1 : ℝ) * (t₀ + c₀ * t), speedSign (X i) * (speedSign (X i) * e * s)) :
          EuclideanSpace ℝ (Fin 3)) ∉ _
        rw [mul_assoc, hflip]
        exact hnot t ht s hs)
  refine ⟨i', t₀', c₀', e', hc₀', he', fun t ht s hs => ?_, ?_⟩
  · rw [hwin t ht s hs]
    show β i ((1 : ℝ) * (t₀ + c₀ * t), speedSign (X i) * (speedSign (X i) * e * s)) = _
    rw [mul_assoc, hflip]
  · have hXi : (if i = i₁ then c₁ * e₁ else if i = i₂ then c₂ * e₂ else 1) = X i := by
      rw [hX]
    have key : c₀' * e' * (c₀ * e) * X i =
        c₀' * e' * (c₀ * (speedSign (X i) * e)) * (speedSign (X i) * X i) := by
      linear_combination (-(c₀' * e' * c₀ * e * X i)) * hdd i
    rw [hXi, key]
    exact mul_pos hpos (hdpos _ (hX0 i))

/-- (L2), existential form.  `χ` is a chart on the open `Z ⊇ cylinder δ ρ` with values in `U`;
`L` has the band family `β` whose bands `i₁`, `i₂` run through the cylinder as the two straight
strips (lengthwise windows); if both strips lie on one band they show the same side; `LT` is
`L` with the straight pair replaced by the twisted pair.  Then the link `Le` with the
turn-backs `turnBacks h w μ δ` (tips at `|p 0| = 8 μ + μ / 2`, legs thin up to
`|p 0| = 33 μ`) exists, with a band family `β'` in which every lengthwise window of `β` outside
`χ '' cylinder (34 μ) ρ` is a lengthwise window (with the stated relation of the
orientations), and `[LT] = A⁸ [L] + (A⁶ - A²) [Le]`. -/
theorem SkeinModule.exists_mk_twistedPair_eq_opens
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (R : Type*) [CommRing R] (A : Rˣ)
    (hA₁ : IsUnit ((A : R) ^ 4 - 1)) (hA₂ : IsUnit ((A : R) ^ 4 + 1))
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiffOn ℝ ∞ χ Z)
    (hχU : MapsTo χ Z (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z)
    {h w a μ δ ρ : ℝ} (hw : 0 < w) (hwh : w < h) (hρ : h + w < ρ) (ha : 0 < a) (haδ : a < δ)
    (hμ : 0 < μ) (hμw : μ ≤ 2 * w) (hμh : 40 * μ ≤ h) (hμδ : 35 * μ ≤ δ)
    (hcyl : cylinder δ ρ ⊆ Z)
    {L LT : FramedLink (𝓡 3) U} {n : ℕ} {β : Fin n → ℝ × ℝ → U} (hβ : IsBandFamily (𝓡 3) β)
    (hL : (L : Set U) = bandSet β)
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (he₁ : |e₁| = 1) (hc₂ : c₂ ≠ 0)
    (he₂ : |e₂| = 1)
    (hwin₁ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      (β i₁ (t₁ + c₁ * t, e₁ * s) : EuclideanSpace ℝ (Fin 3)) = χ (TwoStrand.strip h w (t, s)))
    (hwin₂ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      (β i₂ (t₂ + c₂ * t, e₂ * s) : EuclideanSpace ℝ (Fin 3)) =
        χ (TwoStrand.strip (-h) w (t, s)))
    (hside : i₁ = i₂ → 0 < c₁ * e₁ * (c₂ * e₂))
    (hin : Subtype.val '' (L : Set U) ∩ χ '' cylinder δ ρ = χ '' straightPair h w δ)
    (hinT : Subtype.val '' (LT : Set U) ∩ χ '' cylinder δ ρ = χ '' twistedPair h w a δ)
    (hout : Subtype.val '' (L : Set U) \ χ '' cylinder δ ρ =
      Subtype.val '' (LT : Set U) \ χ '' cylinder δ ρ) :
    ∃ (Le : FramedLink (𝓡 3) U) (n' : ℕ) (β' : Fin n' → ℝ × ℝ → U), IsBandFamily (𝓡 3) β' ∧
      (Le : Set U) = bandSet β' ∧
      Subtype.val '' (Le : Set U) =
        (Subtype.val '' (L : Set U) \ χ '' cylinder δ ρ) ∪ χ '' turnBacks h w μ δ ∧
      (∀ (i : Fin n) (t₀ c₀ e τ₁ τ₂ : ℝ), c₀ ≠ 0 → |e| = 1 → τ₁ ≤ τ₂ →
        (∀ t ∈ Icc τ₁ τ₂, ∀ s ∈ Icc (-1 : ℝ) 1,
          (β i (t₀ + c₀ * t, e * s) : EuclideanSpace ℝ (Fin 3)) ∉ χ '' cylinder (34 * μ) ρ) →
        ∃ (i' : Fin n') (t₀' c₀' e' : ℝ), c₀' ≠ 0 ∧ |e'| = 1 ∧
          (∀ t ∈ Icc τ₁ τ₂, ∀ s ∈ Icc (-1 : ℝ) 1,
            β' i' (t₀' + c₀' * t, e' * s) = β i (t₀ + c₀ * t, e * s)) ∧
          0 < c₀' * e' * (c₀ * e) *
            (if i = i₁ then c₁ * e₁ else if i = i₂ then c₂ * e₂ else 1)) ∧
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A LT =
        ((A ^ 8 : Rˣ) : R) •
            SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L +
          (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) •
            SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A Le := by
  obtain ⟨Le, n', β', hβ', hLe, hcar, hpers, -, hmk⟩ :=
    SkeinModule.exists_mk_twistedPair_eq_opens_cores U R A hA₁ hA₂ hZ hχ hχU hχdet hχi hw hwh hρ
      ha haδ hμ hμw hμh hμδ hcyl hβ hL hc₁ he₁ hc₂ he₂ hwin₁ hwin₂ hside hin hinT hout
  exact ⟨Le, n', β', hβ', hLe, hcar, hpers, hmk⟩

end Skein
