import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.SquareReplacement
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Meridian
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.BandCorner
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.BandStraighten

/-!
# A slide at a site is a smoothing

The upper branch at a crossing site and the near copy of the lower one cross once. The link
smoothed at that crossing with its directions, by corners in the band of the site, is carried onto
any link banded along that band by an ambient isotopy.

## Main results

* `Canon.SpatialFramedLink.CrossingSite.eventually_exists_bandCorners`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

open BandAxes Skein.Slide

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The turn of the band is odd. -/
private lemma turn_neg (x : ℝ) : turn (-x) = -turn x := by
  linarith [neg_turn x, neg_turn (-x), roundSign_neg (1 / 2) x]

private lemma bandPlane_crossingBand (p : ℝ × ℝ) (κ : ℝ) (z : ℂ) :
    bandPlane (crossingBand p κ) z =
      !₂[p.1 + κ * z.im, p.2 + turn z.re * (κ * z.im), -z.re] := by
  rw [bandPlane, crossingBand_apply]
  ext k
  fin_cases k <;> simp [UnknotTube.point]

/-- The standard arc, run from the side `x = -1` in unit time. -/
private lemma image_cornerArc :
    (fun s : ℝ => cornerArc (2 - 4 * s)) '' Icc 0 1 = cornerArc '' Icc (-2) 2 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, ⟨h0, h1⟩, rfl⟩
    exact ⟨2 - 4 * s, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro _ ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨(2 - t) / 4, ⟨by linarith, by linarith⟩, by
      simp only; congr 1; ring⟩

private lemma deriv_roundAbs_neg_two :
    deriv (roundAbs 1) (-2) = -deriv (roundAbs 1) 2 := by
  have h := congrArg (fun f : ℝ → ℝ => deriv f 2) (funext (roundAbs_neg 1))
  simp only [deriv_comp_neg] at h
  linarith

namespace SpatialFramedLink.CrossingSite

variable {L : SpatialFramedLink} {i j : Fin L.numComponents} {p : ℝ × ℝ} {r ε : ℝ}

/-- For small bands, corners in the band at the crossing of the upper branch with the copy give a
link onto which every link banded along the band is carried by an ambient isotopy, still on the
other components and on the component banded away from the site, which there miss the square. -/
theorem eventually_exists_bandCorners (hs : L.CrossingSite i j p r) (hε : 0 < ε) (hεr : ε < r)
    (h : L.toLink.IsExtraCurve (L.pushOff j ε)) (hg : (L.toLink.snoc h).IsGeneric)
    {P : Bool → Fin (L.toLink.snoc h).numComponents × ℝ}
    (hf : SameParam (P false) (i.castSucc, hs.upper - ε))
    (ht : SameParam (P true) (Fin.last _, hs.lower)) :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∃ K : Link.CornerData (L.toLink.snoc h) P,
      ∀ L' : Link, K.IsSquareReplacement L' K.corner →
      ∀ (B : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin B.numComponents),
        L.IsBandedAlong B e i j ε (crossingBand (p.1 - ε, p.2 - ε) κ) →
        ∃ θ : AmbientIsotopy, θ.toFun 1 '' B.toLink.image = L'.image ∧
          ∀ k t, (k ≠ i ∨ (ε + r) / 2 ≤ ‖L.toLink.shadow k t - p‖) →
            θ.toFun 1 (L.curve k t) = L.curve k t ∧ L.toLink.shadow k t ∉ K.square := by
  have hcur : ∀ k, (L.toLink.snoc h).curve k.castSucc = L.curve k := fun k => by simp [Link.snoc]
  have hlast : (L.toLink.snoc h).curve (Fin.last _) = L.pushOff j ε := by simp [Link.snoc]
  -- the branches
  have hup : ∀ y, |y| ≤ r - ε → (L.toLink.snoc h).curve (P false).1 ((P false).2 + y) =
      !₂[p.1 - ε + y, p.2 - ε + y, 1] := by
    intro y hy
    obtain ⟨e1, k, hk⟩ := hf
    obtain ⟨y0, y1⟩ := abs_le.1 hy
    simp only at e1 hk
    rw [e1, hcur, show (P false).2 + y = hs.upper + (y - ε) + (-k : ℤ) by push_cast; linarith,
      L.curve_add_int, (hs.upper_eq _ (abs_le.2 ⟨by linarith, by linarith⟩)).1]
    ext m
    fin_cases m <;> simp <;> ring
  have hlow : ∀ y, |y| ≤ r - ε → (L.toLink.snoc h).curve (P true).1 ((P true).2 + y) =
      !₂[p.1 - ε - y, p.2 - ε + y, -1] := by
    intro y hy
    obtain ⟨e1, k, hk⟩ := ht
    simp only at e1 hk
    obtain ⟨c1, c2⟩ := hs.lower_eq y (by linarith)
    rw [e1, show (P true).2 + y = hs.lower + y + (-k : ℤ) by push_cast; linarith]
    have hper := ((L.toLink.snoc h).periodic (Fin.last _)).int_mul (-k) (hs.lower + y)
    rw [mul_one] at hper
    erw [hper, hlast]
    rw [pushOff, c1, c2]
    ext m
    fin_cases m <;> simp <;> ring
  have h0 : |(0 : ℝ)| ≤ r - ε := by simp; linarith
  have hmeet : (L.toLink.snoc h).shadow (P true).1 (P true).2 =
      (L.toLink.snoc h).shadow (P false).1 (P false).2 := by
    have a := hlow 0 h0
    have b := hup 0 h0
    rw [add_zero] at a b
    simp [Link.shadow, a, b]
  have hne : ¬ SameParam (P true) (P false) := fun e =>
    (Fin.castSucc_lt_last i).ne (((SameParam.symm ht).trans (e.trans hf)).1).symm
  have hsmall : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ b : Bool,
      4 * κ < Link.pieceLength (.inr b : (L.toLink.snoc h).Piece P) := by
    refine eventually_all.2 fun b => Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
      (by simpa using Link.pieceLength_pos (.inr b : (L.toLink.snoc h).Piece P))
  have hscale : Tendsto (fun κ : ℝ => 2 * κ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
      exact mul_pos two_pos hκ
  filter_upwards [hscale.eventually ((hg.eventually_crossingChart hne hmeet).and hsmall),
    Ioo_mem_nhdsGT (show 0 < (r - ε) / 6 by linarith), self_mem_nhdsWithin] with κ
    ⟨⟨hinj, htrans, haxes⟩, hlen⟩ hκr (hκ : 0 < κ)
  have hκ2 : 2 * κ ≤ r - ε := by linarith [hκr.2]
  obtain ⟨A, ρ, hA, hρ, hA0, hAle, hAl, hAr, hAt, himg⟩ := exists_bandProfile hκ
  let K : Link.CornerData (L.toLink.snoc h) P := ⟨2 * κ, A, ρ, by linarith, hlen, hne, hmeet, hA,
    hρ, hA0,
    hAle,
    hAl, hAr, hinj, htrans, haxes⟩
  refine ⟨K, fun L' hL' B e hB => ?_⟩
  set φ := crossingBand (p.1 - ε, p.2 - ε) κ
  -- the corners lie in the plane of the band
  have hmid : ∀ t ∈ Icc (-2 : ℝ) 2, ∀ x : ℝ, x = κ * roundAbs 1 t * -turn (roundSign 1 t) →
      |A x| ≤ r - ε ∧ |x - A x| ≤ r - ε := by
    intro t ht x hx
    have hx' : |x| ≤ 2 * κ := abs_le.2 (himg ▸ ⟨t, ht, hx.symm⟩ : x ∈ Icc (-(2 * κ)) (2 * κ))
    obtain ⟨a1, a2, a3⟩ := hAle x
    obtain ⟨a4, a5⟩ := a3 hx'
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hcorner : ∀ t ∈ Icc (-2 : ℝ) 2,
      K.corner false (κ * roundAbs 1 t * -turn (roundSign 1 t)) = bandPlane φ (cornerArc t) ∧
      K.corner true (κ * roundAbs 1 t * -turn (roundSign 1 t)) =
        bandPlane φ (flipHalf (-1) (cornerArc (-t))) := by
    intro t ht
    set x := κ * roundAbs 1 t * -turn (roundSign 1 t) with hx
    obtain ⟨hP, hQ⟩ := hmid t ht x hx
    obtain ⟨eA, eρ⟩ := hAt t
    have a0 := hlow 0 h0
    have b0 := hup 0 h0
    rw [add_zero] at a0 b0
    simp only [φ, bandPlane_crossingBand]
    constructor
    · show (L.toLink.snoc h).curve (P true).1 ((P true).2 + A x) +
          (L.toLink.snoc h).curve (P false).1 ((P false).2 + (x - A x)) -
        ((1 - ρ x) • (L.toLink.snoc h).curve (P false).1 (P false).2 +
          ρ x • (L.toLink.snoc h).curve (P true).1 (P true).2) = _
      rw [hlow _ hP, hup _ hQ, a0, b0, eA, eρ]
      ext m
      fin_cases m <;> simp [turn_neg, hx] <;> ring
    · show (L.toLink.snoc h).curve (P false).1 ((P false).2 + A x) +
          (L.toLink.snoc h).curve (P true).1 ((P true).2 + (x - A x)) -
        ((1 - ρ x) • (L.toLink.snoc h).curve (P true).1 (P true).2 +
          ρ x • (L.toLink.snoc h).curve (P false).1 (P false).2) = _
      rw [hup _ hP, hlow _ hQ, a0, b0, eA, eρ]
      ext m
      fin_cases m <;> simp [flipHalf, roundSign_neg, roundAbs_neg, hx] <;> ring
  have hfalse : K.corner false '' Icc (-(2 * κ)) (2 * κ) =
      bandPlane φ '' (cornerArc '' Icc (-2) 2) := by
    rw [← himg, image_image, image_image]
    exact image_congr fun t ht => (hcorner t ht).1
  have htrue : K.corner true '' Icc (-(2 * κ)) (2 * κ) =
      bandPlane φ '' (flipHalf (-1) '' (cornerArc '' Icc (-2) 2)) := by
    rw [← himg, image_image, image_image, image_image]
    rw [image_congr fun t ht => (hcorner t ht).2]
    refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨t, ht, rfl⟩ <;>
      exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩
  -- over the square the link meets just the two sides
  have H := hB.isBandSum
  obtain ⟨-, -, -, -, -, hsame, havoid, h1, h2, -, -, hins, -⟩ := hB
  have hsquare : ∀ x ∈ (L.toLink.snoc h).image, (x 0, x 1) ∈ K.square ↔ x ∈ φ '' bandCube := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨t, rfl⟩ := hk
    constructor
    · rintro ⟨u, hu, e'⟩
      obtain ⟨hu1, hu2⟩ := hu
      rcases haxes u ⟨hu1, hu2⟩ (k, t) e'.symm with ⟨h0', hs'⟩ | ⟨h0', hs'⟩
      · have hu1' : |u.1| ≤ 2 * κ := abs_le.2 hu1
        refine ⟨bandSideEnd 1 (-u.1 / κ), fun m => ?_, ?_⟩
        · fin_cases m <;> simp [bandSideEnd, abs_div, abs_of_pos hκ, div_le_iff₀ hκ, hu1']
        · have := (L.toLink.snoc h).curve_eq_of_sameParam hs'
          simp only at this
          rw [← this, hlow _ (hu1'.trans hκ2)]; simp only [φ]
          rw [crossingBand_lower _ _ (by simp [bandSideEnd])]
          ext m
          fin_cases m <;> simp [bandSideEnd] <;> field_simp <;> ring
      · have hu2' : |u.2| ≤ 2 * κ := abs_le.2 hu2
        refine ⟨bandSideEnd (-1) (u.2 / κ), fun m => ?_, ?_⟩
        · fin_cases m <;> simp [bandSideEnd, abs_div, abs_of_pos hκ, div_le_iff₀ hκ, hu2']
        · have := (L.toLink.snoc h).curve_eq_of_sameParam hs'
          simp only at this
          rw [← this, hup _ (hu2'.trans hκ2)]; simp only [φ]
          rw [crossingBand_upper _ _ (by simp [bandSideEnd])]
          ext m
          fin_cases m <;> simp [bandSideEnd] <;> field_simp
    · rintro ⟨q, hq, e'⟩
      have key : q ∈ bandSide (-1) ∨ q ∈ bandSide 1 := by
        cases k using Fin.lastCases with
        | last =>
          rw [hlast] at e'
          exact .inr (h2 ▸ ⟨⟨t, e'.symm⟩, hq⟩)
        | cast k =>
          rw [hcur] at e'
          by_cases hk : k = i
          · subst hk
            exact .inl (h1 ▸ ⟨⟨t, e'.symm⟩, hq⟩)
          · exact absurd ⟨q, hq, e'⟩ (disjoint_left.1 (havoid k hk) (mem_range_self t))
      rw [← e']
      rcases key with hq' | hq'
      · have hy : |κ * q 1| ≤ 2 * κ := by
          rw [abs_mul, abs_of_pos hκ]
          nlinarith [hq'.2.1]
        refine ⟨(0, κ * q 1), ⟨⟨by simp [K]; linarith, by simp [K]; linarith⟩, abs_le.1 hy⟩, ?_⟩
        simp only [φ]
        rw [Link.crossingChart_snd hmeet, crossingBand_upper _ _ hq'.1, hq'.2.2]
        simp [Link.shadow, hup _ (hy.trans hκ2)]
      · have hy : |-(κ * q 1)| ≤ 2 * κ := by
          rw [abs_neg, abs_mul, abs_of_pos hκ]
          nlinarith [hq'.2.1]
        refine ⟨(-(κ * q 1), 0), ⟨abs_le.1 hy, ⟨by simp [K]; linarith, by simp [K]; linarith⟩⟩, ?_⟩
        simp only [φ]
        rw [Link.crossingChart_fst, crossingBand_lower _ _ hq'.1, hq'.2.2]
        simp [Link.shadow, hlow _ (hy.trans hκ2)]
        ring
  -- the other components stay away from the band
  have hd' : ∀ s, HasDerivAt (fun s : ℝ => cornerArc (2 - 4 * s))
      ((-4 : ℝ) • deriv cornerArc (2 - 4 * s)) s := fun s =>
    (contDiff_cornerArc.differentiable (by simp) _).hasDerivAt.scomp s
      (by simpa using ((hasDerivAt_id s).const_mul 4).const_sub 2)
  set S := ⋃ k : {k : Fin L.numComponents // k ≠ i}, range (L.curve k.1)
  have hS : IsClosed S := isClosed_iUnion_of_finite fun k => (L.isFramedLoop k.1).isClosed_range
  have hSd : Disjoint S (φ '' bandCube) := disjoint_iUnion_left.2 fun k => havoid k.1 k.2
  obtain ⟨θ, hθ, hfix⟩ := H.exists_ambientIsotopy_image_eq (fun q hq hm => (hins ⟨hm, hq⟩).1) hS hSd
    (v := fun s => cornerArc (2 - 4 * s))
    (contDiff_cornerArc.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
    (fun s _ => by
      rw [(hd' s).deriv]; exact smul_ne_zero (by norm_num) (deriv_cornerArc_ne_zero _))
    (fun s _ t _ e => by linarith [cornerArc_injective e])
    (by rw [cornerArc_of_ge (by norm_num)]; apply Complex.ext <;> norm_num)
    (by rw [cornerArc_of_le (by norm_num)]; apply Complex.ext <;> norm_num)
    (fun s hs => cornerArc_mem (abs_lt.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩))
    (by
      rw [(hd' 0).deriv]
      simpa [deriv_cornerArc] using
        (deriv_roundAbs_pos one_pos (show (0 : ℝ) < 2 by norm_num)).ne')
    (by
      rw [(hd' 1).deriv]
      norm_num [deriv_cornerArc, deriv_roundAbs_neg_two,
        (deriv_roundAbs_pos one_pos (show (0 : ℝ) < 2 by norm_num)).ne'])
    (by
      filter_upwards [Ico_mem_nhdsGE (show (0 : ℝ) < 1 / 4 by norm_num)] with s hs
      rw [cornerArc_of_ge (by linarith [hs.2])])
    (by
      filter_upwards [Ioc_mem_nhdsLE (show (3 / 4 : ℝ) < 1 by norm_num)] with s hs
      rw [cornerArc_of_le (by linarith [hs.1])])
  refine ⟨θ, ?_, fun k t hkt => ?_⟩
  swap
  · -- such a point is off the band, so it stays, and so is off the square
    have hsq' : L.curve k t ∉ φ '' bandCube →
        L.toLink.shadow k t ∉ K.square := fun hx hsq' =>
      hx ((hsquare _ (mem_iUnion.2 ⟨k.castSucc, t, congrFun (hcur k) t⟩)).1 hsq')
    by_cases hk : k = i
    · subst hk
      have hfar := hkt.resolve_left fun h' => h' rfl
      have hx : L.curve k t ∉ φ '' bandCube := fun ⟨q, hq, e'⟩ => by
        obtain ⟨h1, -⟩ := crossingBand_near (p.1 - ε, p.2 - ε) hκ.le hq
        rw [show crossingBand (p.1 - ε, p.2 - ε) κ q = L.curve k t from e'] at h1
        change ‖L.toLink.shadow k t - _‖ ≤ _ at h1
        have h3 := norm_sub_le_norm_sub_add_norm_sub (L.toLink.shadow k t) (p.1 - ε, p.2 - ε) p
        have h4 : ‖((p.1 - ε, p.2 - ε) : ℝ × ℝ) - p‖ = ε := by
          simp [Prod.norm_def, abs_of_pos hε]
        linarith [hκr.2]
      exact ⟨hfix _ (.inl ⟨.inl ⟨t, rfl⟩, hx⟩), hsq' hx⟩
    · exact ⟨hfix _ (.inr (mem_iUnion.2 ⟨⟨k, hk⟩, t, rfl⟩)),
        hsq' (disjoint_left.1 (havoid k hk) ⟨t, rfl⟩)⟩
  have hBimage : B.toLink.image = range (B.curve (e i)) ∪ S := by
    refine Subset.antisymm (iUnion_subset fun k => ?_)
      (union_subset (fun x hx => mem_iUnion.2 ⟨e i, hx⟩)
      (iUnion_subset fun k => ?_))
    · obtain ⟨k, rfl⟩ := e.surjective k
      by_cases hk : k = i
      · exact hk ▸ subset_union_left
      · exact ((hsame k hk).1 ▸ subset_iUnion (fun k : {k // k ≠ i} => range (L.curve k.1)) ⟨k, hk⟩
          ).trans subset_union_right
    · exact (hsame k.1 k.2).1 ▸ subset_iUnion (fun m => range (B.curve m)) (e k.1)
  have hMimage : (L.toLink.snoc h).image = range (L.curve i) ∪ range (L.pushOff j ε) ∪ S := by
    refine Subset.antisymm (iUnion_subset fun k => ?_) (union_subset (union_subset ?_ ?_)
      (iUnion_subset fun k => ?_))
    · cases k using Fin.lastCases with
      | last => rw [hlast]; exact subset_union_right.trans subset_union_left
      | cast k =>
        rw [hcur]
        by_cases hk : k = i
        · exact hk ▸ subset_union_left.trans subset_union_left
        · exact (subset_iUnion (fun k : {k // k ≠ i} => range (L.curve k.1)) ⟨k, hk⟩).trans
            subset_union_right
    · exact hcur i ▸ subset_iUnion (fun m => range ((L.toLink.snoc h).curve m)) i.castSucc
    · rintro _ ⟨t, rfl⟩
      exact mem_iUnion.2 ⟨Fin.last _, t, congrFun hlast t⟩
    · exact hcur k.1 ▸ subset_iUnion (fun m => range ((L.toLink.snoc h).curve m)) k.1.castSucc
  rw [hBimage, hθ, image_cornerArc, ← hfalse, ← htrue]
  ext x
  have hmem : ∀ y : E3, y ∈ L'.image ↔ (y ∈ (L.toLink.snoc h).image ∧ y ∉ φ '' bandCube) ∨
      ∃ b t, |t| ≤ 2 * κ ∧ K.corner b t = y := fun y => by
    have := hL'.mem_iff y
    simp only [Link.image, mem_iUnion, mem_range] at *
    rw [this]
    refine or_congr_left (and_congr_right fun hy => not_congr (hsquare y ?_))
    simpa [Link.image] using hy
  rw [hmem, hMimage]
  constructor
  · rintro ((⟨hx, hn⟩ | hx) | ⟨t, ht', rfl⟩ | ⟨t, ht', rfl⟩)
    · exact .inl ⟨.inl hx, hn⟩
    · exact .inl ⟨.inr hx, disjoint_left.1 hSd hx⟩
    · exact .inr ⟨false, t, abs_le.2 ht', rfl⟩
    · exact .inr ⟨true, t, abs_le.2 ht', rfl⟩
  · rintro (⟨hx | hx, hn⟩ | ⟨b, t, ht', rfl⟩)
    · exact .inl (.inl ⟨hx, hn⟩)
    · exact .inl (.inr hx)
    · cases b
      · exact .inr (.inl ⟨t, abs_le.1 ht', rfl⟩)
      · exact .inr (.inr ⟨t, abs_le.1 ht', rfl⟩)

end SpatialFramedLink.CrossingSite

end Canon

end
