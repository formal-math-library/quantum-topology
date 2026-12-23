import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Family
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Reparameterised
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.WideSite

/-!
# Band sums at a wide crossing site

At a wide crossing site the upper component and a push of the lower one are the sides of the band
of the crossing, moved diagonally by the length of the push, at all small sizes. These bands with
their annuli form one family, so a band sum along the large band at the origin is a slide at the
site in the sense of `IsOrientedSlideAt`, so also in that of `IsSlideAt`.

## Main results

* `Canon.SpatialFramedLink.WideSite.slideData`: the band data.
* `Canon.SpatialFramedLink.WideSite.isOrientedSlideAt`,
  `Canon.SpatialFramedLink.WideSite.isSlideAt`:
  a band sum at the site is a slide there.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open BandAxes Skein.Slide

namespace SpatialFramedLink

/-- A slide that keeps components and directions is a slide, also of the link with some
components reversed. -/
theorem IsOrientedSlideAt.isSlideAt {L B B' : SpatialFramedLink} {i j : Fin L.numComponents}
    {p : ℝ × ℝ} {τ : Fin L.numComponents ≃ Fin B'.numComponents}
    (h : L.IsOrientedSlideAt i j p B' τ) (hB : B.IsIsotopicUnoriented B') :
    L.IsSlideAt i j p B := by
  filter_upwards [h] with ε hε
  filter_upwards [hε] with κ ⟨B₁, e, hband, _, hiso⟩
  exact ⟨B₁, e, hB.trans (IsIsotopic.isIsotopicUnoriented ⟨_, hiso⟩), hband⟩

/-- An odd bump, the identity on `[-1/8, 1/8]` and zero outside `[-1/4, 1/4]`. -/
def siteBump (x : ℝ) : ℝ := x * Real.smoothTransition (2 - 64 * x ^ 2)

/-- The periodic function that is `t - 1/8` on `[0, 1/4]`, of slope at most `1`. -/
def siteOffset (t : ℝ) : ℝ :=
  periodicContinuation one_pos (fun u => siteBump (u - 1 / 2)) (t + 3 / 8)

/-- The change of parameter that maps `[0, 1/4]` onto the interval of radius `2κ` about
`1/8 - ε`. -/
def siteTime (κ ε t : ℝ) : ℝ := t + (16 * κ - 1) * siteOffset t - ε

lemma contDiff_siteBump : ContDiff ℝ ∞ fun u : ℝ => siteBump (u - 1 / 2) :=
  (contDiff_id.sub contDiff_const).mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))))

lemma siteBump_join : ∀ᶠ u in 𝓝 (0 : ℝ), siteBump (u + 1 - 1 / 2) = siteBump (u - 1 / 2) := by
  filter_upwards [Ioo_mem_nhds (show (-(1 / 4) : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1 / 4 by norm_num)] with u ⟨h1, h2⟩
  simp only [siteBump]
  rw [Real.smoothTransition.zero_of_nonpos (by nlinarith),
    Real.smoothTransition.zero_of_nonpos (by nlinarith), mul_zero, mul_zero]

lemma contDiff_siteOffset : ContDiff ℝ ∞ siteOffset :=
  (contDiff_periodicContinuation one_pos contDiff_siteBump siteBump_join).comp
    (contDiff_id.add contDiff_const)

lemma siteOffset_periodic : Periodic siteOffset 1 := fun t => by
  rw [siteOffset, siteOffset, show t + 1 + 3 / 8 = t + 3 / 8 + 1 by ring,
    periodicContinuation_periodic one_pos]

lemma siteOffset_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 4)) : siteOffset t = t - 1 / 8 := by
  rw [siteOffset, periodicContinuation_eq one_pos _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    siteBump, Real.smoothTransition.one_of_one_le (by nlinarith [ht.1, ht.2])]
  ring

lemma deriv_siteOffset_le (t : ℝ) : deriv siteOffset t ≤ 1 := by
  set T := Real.smoothTransition
  set p := periodicContinuation one_pos (fun u => siteBump (u - 1 / 2)) with hp
  have hper : Periodic (deriv p) 1 := fun u => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f u)
      (funext (periodicContinuation_periodic one_pos fun u => siteBump (u - 1 / 2)))
  rw [show siteOffset = fun t => p (t + 3 / 8) from rfl, deriv_comp_add_const]
  obtain ⟨u, hu, e⟩ := hper.exists_mem_Ico₀ one_pos (t + 3 / 8)
  rw [e, (periodicContinuation_eventuallyEq one_pos siteBump_join hu).deriv_eq]
  set x := u - 1 / 2
  have hin : HasDerivAt (fun u : ℝ => 2 - 64 * (u - 1 / 2) ^ 2) (-128 * x) u :=
    (((((hasDerivAt_id' u).sub_const (1 / 2)).fun_pow 2).const_mul 64).const_sub 2).congr_deriv
      (by simp [x]; ring)
  have hT := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (2 - 64 * x ^ 2)).hasDerivAt.comp u hin
  have h : HasDerivAt (fun u : ℝ => siteBump (u - 1 / 2))
      (1 * T (2 - 64 * x ^ 2) + x * (deriv T (2 - 64 * x ^ 2) * (-128 * x))) u :=
    ((hasDerivAt_id' u).sub_const (1 / 2)).fun_mul hT
  rw [h.deriv]
  have h1 : T (2 - 64 * x ^ 2) ≤ 1 := Real.smoothTransition.le_one _
  have h2 : 0 ≤ deriv T (2 - 64 * x ^ 2) := Real.smoothTransition.monotone.deriv_nonneg
  nlinarith [mul_nonneg h2 (sq_nonneg x)]

lemma siteTime_of_mem (κ ε : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 4)) :
    siteTime κ ε t = 1 / 8 + (16 * κ * (t - 1 / 8) - ε) := by
  rw [siteTime, siteOffset_of_mem ht]
  ring

lemma siteTime_origin (t : ℝ) : siteTime (1 / 16) 0 t = t := by
  simp [siteTime]

/-- The change of parameter at a site as a map of the circle. -/
def siteReparam {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 16) (ε : ℝ) : CircleReparam where
  toFun := siteTime κ ε
  smooth := (contDiff_id.add (contDiff_const.mul contDiff_siteOffset)).sub contDiff_const
  deriv_pos t := by
    have hd : HasDerivAt (siteTime κ ε) (1 + (16 * κ - 1) * deriv siteOffset t) t :=
      ((hasDerivAt_id' t).fun_add ((contDiff_siteOffset.differentiable (by simp)
        t).hasDerivAt.const_mul (16 * κ - 1))).sub_const ε
    rw [hd.deriv]
    nlinarith [deriv_siteOffset_le t]
  map_add_one t := by
    simp only [siteTime, siteOffset_periodic t]
    ring

/-- The size, the move and the length of the push for a band at a site: either the band is at the
origin, or it stays, after the move, in the band of size `1/32`. -/
structure IsSiteBand (σ κ ε r : ℝ) : Prop where
  size_pos : 0 < κ
  move_nonneg : 0 ≤ ε
  move_le : ε ≤ σ
  push_pos : 0 < r
  push_le : r ≤ σ
  fits : (ε = 0 ∧ κ ≤ 1 / 16) ∨ κ + 3 * ε ≤ 1 / 32

lemma IsSiteBand.le {σ κ ε r : ℝ} (h : IsSiteBand σ κ ε r) : κ + 3 * ε ≤ 1 / 16 := by
  rcases h.fits with ⟨rfl, h⟩ | h <;> linarith

lemma IsSiteBand.le_size {σ κ ε r : ℝ} (h : IsSiteBand σ κ ε r) : κ ≤ 1 / 16 := by
  linarith [h.le, h.move_nonneg]

/-- The pushes in the annulus of a band at a site. -/
lemma IsSiteBand.annulus_mem {σ κ ε r : ℝ} (hp : IsSiteBand σ κ ε r) {s : ℝ}
    (hs : s ∈ Icc 0 (r / (2 * κ / 5))) :
    |ε - s * (2 * κ / 5)| ≤ σ := by
  have := hp.size_pos
  have h2 : s * (2 * κ / 5) ≤ r := (le_div_iff₀ (by positivity)).1 hs.2
  rw [abs_le]
  constructor <;> nlinarith [hp.move_le, hp.push_le, hs.1, hp.move_nonneg]

variable {L : SpatialFramedLink} {i j : Fin L.numComponents}

namespace WideSite

variable (h : L.WideSite i j) {σ : ℝ} (hσ : L.IsThinWidth j σ) {κ ε r : ℝ}

include h hσ

omit h hσ in
/-- The annulus below the pushed lower side, in pushes of the lower component. -/
lemma annulus_eq (L : SpatialFramedLink) (j : Fin L.numComponents) (κ ε s t : ℝ) :
    L.pushOff j ε t - s • (2 * κ / 5) • L.framing j t =
      L.pushOff j (ε - s * (2 * κ / 5)) t := by
  simp only [pushOff, sub_smul, mul_smul]
  abel

/-- The band of size `κ` at a site, moved diagonally by `ε`, with the push of the lower component
by `ε` at its lower side and pushes down to `ε - r` in its annulus. -/
def slideData (hp : IsSiteBand σ κ ε r) : SlideData (spectators L i j) where
  φ := crossingBand (-ε, -ε) κ
  a t := L.curve i (siteTime κ ε t)
  b t := L.pushOff j ε (siteTime κ 0 t)
  va t := (2 * κ / 5) • L.framing i (siteTime κ ε t)
  vb t := (2 * κ / 5) • L.framing j (siteTime κ 0 t)
  width := r / (2 * κ / 5)
  width_pos := by
    have := hp.size_pos
    have := hp.push_pos
    positivity
  smooth_chart := (isBandChart_crossingBand hp.size_pos).smooth
  injective_chart := (isBandChart_crossingBand hp.size_pos).injective
  pos_chart := det_fderiv_crossingBand_pos hp.size_pos
  smooth_a := (L.smooth i).comp (siteReparam hp.size_pos hp.le_size ε).smooth
  smooth_b := ((L.smooth j).add ((L.isFraming j).smooth.const_smul ε)).comp
    (siteReparam hp.size_pos hp.le_size 0).smooth
  smooth_va := ((L.isFraming i).smooth.comp
    (siteReparam hp.size_pos hp.le_size ε).smooth).const_smul _
  smooth_vb := ((L.isFraming j).smooth.comp
    (siteReparam hp.size_pos hp.le_size 0).smooth).const_smul _
  periodic_a t := by
    show L.curve i ((siteReparam hp.size_pos hp.le_size ε).toFun (t + 1)) = _
    rw [CircleReparam.map_add_one, L.periodic i]
    rfl
  periodic_b t := by
    show L.pushOff j ε ((siteReparam hp.size_pos hp.le_size 0).toFun (t + 1)) = _
    rw [CircleReparam.map_add_one, L.periodic_pushOff j ε]
    rfl
  periodic_va t := by
    show (2 * κ / 5) • L.framing i ((siteReparam hp.size_pos hp.le_size ε).toFun (t + 1)) = _
    rw [CircleReparam.map_add_one, (L.isFraming i).periodic]
    rfl
  periodic_vb t := by
    show (2 * κ / 5) • L.framing j ((siteReparam hp.size_pos hp.le_size 0).toFun (t + 1)) = _
    rw [CircleReparam.map_add_one, (L.isFraming j).periodic]
    rfl
  side_a t ht := by
    have hκ := hp.size_pos
    have hs : |16 * κ * (t - 1 / 8) - ε| ≤ 1 / 8 := by
      rw [abs_le]
      constructor <;> nlinarith [ht.1, ht.2, hp.le, hp.move_nonneg]
    have e : (!₂[-1, 16 * t - 2, 0] : E3) =
        !₂[-1, (16 * κ * (t - 1 / 8) - ε + ε) / κ, 0] := by
      congr 3
      field_simp
      ring
    refine ⟨?_, ?_⟩ <;> rw [siteTime_of_mem κ ε ht]
    · rw [e, h.upper_band hκ hs 0]
      simp
    · rw [(h.upper_eq _ hs).2, chartVertical_crossingBand hκ]
      congr 1
      ext k
      fin_cases k <;> simp [turn_of_le (show (-1 : ℝ) ≤ -(1 / 2) by norm_num)]
  side_b t ht := by
    have hκ := hp.size_pos
    have hs : |16 * κ * (t - 1 / 8) - 0| ≤ 1 / 8 := by
      rw [sub_zero, abs_le]
      constructor <;> nlinarith [ht.1, ht.2, hp.le_size]
    have e : (!₂[1, 2 - 16 * t, 0] : E3) =
        !₂[1, -(16 * κ * (t - 1 / 8) - 0) / κ, (ε - ε) / (2 * κ / 5)] := by
      ext k
      fin_cases k <;> simp
      field_simp
      ring
    refine ⟨?_, ?_⟩ <;> rw [siteTime_of_mem κ 0 ht]
    · rw [e, h.lower_band hκ hs 0 ε]
      simp
    · rw [(h.lower_eq _ hs).2, chartVertical_crossingBand hκ]
      congr 1
      ext k
      fin_cases k <;> simp [turn_of_ge (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
  cube_a _ _ hq e := h.band_upper hp.size_pos hp.move_nonneg hp.le hq e
  cube_b t q hq e := by
    rcases hp.fits with ⟨rfl, hle⟩ | hle
    · rw [neg_zero, Prod.mk_zero_zero] at e
      exact h.band_lower_zero hp.size_pos hle hq (by simpa [pushOff] using e)
    · obtain ⟨h0, h2⟩ := h.band_lower hσ hp.size_pos hp.move_nonneg hle
        (abs_le.2 ⟨by linarith [hp.move_nonneg, hσ.pos], hp.move_le⟩) hq e
      exact ⟨h0, hq 1, by simpa using h2⟩
  injective_a s t e := by
    obtain ⟨-, m, hm⟩ := L.eq_imp i i _ _ e
    exact ⟨m, (siteReparam hp.size_pos hp.le_size ε).strictMono.injective
      (hm.trans ((siteReparam hp.size_pos hp.le_size ε).map_add_int s m).symm)⟩
  independent_a t := by
    set g := siteReparam hp.size_pos hp.le_size ε
    have hd : deriv (fun u => L.curve i (g.toFun u)) t =
        deriv g.toFun t • deriv (L.curve i) (g.toFun t) :=
      (((L.smooth i).differentiable (by simp) _).hasDerivAt.scomp t
        (g.differentiable t).hasDerivAt).deriv
    refine LinearIndependent.pair_iff.2 fun a b h0 => ?_
    change a • deriv (fun u => L.curve i (g.toFun u)) t +
      b • (2 * κ / 5) • L.framing i (g.toFun t) = 0 at h0
    rw [hd, smul_smul, smul_smul] at h0
    obtain ⟨e₁, e₂⟩ :=
      LinearIndependent.pair_iff.1 (L.linearIndependent_deriv_framing i _) _ _ h0
    exact ⟨(mul_eq_zero.1 e₁).resolve_right (g.deriv_pos t).ne',
      (mul_eq_zero.1 e₂).resolve_right (by linarith [hp.size_pos])⟩
  independent_b s hs t := by
    set g := siteReparam hp.size_pos hp.le_size 0
    have he : (fun u => L.pushOff j ε (g.toFun u) - s • (2 * κ / 5) • L.framing j (g.toFun u)) =
        fun u => L.pushOff j (ε - s * (2 * κ / 5)) (g.toFun u) :=
      funext fun u => annulus_eq L j κ ε s _
    have hP : ContDiff ℝ ∞ (L.pushOff j (ε - s * (2 * κ / 5))) :=
      (L.smooth j).add ((L.isFraming j).smooth.const_smul (ε - s * (2 * κ / 5)))
    refine LinearIndependent.pair_iff.2 fun a b h0 => ?_
    change a • deriv (fun u => L.pushOff j ε (g.toFun u) -
      s • (2 * κ / 5) • L.framing j (g.toFun u)) t + b • (2 * κ / 5) • L.framing j (g.toFun t) = 0
      at h0
    have hd : deriv (fun u => L.pushOff j (ε - s * (2 * κ / 5)) (g.toFun u)) t =
        deriv g.toFun t • deriv (L.pushOff j (ε - s * (2 * κ / 5))) (g.toFun t) :=
      ((hP.differentiable (by simp) _).hasDerivAt.scomp t (g.differentiable t).hasDerivAt).deriv
    rw [he, hd, smul_smul, smul_smul] at h0
    obtain ⟨e₁, e₂⟩ :=
      LinearIndependent.pair_iff.1 (hσ.independent _ (hp.annulus_mem hs) _) _ _ h0
    exact ⟨(mul_eq_zero.1 e₁).resolve_right (g.deriv_pos t).ne',
      (mul_eq_zero.1 e₂).resolve_right (by linarith [hp.size_pos])⟩
  injective_annulus s hs s' hs' t u e := by
    simp only [annulus_eq] at e
    obtain ⟨e1, m, e2⟩ :=
      hσ.injective _ _ (hp.annulus_mem hs) (hp.annulus_mem hs') _ _ e
    refine ⟨mul_right_cancel₀ (b := 2 * κ / 5) (by linarith [hp.size_pos]) (by linarith), m,
      (siteReparam hp.size_pos hp.le_size 0).strictMono.injective ?_⟩
    exact e2.trans ((siteReparam hp.size_pos hp.le_size 0).map_add_int t m).symm
  annulus_ne_a s hs t u := by
    rw [annulus_eq]
    exact hσ.ne_curve i h.ne _ (hp.annulus_mem hs) _ _
  annulus_ne_band s hs t q hq h2 e := by
    rw [annulus_eq] at e
    have hκ := hp.size_pos
    have ha := hp.annulus_mem (Ioc_subset_Icc_self hs)
    have hne : 0 < s * (2 * κ / 5) := mul_pos hs.1 (by positivity)
    rcases hp.fits with ⟨rfl, hle⟩ | hle
    · refine hσ.notMem_square _ ha (by linarith) (siteTime κ 0 t) ⟨!₂[q 0, 16 * κ * q 1, 0],
        ⟨fun k => ?_,
        by simp⟩, ?_⟩
      · fin_cases k
        · simpa using hq 0
        · simpa [abs_mul, abs_of_pos hκ] using
            (mul_le_mul_of_nonneg_left (hq 1) (by positivity : (0 : ℝ) ≤ 16 * κ)).trans
              (by linarith : 16 * κ * 2 ≤ 2)
        · simp
      · rw [← e, crossingBand_apply, crossingBand_apply]
        ext k
        fin_cases k <;> simp [h2] <;> ring_nf <;> simp
    · obtain ⟨-, h'⟩ := h.band_lower hσ hκ hp.move_nonneg hle ha hq e
      rw [h2, eq_div_iff (by positivity)] at h'
      linarith
  isClosed_spectators :=
    isClosed_iUnion_of_finite fun k => (L.toLink.isCompact_range_curve k.1).isClosed
  spectators_a t hm := by
    obtain ⟨k, u, hu⟩ := mem_iUnion.1 hm
    exact k.2.1 (L.eq_imp _ _ _ _ hu).1
  spectators_annulus s hs t hm := by
    obtain ⟨k, u, hu⟩ := mem_iUnion.1 hm
    rw [annulus_eq] at hu
    exact hσ.ne_curve k.1 k.2.2 _ (hp.annulus_mem hs) _ _ hu.symm
  spectators_cube := disjoint_left.2 <| by
    rintro x ⟨q, hq, rfl⟩ hm
    obtain ⟨k, u, hu⟩ := mem_iUnion.1 hm
    exact h.band_other hp.size_pos hp.move_nonneg hp.le k.2.1 k.2.2 hq u hu.symm

/-- A band sum along the large band at the origin of a wide site is a slide at the site, with the
components of the band sum and their directions. -/
theorem isOrientedSlideAt {r₀ : ℝ} (hp : IsSiteBand σ (1 / 16) 0 r₀) {c d : ℝ → E3}
    (hc : IsBandCap c) (hd : IsBandCap d) {M : SpatialFramedLink}
    {f : Fin L.numComponents ≃ Fin M.numComponents}
    (hM : (h.slideData hσ hp).IsSumLink L i j c d M f) {B : SpatialFramedLink}
    {τ : Fin L.numComponents ≃ Fin B.numComponents}
    (hB : B.IsIsotopicVia M (τ.symm.trans f)) : L.IsOrientedSlideAt i j 0 B τ := by
  classical
  filter_upwards [Ioo_mem_nhdsGT (lt_min hσ.pos (by norm_num : (0 : ℝ) < 1 / 128))] with ε hε
  filter_upwards [Ioo_mem_nhdsGT hε.1] with κ hκ
  obtain ⟨hεσ, hε'⟩ := lt_min_iff.1 hε.2
  set T := Real.smoothTransition
  -- the path from the large band to the small one
  let kap : ℝ → ℝ := fun u => 1 / 16 + T (2 * u) * (κ - 1 / 16)
  let eps : ℝ → ℝ := fun u => T (2 * u - 1) * ε
  let push : ℝ → ℝ := fun u => r₀ + T (2 * u - 1) * (ε - r₀)
  have hpu : ∀ u, IsSiteBand σ (kap u) (eps u) (push u) := fun u => by
    have a0 : 0 ≤ T (2 * u) := Real.smoothTransition.nonneg _
    have a1 : T (2 * u) ≤ 1 := Real.smoothTransition.le_one _
    have b0 : 0 ≤ T (2 * u - 1) := Real.smoothTransition.nonneg _
    have b1 : T (2 * u - 1) ≤ 1 := Real.smoothTransition.le_one _
    refine ⟨?_, mul_nonneg b0 hε.1.le, ?_, ?_, ?_, ?_⟩
    · show 0 < 1 / 16 + T (2 * u) * (κ - 1 / 16)
      nlinarith [hκ.1, hκ.2]
    · show T (2 * u - 1) * ε ≤ σ
      nlinarith [hε.1]
    · show 0 < r₀ + T (2 * u - 1) * (ε - r₀)
      rcases b1.eq_or_lt with b2 | b2
      · rw [b2]; linarith [hε.1]
      · nlinarith [mul_pos (sub_pos.2 b2) hp.push_pos, mul_nonneg b0 hε.1.le]
    · show r₀ + T (2 * u - 1) * (ε - r₀) ≤ σ
      nlinarith [mul_le_mul_of_nonneg_left hp.push_le (sub_nonneg.2 b1),
        mul_le_mul_of_nonneg_left hεσ.le b0]
    rcases le_or_gt u (1 / 2) with hu | hu
    · left
      have : T (2 * u - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      refine ⟨by simp [eps, this], ?_⟩
      show 1 / 16 + T (2 * u) * (κ - 1 / 16) ≤ 1 / 16
      nlinarith [hκ.2]
    · right
      have : T (2 * u) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      show 1 / 16 + T (2 * u) * (κ - 1 / 16) + 3 * (T (2 * u - 1) * ε) ≤ 1 / 32
      rw [this]
      nlinarith [hκ.2, hε.1]
  let D : ℝ → SlideData (spectators L i j) := fun u => h.slideData hσ (hpu u)
  have congr_data : ∀ {κ₁ ε₁ r₁ κ₂ ε₂ r₂ : ℝ} (h₁ : IsSiteBand σ κ₁ ε₁ r₁)
      (h₂ : IsSiteBand σ κ₂ ε₂ r₂), κ₁ = κ₂ → ε₁ = ε₂ → r₁ = r₂ →
      h.slideData hσ h₁ = h.slideData hσ h₂ := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl
    rfl
  have hp1 : IsSiteBand σ κ ε ε :=
    ⟨hκ.1, hε.1.le, hεσ.le, hε.1, hεσ.le, .inr (by linarith [hκ.2])⟩
  have hD0 : D 0 = h.slideData hσ hp := congr_data _ _
    (by simp [kap, T, Real.smoothTransition.zero_of_nonpos])
    (by simp [eps, T, Real.smoothTransition.zero_of_nonpos])
    (by simp [push, T, Real.smoothTransition.zero_of_nonpos])
  have hD1 : D 1 = h.slideData hσ hp1 := congr_data _ _
    (by simp [kap, T, Real.smoothTransition.one_of_one_le])
    (by simp [eps, T]; norm_num)
    (by simp [push, T]; norm_num)
  -- the slide along the small band, for stretched framings and new parameters
  have hc' : 0 < 2 * κ / 5 := by linarith [hκ.1]
  let g : Fin L.numComponents → CircleReparam := fun k =>
    if k = i then siteReparam hκ.1 hp1.le_size ε
    else if k = j then siteReparam hκ.1 hp1.le_size 0 else .id
  let cf : Fin L.numComponents → ℝ := fun k => if k = i ∨ k = j then 2 * κ / 5 else 1
  have hcf : ∀ k, 0 < cf k := fun k => by
    simp only [cf]
    split_ifs
    exacts [hc', one_pos]
  set L' := L.reparameterised g cf hcf
  have hgi : g i = siteReparam hκ.1 hp1.le_size ε := if_pos rfl
  have hgj : g j = siteReparam hκ.1 hp1.le_size 0 := (if_neg h.ne.symm).trans (if_pos rfl)
  have hoth : ∀ k, k ≠ i → k ≠ j → L'.curve k = L.curve k ∧ L'.framing k = L.framing k :=
    fun k hi hj => by
      refine ⟨funext fun t => ?_, funext fun t => ?_⟩
      · show L.curve k ((g k).toFun t) = _
        simp [g, hi, hj, CircleReparam.id]
      · show cf k • L.framing k ((g k).toFun t) = _
        simp [g, cf, hi, hj, CircleReparam.id]
  have ea : (h.slideData hσ hp1).a = L'.curve i := by
    show _ = fun t => L.curve i ((g i).toFun t)
    rw [hgi]
    rfl
  have eva : (h.slideData hσ hp1).va = L'.framing i := by
    show _ = fun t => cf i • L.framing i ((g i).toFun t)
    rw [hgi, show cf i = 2 * κ / 5 from if_pos (.inl rfl)]
    rfl
  have evb : (h.slideData hσ hp1).vb = L'.framing j := by
    show _ = fun t => cf j • L.framing j ((g j).toFun t)
    rw [hgj, show cf j = 2 * κ / 5 from if_pos (.inr rfl)]
    rfl
  have ecj : L'.curve j = fun t =>
      (h.slideData hσ hp1).b t - (h.slideData hσ hp1).width • (h.slideData hσ hp1).vb t := by
    funext t
    show L.curve j ((g j).toFun t) = L.pushOff j ε (siteTime κ 0 t) -
      (ε / (2 * κ / 5)) • (2 * κ / 5) • L.framing j (siteTime κ 0 t)
    rw [hgj, annulus_eq, div_mul_cancel₀ _ hc'.ne', sub_self]
    simp [pushOff]
    rfl
  have eb : (h.slideData hσ hp1).b = L'.pushOff j (h.slideData hσ hp1).width := funext fun t => by
    show _ = L'.curve j t + (h.slideData hσ hp1).width • L'.framing j t
    rw [congrFun ecj t, ← congrFun evb t, sub_add_cancel]
  obtain ⟨B₀, e, hb, hsum, hsumf⟩ := SlideData.exists_isBandedAlong_squash (L := L') (i := i)
    (j := j) h.ne (h.slideData hσ hp1) hc hd
    (fun k hi hj => (hoth k hi hj).1 ▸ subset_iUnion
      (fun k : {k // k ≠ i ∧ k ≠ j} => range (L.curve k.1)) ⟨k, hi, hj⟩)
    ea eva eb evb one_pos le_rfl fun q hq _ ⟨t, ht⟩ => by
      -- the band misses the lower component
      change L.curve j ((g j).toFun t) = crossingBand (-ε, -ε) κ q at ht
      obtain ⟨-, h2⟩ := h.band_lower hσ hκ.1 hε.1.le (by linarith [hκ.2]) (a := 0)
        (by simpa using hσ.pos.le) hq (t := (g j).toFun t) (by rw [← ht]; simp [pushOff])
      have := (abs_le.1 (hq 2)).1
      rw [h2, zero_sub, neg_div, neg_le_neg_iff, div_le_iff₀ hc'] at this
      linarith [hκ.2]
  have hsame := hb.2.2.2.2.2.1
  have hsum' : (D 1).IsSumLink L i j c d B₀ e := by
    rw [hD1]
    exact
      { ne := h.ne
        curve_sum := hsum
        framing_sum := hsumf
        curve_over := (hsame j h.ne.symm).1.trans ecj
        framing_over := (hsame j h.ne.symm).2.trans evb.symm
        curve_of_ne := fun k hi hj => (hsame k hi).1.trans (hoth k hi hj).1
        framing_of_ne := fun k hi hj => (hsame k hi).2.trans (hoth k hi hj).2 }
  have hk : ContDiff ℝ ∞ kap := contDiff_const.add
    ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  have h2 : ContDiff ℝ ∞ fun u : ℝ => T (2 * u - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have he : ContDiff ℝ ∞ eps := h2.mul contDiff_const
  have hr : ContDiff ℝ ∞ push := contDiff_const.add (h2.mul contDiff_const)
  have ht : ∀ {v : ℝ → ℝ}, ContDiff ℝ ∞ v →
      ContDiff ℝ ∞ fun z : ℝ × ℝ => siteTime (kap z.1) (v z.1) z.2 := fun hv =>
    (contDiff_snd.add ((((contDiff_const.mul (hk.comp contDiff_fst))).sub contDiff_const).mul
      (contDiff_siteOffset.comp contDiff_snd))).sub (hv.comp contDiff_fst)
  have hfac : ContDiff ℝ ∞ fun z : ℝ × ℝ => 2 * kap z.1 / 5 :=
    (contDiff_const.mul (hk.comp contDiff_fst)).div_const 5
  have hiso := SlideData.isIsotopicVia_of_family D hc hd
    (contDiff_crossingBand ((he.comp contDiff_fst).neg) ((he.comp contDiff_fst).neg)
      (hk.comp contDiff_fst) contDiff_snd)
    ((L.smooth i).comp (ht he))
    ((L.contDiff_uncurry_pushOff j).comp ((he.comp contDiff_fst).prodMk (ht contDiff_const)))
    (hfac.smul ((L.isFraming i).smooth.comp (ht he)))
    (hfac.smul ((L.isFraming j).smooth.comp (ht contDiff_const)))
    (hr.div ((contDiff_const.mul hk).div_const 5) fun u => by
      have := (hpu u).size_pos
      positivity)
    (fun k hi hj => subset_iUnion
      (fun k : {k // k ≠ i ∧ k ≠ j} => range (L.curve k.1)) ⟨k, hi, hj⟩)
    (hD0 ▸ hM) hsum'
  obtain ⟨B', e', hB', hb', hdir'⟩ := hb.of_reparameterised
  have hφ : (fun q => (h.slideData hσ hp1).φ (bandSquash 1 q)) = crossingBand (-ε, -ε) κ :=
    funext fun q => congrArg (crossingBand (-ε, -ε) κ)
      (by ext k; fin_cases k <;> simp)
  rw [hφ, show (h.slideData hσ hp1).width * cf j = ε from by
    rw [show cf j = 2 * κ / 5 from if_pos (.inr rfl)]
    exact div_mul_cancel₀ _ hc'.ne'] at hb'
  have hpt : ((0 : ℝ × ℝ).1 - ε, (0 : ℝ × ℝ).2 - ε) = (-ε, -ε) := by simp
  refine ⟨B', e', hpt ▸ hb', ?_, ?_⟩
  · rw [hφ] at hdir'
    rw [hpt]
    refine hdir' ?_
    rw [← ea]
    erw [hsum]
    exact (h.slideData hσ hp1).keepsFraming_deriv_sumCurve hc hd fun q hq _ => ⟨q, hq, rfl⟩
  · rw [show τ.symm.trans e' =
      ((τ.symm.trans f).trans (f.symm.trans e)).trans (e.symm.trans e') from
        Equiv.ext fun k =>
          (congrArg e' (((e.symm_apply_apply _).trans (f.symm_apply_apply _)))).symm]
    exact (hB.trans hiso).trans hB'

/-- A band sum along the large band at the origin of a wide site is a slide at the site. -/
theorem isSlideAt {r₀ : ℝ} (hp : IsSiteBand σ (1 / 16) 0 r₀) {c d : ℝ → E3} (hc : IsBandCap c)
    (hd : IsBandCap d) {M : SpatialFramedLink} {f : Fin L.numComponents ≃ Fin M.numComponents}
    (hM : (h.slideData hσ hp).IsSumLink L i j c d M f) {B : SpatialFramedLink}
    (hB : B.IsIsotopicUnoriented M) : L.IsSlideAt i j 0 B := by
  obtain ⟨rv, E, hE⟩ := hB
  refine (h.isOrientedSlideAt hσ hp hc hd hM (B := B.reverseComponents rv) (τ := f.trans E.symm)
    ?_).isSlideAt (B.isIsotopicUnoriented_reverseComponents rv)
  rwa [show (f.trans E.symm).symm.trans f = E from Equiv.ext fun k => by simp]

end WideSite

end SpatialFramedLink

end Canon

end
