import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.ReplaceComponent
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.SphereMap
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.NormalForm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.LoweredSide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.SiteSlideData

/-!
# A band slide is a slide at a crossing

Some components of a band slide can be reversed and the link moved so that the band stands at a
crossing site, and then the slide is the slide at that site.

## Main results

* `Canon.exists_ambientIsotopy_bandCube`: an isotopy carries one positive band to another.
* `Canon.SpatialFramedLink.IsBandSlide.exists_isSlideAt`
* `Canon.SpatialFramedLink.IsBandedAlong.exists_isOrientedSlideAt`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open BandAxes Skein.Slide

/-- The determinant of a linear map of space is that of its matrix. -/
lemma det_eq_det_coordMatrix (L : E3 →L[ℝ] E3) : L.det = (coordMatrix L).det := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  congr 1

/-- An ambient isotopy carries the cube of one positive band to that of another, with the
verticals. -/
theorem exists_ambientIsotopy_bandCube {φ ψ : E3 → E3} (hφ : IsBandChart φ) (hψ : IsBandChart ψ)
    (pφ : ∀ q, 0 < (coordMatrix (fderiv ℝ φ q)).det)
    (pψ : ∀ q, 0 < (coordMatrix (fderiv ℝ ψ q)).det) :
    ∃ Θ : AmbientIsotopy, ∀ q ∈ bandCube, Θ.toFun 1 (φ q) = ψ q ∧
      fderiv ℝ (Θ.toFun 1) (φ q) (chartVertical φ q) = chartVertical ψ q := by
  obtain ⟨P, hP⟩ := AmbientIsotopy.exists_eqOn_closedBall (φ := φ) (R := 4) (by norm_num)
    hφ.smooth.contDiffOn hφ.injective.injOn fun x _ => by
      rw [det_eq_det_coordMatrix]; exact pφ x
  obtain ⟨Q, hQ⟩ := AmbientIsotopy.exists_eqOn_closedBall (φ := ψ) (R := 4) (by norm_num)
    hψ.smooth.contDiffOn hψ.injective.injOn fun x _ => by
      rw [det_eq_det_coordMatrix]; exact pψ x
  refine ⟨P.symm.trans Q, fun q hq => ?_⟩
  have hball : q ∈ Metric.ball (0 : E3) 4 := by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num),
      Fin.sum_univ_three]
    have h := fun k => sq_le_sq' (abs_le.1 (hq k)).1 (abs_le.1 (hq k)).2
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [h 0, h 1, h 2]
  have hev : (fun x => (P.symm.trans Q).toFun 1 (φ x)) =ᶠ[𝓝 q] ψ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hball] with x hx
    have hx' := Metric.ball_subset_closedBall hx
    show Q.toFun 1 (P.invFun 1 (φ x)) = ψ x
    rw [← hP hx', P.left_inv, hQ hx']
  refine ⟨hev.self_of_nhds, ?_⟩
  have hd : fderiv ℝ (fun x => (P.symm.trans Q).toFun 1 (φ x)) q =
      (fderiv ℝ ((P.symm.trans Q).toFun 1) (φ q)).comp (fderiv ℝ φ q) :=
    fderiv_comp q (((P.symm.trans Q).smooth_at 1).differentiable (by simp) _)
      (hφ.smooth.differentiable (by simp) q)
  rw [chartVertical, chartVertical, ← hev.fderiv_eq, hd]
  rfl

/-- A point of a cap lies in the cube, also at its end. -/
lemma IsBandCap.mem_cube_Icc {c : ℝ → E3} (hc : IsBandCap c) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (1 / 16)) : c u ∈ bandCube ∧ -c u ∈ bandCube := by
  rcases hu.2.eq_or_lt with rfl | h
  · rw [hc.eq_of_ge (1 / 16) (by norm_num)]
    constructor <;> intro k <;> fin_cases k <;> simp
  · exact hc.mem_cube ⟨hu.1, h⟩

namespace SpatialFramedLink

/-- A band sum in normal form is, after an isotopy, a slide at a crossing site that keeps the
components and directions. -/
theorem exists_isOrientedSlideAt_of_isSumLink {L M : SpatialFramedLink}
    {i j : Fin L.numComponents} {D : SlideData (spectators L i j)} {c d : ℝ → E3}
    {f : Fin L.numComponents ≃ Fin M.numComponents} (hc : IsBandCap c) (hd : IsBandCap d)
    (hDa : D.a = L.curve i) (hDva : D.va = L.framing i) (hDb : D.b = L.curve j)
    (hDvb : D.vb = L.framing j) (hM : D.IsSumLink L i j c d M f) {B : SpatialFramedLink}
    {τ : Fin L.numComponents ≃ Fin B.numComponents} (hB : B.IsIsotopicVia M (τ.symm.trans f)) :
    ∃ (A₁ : SpatialFramedLink) (e₁ : Fin L.numComponents ≃ Fin A₁.numComponents) (ρ : ℝ),
      L.IsIsotopicVia A₁ e₁ ∧ Nonempty (A₁.CrossingSite (e₁ i) (e₁ j) 0 ρ) ∧
      A₁.IsOrientedSlideAt (e₁ i) (e₁ j) 0 B (e₁.symm.trans τ) := by
  classical
  have hij : i ≠ j := hM.ne
  -- the band is carried to the large band at the origin
  have hψ := isBandChart_crossingBand (p := 0) (κ := 1 / 16) (by norm_num)
  obtain ⟨Θ, hΘ⟩ := exists_ambientIsotopy_bandCube (φ := D.φ)
    ⟨D.smooth_chart, D.injective_chart, D.injective_fderiv⟩ hψ D.pos_chart
    (det_fderiv_crossingBand_pos (by norm_num))
  set θ := Θ.toFun 1
  have hθ : ContDiff ℝ ∞ θ := Θ.smooth_at 1
  let cf : Fin L.numComponents → ℝ := fun k => if k = i ∨ k = j then 40 else 1
  have hcf : ∀ k, 0 < cf k := fun k => by simp only [cf]; split_ifs <;> norm_num
  have cfi : cf i = 40 := if_pos (.inl rfl)
  have cfj : cf j = 40 := if_pos (.inr rfl)
  let A₁ := (L.stage Θ 1).reparameterised (fun _ => .id) cf hcf
  have hcurve : ∀ (k : Fin L.numComponents) t, A₁.curve k t = θ (L.curve k t) := fun k t => rfl
  have hfield : ∀ (k : Fin L.numComponents) t,
      A₁.framing k t = cf k • fderiv ℝ θ (L.curve k t) (L.framing k t) := fun k t => rfl
  have hcube : ∀ {q}, q ∈ bandCube → θ (D.φ q) = crossingBand 0 (1 / 16) q :=
    fun hq => (hΘ _ hq).1
  have hW : A₁.WideSite i j :=
    { ne := hij
      upper_eq := fun s hs => by
        obtain ⟨h0, h1⟩ := abs_le.1 hs
        obtain ⟨ea, eva⟩ := D.side_a (1 / 8 + s) ⟨by linarith, by linarith⟩
        have hq : (!₂[-1, 16 * (1 / 8 + s) - 2, 0] : E3) ∈ bandCube := fun k => by
          fin_cases k <;> simp [abs_le] <;> constructor <;> linarith
        rw [hcurve, hfield, cfi, ← congrFun hDa, ← congrFun hDva, ea, eva, (hΘ _ hq).1,
          (hΘ _ hq).2, crossingBand_upper _ _ (by simp),
          chartVertical_crossingBand (by norm_num), smul_smul]
        refine ⟨?_, ?_⟩
        · ext k
          fin_cases k <;> simp <;> ring
        · ext k
          fin_cases k <;> simp [turn_of_le (show (-1 : ℝ) ≤ -(1 / 2) by norm_num)] <;> norm_num
      lower_eq := fun s hs => by
        obtain ⟨h0, h1⟩ := abs_le.1 hs
        obtain ⟨eb, evb⟩ := D.side_b (1 / 8 + s) ⟨by linarith, by linarith⟩
        have hq : (!₂[1, 2 - 16 * (1 / 8 + s), 0] : E3) ∈ bandCube := fun k => by
          fin_cases k <;> simp [abs_le] <;> constructor <;> linarith
        rw [hcurve, hfield, cfj, ← congrFun hDb, ← congrFun hDvb, eb, evb, (hΘ _ hq).1,
          (hΘ _ hq).2, crossingBand_lower _ _ (by simp),
          chartVertical_crossingBand (by norm_num), smul_smul]
        refine ⟨?_, ?_⟩
        · ext k
          fin_cases k <;> simp <;> ring
        · ext k
          fin_cases k <;> simp [turn_of_ge (show (1 / 2 : ℝ) ≤ 1 by norm_num)] <;> norm_num
      clear := fun (k : Fin L.numComponents) t ⟨q, hq, eq⟩ => by
        have e : D.φ q = L.curve k t := Θ.injective_at 1 ((hcube hq).trans eq)
        rcases eq_or_ne k i with rfl | hki
        · obtain ⟨q0, q1, q2⟩ := D.cube_a t q hq (e.trans (congrFun hDa t).symm)
          obtain ⟨b0, b1⟩ := abs_le.1 q1
          have ha : D.a (1 / 8 + q 1 / 16) = D.a t := by
            rw [(D.side_a _ ⟨by linarith, by linarith⟩).1, congrFun hDa t, ← e]
            congr 1
            ext l
            fin_cases l <;> simp [q0, q2]
            ring
          obtain ⟨m, hm⟩ := D.injective_a _ _ ha
          exact ⟨q 1 / 16, abs_le.2 ⟨by linarith, by linarith⟩, m, hm, .inl rfl⟩
        rcases eq_or_ne k j with rfl | hkj
        · obtain ⟨q0, q1, q2⟩ := D.cube_b t q hq (e.trans (congrFun hDb t).symm)
          obtain ⟨b0, b1⟩ := abs_le.1 q1
          have hb : L.curve k (1 / 8 + -(q 1 / 16)) = L.curve k t := by
            rw [← congrFun hDb, (D.side_b _ ⟨by linarith, by linarith⟩).1, ← e]
            congr 1
            ext l
            fin_cases l <;> simp [q0, q2]
            ring
          obtain ⟨-, m, hm⟩ := L.eq_imp _ _ _ _ hb
          exact ⟨-(q 1 / 16), abs_le.2 ⟨by linarith, by linarith⟩, m, hm, .inr rfl⟩
        exact (disjoint_left.1 D.spectators_cube ⟨q, hq, rfl⟩
          (e ▸ mem_iUnion.2 ⟨⟨k, hki, hkj⟩, t, rfl⟩)).elim }
  obtain ⟨σ, hσ⟩ := hW.exists_isThinWidth
  -- a short enough push
  obtain ⟨w, hlow, hw0, hw⟩ := ((hW.eventually_isLoweredFamily hθ D.smooth_b D.smooth_vb
    D.periodic_b D.periodic_vb
    (fun t => by rw [hcurve, congrFun hDb t])
    (fun t => by rw [hfield, cfj, congrFun hDb t, congrFun hDvb t])).and
    (Ioo_mem_nhdsGT (lt_min D.width_pos (mul_pos (by norm_num : (0 : ℝ) < 40) hσ.pos)))).exists
  obtain ⟨hwD, hwσ⟩ := lt_min_iff.1 hw
  have hp : IsSiteBand σ (1 / 16) 0 (w / 40) :=
    ⟨by norm_num, le_rfl, hσ.pos.le, by positivity, by linarith, .inl ⟨rfl, le_rfl⟩⟩
  set D₁ := hW.slideData hσ hp with hD₁
  have e1 : ∀ t, D₁.a t = θ (D.a t) ∧ D₁.va t = fderiv ℝ θ (D.a t) (D.va t) ∧
      D₁.b t = θ (D.b t) ∧ D₁.vb t = fderiv ℝ θ (D.b t) (D.vb t) := fun t => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show A₁.curve i (siteTime (1 / 16) 0 t) = _
      rw [siteTime_origin, hcurve, congrFun hDa t]
    · show (2 * (1 / 16) / 5 : ℝ) • A₁.framing i (siteTime (1 / 16) 0 t) = _
      rw [siteTime_origin, hfield, cfi, congrFun hDa t, congrFun hDva t, smul_smul]
      norm_num
    · show A₁.pushOff j 0 (siteTime (1 / 16) 0 t) = _
      rw [siteTime_origin, congrFun hDb t]
      show A₁.curve j t + (0 : ℝ) • A₁.framing j t = _
      rw [zero_smul, add_zero, hcurve]
    · show (2 * (1 / 16) / 5 : ℝ) • A₁.framing j (siteTime (1 / 16) 0 t) = _
      rw [siteTime_origin, hfield, cfj, congrFun hDb t, congrFun hDvb t, smul_smul]
      norm_num
  have hwidth : D₁.width = w := by
    show w / 40 / (2 * (1 / 16) / 5) = w
    ring
  have hφ₁ : D₁.φ = crossingBand 0 (1 / 16) := by
    show crossingBand (-(0 : ℝ), -(0 : ℝ)) (1 / 16) = _
    rw [neg_zero, Prod.mk_zero_zero]
  have hsum : ∀ t, θ (D.sumCurve c d t) = D₁.sumCurve c d t ∧
      fderiv ℝ θ (D.sumCurve c d t) (D.sumFraming c d t) = D₁.sumFraming c d t := fun t =>
    Prod.ext_iff.1 (D.map_sumBand D₁ (fun z => (θ z.1, fderiv ℝ θ z.1 z.2))
      (fun u => by simp only [(e1 u).1, (e1 u).2.1])
      (fun u => by simp only [(e1 u).2.2.1, (e1 u).2.2.2])
      (fun u hu => by
        obtain ⟨h₁, h₂⟩ := hΘ _ (hc.mem_cube_Icc hu).1
        simp only [hφ₁, θ, h₁, h₂])
      (fun u hu => by
        obtain ⟨h₁, h₂⟩ := hΘ _ (hd.mem_cube_Icc hu).2
        simp only [hφ₁, θ, h₁, h₂]) t)
  set T := Real.smoothTransition
  -- the component slid over is brought near to the side
  have hspec : ∀ k, k ≠ i → k ≠ j → ∀ u, L.curve k u ∈ spectators L i j := fun k h₁ h₂ u =>
    mem_iUnion.2 ⟨⟨k, h₁, h₂⟩, u, rfl⟩
  let C : ℝ → ℝ → E3 := fun u t => D.b t - (D.width + T u * (w - D.width)) • D.vb t
  have hmem : ∀ u, D.width + T u * (w - D.width) ∈ Ioc 0 D.width := fun u => by
    have h0 : 0 ≤ T u := Real.smoothTransition.nonneg u
    have h1 : T u ≤ 1 := Real.smoothTransition.le_one u
    refine ⟨?_, by nlinarith⟩
    nlinarith [D.width_pos]
  have hfit : ∀ u, FitsAt M (f j) (C u) D.vb := fun u =>
    { smooth := D.smooth_b.sub (D.smooth_vb.const_smul _)
      periodic := fun t => by simp only [C, D.periodic_b t, D.periodic_vb t]
      deriv_ne_zero := fun t =>
        (D.independent_b _ (Ioc_subset_Icc_self (hmem u)) t).ne_zero 0
      eq_imp := fun s t e => (D.injective_annulus _ (Ioc_subset_Icc_self (hmem u)) _
        (Ioc_subset_Icc_self (hmem u)) s t e).2
      ne_curve := fun k hk s t e => by
        obtain ⟨k, rfl⟩ := f.surjective k
        have hkj : k ≠ j := fun h => hk (congrArg f h)
        rcases eq_or_ne k i with rfl | hki
        · rw [hM.curve_sum] at e
          exact D.sumCurve_ne_annulus hc hd (hmem u) t s e.symm
        · rw [hM.curve_of_ne k hki hkj] at e
          exact D.spectators_annulus _ (Ioc_subset_Icc_self (hmem u)) s
            (show C u s ∈ _ from e ▸ hspec k hki hkj t)
      isFraming := ⟨D.smooth_vb, D.periodic_vb, fun t a e => by
        have := (LinearIndependent.pair_iff.1
          (D.independent_b _ (Ioc_subset_Icc_self (hmem u)) t) a (-1)
          (by rw [show D.vb t = a • deriv (C u) t from e]; module)).2
        norm_num at this⟩ }
  have hiso₁ := M.isIsotopicVia_replace_family (i := f j) (C := C) (W := fun _ => D.vb)
    ((D.smooth_b.comp contDiff_snd).sub ((contDiff_const.add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)).smul
        (D.smooth_vb.comp contDiff_snd)))
    (D.smooth_vb.comp contDiff_snd) hfit
    (by
      funext t
      simp [C, T, Real.smoothTransition.zero, hM.curve_over])
    hM.framing_over.symm
  let M' := (replace (hfit 1)).stage Θ 1
  let j' : Fin M'.numComponents := f j
  have hC1 : C 1 = fun t => D.b t - w • D.vb t := funext fun t => by
    simp [C, T, Real.smoothTransition.one]
  have hM'j : M'.curve j' = loweredCurve θ D.b D.vb w 0 := funext fun t => by
    show θ ((replace (hfit 1)).curve (f j) t) = _
    rw [replace_curve_self, hC1]
    simp [loweredCurve]
  have hM'j' : M'.framing j' = loweredField θ D.b D.vb w 0 := funext fun t => by
    show fderiv ℝ θ ((replace (hfit 1)).curve (f j) t) ((replace (hfit 1)).framing (f j) t) = _
    rw [replace_curve_self, replace_framing_self, hC1]
    simp [loweredField]
  have hM'i : M'.curve (f i) = D₁.sumCurve c d ∧ M'.framing (f i) = D₁.sumFraming c d := by
    have hne : f i ≠ f j := f.injective.ne hij
    refine ⟨funext fun t => ?_, funext fun t => ?_⟩
    · show θ ((replace (hfit 1)).curve (f i) t) = _
      rw [replace_curve_of_ne _ hne, hM.curve_sum, (hsum t).1]
    · show fderiv ℝ θ ((replace (hfit 1)).curve (f i) t)
        ((replace (hfit 1)).framing (f i) t) = _
      rw [replace_curve_of_ne _ hne, replace_framing_of_ne _ hne, hM.curve_sum, hM.framing_sum,
        (hsum t).2]
  have hM'k : ∀ k, k ≠ i → k ≠ j →
      M'.curve (f k) = A₁.curve k ∧ M'.framing (f k) = A₁.framing k := fun k hki hkj => by
    have hne : f k ≠ f j := f.injective.ne hkj
    refine ⟨funext fun t => ?_, funext fun t => ?_⟩
    · show θ ((replace (hfit 1)).curve (f k) t) = _
      rw [replace_curve_of_ne _ hne, hM.curve_of_ne k hki hkj, hcurve]
    · show fderiv ℝ θ ((replace (hfit 1)).curve (f k) t)
        ((replace (hfit 1)).framing (f k) t) = _
      rw [replace_curve_of_ne _ hne, replace_framing_of_ne _ hne, hM.curve_of_ne k hki hkj,
        hM.framing_of_ne k hki hkj, hfield, show cf k = 1 from if_neg (by simp [hki, hkj]),
        one_smul]
  have hTu : ∀ u, T u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hGs : ∀ x, ContDiff ℝ ∞ (loweredCurve θ D.b D.vb w x) := fun x =>
    ((hθ.comp (D.smooth_b.sub (D.smooth_vb.const_smul w))).const_smul (1 - x)).add
      (((hθ.comp D.smooth_b).sub ((((hθ.fderiv_right (m := ∞) (by simp)).comp
        D.smooth_b).clm_apply D.smooth_vb).const_smul w)).const_smul x)
  have hfield' : ContDiff ℝ ∞ fun z : ℝ × ℝ => loweredField θ D.b D.vb w (T z.1) z.2 := by
    have hd := hθ.fderiv_right (m := ∞) (by simp)
    have hx : ContDiff ℝ ∞ fun z : ℝ × ℝ => T z.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub hx).smul ((hd.comp ((D.smooth_b.comp contDiff_snd).sub
      ((D.smooth_vb.comp contDiff_snd).const_smul w))).clm_apply
        (D.smooth_vb.comp contDiff_snd))).add
      (hx.smul ((hd.comp (D.smooth_b.comp contDiff_snd)).clm_apply
        (D.smooth_vb.comp contDiff_snd)))
  have hcurve' : ContDiff ℝ ∞ fun z : ℝ × ℝ => loweredCurve θ D.b D.vb w (T z.1) z.2 := by
    have hx : ContDiff ℝ ∞ fun z : ℝ × ℝ => T z.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub hx).smul (hθ.comp ((D.smooth_b.comp contDiff_snd).sub
      ((D.smooth_vb.comp contDiff_snd).const_smul w)))).add
      (hx.smul ((hθ.comp (D.smooth_b.comp contDiff_snd)).sub
        ((((hθ.fderiv_right (m := ∞) (by simp)).comp
          (D.smooth_b.comp contDiff_snd)).clm_apply
            (D.smooth_vb.comp contDiff_snd)).const_smul w)))
  have hfit' : ∀ u, FitsAt M' j' (loweredCurve θ D.b D.vb w (T u))
      (loweredField θ D.b D.vb w (T u)) := fun u =>
    { smooth := hGs _
      periodic := fun t => by simp [loweredCurve, D.periodic_b t, D.periodic_vb t]
      deriv_ne_zero := fun t => (hlow.independent _ (hTu u) t).ne_zero 0
      eq_imp := hlow.eq_imp _ (hTu u)
      ne_curve := fun k hk s t e => by
        obtain ⟨k, rfl⟩ : ∃ k', f k' = k := f.surjective k
        have hkj : k ≠ j := fun h => hk (congrArg f h)
        rcases eq_or_ne k i with rfl | hki
        · rw [hM'i.1] at e
          rcases D₁.sum_cases hc hd t with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ <;>
            rw [hv.apply_eq] at e
          · rw [(e1 v).1, congrFun hDa v, ← hcurve] at e
            exact hlow.ne_curve _ (hTu u) s k v e
          · rw [hφ₁] at e
            exact hlow.notMem_square _ (hTu u) s
              (e ▸ mem_image_of_mem _ ⟨(hc.mem_cube hv.1).1, hc.apply_two v⟩)
          · rw [(e1 v).2.2.1, congrFun hDb v, ← hcurve] at e
            exact hlow.ne_curve _ (hTu u) s j v e
          · rw [hφ₁] at e
            exact hlow.notMem_square _ (hTu u) s
              (e ▸ mem_image_of_mem _ ⟨(hd.mem_cube hv.1).2, by simp [hd.apply_two]⟩)
        · rw [(hM'k k hki hkj).1] at e
          exact hlow.ne_curve _ (hTu u) s k t e
      isFraming := ⟨hfield'.comp (f := fun t => (u, t)) (contDiff_const.prodMk contDiff_id),
        fun t => by simp [loweredField, D.periodic_b t, D.periodic_vb t],
        fun t a e => by
          have := (LinearIndependent.pair_iff.1 (hlow.independent _ (hTu u) t) a (-1)
            (by rw [e]; module)).2
          norm_num at this⟩ }
  have hiso₂ := M'.isIsotopicVia_replace_family (i := j')
    (C := fun u => loweredCurve θ D.b D.vb w (T u))
    (W := fun u => loweredField θ D.b D.vb w (T u)) hcurve' hfield' hfit'
    (by simp [T, Real.smoothTransition.zero, hM'j])
    (by simp [T, Real.smoothTransition.zero, hM'j'])
  let M₁ := replace (hfit' 1)
  have hsumLink : D₁.IsSumLink A₁ i j c d M₁ f := by
    have hne : ∀ {k}, k ≠ j → (f k : Fin M'.numComponents) ≠ j' := fun h => f.injective.ne h
    refine ⟨hij, ?_, ?_, ?_, ?_, fun k hki hkj => ?_, fun k hki hkj => ?_⟩
    · exact (replace_curve_of_ne (hfit' 1) (hne hij)).trans hM'i.1
    · exact (replace_framing_of_ne (hfit' 1) (hne hij)).trans hM'i.2
    · refine (replace_curve_self (hfit' 1)).trans (funext fun t => ?_)
      rw [hwidth, (e1 t).2.2.1, (e1 t).2.2.2]
      simp [loweredCurve, T, Real.smoothTransition.one]
    · refine (replace_framing_self (hfit' 1)).trans (funext fun t => ?_)
      rw [(e1 t).2.2.2]
      simp [loweredField, T, Real.smoothTransition.one]
    · exact (replace_curve_of_ne (hfit' 1) (hne hkj)).trans (hM'k k hki hkj).1
    · exact (replace_framing_of_ne (hfit' 1) (hne hkj)).trans (hM'k k hki hkj).2
  have hstage : ∀ F : SpatialFramedLink, F.IsIsotopicVia (F.stage Θ 1) (Equiv.refl _) := fun F =>
    ⟨Θ, fun _ => .id, fun _ _ => rfl, fun k => ((F.stage Θ 1).isFraming k).homotopic_refl⟩
  exact ⟨A₁, Equiv.refl _, 1 / 64,
    (hstage L).trans (isIsotopicVia_reparameterised (L.stage Θ 1) (fun _ => .id) cf hcf),
    ⟨hW.crossingSite⟩,
    hW.isOrientedSlideAt hσ hp hc hd hsumLink (((hB.trans hiso₁).trans (hstage _)).trans hiso₂)⟩

/-- A band slide is, after reversing some components and an isotopy, a slide at a crossing site
that keeps the components. Only the banded component may have to be reversed on one side alone,
and it need not be if it runs the same way as before outside the band. -/
theorem IsBandedAlong.exists_isOrientedSlideAt {A B : SpatialFramedLink}
    {e : Fin A.numComponents ≃ Fin B.numComponents} {i₀ j₀ : Fin A.numComponents} {ε : ℝ}
    {φ : E3 → E3} (h : A.IsBandedAlong B e i₀ j₀ ε φ) :
    ∃ (r : Fin A.numComponents → Bool) (r' : Fin B.numComponents → Bool) (A₁ : SpatialFramedLink)
      (eA : Fin A.numComponents ≃ Fin A₁.numComponents) (ρ : ℝ),
      (A.reverseComponents r).IsIsotopicVia A₁ eA ∧
      Nonempty (A₁.CrossingSite (eA i₀) (eA j₀) 0 ρ) ∧
      A₁.IsOrientedSlideAt (eA i₀) (eA j₀) 0 (B.reverseComponents r') (eA.symm.trans e) ∧
      (∀ k, k ≠ i₀ → r' (e k) = r k) ∧
      (KeepsFraming (φ '' bandCube) (A.curve i₀) (deriv (A.curve i₀))
          (B.curve (e i₀)) (deriv (B.curve (e i₀))) → r' (e i₀) = r i₀) := by
  obtain ⟨L, eA, D, c, d, M, f, r, r', hc, hd, hDa, hDva, hDb, hDvb, hM, hr, hB, hk, hi⟩ :=
    h.exists_sumLink_via
  rw [show e.symm.trans (eA.trans f) = (eA.symm.trans e).symm.trans f from
    Equiv.ext fun k => by simp] at hB
  obtain ⟨A₁, e₁, ρ, hiso, hs, hA₁⟩ :=
    exists_isOrientedSlideAt_of_isSumLink hc hd hDa hDva hDb hDvb hM hB
  refine ⟨r, r', A₁, eA.trans e₁, ρ, hr.trans hiso, hs, ?_, hk, hi⟩
  have ht : (eA.trans e₁).symm.trans e = e₁.symm.trans (eA.symm.trans e) :=
    Equiv.ext fun k => rfl
  exact ht ▸ hA₁

/-- A band slide is, after reversing some components and an isotopy, a slide at a crossing
site. -/
theorem IsBandSlide.exists_isSlideAt {A B : SpatialFramedLink} (h : A.IsBandSlide B) :
    ∃ (r : Fin A.numComponents → Bool) (A₁ : SpatialFramedLink) (i j : Fin A₁.numComponents)
      (ρ : ℝ), (A.reverseComponents r).IsIsotopic A₁ ∧
        Nonempty (A₁.CrossingSite i j 0 ρ) ∧ A₁.IsSlideAt i j 0 B := by
  obtain ⟨e, i, j, ε, φ, h⟩ := h
  obtain ⟨r, r', A₁, eA, ρ, hA, hs, hB, -, -⟩ := h.exists_isOrientedSlideAt
  exact ⟨r, A₁, eA i, eA j, ρ, ⟨eA, hA⟩, hs,
    hB.isSlideAt (B.isIsotopicUnoriented_reverseComponents r')⟩

end SpatialFramedLink

end Canon

end
