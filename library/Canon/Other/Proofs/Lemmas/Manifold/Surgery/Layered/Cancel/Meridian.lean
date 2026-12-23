import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.SelectComponents
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Cancel.Band
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.DiscLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Ringed

/-!
# The slid component is a meridian

After the slide of a parallel pair the loop shrinks to the rim of a small disc in the annulus,
which the lower component crosses once and which the constant framing leaves everywhere: a
meridian of the lower component with framing number zero.

## Main results

* `LayerCancel.ParallelPair.exists_isRinged`: the link is Kirby equivalent to the other
  components with such a meridian.
-/

noncomputable section

open Set Function Metric Complex
open scoped ContDiff

namespace Canon.LayerCancel

open LayerCrossing (turnFactor phase)
open Real (smoothTransition)
open SpatialFramedLink (FitsAt replace)

/-- A small disc round the crossing stays in the annulus over the period from zero to one. -/
theorem meridianPoint_mem {p : ℝ × ℝ}
    (hp : p ∈ Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (3 / 10 : ℝ) (7 / 10)) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    (p.1 - z.re / 20, p.2 - z.im / 20) ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rw [mem_closedBall, dist_zero_right] at hz
  obtain ⟨h1, h2⟩ := abs_le.1 ((abs_re_le_norm z).trans hz)
  obtain ⟨h3, h4⟩ := abs_le.1 ((abs_im_le_norm z).trans hz)
  exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
    ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩

namespace ParallelPair

variable {L : SpatialFramedLink} {i j : Fin L.numComponents} (P : ParallelPair L i j)

/-- The small disc round the crossing of the annulus. -/
def meridianDisc (p : ℝ × ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  P.chart (annulus (p.1 - z.re / 20, p.2 - z.im / 20))

theorem contDiff_meridianDisc (p : ℝ × ℝ) : ContDiff ℝ ∞ (P.meridianDisc p) :=
  P.contDiff_chart.comp (contDiff_annulus.comp
    ((contDiff_const.sub (Complex.reCLM.contDiff.div_const 20)).prodMk
      (contDiff_const.sub (Complex.imCLM.contDiff.div_const 20))))

/-- The differential of the small disc. -/
theorem fderiv_meridianDisc (p : ℝ × ℝ) (z v : ℂ) : fderiv ℝ (P.meridianDisc p) z v =
    fderiv ℝ P.chart (annulus (p.1 - z.re / 20, p.2 - z.im / 20))
      (-(v.re / 20), (-(v.im / 20)) • (turnFactor (p.1 - z.re / 20) - far) +
        ((p.2 - z.im / 20) * -(v.re / 20) * (2 * Real.pi * deriv phase (p.1 - z.re / 20))) •
          (I * turnFactor (p.1 - z.re / 20))) := by
  have hline : HasDerivAt (fun r : ℝ => z + r • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have hk : HasDerivAt (fun r : ℝ => (p.1 - (z + r • v).re / 20, p.2 - (z + r • v).im / 20))
      (-(v.re / 20), -(v.im / 20)) 0 :=
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).div_const 20).const_sub _ |>.prodMk
      (((Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).div_const 20).const_sub _)
  have h1 := (P.contDiff_chart.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_annulus hk)
  have h2 :=
    ((P.contDiff_meridianDisc p).differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by simp)
  simp only [zero_smul, add_zero] at h1
  exact h2.unique h1

/-- The last loop is the rim of the small disc. -/
theorem loopCurve_one (p : ℝ × ℝ) : P.loopCurve p 1 = fun τ => P.meridianDisc p (rimPoint τ) := by
  funext τ
  rw [rimPoint_eq, meridianDisc, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, loopCurve]
  simp [loop, loopWidth, loopHeight, div_eq_inv_mul]

/-- The constant field along a loop fits. -/
theorem fitsAt_one {p : ℝ × ℝ} (hp : p ∈ Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (3 / 10 : ℝ) (7 / 10))
    (hp0 : (annulus p).2 = 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    FitsAt L i (P.loopCurve p u) (P.loopFraming p u fun _ => (0, 1)) :=
  P.fitsAt_loop hp hp0 hu contDiff_const (fun _ => rfl) fun τ r => one_ne_smul_deriv_loop p u τ r

variable {p : ℝ × ℝ} (hp : p ∈ Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (3 / 10 : ℝ) (7 / 10))
  (hp0 : (annulus p).2 = 0)

include hp hp0

/-- Shrinking the first loop, its framing deformed to the constant one, is an isotopy. -/
theorem isIsotopicVia_shrink : (replace (P.fitsAt_loopField hp hp0 0)).IsIsotopicVia
    (replace (P.fitsAt_one hp hp0 (u := 1) ⟨zero_le_one, le_rfl⟩)) (Equiv.refl _) := by
  have hS : ∀ u, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine (SpatialFramedLink.isIsotopicVia_replace (C := fun _ => P.loopCurve p 0)
    (W := fun v => P.loopFraming p 0 (loopField p v))
    (((P.contDiff_loopCurve p).comp (contDiff_prodMk_right 0)).comp contDiff_snd)
    (P.contDiff_loopFraming p contDiff_const (contDiff_loopField p))
    (fun v => P.fitsAt_loopField hp hp0 v) (P.fitsAt_loopField hp hp0 0)
    (P.fitsAt_one hp hp0 (u := 0) ⟨le_rfl, zero_le_one⟩) rfl rfl rfl ?_).trans
    (SpatialFramedLink.isIsotopicVia_replace (C := fun u => P.loopCurve p (smoothTransition u))
      (W := fun u => P.loopFraming p (smoothTransition u) fun _ => (0, 1))
      ((P.contDiff_loopCurve p).comp
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
      (P.contDiff_loopFraming p (Real.smoothTransition.contDiff.comp contDiff_fst) contDiff_const)
      (fun u => P.fitsAt_one hp hp0 (hS u)) (P.fitsAt_one hp hp0 (u := 0) ⟨le_rfl, zero_le_one⟩)
      (P.fitsAt_one hp hp0 (u := 1) ⟨zero_le_one, le_rfl⟩)
      (by simp [Real.smoothTransition.zero]) (by simp [Real.smoothTransition.zero])
      (by simp [Real.smoothTransition.one]) (by simp [Real.smoothTransition.one]))
  funext τ
  show fderiv ℝ P.chart _ (loopField p 1 τ) = fderiv ℝ P.chart _ ((0 : ℝ), (1 : ℂ))
  rw [loopField_one]

omit hp hp0 in
theorem injective_fderiv_meridianDisc (z : ℂ) : Injective (fderiv ℝ (P.meridianDisc p) z) :=
  (injective_iff_map_eq_zero _).2 fun v hv => by
    rw [P.fderiv_meridianDisc] at hv
    obtain ⟨ha, hb⟩ := Prod.ext_iff.1 (P.injective_fderiv _ (hv.trans (map_zero _).symm))
    simp only [Prod.fst_zero, Prod.snd_zero] at ha hb
    rw [ha, mul_zero, zero_mul, zero_smul, add_zero] at hb
    exact Complex.ext (by simpa using ha)
      (by simpa [sub_ne_zero.2 (turnFactor_ne_far _)] using hb)

omit hp0 in
theorem injOn_meridianDisc : InjOn (P.meridianDisc p) (closedBall 0 1) := fun z hz z' hz' e => by
  obtain ⟨hw, n, hn⟩ := P.injective_mod _ _ e
  simp only [annulus_fst] at hn
  obtain ⟨⟨a1, a2⟩, -⟩ := meridianPoint_mem hp hz
  obtain ⟨⟨b1, b2⟩, -⟩ := meridianPoint_mem hp hz'
  simp only at a1 a2 b1 b2
  obtain rfl : n = 0 := by
    have : -1 < (n : ℝ) ∧ (n : ℝ) < 1 := ⟨by linarith, by linarith⟩
    have : -1 < n ∧ n < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    omega
  rw [Int.cast_zero, add_zero] at hn
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (injective_annulus
    (show annulus (p.1 - z.re / 20, p.2 - z.im / 20) = annulus (p.1 - z'.re / 20, p.2 - z'.im / 20)
      from Prod.ext hn.symm hw))
  simp at e1 e2
  exact Complex.ext e1 e2

omit hp hp0 in
/-- The constant framing along the rim leaves the small disc. -/
theorem fderiv_meridianDisc_ne_one (z v : ℂ) : fderiv ℝ (P.meridianDisc p) z v ≠
    fderiv ℝ P.chart (annulus (p.1 - z.re / 20, p.2 - z.im / 20)) (0, 1) := fun h => by
  rw [P.fderiv_meridianDisc] at h
  refine annulus_direction_ne_one (p.1 - z.re / 20) (-(v.re / 20)) (-(v.im / 20))
    ((p.2 - z.im / 20) * (2 * Real.pi * deriv phase (p.1 - z.re / 20)))
    (Eq.trans ?_ (P.injective_fderiv _ h))
  refine Prod.ext rfl ?_
  simp only [real_smul]
  push_cast
  ring

/-- The small disc meets the link only at its centre, on the lower component. -/
theorem meridianDisc_ne_curve {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (hz0 : z ≠ 0)
    {k : Fin L.numComponents} (hk : k ≠ i) (t : ℝ) : P.meridianDisc p z ≠ L.curve k t := fun e => by
  obtain ⟨h1, h2⟩ := meridianPoint_mem hp hz
  rcases eq_or_ne k j with rfl | hkj
  · rw [P.curve_lower] at e
    have := eq_of_annulus_eq_zero (p := (p.1 - z.re / 20, p.2 - z.im / 20)) (q := p)
      ⟨⟨h1.1.le, h1.2.le⟩, h2⟩
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
        ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩ (P.injective_mod _ _ e).1 hp0
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 this
    simp at e1 e2
    exact hz0 (Complex.ext e1 e2)
  · exact P.others k hk hkj t _ ((norm_annulus_le h2).trans (by norm_num)) e.symm

omit hp in
/-- The lower component crosses the small disc. -/
theorem crosses_meridianDisc (hd : deriv phase p.1 ≠ 0) (hl : p.2 ∈ Icc (0 : ℝ) 1) (z : ℂ) :
    P.meridianDisc p 0 = L.curve j p.1 ∧
      fderiv ℝ (P.meridianDisc p) 0 z ≠ deriv (L.curve j) p.1 := by
  have hann : annulus p = (p.1, 0) := Prod.ext rfl hp0
  refine ⟨by simp [meridianDisc, hann, P.curve_lower], fun e => ?_⟩
  have hcurve : HasDerivAt (L.curve j) (fderiv ℝ P.chart (p.1, 0) (1, 0)) p.1 := by
    rw [funext P.curve_lower]
    exact HasFDerivAt.comp_hasDerivAt p.1 (P.contDiff_chart.differentiable (by simp) _).hasFDerivAt
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 (0 : ℂ)))
  rw [P.fderiv_meridianDisc, hcurve.deriv] at e
  simp only [zero_re, zero_im, zero_div, sub_zero, hann] at e
  obtain ⟨ha, hb⟩ := Prod.ext_iff.1 (P.injective_fderiv _ e)
  simp only at ha hb
  obtain ⟨s, hs, hs0, hs5, hsl⟩ := turnFactor_of_annulus_eq_zero hl hp0
  obtain ⟨e1, e2⟩ := Complex.ext_iff.1 hb
  rw [ha] at e1 e2
  simp [hs, far] at e1 e2
  set K := p.2 * (2 * Real.pi * deriv phase p.1) * s with hK
  have : K * 5 = 0 := by
    rw [hK]
    linear_combination (-2) * e1 + e2
  have hl0 : p.2 ≠ 0 := fun h => by rw [h] at hsl; simp at hsl
  simp [hK, hl0, hd, hs0.ne, Real.pi_ne_zero] at this

include P in
/-- The link is Kirby equivalent to the link of the other components with a meridian, framed
zero, of the lower one. -/
theorem exists_isRinged_of_puncture (hd : deriv phase p.1 ≠ 0) {m : ℕ}
    (f : Option (Fin m) ≃ {k : Fin L.numComponents // k ≠ i}) 
    (hf : (f none : Fin L.numComponents) = j) :
    ∃ L' : SpatialFramedLink, L.IsKirbyEquivalent L' ∧
      L'.IsRinged (L.selectComponents
        (finSuccEquivLast.toEmbedding.trans (f.toEmbedding.trans (.subtype _)))).toLink
        (Fin.last m) (fun k => L.framingNumber
          (f (finSuccEquivLast k) : Fin L.numComponents)) 0 := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set B := replace (P.fitsAt_one hp hp0 h1)
  refine ⟨B, ?_, ?_⟩
  · exact Relation.EqvGen.trans _ _ _ (.rel _ _ (.inr (.inr (.inr
      ⟨L, replace (P.fitsAt_loopField hp hp0 0),
        (SpatialFramedLink.isIsotopic_refl L).isIsotopicUnoriented,
        ⟨_, _, _, _, _, P.isBandedAlong_loop hp hp0⟩,
        (SpatialFramedLink.isIsotopic_refl _).isIsotopicUnoriented⟩))))
      (.rel _ _ (.inl (SpatialFramedLink.IsIsotopic.isIsotopicUnoriented
        ⟨_, P.isIsotopicVia_shrink hp hp0⟩)))
  have hcurve : B.curve i = P.loopCurve p 1 := SpatialFramedLink.replace_curve_self _
  have hframe : B.framing i = P.loopFraming p 1 fun _ => (0, 1) :=
    SpatialFramedLink.replace_framing_self _
  let g : Option {k : Fin L.numComponents // k ≠ i} ≃ Fin L.numComponents :=
    Equiv.optionSubtypeNe i
  let e : Option (Fin (m + 1)) ≃ Fin B.numComponents :=
    (Equiv.optionCongr (finSuccEquivLast.trans f)).trans g
  have henone : e none = i := Equiv.optionSubtypeNe_none i
  have hesome : ∀ k, e (some k) = (f (finSuccEquivLast k) : Fin L.numComponents) := fun k =>
    Equiv.optionSubtypeNe_some i _
  refine ⟨e, fun k => ⟨?_, ?_⟩, ⟨P.meridianDisc p, ?_, ?_⟩, ?_⟩
  · exact (congrArg (fun x => range (B.curve x)) (hesome k)).trans
      (congrArg range (SpatialFramedLink.replace_curve_of_ne _ (f (finSuccEquivLast k)).2))
  · refine (congrArg B.framingNumber (hesome k)).trans ?_
    have hk := (f (finSuccEquivLast k)).2
    have hc := SpatialFramedLink.replace_curve_of_ne (P.fitsAt_one hp hp0 h1) hk
    have hw := SpatialFramedLink.replace_framing_of_ne (P.fitsAt_one hp hp0 h1) hk
    refine B.framingNumber_eq_of_hasPushOffLinking _ ?_
    rw [hc, hw]
    exact L.hasPushOffLinking_framingNumber _
  · refine ⟨P.contDiff_meridianDisc p, fun z _ => P.injective_fderiv_meridianDisc z,
      P.injOn_meridianDisc hp, ⟨p.1, ?_⟩, fun z hz hz0 hm => ?_⟩
    · have hlast : (f (finSuccEquivLast (Fin.last m)) : Fin L.numComponents) = j := by simp [hf]
      have hc := P.crosses_meridianDisc hp0 hd ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
      show _ = L.curve (f (finSuccEquivLast (Fin.last m)) : Fin L.numComponents) _ ∧ ∀ z, _ ≠
        deriv (L.curve (f (finSuccEquivLast (Fin.last m)) : Fin L.numComponents)) _
      rw [hlast]
      exact ⟨(hc 0).1, fun z => (hc z).2⟩
    · obtain ⟨k, t, hkt⟩ := mem_iUnion.1 hm
      exact P.meridianDisc_ne_curve hp hp0 hz hz0 (f (finSuccEquivLast k)).2 t hkt.symm
  · refine (congrArg (fun x => range (B.curve x)) henone).trans ?_
    rw [hcurve, P.loopCurve_one p, ← range_rimPoint, ← range_comp]
    rfl
  · refine (congrArg B.framingNumber henone).trans ?_
    refine B.framingNumber_eq_of_hasPushOffLinking _ ?_
    rw [hcurve, hframe, P.loopCurve_one p]
    refine hasPushOffLinking_rim_zero (P.contDiff_meridianDisc p)
      (fun z _ => P.injective_fderiv_meridianDisc z) (P.injOn_meridianDisc hp)
      (P.fitsAt_one hp hp0 h1).isFraming.smooth (P.fitsAt_one hp hp0 h1).isFraming.periodic
      fun t w => ?_
    have := P.fderiv_meridianDisc_ne_one (p := p) (rimPoint t) w
    have he : annulus (loop p 1 t) =
        annulus (p.1 - (rimPoint t).re / 20, p.2 - (rimPoint t).im / 20) := by
      rw [rimPoint_eq, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
      simp [loop, loopWidth, loopHeight, div_eq_inv_mul]
    simpa only [loopFraming, he] using this

omit hp hp0

/-- A parallel pair is Kirby equivalent to the other components with a meridian, framed zero, of
the lower one. -/
theorem exists_isRinged {m : ℕ} (P : ParallelPair L i j)
    (f : Option (Fin m) ≃ {k : Fin L.numComponents // k ≠ i})
    (hf : (f none : Fin L.numComponents) = j) :
    ∃ L' : SpatialFramedLink, L.IsKirbyEquivalent L' ∧
      L'.IsRinged (L.selectComponents
        (finSuccEquivLast.toEmbedding.trans (f.toEmbedding.trans (.subtype _)))).toLink
        (Fin.last m) (fun k => L.framingNumber
          (f (finSuccEquivLast k) : Fin L.numComponents)) 0 := by
  obtain ⟨p, hp, hp0, hd⟩ := exists_puncture
  exact P.exists_isRinged_of_puncture hp hp0 hd f hf

end ParallelPair

end Canon.LayerCancel
