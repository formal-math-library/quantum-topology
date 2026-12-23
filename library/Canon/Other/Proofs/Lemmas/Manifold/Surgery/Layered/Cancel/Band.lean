import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Cancel.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Crossing.BandChart

/-!
# The band of a parallel pair

The band joins the upper component to the push-off of the lower one at time zero, across the
annulus between them, in a chart whose vertical is the common direction of the two framings
there. It gives a band slide of the upper component over the lower one, to the first loop round
the crossing of the annulus.

## Main definitions

* `LayerCancel.bandPoint`: the chart of the band, in coordinates round the lower component.

## Main results

* `LayerCancel.ParallelPair.isBandedAlong_loop`.
-/

noncomputable section

open Set Function Complex
open scoped ContDiff

namespace Canon.LayerCancel

open LayerCrossing (turnFactor sideways)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The chart of the band in coordinates round the lower component. -/
def bandPoint (q : E3) : ℝ × ℂ := (sideways (q 1) / 10, ⟨1 + q 2 / 4, 1 - q 0⟩)

theorem contDiff_bandPoint : ContDiff ℝ ∞ bandPoint :=
  (((contDiff_const.mul (LayerCrossing.contDiff_squash (by norm_num))).comp
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).div_const 10).prodMk
      (Complex.equivRealProdCLM.symm.contDiff.comp
        ((contDiff_const.add
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.div_const 4)).prodMk
          (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)))

theorem abs_bandPoint_time_lt (q : E3) : |(bandPoint q).1| < 3 / 10 := by
  rw [show (bandPoint q).1 = sideways (q 1) / 10 from rfl, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 10)]
  linarith [LayerCrossing.abs_sideways_lt (q 1)]

theorem hasFDerivAt_bandPoint (q v : E3) :
    fderiv ℝ bandPoint q v =
      (3 * LayerCrossing.squashSlope 5 (q 1) * v 1 / 10, ⟨v 2 / 4, -v 0⟩) := by
  have hd := ((contDiff_bandPoint.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q) (by simp))
  rw [one_smul] at hd
  have h0 : ∀ k, HasDerivAt (fun r : ℝ => (q + r • v) k) (v k) 0 := fun k => by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v k)).const_add (q k)
  have hside : HasDerivAt sideways (3 * LayerCrossing.squashSlope 5 (q 1)) (q 1) :=
    (LayerCrossing.hasDerivAt_squash (by norm_num) _).const_mul 3
  have h1 := (hside.comp_of_eq (0 : ℝ) (h0 1) (by simp)).div_const 10
  have h2 := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((((h0 2).div_const 4).const_add 1).prodMk ((h0 0).const_sub 1))
  exact hd.unique (h1.prodMk h2)

theorem injective_fderiv_bandPoint (q : E3) : Injective (fderiv ℝ bandPoint q) :=
  (injective_iff_map_eq_zero _).2 fun v h => by
    rw [hasFDerivAt_bandPoint] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨h2, h0⟩ := Complex.ext_iff.1 h2
    have := (LayerCrossing.squashSlope_pos (c := 5) (by norm_num) (q 1)).ne'
    simp [this] at h1 h2 h0
    ext k
    fin_cases k <;> simp [h0, h1, h2]

/-- The vertical direction of the band is the real direction across the core. -/
theorem fderiv_bandPoint_vertical (q : E3) :
    fderiv ℝ bandPoint q (EuclideanSpace.single 2 1) = (4 : ℝ)⁻¹ • (0, 1) := by
  rw [hasFDerivAt_bandPoint]
  simp [Complex.ext_iff]

/-- The band keeps within distance eight of the core. -/
theorem norm_bandPoint_lt {q : E3} (hq : q ∈ bandCube) : ‖(bandPoint q).2‖ < 8 := by
  refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
  have h0 := abs_le.1 (hq 0)
  have h2 := abs_le.1 (hq 2)
  have h3 : |1 + q 2 / 4| ≤ 3 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : |1 - q 0| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
  show |1 + q 2 / 4| + |1 - q 0| < 8
  linarith

/-- A time that the band takes modulo whole periods is near zero. -/
theorem turnFactor_of_bandPoint {q : E3} (hq : q ∈ bandCube) {t : ℝ} {n : ℤ}
    (h : t = (bandPoint q).1 + n) : turnFactor t = 1 := by
  rw [h, LayerCrossing.turnFactor_add_int, turnFactor, LayerCrossing.phase_of_near_zero]
  · simp
  all_goals
    have := abs_le.1 (LayerCrossing.sideways_mem (hq 1))
    show _ ≤ _
    simp only [bandPoint]
    linarith [this.1, this.2]

/-- Near time zero the band covers the annulus. -/
theorem exists_bandPoint_eq {x : ℝ × ℝ} (ht : x.1 ∈ Icc (0 : ℝ) 1)
    (hn : 3 / 10 ≤ |x.1 - 1 / 2|) (hl : x.2 ∈ Icc (0 : ℝ) 1) :
    ∃ q ∈ bandCube, q 2 = 0 ∧ (bandPoint q).2 = (annulus x).2 ∧
      ∃ n : ℤ, (bandPoint q).1 = x.1 + n := by
  obtain ⟨n, hn'⟩ : ∃ n : ℤ, |10 * (x.1 + n)| ≤ 2 := by
    rcases le_abs.1 hn with h | h
    · exact ⟨-1, abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith [ht.2]⟩⟩
    · exact ⟨0, abs_le.2 ⟨by push_cast; linarith [ht.1], by push_cast; linarith⟩⟩
  obtain ⟨y, hy, hye⟩ := LayerCrossing.exists_sideways_eq hn'
  have hout : x.1 ∉ Ioo (1 / 4 : ℝ) (3 / 4) := fun h => by
    rcases le_abs.1 hn with e | e <;> linarith [h.1, h.2]
  refine ⟨!₂[2 * x.2 - 1, y, 0], fun k => ?_, rfl, ?_, n, ?_⟩
  · fin_cases k
    · exact abs_le.2 ⟨by simpa using by linarith [hl.1], by simpa using by linarith [hl.2]⟩
    · exact hy
    · simp
  · simp [bandPoint, annulus, (turnFactor_eq_one_of_notMem ht hout).1, far, Complex.ext_iff]
    ring
  · simp [bandPoint, hye]

namespace ParallelPair

variable {L : SpatialFramedLink} {i j : Fin L.numComponents} (P : ParallelPair L i j)

/-- The chart of the band in space. -/
def bandChart (q : E3) : E3 := P.chart (bandPoint q)

theorem injective_bandChart : Injective P.bandChart := fun q q' h => by
  obtain ⟨hw, n, hn⟩ := P.injective_mod _ _ h
  have h1 := abs_lt.1 (abs_bandPoint_time_lt q)
  have h2 := abs_lt.1 (abs_bandPoint_time_lt q')
  obtain rfl : n = 0 := by
    have : -1 < (n : ℝ) ∧ (n : ℝ) < 1 := ⟨by linarith, by linarith⟩
    have : -1 < n ∧ n < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    omega
  simp [bandPoint, Complex.ext_iff] at hw hn
  ext k
  fin_cases k
  exacts [hw.2, (LayerCrossing.strictMono_sideways.injective hn).symm, hw.1]

theorem fderiv_bandChart (q v : E3) : fderiv ℝ P.bandChart q v =
    fderiv ℝ P.chart (bandPoint q) (fderiv ℝ bandPoint q v) :=
  DFunLike.congr_fun (((P.contDiff_chart.differentiable (by simp) _).hasFDerivAt.comp q
    (contDiff_bandPoint.differentiable (by simp) q).hasFDerivAt).fderiv) v

/-- Where the band passes, the real direction across the core points vertically. -/
theorem exists_vertical {q : E3} {x : ℝ × ℂ} {n : ℤ} (hn : x.1 = (bandPoint q).1 + n)
    (hw : x.2 = (bandPoint q).2) :
    ∃ c : ℝ, 0 < c ∧ fderiv ℝ P.chart x (0, 1) =
      c • fderiv ℝ P.bandChart q (EuclideanSpace.single 2 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [P.fderiv_bandChart, fderiv_bandPoint_vertical, map_smul, smul_smul,
    mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_smul,
    show x = ((bandPoint q).1 + n, (bandPoint q).2) from Prod.ext hn hw, P.fderiv_chart_add_int]

/-- Near time zero the band covers the annulus in space. -/
theorem mem_image_bandChart {x : ℝ × ℝ} (ht : x.1 ∈ Icc (0 : ℝ) 1)
    (hn : 3 / 10 ≤ |x.1 - 1 / 2|) (hl : x.2 ∈ Icc (0 : ℝ) 1) :
    P.chart (annulus x) ∈ P.bandChart '' bandCube := by
  obtain ⟨q, hq, -, hw, n, hq1⟩ := exists_bandPoint_eq ht hn hl
  refine ⟨q, hq, ?_⟩
  rw [bandChart, show bandPoint q = (x.1 + n, (annulus x).2) from Prod.ext hq1 hw, P.chart_add_int]
  rfl

/-- What the cube of the band holds of a curve at position `w` across the core. -/
theorem preimage_inter_bandCube {γ : ℝ → E3} {w : ℝ → ℂ} (hγ : ∀ t, γ t = P.chart (t, w t))
    {a : ℝ} (hw : ∀ t, turnFactor t = 1 → w t = ⟨1, 1 - a⟩) (ha : |a| ≤ 2) :
    P.bandChart ⁻¹' range γ ∩ bandCube = bandSide a := by
  ext q
  constructor
  · rintro ⟨⟨t, ht⟩, hq⟩
    rw [hγ] at ht
    obtain ⟨e, n, hn⟩ := P.injective_mod _ _ ht.symm
    rw [hw t (turnFactor_of_bandPoint hq hn)] at e
    simp [bandPoint, Complex.ext_iff] at e
    exact ⟨e.2, hq 1, by linarith [e.1]⟩
  · rintro ⟨h0, h1, h2⟩
    have hq : q ∈ bandCube := fun k => by
      fin_cases k
      · exact h0.symm ▸ ha
      · exact h1
      · simp [h2]
    refine ⟨⟨(bandPoint q).1, ?_⟩, hq⟩
    rw [hγ, hw _ (turnFactor_of_bandPoint hq (n := 0) (by simp)), bandChart,
      show bandPoint q = ((bandPoint q).1, (⟨1, 1 - a⟩ : ℂ)) by simp [bandPoint, h0, h2]]

/-- A curve framed across the core at time zero is vertically framed in the band. -/
theorem isVerticalInCube {γ v : ℝ → E3} {w : ℝ → ℂ} {u : ℝ → ℂ} (hγ : ∀ t, γ t = P.chart (t, w t))
    (hv : ∀ t, v t = fderiv ℝ P.chart (t, w t) (0, u t))
    (hu : ∀ t, turnFactor t = 1 → u t = 1) :
    SpatialFramedLink.IsVerticalInCube P.bandChart γ v := fun t q hq e => by
  rw [hγ] at e
  obtain ⟨ew, n, hn⟩ := P.injective_mod _ _ e
  obtain ⟨c, hc, h⟩ := P.exists_vertical (x := (t, w t)) hn ew.symm
  exact ⟨c, hc, by rw [hv, hu t (turnFactor_of_bandPoint hq hn), h]⟩

variable {p : ℝ × ℝ} (hp : p ∈ Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (3 / 10 : ℝ) (7 / 10))
  (hp0 : (annulus p).2 = 0)

include hp

/-- The first loop with its framing fits in the place of the upper component. -/
theorem fitsAt_loopField (hp0 : (annulus p).2 = 0) (v : ℝ) :
    SpatialFramedLink.FitsAt L i (P.loopCurve p 0) (P.loopFraming p 0 (loopField p v)) := by
  have h1 : ContDiff ℝ ∞ (loopField p v) := by
    simpa only [comp_def, uncurry_apply_pair] using
      (contDiff_loopField p).comp (contDiff_prodMk_right v)
  exact P.fitsAt_loop hp hp0 (left_mem_Icc.2 zero_le_one) h1 (periodic_loopField p v)
    (fun τ r => loopField_ne_smul hp v τ r)

omit hp

include P

/-- The outer edge of the annulus round the lower component. -/
theorem pushOff_one (t : ℝ) : L.pushOff j 1 t = P.chart (t, turnFactor t) := by
  rw [P.pushOff_lower (right_mem_Icc.2 zero_le_one), one_smul]

/-- The framing of the lower component, at the outer edge. -/
theorem framing_lower_edge (t : ℝ) :
    L.framing j t = fderiv ℝ P.chart (t, turnFactor t) (0, turnFactor t) :=
  (P.framing_lower t).trans (P.fderiv_chart_across t
    (by rw [LayerCrossing.norm_turnFactor]; norm_num) _).symm

/-- The lower component has an annulus of width one along its framing. -/
theorem isParallelWidth_lower : L.IsParallelWidth j 1 := by
  have hgw : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → ∀ t, ‖r • turnFactor t‖ < 8 := fun {r} h t => by
    rw [norm_smul, LayerCrossing.norm_turnFactor, mul_one, Real.norm_eq_abs, abs_of_nonneg h.1]
    linarith [h.2]
  refine ⟨one_pos, fun r hr t => ?_, fun s hs r hr t u e => ?_, fun k hk r hr t u e => ?_⟩
  · have hd : HasDerivAt (L.pushOff j r) (fderiv ℝ P.chart (t, r • turnFactor t)
        (1, r • deriv turnFactor t)) t := by
      rw [funext (P.pushOff_lower hr)]
      exact HasFDerivAt.comp_hasDerivAt t (P.contDiff_chart.differentiable (by simp) _).hasFDerivAt
        ((hasDerivAt_id' t).prodMk
          ((LayerCrossing.contDiff_turnFactor.differentiable (by simp) t).hasDerivAt.const_smul r))
    rw [hd.deriv, P.framing_lower, ← P.fderiv_chart_across t (hgw hr t)]
    refine LinearIndependent.pair_iff.2 fun x y h => ?_
    rw [← map_smul, ← map_smul, ← map_add] at h
    have h' := Prod.ext_iff.1 (P.injective_fderiv _ (h.trans (map_zero _).symm))
    simp at h'
    have hx : x = 0 := h'.1
    rw [hx] at h'
    simp [LayerCrossing.turnFactor_ne_zero] at h'
    exact ⟨hx, h'⟩
  · rw [P.pushOff_lower hs, P.pushOff_lower hr] at e
    obtain ⟨hw, n, hn⟩ := P.injective_mod _ _ e
    refine ⟨?_, n, hn⟩
    have := congrArg (‖·‖) hw
    simpa [norm_smul, LayerCrossing.norm_turnFactor, abs_of_nonneg hs.1, abs_of_nonneg hr.1]
      using this
  · rw [P.pushOff_lower hr] at e
    rcases eq_or_ne k i with rfl | hki
    · rw [P.curve_upper] at e
      have := congrArg normSq (P.injective_mod _ _ e).1
      rw [normSq_eq_norm_sq, norm_smul, LayerCrossing.norm_turnFactor] at this
      simp [far, normSq_apply] at this
      nlinarith [hr.1, hr.2]
    · exact P.others k hki hk u _ (hgw hr t).le e.symm

/-- The other components miss the band. -/
theorem disjoint_bandChart {k : Fin L.numComponents} (hk : k ≠ i) :
    Disjoint (range (L.curve k)) (P.bandChart '' bandCube) := by
  refine disjoint_left.2 ?_
  rintro x ⟨t, rfl⟩ ⟨q, hq, e⟩
  rcases eq_or_ne k j with rfl | hkj
  · rw [P.curve_lower] at e
    have := congrArg re (P.injective_mod _ _ e).1
    simp [bandPoint] at this
    linarith [(abs_le.1 (hq 2)).1]
  · exact P.others k hk hkj t _ (norm_bandPoint_lt hq).le e.symm

/-- A point of the first loop at a time of the band. -/
theorem loopCurve_eq_bandChart {τ : ℝ} {q : E3} (hq : q ∈ bandCube)
    (e : P.bandChart q = P.loopCurve p 0 τ) :
    turnFactor (loop p 0 τ).1 = 1 ∧ (loop p 0 τ).1 ∉ Ioo (1 / 4 : ℝ) (3 / 4) ∧
      (annulus (loop p 0 τ)).2 = (bandPoint q).2 ∧
        ∃ n : ℤ, (loop p 0 τ).1 = (bandPoint q).1 + n := by
  obtain ⟨ew, n, hn⟩ := P.injective_mod _ _ e
  simp only [annulus_fst] at hn
  refine ⟨turnFactor_of_bandPoint hq hn, ?_, ew.symm, n, hn⟩
  intro hin
  have hs := abs_le.1 (LayerCrossing.sideways_mem (hq 1))
  simp only [bandPoint] at hn
  have hlo : (0 : ℝ) < n := by linarith [hin.1, hs.2]
  have hhi : (n : ℝ) < 1 := by linarith [hin.2, hs.1]
  have : 0 < n ∧ n < 1 := ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  omega

include hp

/-- Outside the band the first loop runs along the two parents, and covers them. -/
theorem range_loopCurve_diff : range (P.loopCurve p 0) \ P.bandChart '' bandCube =
    (range (L.curve i) ∪ range (L.pushOff j 1)) \ P.bandChart '' bandCube := by
  have hmem := fun τ => loop_mem (left_mem_Icc.2 zero_le_one) hp τ
  ext x
  constructor
  · rintro ⟨⟨τ, rfl⟩, hout⟩
    refine ⟨?_, hout⟩
    have hedge : |(loop p 0 τ).1 - 1 / 2| ≤ 3 / 10 := le_of_lt <| lt_of_not_ge fun hge =>
      hout (P.mem_image_bandChart ⟨(hmem τ).1.1.le, (hmem τ).1.2.le⟩ hge (hmem τ).2)
    rcases loop_zero_snd hedge with ⟨hl, -⟩ | ⟨hl, -⟩
    · refine .inl ⟨(loop p 0 τ).1, ?_⟩
      rw [P.curve_upper, loopCurve,
        show annulus (loop p 0 τ) = ((loop p 0 τ).1, far) by simp [annulus, hl]]
    · refine .inr ⟨(loop p 0 τ).1, ?_⟩
      rw [P.pushOff_one, loopCurve, show annulus (loop p 0 τ) =
        ((loop p 0 τ).1, turnFactor (loop p 0 τ).1) by simp [annulus, hl]]
  · rintro ⟨hx, hout⟩
    refine ⟨?_, hout⟩
    obtain ⟨s, l, hl, rfl⟩ : ∃ s l, (l = 0 ∨ l = 1) ∧ x = P.chart (annulus (s, l)) := by
      rcases hx with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · exact ⟨s, 0, .inl rfl, by rw [P.curve_upper, annulus_zero]⟩
      · exact ⟨s, 1, .inr rfl, by rw [P.pushOff_one, annulus_one]⟩
    have hper : P.chart (annulus (s, l)) = P.chart (annulus (Int.fract s, l)) := by
      conv_lhs => rw [← Int.fract_add_floor s]
      rw [show annulus (Int.fract s + ⌊s⌋, l) = (Int.fract s + ⌊s⌋, (annulus (Int.fract s, l)).2)
        from Prod.ext rfl (by simp only [annulus, LayerCrossing.turnFactor_add_int]),
        P.chart_add_int]
      rfl
    rw [hper] at hout ⊢
    have hlI : l ∈ Icc (0 : ℝ) 1 := by rcases hl with rfl | rfl <;> simp
    obtain ⟨τ, hτ⟩ := exists_loop_zero (p := p) (le_of_lt <| lt_of_not_ge fun hge => hout
      (P.mem_image_bandChart (x := (Int.fract s, l))
        ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ hge hlI)) l hl
    exact ⟨τ, by rw [loopCurve, hτ]⟩

/-- In the band the first loop stays in its plane, off the middle line. -/
theorem preimage_loopCurve_subset :
    P.bandChart ⁻¹' range (P.loopCurve p 0) ∩ bandCube ⊆ {q | q 1 ≠ 0 ∧ q 2 = 0} := by
  rintro q ⟨⟨τ, hτ⟩, hq⟩
  obtain ⟨hg, -, hw, n, hn⟩ := P.loopCurve_eq_bandChart hq hτ.symm
  refine ⟨fun h1 => ?_, ?_⟩
  · have h1' : (bandPoint q).1 = 0 := by simp [bandPoint, h1, LayerCrossing.sideways_zero]
    rw [h1', zero_add] at hn
    obtain ⟨ht0, ht1⟩ := (loop_mem (left_mem_Icc.2 zero_le_one) hp τ).1
    rw [hn] at ht0 ht1
    norm_cast at ht0 ht1
    omega
  · have := congrArg re hw
    simp [annulus, bandPoint, hg, far] at this
    linarith

/-- The first loop with its framing is vertical in the band. -/
theorem isVerticalInCube_loopCurve : SpatialFramedLink.IsVerticalInCube P.bandChart
    (P.loopCurve p 0) (P.loopFraming p 0 (loopField p 0)) := fun τ q hq e => by
  obtain ⟨-, hout, hw, n, hn⟩ := P.loopCurve_eq_bandChart hq e
  obtain ⟨c, hc, h⟩ := P.exists_vertical (x := annulus (loop p 0 τ)) hn hw
  exact ⟨c, hc, by rw [loopFraming, (loopField_zero hp τ).1 hout, h]⟩

omit hp in
/-- The share and, up to periods, the time of a point of the first loop on an edge. -/
theorem loop_eq_of_loopCurve_eq {τ s l : ℝ}
    (e : P.loopCurve p 0 τ = P.chart (s, (annulus (s, l)).2)) :
    (loop p 0 τ).2 = l ∧ ∃ n : ℤ, s = (loop p 0 τ).1 + n := by
  obtain ⟨ew, n, hn⟩ := P.injective_mod _ _ e
  refine ⟨?_, n, hn⟩
  have : annulus (loop p 0 τ) = annulus ((loop p 0 τ).1, l) := by
    refine Prod.ext rfl (ew.trans ?_)
    simp only [annulus_fst] at hn
    simp [annulus, hn, LayerCrossing.turnFactor_add_int]
  exact congrArg Prod.snd (injective_annulus this)

/-- The first loop keeps the framing of the upper component. -/
theorem keepsFraming_upper (S : Set E3) : SpatialFramedLink.KeepsFraming S (L.curve i)
    (L.framing i) (P.loopCurve p 0) (P.loopFraming p 0 (loopField p 0)) := fun τ s _ e => by
  rw [P.curve_upper, show far = (annulus (s, 0)).2 by simp [annulus]] at e
  obtain ⟨hl, n, hn⟩ := P.loop_eq_of_loopCurve_eq e
  refine ⟨1, one_pos, ?_⟩
  rw [one_smul, P.framing_upper, hn, P.fderiv_chart_add_int, LayerCrossing.turnFactor_add_int,
    loopFraming, (loopField_zero hp τ).2.1 hl,
    show annulus (loop p 0 τ) = ((loop p 0 τ).1, far) by simp [annulus, hl]]

/-- The first loop keeps the framing of the push-off of the lower component. -/
theorem keepsFraming_lower (S : Set E3) : SpatialFramedLink.KeepsFraming S (L.pushOff j 1)
    (L.framing j) (P.loopCurve p 0) (P.loopFraming p 0 (loopField p 0)) := fun τ s _ e => by
  rw [P.pushOff_one, show turnFactor s = (annulus (s, 1)).2 by simp [annulus]] at e
  obtain ⟨hl, n, hn⟩ := P.loop_eq_of_loopCurve_eq e
  refine ⟨1, one_pos, ?_⟩
  rw [one_smul, P.framing_lower_edge, hn, LayerCrossing.turnFactor_add_int,
    P.fderiv_chart_add_int, loopFraming, (loopField_zero hp τ).2.2 hl,
    show annulus (loop p 0 τ) = ((loop p 0 τ).1, turnFactor (loop p 0 τ).1) by simp [annulus, hl]]

include hp0

/-- The slide of the upper component along the band makes it the first loop. -/
theorem isBandedAlong_loop :
    L.IsBandedAlong (SpatialFramedLink.replace (P.fitsAt_loopField hp hp0 0))
      (Equiv.refl (Fin L.numComponents)) i j 1 P.bandChart := by
  have hcurve := SpatialFramedLink.replace_curve_self (P.fitsAt_loopField hp hp0 0)
  have hframe := SpatialFramedLink.replace_framing_self (P.fitsAt_loopField hp hp0 0)
  refine ⟨P.ne, P.isParallelWidth_lower, P.contDiff_chart.comp contDiff_bandPoint,
    P.injective_bandChart, fun q => ?_,
    fun k hk => ⟨SpatialFramedLink.replace_curve_of_ne _ hk,
      SpatialFramedLink.replace_framing_of_ne _ hk⟩, fun k hk => P.disjoint_bandChart hk,
    P.preimage_inter_bandCube (w := fun _ => far) P.curve_upper
      (fun _ _ => by simp [far, Complex.ext_iff]; norm_num) (by norm_num),
    P.preimage_inter_bandCube P.pushOff_one (fun t h => by simp [h, Complex.ext_iff]) (by norm_num),
    fun s hs t q hq h2 e => ?_, ?_, ?_,
    P.isVerticalInCube P.curve_upper P.framing_upper (fun t h => by simp [h]),
    P.isVerticalInCube P.pushOff_one P.framing_lower_edge (fun t h => h), ?_, ?_, ?_⟩
  · exact fun a b h => injective_fderiv_bandPoint q
      (P.injective_fderiv _ (by rwa [P.fderiv_bandChart, P.fderiv_bandChart] at h))
  · rw [P.pushOff_lower (Ico_subset_Icc_self hs)] at e
    have := congrArg re (P.injective_mod _ _ e).1
    simp [bandPoint, h2] at this
    have h1 := (abs_re_le_norm (turnFactor t)).trans_eq (LayerCrossing.norm_turnFactor t)
    nlinarith [hs.1, hs.2, (abs_le.1 h1).2]
  · show range ((SpatialFramedLink.replace _).curve i) \ _ = _
    rw [hcurve]
    exact P.range_loopCurve_diff hp
  · show P.bandChart ⁻¹' range ((SpatialFramedLink.replace _).curve i) ∩ _ ⊆ _
    rw [hcurve]
    exact P.preimage_loopCurve_subset hp
  · show SpatialFramedLink.IsVerticalInCube P.bandChart ((SpatialFramedLink.replace _).curve i)
      ((SpatialFramedLink.replace _).framing i)
    rw [hcurve, hframe]
    exact P.isVerticalInCube_loopCurve hp
  · show SpatialFramedLink.KeepsFraming _ (L.curve i) (L.framing i)
      ((SpatialFramedLink.replace _).curve i) ((SpatialFramedLink.replace _).framing i)
    rw [hcurve, hframe]
    exact P.keepsFraming_upper hp _
  · show SpatialFramedLink.KeepsFraming _ (L.pushOff j 1) (L.framing j)
      ((SpatialFramedLink.replace _).curve i) ((SpatialFramedLink.replace _).framing i)
    rw [hcurve, hframe]
    exact P.keepsFraming_lower hp _

end ParallelPair

end Canon.LayerCancel
