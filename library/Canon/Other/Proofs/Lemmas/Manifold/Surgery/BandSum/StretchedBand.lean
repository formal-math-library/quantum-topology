import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveSegment
import Canon.Other.Proofs.Lemmas.Knot.Framing.ParallelWidth
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.SideChart
import Canon.Other.Proofs.Lemmas.Skein.Slide.NormalForm

/-!
# A band in normal form around a given band

The chart of a band slide is bent so that the two sides are straight, with exact vertical framings,
a little beyond the band, then stretched in `y`, so that the band becomes the part `|y| ≤ 9/16`
and what is at least a given amount away from its middle line becomes `1/2 ≤ |y|`, and thinned,
so that nothing else meets it. This gives band data in normal form.

## Main results

* `Canon.SpatialFramedLink.IsBandedAlong.exists_slideData`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open Skein.Slide

/-- The chart `ψ` is `φ` on the band, stretched in `y` so that the band is `|y| ≤ 9/16` and its
part with `m ≤ |y|` lies in `1/2 ≤ |y|`. -/
structure IsStretchedBand (φ ψ : E3 → E3) (m : ℝ) : Prop where
  exists_flat : ∀ q ∈ bandSquare, ∃ w : E3, w 0 = q 0 ∧ w 2 = 0 ∧ |w 1| ≤ 9 / 16 ∧
    (q 1 ≤ -m → w 1 ≤ -(1 / 2)) ∧ (m ≤ q 1 → 1 / 2 ≤ w 1) ∧ (q 1 = 2 → w 1 = 9 / 16) ∧
    (q 1 = -2 → w 1 = -(9 / 16)) ∧ ψ w = φ q ∧
    ∃ r : ℝ, 0 < r ∧ chartVertical ψ w = r • fderiv ℝ φ q (EuclideanSpace.single 2 1)
  notMem : ∀ w, w 2 = 0 → 9 / 16 < |w 1| → ψ w ∉ φ '' bandSquare

/-- An odd increasing function of slope `e` outside `[-9/16, 9/16]` that takes the value `2` at
`9/16` and is as small as `e / 2` up to `1/2`. -/
lemma exists_stretchedBandMap {e : ℝ} (he : 0 < e) (he' : e < 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 < deriv g y) ∧ (∀ y, g (-y) = -g y) ∧
      g (1 / 2) = e / 2 ∧ g (9 / 16) = 2 ∧ g 2 ≤ 2 + 2 * e := by
  set T := Real.smoothTransition
  set K : ℝ := 2 - 9 * e / 16
  have hK : 0 < K := by simp only [K]; linarith
  have hT : ∀ x, 0 ≤ deriv T x := fun x => Real.smoothTransition.monotone.deriv_nonneg
  have hd : ∀ x, HasDerivAt T (deriv T x) x := fun x =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt
  refine ⟨fun y => e * y + K * (T (16 * y - 8) - T (16 * -y - 8)),
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul
      ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
        contDiff_const)).sub (Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul contDiff_neg).sub contDiff_const)))), fun y => ?_,
    fun y => by ring_nf, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun x => T (16 * x - 8)) _ y :=
      (hd (16 * y - 8)).comp (h := fun x : ℝ => 16 * x - 8) y
        (((hasDerivAt_id' y).const_mul 16).sub_const 8)
    have h2 : HasDerivAt (fun x => T (16 * -x - 8)) _ y :=
      (hd (16 * -y - 8)).comp (h := fun x : ℝ => 16 * -x - 8) y
        (((hasDerivAt_neg' y).const_mul 16).sub_const 8)
    rw [((((hasDerivAt_id' y).const_mul e).fun_add ((h1.fun_sub h2).const_mul K))).deriv]
    nlinarith [hT (16 * y - 8), hT (16 * -y - 8),
      mul_nonneg hK.le (add_nonneg (hT (16 * y - 8)) (hT (16 * -y - 8)))]
  · simp only
    rw [show (16 : ℝ) * (1 / 2) - 8 = 0 by norm_num,
      show T 0 = 0 from Real.smoothTransition.zero,
      show T (16 * -(1 / 2) - 8) = 0 from Real.smoothTransition.zero_of_nonpos (by norm_num)]
    ring
  · simp only
    rw [show (16 : ℝ) * (9 / 16) - 8 = 1 by norm_num,
      show T 1 = 1 from Real.smoothTransition.one,
      show T (16 * -(9 / 16) - 8) = 0 from Real.smoothTransition.zero_of_nonpos (by norm_num)]
    simp only [K]
    ring
  · simp only
    rw [show T (16 * 2 - 8) = 1 from Real.smoothTransition.one_of_one_le (by norm_num),
      show T (16 * -2 - 8) = 0 from Real.smoothTransition.zero_of_nonpos (by norm_num)]
    simp only [K]
    linarith

namespace IsBandChart

variable {φ : E3 → E3}

/-- A short vertical step from a compact part of the plane `z = 0` leaves that plane. -/
lemma eventually_flat_notMem (hφ : IsBandChart φ) {K : Set E3} (hK : IsCompact K)
    (hK2 : ∀ q ∈ K, q 2 = 0) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q₀ ∈ K, r ≠ 0 → ∀ q,
      φ q = φ q₀ + r • fderiv ℝ φ q₀ (EuclideanSpace.single 2 1) → q 2 ≠ 0 := by
  set N : E3 → ℝ := fun q => ‖fderiv ℝ φ q (EuclideanSpace.single 2 1)‖
  have hN : Continuous N :=
    ((hφ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).norm
  suffices hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q₀ ∈ K, q₀ ∈ K → r ≠ 0 → ∀ q,
      φ q = φ q₀ + r • fderiv ℝ φ q₀ (EuclideanSpace.single 2 1) → q 2 ≠ 0 from
    hev.mono fun r h q₀ hq => h q₀ hq hq
  refine hK.eventually_forall_of_forall_eventually fun q₀ _ => ?_
  set l := (N q₀)⁻¹
  have hl : 0 < l := inv_pos.2 (norm_pos_iff.2 (hφ.vertical_ne q₀))
  have hc : Continuous fun p : ℝ × E3 => (φ p.2, p.1 * N p.2, hφ.vertical p.2) :=
    (hφ.smooth.continuous.comp continuous_snd).prodMk ((continuous_fst.mul
      (hN.comp continuous_snd)).prodMk (hφ.continuous_vertical.comp continuous_snd))
  have ht : Tendsto (fun p : ℝ × E3 => (φ p.2, p.1 * N p.2, hφ.vertical p.2))
      (𝓝 ((0 : ℝ), q₀)) (𝓝 (φ q₀, 0, hφ.vertical q₀)) := by
    simpa using hc.tendsto ((0 : ℝ), q₀)
  filter_upwards [ht.eventually (hφ.eventually_step q₀ (half_pos hl))] with p hp hpK hr q hq hq2
  have e : φ p.2 + (p.1 * N p.2) • hφ.vertical p.2 = φ q := by
    rw [hq, IsBandChart.vertical, smul_smul, mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 (hφ.vertical_ne _)), mul_one]
  have h2 := hp 2
  simp only [e, leftInverse_invFun hφ.injective _, if_true, hq2, hK2 p.2 hpK] at h2
  rw [sub_zero, zero_sub, abs_neg, abs_mul,
    show ‖fderiv ℝ φ q₀ (EuclideanSpace.single 2 1)‖⁻¹ = l from rfl, abs_of_pos hl] at h2
  nlinarith [abs_pos.2 (mul_ne_zero hr (norm_ne_zero_iff.2 (hφ.vertical_ne p.2)))]

/-- A closed set that misses the band misses a thin neighbourhood of it. -/
lemma exists_box {ψ : E3 → E3} (hψ : Continuous ψ) {C : Set E3} (hC : IsClosed C)
    (h : ∀ q ∈ bandSquare, ψ q ∉ C) :
    ∃ η : ℝ, 0 < η ∧ ∀ q : E3, |q 0| ≤ 2 → |q 1| ≤ 2 + η → |q 2| ≤ η → ψ q ∉ C := by
  have hev : ∀ᶠ r in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
      ψ !₂[p.1, p.2 + r.1, r.2] ∉ C := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun p hp => ?_
    have hc : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ => ψ !₂[z.2.1, z.2.2 + z.1.1, z.1.2] :=
      hψ.comp (by fun_prop)
    refine hc.continuousAt.eventually_mem (hC.isOpen_compl.mem_nhds (h _ ⟨fun k => ?_, ?_⟩))
    · fin_cases k <;> simp [abs_le, hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    · simp
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨η / 2, half_pos hη, fun q h0 h1 h2 => ?_⟩
  set y := max (-2) (min 2 (q 1))
  have hy : |q 1 - y| ≤ η / 2 := by
    obtain ⟨a, b⟩ := abs_le.1 h1
    rw [abs_le]
    rcases le_total 2 (q 1) with h | h
    · simp [y, h]; constructor <;> linarith
    rcases le_total (q 1) (-2) with h' | h'
    · simp [y, h, h']; constructor <;> linarith
    · simp [y, h, h']; linarith
  have := hball (y := (q 1 - y, q 2)) (by
      simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
      constructor <;> linarith) (q 0, y)
    ⟨abs_le.1 h0, le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have e : (!₂[q 0, y + (q 1 - y), q 2] : E3) = q := by
    ext k
    fin_cases k <;> simp
  simp only [e] at this
  exact this

end IsBandChart

namespace SpatialFramedLink

variable {A B : SpatialFramedLink} {e : Fin A.numComponents ≃ Fin B.numComponents}
  {i j : Fin A.numComponents} {ε : ℝ} {φ : E3 → E3}

/-- In a positive chart of a band slide there are band data in normal form: the banded component
and the push-off of the other one in other parameters, with framings changed by positive factors,
in a chart that is the given one on the band, stretched and bent outside it. -/
theorem IsBandedAlong.exists_slideData (h : A.IsBandedAlong B e i j ε φ)
    (hpos : ∀ q, 0 < (coordMatrix (fderiv ℝ φ q)).det) {m : ℝ} (hm : 0 < m) :
    ∃ D : SlideData (spectators A i j), IsStretchedBand φ D.φ m ∧
      range D.a = range (A.curve i) ∧
      (∀ t s, D.a t = A.curve i s → ∃ c : ℝ, 0 < c ∧ D.va t = c • A.framing i s) ∧
      range D.b = range (A.pushOff j ε) ∧
      (∀ t s, D.b t = A.pushOff j ε s → ∃ c : ℝ, 0 < c ∧ D.vb t = c • A.framing j s) ∧
      (∀ t, D.b t - D.width • D.vb t ∈ range (A.curve j)) ∧
      ∀ t s, D.b t - D.width • D.vb t = A.curve j s →
        ∃ c : ℝ, 0 < c ∧ D.vb t = c • A.framing j s := by
  obtain ⟨hij, ⟨hε, hind, hinj, hne⟩, hs, hi, hd, -, havoid, h1, h2, hann, -, -, v1, v2, -, -, -⟩ :=
    h
  have hφ : IsBandChart φ := ⟨hs, hi, hd⟩
  have hεI : ε ∈ Icc 0 ε := right_mem_Icc.2 hε.le
  set P := A.pushOff j ε
  have hPs : ∀ r, ContDiff ℝ ∞ (A.pushOff j r) := fun r =>
    (A.contDiff_uncurry_pushOff j).comp (contDiff_const.prodMk contDiff_id)
  have hPd : ∀ t, deriv P t ≠ 0 := fun t => (hind ε hεI t).ne_zero 0
  have hPi : ∀ s t, P s = P t → ∃ k : ℤ, t = s + k := fun s t e =>
    (hinj ε hεI ε hεI s t e).2
  have hp2 : ∀ {y : ℝ}, y ∈ Icc (-2 : ℝ) 2 → ∀ a : ℝ, !₂[a, y, 0] ∈ bandSide a := fun hy a =>
    ⟨by simp, by simpa using abs_le.2 hy, by simp⟩
  -- the parameters along the two sides
  have hside : ∀ (a : ℝ), ContDiff ℝ ∞ fun y : ℝ => φ !₂[a, y, 0] := fun a =>
    hs.comp (contDiff_euclidean.2 fun k => by
      fin_cases k
      exacts [contDiff_const, contDiff_id, contDiff_const])
  have hsd : ∀ (a y : ℝ), deriv (fun y : ℝ => φ !₂[a, y, 0]) y ≠ 0 := fun a y h0 => by
    have hl : HasDerivAt (fun y : ℝ => (!₂[a, y, 0] : E3)) (EuclideanSpace.single 1 1) y := by
      have : (fun y : ℝ => (!₂[a, y, 0] : E3)) =
          fun y => !₂[a, 0, 0] + y • EuclideanSpace.single 1 (1 : ℝ) := by
        funext y
        ext k
        fin_cases k <;> simp
      rw [this]
      simpa using ((hasDerivAt_id y).smul_const
        (EuclideanSpace.single 1 (1 : ℝ))).const_add (!₂[a, 0, 0] : E3)
    change deriv (φ ∘ fun y : ℝ => (!₂[a, y, 0] : E3)) y = 0 at h0
    rw [((hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y hl).deriv] at h0
    simpa using hd _ (h0.trans (map_zero _).symm)
  have hsi : ∀ a : ℝ, InjOn (fun y : ℝ => φ !₂[a, y, 0]) (Icc (-2) 2) := fun a y _ z _ e => by
    simpa using congrArg (fun q : E3 => q 1) (hi e)
  obtain ⟨τa, sa, da, ea, la⟩ := exists_param_of_mem_range (A.smooth i) (A.periodic i)
    (A.deriv_ne_zero i) (fun s t h => (A.eq_imp i i s t h).2) (hside (-1))
    (by norm_num : (-2 : ℝ) < 2) (fun y _ => hsd _ y) (hsi _)
    fun y hy => (h1.symm ▸ hp2 hy (-1) : !₂[-1, y, 0] ∈ φ ⁻¹' range (A.curve i) ∩ bandCube).1
  obtain ⟨τb, sb, db, eb, lb⟩ := exists_param_of_mem_range (hPs ε) (A.periodic_pushOff j ε)
    hPd hPi (hside 1)
    (by norm_num : (-2 : ℝ) < 2) (fun y _ => hsd _ y) (hsi _)
    fun y hy => (h2.symm ▸ hp2 hy 1 : !₂[1, y, 0] ∈ φ ⁻¹' range P ∩ bandCube).1
  set va : ℝ → E3 := A.framing i
  set vj : ℝ → E3 := A.framing j
  have hcube : ∀ {a y : ℝ}, |a| ≤ 1 → y ∈ Icc (-2 : ℝ) 2 → (!₂[a, y, 0] : E3) ∈ bandCube :=
    fun ha hy k => by
      obtain ⟨a0, a1⟩ := abs_le.1 ha
      fin_cases k <;> simp [abs_le] <;> constructor <;> linarith [hy.1, hy.2]
  -- the bent chart
  obtain ⟨G, κ, hκ, sG, iG, pG, flatG, sideG⟩ := exists_sideChart hφ
    (fun s y => if s then P (τb y) else A.curve i (τa y))
    (fun s y => if s then vj (τb y) else va (τa y))
    (fun s => by cases s; exacts [(A.smooth i).comp sa, (hPs ε).comp sb])
    (fun s => by cases s; exacts [(A.isFraming i).smooth.comp sa, (A.isFraming j).smooth.comp sb])
    (fun s y hy => by
      cases s <;> simp only [bandSideSign, Bool.false_eq_true, if_false, if_true]
      exacts [ea y hy, eb y hy])
    (fun s y hy => by
      cases s <;> simp only [bandSideSign, Bool.false_eq_true, if_false, if_true]
      · exact v1 _ _ (hcube (by norm_num) hy) (ea y hy).symm
      · exact v2 _ _ (hcube (by norm_num) hy) (eb y hy).symm)
  set φ₁ : E3 → E3 := φ ∘ G
  have hφ₁d : ∀ q v, fderiv ℝ φ₁ q v = fderiv ℝ φ (G q) (fderiv ℝ G q v) := fun q v => by
    rw [fderiv_comp q (hs.differentiable (by simp) _) (sG.differentiable (by simp) _)]
    rfl
  have hφ₁p : ∀ q, 0 < (coordMatrix (fderiv ℝ φ₁ q)).det := fun q => by
    rw [fderiv_comp q (hs.differentiable (by simp) _) (sG.differentiable (by simp) _),
      det_coordMatrix_comp]
    exact mul_pos (hpos _) (pG _)
  have hφ₁ : IsBandChart φ₁ := ⟨hs.comp sG, hi.comp iG,
    fun q => injective_of_det_coordMatrix_ne_zero (hφ₁p q).ne'⟩
  have hφ₁q : ∀ q ∈ bandSquare, φ₁ q = φ q := fun q hq =>
    congrArg φ (flatG q (hq.1 1) hq.2).1
  -- the length of the straight stretch
  obtain ⟨Y, hY2, hYκ, hYa, hYb⟩ : ∃ Y : ℝ, 2 < Y ∧ Y ≤ 2 + κ ∧
      |τa Y - τa (-Y)| < 1 ∧ |τb Y - τb (-Y)| < 1 := by
    have hev : ∀ᶠ y in 𝓝 (2 : ℝ), |τa y - τa (-y)| < 1 ∧ |τb y - τb (-y)| < 1 :=
      ((sa.continuous.sub (sa.continuous.comp continuous_neg)).abs.continuousAt.eventually_lt
        continuousAt_const la).and
      ((sb.continuous.sub (sb.continuous.comp continuous_neg)).abs.continuousAt.eventually_lt
        continuousAt_const lb)
    obtain ⟨Y, ⟨hA, hB⟩, h1, h2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioc_mem_nhdsGT (show (2 : ℝ) < 2 + κ by linarith))).exists
    exact ⟨Y, h1, h2, hA, hB⟩
  have hyκ : ∀ {y}, y ∈ Icc (-Y) Y → |y| ≤ 2 + κ := fun hy => (abs_le.2 hy).trans hYκ
  have lineA : ∀ y ∈ Icc (-Y) Y, φ₁ !₂[-1, y, 0] = A.curve i (τa y) ∧
      fderiv ℝ φ₁ !₂[-1, y, 0] (EuclideanSpace.single 2 1) = va (τa y) := fun y hy => by
    rw [hφ₁d]
    simpa [φ₁, bandSideSign] using sideG false y (hyκ hy)
  have lineB : ∀ y ∈ Icc (-Y) Y, φ₁ !₂[1, y, 0] = P (τb y) ∧
      fderiv ℝ φ₁ !₂[1, y, 0] (EuclideanSpace.single 2 1) = vj (τb y) := fun y hy => by
    rw [hφ₁d]
    simpa [φ₁, bandSideSign] using sideG true y (hyκ hy)
  obtain ⟨pa, qa, covA, missA⟩ := exists_rest_interval sa.continuous da (Y := Y) (by linarith) hYa
  obtain ⟨pb, qb, covB, missB⟩ := exists_rest_interval sb.continuous db (Y := Y) (by linarith) hYb
  -- near the second side the annulus leaves the plane of the band
  obtain ⟨δ, hδ, hδε, hflat⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ y ∈ Icc (-Y) Y, ∀ r ∈ Ioc 0 δ,
      ∀ q, φ₁ q = P (τb y) - r • vj (τb y) → q 2 ≠ 0 := by
    have hK : IsCompact ((fun y : ℝ => (!₂[1, y, 0] : E3)) '' Icc (-Y) Y) :=
      isCompact_Icc.image (by fun_prop)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hφ₁.eventually_flat_notMem hK
      (by rintro _ ⟨y, -, rfl⟩; simp))
    refine ⟨min (δ / 2) ε, lt_min (half_pos hδ) hε, min_le_right _ _,
      fun y hy r hr q hq => hball (y := -r) ?_ _ ⟨y, hy, rfl⟩ (neg_ne_zero.2 hr.1.ne') q ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hr.1]
      linarith [hr.2, min_le_left (δ / 2) ε]
    · rw [(lineB y hy).2, (lineB y hy).1, hq, neg_smul, sub_eq_add_neg]
  -- what a thin band has to avoid
  set Ca := A.curve i '' Icc pa qa
  set Cb := (fun z : ℝ × ℝ => A.pushOff j (ε - z.1) z.2) ''
    ((Icc δ ε ×ˢ Icc 0 1) ∪ (Icc 0 δ ×ˢ Icc pb qb))
  set C := Ca ∪ Cb ∪ spectators A i j
  have hsper : ∀ r t (n : ℤ), A.pushOff j r (t + n) = A.pushOff j r t := fun r t n => by
    simpa using (A.periodic_pushOff j r).int_mul n t
  have hmem : ∀ {x}, x ∈ spectators A i j → ∃ k, k ≠ i ∧ k ≠ j ∧ x ∈ range (A.curve k) :=
    fun hx => let ⟨⟨k, hk⟩, hk'⟩ := mem_iUnion.1 hx
    ⟨k, hk.1, hk.2, hk'⟩
  have hspec : IsClosed (spectators A i j) :=
    isClosed_iUnion_of_finite fun k => (A.toLink.isCompact_range_curve k.1).isClosed
  have hCc : IsClosed C := ((isCompact_Icc.image (A.smooth i).continuous).isClosed.union
    ((((isCompact_Icc.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_Icc)).image
      ((A.contDiff_uncurry_pushOff j).continuous.comp
        ((continuous_const.sub continuous_fst).prodMk continuous_snd))).isClosed)).union hspec
  have hCsq : ∀ q ∈ bandSquare, φ₁ q ∉ C := by
    intro q hq
    rw [hφ₁q q hq]
    have hY' : q 1 ∈ Ioo (-Y) Y :=
      ⟨by linarith [(abs_le.1 (hq.1 1)).1], by linarith [(abs_le.1 (hq.1 1)).2]⟩
    have hline : ∀ {a : ℝ}, q ∈ bandSide a → (!₂[a, q 1, 0] : E3) = q := fun {a} hs => by
      ext k
      fin_cases k <;> simp [hs.1, hs.2.2]
    rintro ((⟨t, ht, et⟩ | ⟨⟨r, t⟩, hrt, et⟩) | hS)
    · have hs1 : q ∈ bandSide (-1) := h1 ▸ ⟨⟨t, et⟩, hq.1⟩
      have ey := ea (q 1) (abs_le.1 hs1.2.1)
      simp only [hline hs1, ← et] at ey
      obtain ⟨n, rfl⟩ := (A.eq_imp i i _ _ ey).2
      exact missA _ hY' n ht
    · simp only at et
      have hr : r ∈ Icc 0 ε := by
        rcases hrt with ⟨h', -⟩ | ⟨h', -⟩
        exacts [⟨hδ.le.trans h'.1, h'.2⟩, ⟨h'.1, h'.2.trans hδε⟩]
      rcases hr.1.eq_or_lt with rfl | hr0
      · rw [sub_zero] at et
        have hs2 : q ∈ bandSide 1 := h2 ▸ ⟨⟨t, et⟩, hq.1⟩
        have ey := eb (q 1) (abs_le.1 hs2.2.1)
        simp only [hline hs2, ← et] at ey
        obtain ⟨n, rfl⟩ := hPi _ _ ey
        rcases hrt with ⟨h', -⟩ | ⟨-, h'⟩
        · linarith [h'.1]
        · exact missB _ hY' n h'
      · exact hann (ε - r) ⟨by linarith [hr.2], by linarith⟩ t q hq.1 hq.2 et.symm
    · obtain ⟨k, hk, -, hk'⟩ := hmem hS
      exact disjoint_left.1 (havoid k hk) hk' ⟨q, hq.1, rfl⟩
  obtain ⟨η, hη, hbox⟩ := IsBandChart.exists_box hφ₁.smooth.continuous hCc hCsq
  -- stretching and thinning
  set e₀ : ℝ := min (min (1 / 2) (2 * m)) (min (η / 2) ((Y - 2) / 2))
  have he0 : 0 < e₀ := lt_min (lt_min (by norm_num) (by linarith))
    (lt_min (half_pos hη) (by linarith))
  obtain ⟨g, sg, dg, og, g12, g916, g2⟩ := exists_stretchedBandMap he0
    (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num))
  have hgm := strictMono_of_deriv_pos dg
  have hem : e₀ / 2 ≤ m := by
    linarith [show e₀ ≤ 2 * m from (min_le_left _ _).trans (min_le_right _ _)]
  have hgη : g 2 ≤ 2 + η := by
    linarith [show e₀ ≤ η / 2 from (min_le_right _ _).trans (min_le_left _ _)]
  have hgY : g 2 ≤ Y := by
    linarith [show e₀ ≤ (Y - 2) / 2 from (min_le_right _ _).trans (min_le_right _ _)]
  set lam : ℝ := min 1 (η / 2)
  have hlam : 0 < lam := lt_min one_pos (half_pos hη)
  set fy : E3 → ℝ := fun q => g (q 1) - q 1
  set fz : E3 → ℝ := fun q => (lam - 1) * q 2
  set pr : ∀ k : Fin 3, E3 →L[ℝ] ℝ := fun k => EuclideanSpace.proj (𝕜 := ℝ) k
  have sy : ContDiff ℝ ∞ fy := (sg.comp (pr 1).contDiff).sub (pr 1).contDiff
  have sz : ContDiff ℝ ∞ fz := contDiff_const.mul (pr 2).contDiff
  have dy : ∀ q v, fderiv ℝ fy q v = (deriv g (q 1) - 1) * v 1 := fun q v => by
    have h : HasFDerivAt fy (deriv g (q 1) • pr 1 - pr 1) q :=
      ((sg.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt q (pr 1).hasFDerivAt).sub
        (pr 1).hasFDerivAt
    rw [h.fderiv]
    simp [pr]
    ring
  have dz : ∀ q v, fderiv ℝ fz q v = (lam - 1) * v 2 := fun q v => by
    have h : HasFDerivAt fz ((lam - 1) • pr 2) q := (pr 2).hasFDerivAt.const_mul (lam - 1)
    rw [h.fderiv]
    simp [pr]
  have ly : ∀ q, -1 < fderiv ℝ fy q (EuclideanSpace.single 1 1) := fun q => by
    rw [dy]
    simp
    linarith [dg (q 1)]
  have lz : ∀ q, -1 < fderiv ℝ fz q (EuclideanSpace.single 2 1) := fun q => by
    rw [dz]
    simp
    linarith
  set Q : E3 → E3 := coordShear 2 fz ∘ coordShear 1 fy
  have sQ : ContDiff ℝ ∞ Q := (contDiff_coordShear sz).comp (contDiff_coordShear sy)
  have hQ : ∀ q : E3, Q q 0 = q 0 ∧ Q q 1 = g (q 1) ∧ Q q 2 = lam * q 2 := fun q => by
    simp [Q, coordShear, fy, fz]
    ring
  have hQv : ∀ q, fderiv ℝ Q q (EuclideanSpace.single 2 1) = lam • EuclideanSpace.single 2 1 :=
    fun q => by
      rw [fderiv_comp q ((contDiff_coordShear sz).differentiable (by simp) _)
        ((contDiff_coordShear sy).differentiable (by simp) _), ContinuousLinearMap.comp_apply,
        fderiv_coordShear_apply sy, dy, fderiv_coordShear_apply sz, dz]
      ext k
      fin_cases k <;> simp
  set ψ : E3 → E3 := φ₁ ∘ Q
  have sψ : ContDiff ℝ ∞ ψ := hφ₁.smooth.comp sQ
  have hψi : Injective ψ := hφ₁.injective.comp ((injective_coordShear sz lz).comp
    (injective_coordShear sy ly))
  have hψv : ∀ q, chartVertical ψ q =
      lam • fderiv ℝ φ₁ (Q q) (EuclideanSpace.single 2 1) := fun q => by
    rw [chartVertical, fderiv_comp q (hφ₁.smooth.differentiable (by simp) _)
      (sQ.differentiable (by simp) _), ContinuousLinearMap.comp_apply, hQv, map_smul]
  have hψl : ∀ a y : ℝ, Q !₂[a, y, 0] = !₂[a, g y, 0] := fun a y => by
    ext k
    obtain ⟨q0, q1, q2⟩ := hQ !₂[a, y, 0]
    fin_cases k <;> simp [q0, q1, q2]
  have hgI : ∀ {y}, y ∈ Icc (-2 : ℝ) 2 → g y ∈ Icc (-Y) Y := fun hy =>
    ⟨by linarith [og 2, hgm.monotone hy.1], (hgm.monotone hy.2).trans hgY⟩
  have hbox' : ∀ q ∈ bandCube, ψ q ∉ C := fun q hq => by
    obtain ⟨q0, q1, q2⟩ := hQ q
    obtain ⟨a, b⟩ := abs_le.1 (hq 1)
    refine hbox _ (q0 ▸ hq 0) ?_ ?_
    · rw [q1, abs_le]
      constructor <;> linarith [og 2, hgm.monotone a, hgm.monotone b]
    · rw [q2, abs_mul, abs_of_pos hlam]
      calc lam * |q 2| ≤ η / 2 * 2 :=
            mul_le_mul (min_le_right _ _) (hq 2) (abs_nonneg _) (by positivity)
        _ = η := by ring
  -- a point of a side in the cube
  have hback : ∀ {q : E3} {a y : ℝ}, q ∈ bandCube → Q q = !₂[a, y, 0] → q ∈ bandSide a :=
    fun {q a y} hq e => by
      obtain ⟨q0, -, q2⟩ := hQ q
      rw [e] at q0 q2
      simp at q0 q2
      exact ⟨q0.symm, hq 1, by simpa [hlam.ne'] using q2.symm⟩
  -- the two curves
  set fa : ℝ → ℝ := fun t => τa (g (16 * t - 2))
  set fb : ℝ → ℝ := fun t => τb (g (2 - 16 * t))
  have hda : ∀ t, deriv fa t = deriv τa (g (16 * t - 2)) * (deriv g (16 * t - 2) * 16) :=
    fun t => by
      have h1 : HasDerivAt (fun t : ℝ => 16 * t - 2) 16 t := by
        simpa using ((hasDerivAt_id t).const_mul (16 : ℝ)).sub_const 2
      exact (((sa.differentiable (by simp) _).hasDerivAt.comp t
        ((sg.differentiable (by simp) _).hasDerivAt.comp t h1))).deriv
  have hdb : ∀ t, deriv fb t = deriv τb (g (2 - 16 * t)) * (deriv g (2 - 16 * t) * -16) :=
    fun t => by
      have h1 : HasDerivAt (fun t : ℝ => 2 - 16 * t) (-16) t := by
        simpa using ((hasDerivAt_id t).const_mul (16 : ℝ)).const_sub 2
      exact (((sb.differentiable (by simp) _).hasDerivAt.comp t
        ((sg.differentiable (by simp) _).hasDerivAt.comp t h1))).deriv
  have hg2 : g 2 ∈ Icc 0 Y := ⟨by linarith [g916, hgm (show (9 / 16 : ℝ) < 2 by norm_num)], hgY⟩
  have hspan : ∀ {τ : ℝ → ℝ}, ((∀ u, 0 < deriv τ u) ∨ ∀ u, deriv τ u < 0) →
      |τ Y - τ (-Y)| < 1 → |τ (g 2) - τ (g (-2))| < 1 := fun {τ} hs hY => by
    rw [og 2]
    obtain ⟨e0, e1⟩ := abs_lt.1 hY
    rcases hs with h | h
    · have hm := (strictMono_of_deriv_pos h).monotone
      rw [abs_lt]
      constructor <;> linarith [hm hg2.2, hm (neg_le_neg hg2.2),
        hm (show -g 2 ≤ g 2 by linarith [hg2.1])]
    · have hm := (strictAnti_of_deriv_neg h).antitone
      rw [abs_lt]
      constructor <;> linarith [hm hg2.2, hm (neg_le_neg hg2.2),
        hm (show -g 2 ≤ g 2 by linarith [hg2.1])]
  obtain ⟨σa, ssa, dsa, jsa, isa, esa⟩ := exists_degreeOne_eqOn
    (f := fa) (sa.comp (sg.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
    (da.imp (fun h t => hda t ▸ mul_pos (h _) (mul_pos (dg _) (by norm_num)))
      fun h t => hda t ▸ mul_neg_of_neg_of_pos (h _) (mul_pos (dg _) (by norm_num)))
    (a := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num [fa]; exact hspan da hYa)
  obtain ⟨σb, ssb, dsb, jsb, isb, esb⟩ := exists_degreeOne_eqOn
    (f := fb) (sb.comp (sg.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))))
    (db.symm.imp
      (fun h t => hdb t ▸ mul_pos_of_neg_of_neg (h _)
        (mul_neg_of_pos_of_neg (dg _) (by norm_num)))
      fun h t => hdb t ▸ mul_neg_of_pos_of_neg (h _)
        (mul_neg_of_pos_of_neg (dg _) (by norm_num)))
    (a := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num [fb]; rw [abs_sub_comm]; exact hspan db hYb)
  have perσ : ∀ {σ : ℝ → ℝ} {f : ℝ → E3}, Periodic f 1 →
      (∀ s t, (∃ n : ℤ, σ t = σ s + n) ↔ ∃ n : ℤ, t = s + n) →
      Periodic (fun t => f (σ t)) 1 := fun {σ f} hf hσ t => by
    obtain ⟨n, hn⟩ := (hσ t (t + 1)).2 ⟨1, by norm_num⟩
    show f (σ (t + 1)) = f (σ t)
    rw [hn]
    simpa using hf.int_mul n (σ t)
  have hlamI : ∀ {s}, s ∈ Icc 0 (ε / lam) → ε - s * lam ∈ Icc 0 ε := fun {s} hs => by
    have := (le_div_iff₀ hlam).1 hs.2
    exact ⟨by linarith, by nlinarith [hs.1]⟩
  have hann' : ∀ s t, P (σb t) - s • (lam • vj (σb t)) = A.pushOff j (ε - s * lam) (σb t) :=
    fun s t => by
      simp only [P, pushOff, vj]
      module
  -- the annulus leaves the square of the band
  have hband : ∀ S ∈ Icc 0 ε, ∀ t (q : E3), q ∈ bandCube → ψ q = A.pushOff j (ε - S) t →
      S ≤ δ ∧ ∃ n : ℤ, ∃ y ∈ Icc (-Y) Y, τb y = t + n := fun S hS t q hq e => by
    have hnot : ∀ u ∈ Icc δ ε ×ˢ Icc (0 : ℝ) 1 ∪ Icc 0 δ ×ˢ Icc pb qb,
        A.pushOff j (ε - S) t ≠ A.pushOff j (ε - u.1) u.2 := fun u hu e' =>
      hbox' q hq (.inl (.inr ⟨u, hu, (e.trans e').symm⟩))
    rcases le_or_gt δ S with hδS | hδS
    · refine absurd ?_ (hnot (S, Int.fract t)
        (.inl ⟨⟨hδS, hS.2⟩, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩))
      show _ = A.pushOff j (ε - S) (Int.fract t)
      rw [Int.fract, sub_eq_add_neg t, ← Int.cast_neg, hsper]
    refine ⟨hδS.le, (covB t).resolve_left fun ⟨n, hn⟩ => ?_⟩
    exact hnot (S, t + n) (.inr ⟨⟨hS.1, hδS.le⟩, hn⟩) (hsper _ _ _).symm
  let D : SlideData (spectators A i j) :=
    { φ := ψ
      a := fun t => A.curve i (σa t)
      b := fun t => P (σb t)
      va := fun t => lam • va (σa t)
      vb := fun t => lam • vj (σb t)
      width := ε / lam
      width_pos := div_pos hε hlam
      smooth_chart := sψ
      injective_chart := hψi
      pos_chart := fun q => by
        show 0 < (coordMatrix (fderiv ℝ ψ q)).det
        rw [fderiv_comp q (hφ₁.smooth.differentiable (by simp) _)
          (sQ.differentiable (by simp) _), det_coordMatrix_comp,
          fderiv_comp q ((contDiff_coordShear sz).differentiable (by simp) _)
          ((contDiff_coordShear sy).differentiable (by simp) _), det_coordMatrix_comp]
        exact mul_pos (hφ₁p _) (mul_pos (det_coordMatrix_coordShear_pos sz lz _)
          (det_coordMatrix_coordShear_pos sy ly _))
      smooth_a := (A.smooth i).comp ssa
      smooth_b := (hPs ε).comp ssb
      smooth_va := ((A.isFraming i).smooth.comp ssa).const_smul lam
      smooth_vb := ((A.isFraming j).smooth.comp ssb).const_smul lam
      periodic_a := perσ (A.periodic i) isa
      periodic_b := perσ (A.periodic_pushOff j ε) isb
      periodic_va := perσ (f := fun s => lam • va s)
        (fun s => by simp [va, (A.isFraming i).periodic s]) isa
      periodic_vb := perσ (f := fun s => lam • vj s)
        (fun s => by simp [vj, (A.isFraming j).periodic s]) isb
      side_a := fun t ht => by
        obtain ⟨e1, e2⟩ := lineA (g (16 * t - 2))
          (hgI ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        rw [hψv]
        show A.curve i (σa t) = φ₁ (Q _) ∧ _
        rw [hψl, e1, e2, esa ht]
        exact ⟨rfl, rfl⟩
      side_b := fun t ht => by
        obtain ⟨e1, e2⟩ := lineB (g (2 - 16 * t))
          (hgI ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        rw [hψv]
        show P (σb t) = φ₁ (Q _) ∧ _
        rw [hψl, e1, e2, esb ht]
        exact ⟨rfl, rfl⟩
      cube_a := fun t q hq e => by
        rcases covA (σa t) with ⟨n, hn⟩ | ⟨n, y, hy, ey⟩
        · refine absurd (.inl (.inl ⟨_, hn, ?_⟩)) (hbox' q hq)
          rw [e]
          simpa using (A.periodic i).int_mul n (σa t)
        · refine hback hq (hφ₁.injective (e.trans ?_) : Q q = !₂[-1, y, 0])
          rw [(lineA y hy).1, ey]
          simpa using ((A.periodic i).int_mul n (σa t)).symm
      cube_b := fun t q hq e => by
        obtain ⟨-, n, y, hy, ey⟩ := hband 0 (left_mem_Icc.2 hε.le) (σb t) q hq
          (by rw [sub_zero]; exact e)
        refine hback hq (hφ₁.injective (e.trans ?_) : Q q = !₂[1, y, 0])
        rw [(lineB y hy).1, ey]
        exact (hsper _ _ _).symm
      injective_a := fun s t e => (isa s t).1 (A.eq_imp i i _ _ e).2
      independent_a := fun t => by
        have hd := ((A.smooth i).differentiable (by simp) _).hasDerivAt.scomp t
          (ssa.differentiable (by simp) t).hasDerivAt
        rw [show deriv (fun t => A.curve i (σa t)) t = _ from hd.deriv]
        exact LinearIndependent.pair_iff.2 fun x y e => by
          obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (A.linearIndependent_deriv_framing i _)
            (x * deriv σa t) (y * lam) (by rwa [mul_smul, mul_smul])
          exact ⟨(mul_eq_zero.1 h1).resolve_right (dsa t),
            (mul_eq_zero.1 h2).resolve_right hlam.ne'⟩
      independent_b := fun s hs t => by
        simp only [hann']
        have hd := ((hPs (ε - s * lam)).differentiable (by simp) _).hasDerivAt.scomp t
          (ssb.differentiable (by simp) t).hasDerivAt
        rw [show deriv (fun t => A.pushOff j (ε - s * lam) (σb t)) t = _ from hd.deriv]
        exact LinearIndependent.pair_iff.2 fun x y e => by
          obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hind _ (hlamI hs) (σb t))
            (x * deriv σb t) (y * lam) (by rwa [mul_smul, mul_smul])
          exact ⟨(mul_eq_zero.1 h1).resolve_right (dsb t),
            (mul_eq_zero.1 h2).resolve_right hlam.ne'⟩
      injective_annulus := fun s hs r hr t u e => by
        simp only [hann'] at e
        obtain ⟨e1, e2⟩ := hinj _ (hlamI hs) _ (hlamI hr) _ _ e
        exact ⟨mul_right_cancel₀ hlam.ne' (by linarith), (isb t u).1 e2⟩
      annulus_ne_a := fun s hs t u => by
        rw [hann']
        exact hne i hij _ (hlamI hs) _ _
      annulus_ne_band := fun s hs t q hq h2 e => by
        rw [hann'] at e
        have hS := hlamI (Ioc_subset_Icc_self hs)
        have h0 : 0 < s * lam := mul_pos hs.1 hlam
        obtain ⟨hSδ, n, y, hy, ey⟩ := hband (s * lam) ⟨h0.le, by linarith [hS.1]⟩ (σb t) q hq e
        refine hflat y hy (s * lam) ⟨h0, hSδ⟩ (Q q) ?_ (by simp [(hQ q).2.2, h2])
        refine e.trans ?_
        rw [← hsper _ (σb t) n, ← ey]
        simp only [P, pushOff, vj]
        module
      isClosed_spectators := hspec
      spectators_a := fun t ht => by
        obtain ⟨k, hk, -, s, e⟩ := hmem ht
        exact hk (A.eq_imp k i s (σa t) e).1
      spectators_annulus := fun s hs t ht => by
        obtain ⟨k, -, hk, u, e⟩ := hmem ht
        simp only [hann'] at e
        exact hne k hk _ (hlamI hs) _ _ e.symm
      spectators_cube := disjoint_left.2 fun x ⟨q, hq, e⟩ hx =>
        hbox' q hq (.inr (e ▸ hx)) }
  have hw : ε / lam * lam = ε := div_mul_cancel₀ ε hlam.ne'
  have hbot : ∀ t, D.b t - D.width • D.vb t = A.curve j (σb t) := fun t => by
    show P (σb t) - (ε / lam) • (lam • vj (σb t)) = _
    rw [hann', hw, sub_self, pushOff]
    simp
  refine ⟨D, ⟨fun q hq => ?_, fun w hw2 hw1 => ?_⟩, ?_, fun t s e => ?_, ?_, fun t s e => ?_,
    fun t => ⟨σb t, (hbot t).symm⟩, fun t s e => ?_⟩
  · obtain ⟨a, b⟩ := abs_le.1 (hq.1 1)
    obtain ⟨y, hy, ey⟩ := intermediate_value_Icc (show -(9 / 16 : ℝ) ≤ 9 / 16 by norm_num)
      sg.continuous.continuousOn
      (show q 1 ∈ Icc (g (-(9 / 16))) (g (9 / 16)) from
        ⟨by rw [og, g916]; exact a, by rw [g916]; exact b⟩)
    have hQq : Q !₂[q 0, y, 0] = q := by
      rw [hψl, ey]
      ext k
      fin_cases k <;> simp [show q 2 = 0 from hq.2]
    obtain ⟨hGq, r, hr, hGv⟩ := flatG q (hq.1 1) hq.2
    refine ⟨!₂[q 0, y, 0], by simp, by simp, by simpa using abs_le.2 hy, fun h => ?_,
      fun h => ?_, fun h => ?_, fun h => ?_, ?_, lam * r, mul_pos hlam hr, ?_⟩
    · have : g y ≤ g (-(1 / 2)) := by rw [ey, og, g12]; linarith
      simpa using hgm.le_iff_le.1 this
    · have : g (1 / 2) ≤ g y := by rw [ey, g12]; linarith
      simpa using hgm.le_iff_le.1 this
    · simpa using hgm.injective (ey.trans (h.trans g916.symm))
    · simpa using hgm.injective (ey.trans (h.trans (by rw [og, g916])))
    · show φ₁ (Q _) = φ q
      rw [hQq, hφ₁q q hq]
    · show chartVertical ψ _ = _
      rw [hψv, hQq, hφ₁d, hGv, map_smul, hGq, smul_smul]
  · rintro ⟨q, hq, e⟩
    have hGQ : G (Q w) = q := hi e.symm
    have : Q w = q := iG (hGQ.trans (flatG q (hq.1 1) hq.2).1.symm)
    have h1 : g (w 1) = q 1 := by rw [← (hQ w).2.1, this]
    obtain ⟨a, b⟩ := abs_le.1 (hq.1 1)
    rcases lt_abs.1 hw1 with h | h
    · linarith [hgm h]
    · linarith [hgm (show w 1 < -(9 / 16) by linarith), og (9 / 16)]
  · exact jsa.range_comp (A.curve i)
  · obtain ⟨n, rfl⟩ := (A.eq_imp i i (σa t) s e).2
    refine ⟨lam, hlam, ?_⟩
    show lam • va (σa t) = _
    congr 1
    simpa [va] using ((A.isFraming i).periodic.int_mul n (σa t)).symm
  · exact jsb.range_comp P
  · obtain ⟨n, rfl⟩ := hPi (σb t) s e
    refine ⟨lam, hlam, ?_⟩
    show lam • vj (σb t) = _
    congr 1
    simpa [vj] using ((A.isFraming j).periodic.int_mul n (σb t)).symm
  · rw [hbot] at e
    obtain ⟨n, rfl⟩ := (A.eq_imp j j (σb t) s e).2
    refine ⟨lam, hlam, ?_⟩
    show lam • vj (σb t) = _
    congr 1
    simpa [vj] using ((A.isFraming j).periodic.int_mul n (σb t)).symm

end SpatialFramedLink

end Canon

end
