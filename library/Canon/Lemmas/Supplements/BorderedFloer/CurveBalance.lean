/-
Logarithms on the curves of a bordered diagram along a holomorphic curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Ramification.Basic
import Canon.Lemmas.Supplements.BorderedFloer.DiscLogs
import Canon.Lemmas.Supplements.BorderedFloer.EndRay
import Canon.Lemmas.Supplements.BorderedFloer.SurfaceLogs

/-!
# The balance of a curve

Let a map of the surface of a bordered diagram to the circle have logarithms on the β-circles and
on the α-curves off the puncture, the latter with constant values on the rays at the puncture.  For
a holomorphic curve from `x` to `y` the differences of the two logarithms at the points of `y` and
at those of `x` have sums that differ by the changes of the values on the rays along its chords.

## Main results

* `Supplements.CurveBalance.balance`: the balance.
-/

open Set Filter Topology Metric Function DiscBranchedCover StripCover HeegaardFloer
open BorderedFloer BorderedFloer.Strips Supplements.DiscLogs Supplements.SurfaceLogs
open FloerTheory.BorderedUniqueness
open scoped Manifold Real

noncomputable section

namespace Supplements.CurveBalance

/-! ### The two lines of the strip -/

/-- The time on the halves of the circle at which the map to the disc takes the height `h`. -/
def edgeTime (h : ℝ) : ℝ :=
  (1 - Real.exp (-(π * h)) ^ 2) / (1 + Real.exp (-(π * h)) ^ 2)

theorem strictMono_edgeTime : StrictMono edgeTime := fun h h' hh => by
  have h1 : Real.exp (-(π * h')) < Real.exp (-(π * h)) :=
    Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left hh Real.pi_pos))
  have h2 := Real.exp_pos (-(π * h'))
  rw [edgeTime, edgeTime, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem edgeTime_mem (h : ℝ) : edgeTime h ∈ Ioo (-1 : ℝ) 1 := by
  have h1 := Real.exp_pos (-(π * h))
  rw [edgeTime, mem_Ioo, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith

/-- The map to the disc on the lines over `0` and `1`. -/
theorem toDisc_line {e : ℝ} (he : e = 0 ∨ e = 1) {w : ℂ} (hw : w.re = e) :
    toDisc w = arc (2 * e - 1) (edgeTime w.im) := by
  have hmem : w.re ∈ Icc (0 : ℝ) 1 := by rcases he with h | h <;> simp [hw, h]
  set a := Real.exp (-(π * w.im)) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have h1 : 1 + edgeTime w.im = 2 / (1 + a ^ 2) := by
    rw [edgeTime]
    field_simp
    ring
  have h2 : 1 - edgeTime w.im = 2 * a ^ 2 / (1 + a ^ 2) := by
    rw [edgeTime]
    field_simp
    ring
  have hs : √(1 - edgeTime w.im ^ 2) = 2 * a / (1 + a ^ 2) := by
    rw [show 1 - edgeTime w.im ^ 2 = (2 * a / (1 + a ^ 2)) ^ 2 by
      rw [show 1 - edgeTime w.im ^ 2 = (1 + edgeTime w.im) * (1 - edgeTime w.im) by ring, h1, h2]
      ring, Real.sqrt_sq (by positivity)]
  have hexp : Complex.exp (Complex.I * π * w) = ((1 - 2 * e) * a : ℝ) := by
    have hw' : Complex.I * π * w = (π * e : ℝ) * Complex.I + (-(π * w.im) : ℝ) := by
      refine Complex.ext ?_ ?_ <;> simp [hw]
    rw [hw', Complex.exp_add, ← Complex.ofReal_exp]
    rcases he with rfl | rfl
    · simp [ha]
    · simp [ha, Complex.exp_pi_mul_I]
      norm_num
  rw [toDisc, div_eq_iff (exp_add_I_ne_zero hmem), hexp, arc, hs]
  have h3 : edgeTime w.im = 2 / (1 + a ^ 2) - 1 := by linarith
  rcases he with rfl | rfl <;> refine Complex.ext ?_ ?_ <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, h3] <;>
    field_simp <;> ring

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The points of a branched cover of the strip over a half of the circle. -/
theorem mem_edge [CompactSpace X] [BorderedRiemannSurface X] {v : X → ℂ} {P Q : Set X}
    (hv : IsStripMap v P Q) {e : ℝ} (he : e = 0 ∨ e = 1) {q : X} {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hq : completion v P Q q = arc (2 * e - 1) t) (hPQ : q ∉ P ∪ Q) :
    q ∈ (𝓡∂ 2).boundary X ∧ (v q).re = e ∧ t = edgeTime (v q).im := by
  have hε : (2 * e - 1) ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have hb := hv.isDiscMap.mem_boundary_of_norm_eq_one hv.isNowhereConstant
    (by rw [hq, norm_arc hε ht])
  obtain ⟨e', he', hre⟩ : ∃ e', (e' = 0 ∨ e' = 1) ∧ (v q).re = e' :=
    ⟨_, hv.boundary q hb hPQ, rfl⟩
  rw [IsStripMap.completion_of_notMem hPQ, toDisc_line he' hre] at hq
  have h1 : edgeTime (v q).im = t := neg_injective (congrArg Complex.re hq)
  have h2 : (2 * e' - 1) * √(1 - edgeTime (v q).im ^ 2) = (2 * e - 1) * √(1 - t ^ 2) :=
    congrArg Complex.im hq
  rw [h1] at h2
  have h3 : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 (by
    obtain ⟨h4, h5⟩ := edgeTime_mem (v q).im
    rw [← h1]
    nlinarith)
  exact ⟨hb, by linarith [mul_right_cancel₀ h3.ne' h2], h1.symm⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

variable {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {F : C(H.Surface, Circle)} {A B : H.Surface → ℝ} {κ : Fin (4 * k) → ℤ}

/-- **The balance of a curve.** -/
theorem balance (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {V : Set H.Surface}
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w)
    (hL : IsLog H F A B κ) :
    ∑ᶠ a ∈ y.1, (B a - A a) - ∑ᶠ a ∈ x.1, (B a - A a) =
      ((ρs.map fun ρ => ∑ c ∈ ρ, (κ c.1 - κ c.2)).sum : ℤ) * (2 * π) := by
  classical
  have := h.source.1
  have := h.source.2
  obtain ⟨Δ, hΔ⟩ := exists_change_of_jumps h.isStripMap.isDiscMap h.isStripMap.isNowhereConstant
    (F.comp ⟨u, h.continuous.1⟩)
  obtain ⟨t, lab, ht, hlab, hchord⟩ := h.chords
  have hEre : ∀ q ∈ E, (v q).re = 1 := fun q hq => by rw [(hchord ⟨q, hq⟩).1]; simp
  have hbot : completion v Pm Pp ⁻¹' {1} = Pm :=
    Set.ext fun q => h.isStripMap.completion_eq_one_iff
  have htop : completion v Pm Pp ⁻¹' {-1} = Pp :=
    Set.ext fun q => h.isStripMap.completion_eq_neg_one_iff
  have hEP : ∀ q ∈ E, q ∉ Pm ∪ Pp := fun q hq hP => disjoint_left.1 h.punctures.2.2.2 hP hq
  -- the values of the curve at its ends
  have hend : ∀ q ∈ Pm ∪ Pp, u q ∈ (H.alphaSet \ {H.puncture}) ∩ H.betaSet := by
    rintro q (hq | hq)
    · exact x.2.1 (h.asymptotic.1.2.subset (mem_image_of_mem u hq))
    · exact y.2.1 (h.asymptotic.2.2.subset (mem_image_of_mem u hq))
  have hsum : ∀ g : H.Surface → ℝ, ∑ᶠ q ∈ Pp, g (u q) = ∑ᶠ a ∈ y.1, g a ∧
      ∑ᶠ q ∈ Pm, g (u q) = ∑ᶠ a ∈ x.1, g a := fun g =>
    ⟨by rw [← h.asymptotic.2.2, finsum_mem_image h.asymptotic.2.1],
      by rw [← h.asymptotic.1.2, finsum_mem_image h.asymptotic.1.1]⟩
  -- the line over the β-circles
  have hbeta : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ q, completion v Pm Pp q = arc (-1) s → u q ∈ H.betaSet := by
    intro s hs q hq
    by_cases hP : q ∈ Pm ∪ Pp
    · exact (hend q hP).2
    obtain ⟨hb, hre, -⟩ := mem_edge h.isStripMap (.inl rfl) hs (by simpa using hq) hP
    rcases h.boundary q ⟨hb, fun hh => hh.elim hP fun hE => by
      rw [hEre q hE] at hre; norm_num at hre⟩ with hh | hh
    · rw [hre] at hh
      norm_num at hh
    · exact hh.2
  have hleft := hΔ (-1) (by norm_num) (fun q => B (u q)) (fun _ => 0) ∅ (by simp) (by simp)
    fun s hs q hq => by
      have hc : ContinuousWithinAt (fun q => B (u q))
          {p | ∃ s ∈ Icc (-1 : ℝ) 1, completion v Pm Pp p = arc (-1) s} q :=
        (hL.beta.1 (u q) (hbeta s hs q hq)).comp h.continuous.1.continuousWithinAt
          fun p hp => let ⟨s', hs', hp'⟩ := hp; hbeta s' hs' p hp'
      exact ⟨hL.beta.2 _ (hbeta s hs q hq), by simpa using hc⟩
  rw [hbot, htop, (hsum B).1, (hsum B).2, Finset.sum_empty, Int.cast_zero, zero_mul,
    add_zero] at hleft
  -- the line over the α-curves
  let G : X → ℝ := fun q => if hq : q ∈ E then κ (lab ⟨q, hq⟩).2.1 * (2 * π) else A (u q)
  let j : X → ℤ := fun q => if hq : q ∈ E then κ (lab ⟨q, hq⟩).2.2 - κ (lab ⟨q, hq⟩).2.1 else 0
  have hEfin : E.Finite := h.punctures.1.subset subset_union_right
  have halpha : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ q, completion v Pm Pp q = arc 1 s → q ∉ E →
      u q ∈ H.alphaSet \ {H.puncture} := by
    intro s hs q hq hE
    by_cases hP : q ∈ Pm ∪ Pp
    · exact (hend q hP).1
    obtain ⟨hb, hre, -⟩ := mem_edge h.isStripMap (.inr rfl) hs (by norm_num [hq]) hP
    rcases h.boundary q ⟨hb, fun hh => hh.elim hP hE⟩ with hh | hh
    · exact ⟨hh.2, fun hp => hE ((h.eq_puncture_iff q).1 hp)⟩
    · rw [hre] at hh
      norm_num at hh
  have hright := hΔ 1 (by norm_num) G j hEfin.toFinset (fun q hq => dif_neg (by simpa using hq))
    (fun q hq => ?_) fun s hs q hq => ?_
  · rw [hbot, htop] at hright
    have hG : ∀ P ⊆ Pm ∪ Pp, ∑ᶠ q ∈ P, G q = ∑ᶠ q ∈ P, A (u q) := fun P hP =>
      finsum_mem_congr rfl fun q hq => dif_neg fun hE => hEP q hE (hP hq)
    rw [hG _ subset_union_left, hG _ subset_union_right, (hsum A).1, (hsum A).2] at hright
    have hj : ∑ q ∈ hEfin.toFinset, j q =
        -(ρs.map fun ρ => ∑ c ∈ ρ, (κ c.1 - κ c.2)).sum := by
      let g : Fin ρs.length × (Fin (4 * k) × Fin (4 * k)) → ℤ := fun l => κ l.2.2 - κ l.2.1
      have : Fintype E := hEfin.fintype
      rw [Finset.sum_subtype hEfin.toFinset (p := (· ∈ E)) (by simp),
        show ∑ q : {q // q ∈ E}, j q = ∑ q : E, g (lab q) from
          Finset.sum_congr rfl fun q _ => dif_pos q.2,
        Finset.sum_nbij (t := Finset.univ.filter fun l => l.2 ∈ ρs[(l.1 : ℕ)]) (g := g) lab
          (fun q _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hlab.mapsTo (mem_univ q)⟩)
          (by simpa using hlab.injOn) (fun l hl => by
            obtain ⟨q, -, hq⟩ := hlab.surjOn (Finset.mem_filter.1 hl).2
            exact ⟨q, by simp, hq⟩) fun _ _ => rfl,
        Finset.sum_filter, Fintype.sum_prod_type, ← Fin.sum_univ_fun_getElem,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext; simp) fun c _ => (neg_sub _ _).symm
    rw [finsum_mem_sub_distrib _ _ (CurvePunctures.finite_generator y),
      finsum_mem_sub_distrib _ _ (CurvePunctures.finite_generator x)]
    rw [hj, Int.cast_neg] at hright
    linarith
  · have hqE : q ∈ E := hEfin.mem_toFinset.1 hq
    refine ⟨edgeTime (v q).im, edgeTime_mem _, ?_⟩
    rw [IsStripMap.completion_of_notMem (hEP q hqE), toDisc_line (.inr rfl) (hEre q hqE)]
    norm_num
  · have hnE : ∀ᶠ p in 𝓝 q, p ∈ E → p = q := by
      filter_upwards [(hEfin.subset (sdiff_subset (t := {q}))).isClosed.isOpen_compl.mem_nhds
        fun hh : q ∈ E \ {q} => hh.2 rfl] with p hp hpE
      exact by_contra fun hne => hp ⟨hpE, hne⟩
    by_cases hE : q ∈ E
    · obtain ⟨hτ, hc⟩ := hchord ⟨q, hE⟩
      set c := (lab ⟨q, hE⟩).2
      have hGq : G q = κ c.1 * (2 * π) := dif_pos hE
      have hjq : j q = κ c.2 - κ c.1 := dif_pos hE
      have hpq : u q = H.puncture := (h.eq_puncture_iff q).2 hE
      obtain ⟨-, -, hs'⟩ := mem_edge h.isStripMap (.inr rfl) hs (by norm_num [hq]) (hEP q hE)
      refine ⟨?_, (continuousWithinAt_const (b := (κ c.1 : ℝ) * (2 * π))).congr_of_eventuallyEq
        ?_ ?_⟩
      · rw [hGq, Circle.exp_int_mul_two_pi]
        exact (hL.disc (u q) (hpq ▸ NiceCode.puncture_mem_disc H (by norm_num))).symm
      · have hfull : ∀ᶠ w in 𝓝[closedStrip] v q,
            {p | p ∉ Pm ∪ Pp ∧ v p = w}.ncard = H.genus := by
          obtain ⟨-, hline, hfin⟩ := h.fibre_bounds
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
            (hfin.isClosed.isOpen_compl.mem_nhds fun hh => hh.2 (hline _ (.inr (hEre q hE))))]
            with w hw hw' using by_contra fun hne => hw' ⟨hw, hne⟩
        have hnorm : ∀ᶠ p in 𝓝 q, ‖H.endChart (u p)‖ < 1 / 2 := by
          have h1 : ContinuousAt (fun p => ‖H.endChart (u p)‖) q := ((H.endChart.continuousAt
            (hpq ▸ H.endChart_spec.1)).comp h.continuous.1.continuousAt).norm
          refine h1.eventually_lt continuousAt_const ?_
          rw [hpq, H.endChart_spec.2.1, norm_zero]
          norm_num
        have hPo : ∀ᶠ p in 𝓝 q, p ∉ Pm ∪ Pp :=
          (h.punctures.1.subset subset_union_left).isClosed.isOpen_compl.mem_nhds (hEP q hE)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnE,
          mem_nhdsWithin_of_mem_nhds (EndRay.eventually_ray h.toIsCurveData hV hJ hE hc hτ hfull),
          mem_nhdsWithin_of_mem_nhds hnorm, mem_nhdsWithin_of_mem_nhds hPo]
          with p ⟨s', hs1, hp⟩ hpE hray hn hP
        obtain rfl | hne := eq_or_ne p q
        · rw [hGq, hq]
          simp [arc]
        obtain ⟨hb, -, hs2⟩ := mem_edge h.isStripMap (.inr rfl) hs1 (by norm_num [hp]) hP
        obtain ⟨-, hsrc, r, hr, he⟩ := hray hb hne
        have hr2 : r ≤ 1 / 2 := by
          rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg hr.le] at hn
          exact hn.le
        have hA := hL.ray (if t (lab ⟨q, hE⟩).1 < (v p).im then c.2 else c.1) r ⟨hr, hr2⟩
        rw [Gluing.rayPoint, ← he, H.endChart.left_inv hsrc] at hA
        have hlt : s < -(completion v Pm Pp p).re ↔ t (lab ⟨q, hE⟩).1 < (v p).im := by
          rw [hp, show -(arc 1 s').re = s' by simp [arc], hs', hs2, strictMono_edgeTime.lt_iff_lt,
            hτ]
          simp
        rw [show G p = A (u p) from dif_neg fun hh => hne (hpE hh), hA, hjq]
        by_cases hlt' : t (lab ⟨q, hE⟩).1 < (v p).im
        · rw [if_pos hlt', if_pos (hlt.2 hlt')]
          push_cast
          ring
        · rw [if_neg hlt', if_neg fun hh => hlt' (hlt.1 hh), sub_zero]
      · rw [hGq, hq]
        simp [arc]
    · have hjq : j q = 0 := dif_neg hE
      have hev : ∀ᶠ p in 𝓝 q, p ∉ E := hEfin.isClosed.isOpen_compl.mem_nhds hE
      have hu : Tendsto u (𝓝[{p | ∃ s ∈ Icc (-1 : ℝ) 1, completion v Pm Pp p = arc 1 s}] q)
          (𝓝[H.alphaSet \ {H.puncture}] u q) := tendsto_nhdsWithin_iff.2
        ⟨h.continuous.1.continuousWithinAt, by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hev]
            with p ⟨s', hs', hp⟩ hpE using halpha s' hs' p hp hpE⟩
      refine ⟨?_, ?_⟩
      · rw [show G q = A (u q) from dif_neg hE]
        exact hL.alpha.2 _ (halpha s hs q hq hE)
      · have hc : ContinuousWithinAt (fun p => A (u p)) _ q :=
          (hL.alpha.1 (u q) (halpha s hs q hq hE)).tendsto.comp hu
        have hG' : ∀ p ∉ E, (G p - if s < -(completion v Pm Pp p).re then (j q : ℝ) * (2 * π)
            else 0) = A (u p) := fun p hp => by
          rw [hjq, show G p = A (u p) from dif_neg hp]
          simp
        refine hc.congr_of_eventuallyEq ?_ (hG' q hE)
        filter_upwards [mem_nhdsWithin_of_mem_nhds hev] with p hp using hG' p hp

end Supplements.CurveBalance
