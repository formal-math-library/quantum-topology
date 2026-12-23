import Canon.Other.Proofs.Lemmas.Analysis.PeriodicGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.BandMoves
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Local shifts in a band

Near a point of a band one coordinate may be moved by any smooth function of the other one that
vanishes at the point, by an isotopy which moves only points of a given box about the point off
the coordinate line through it.

## Main results

* `Canon.IsAnnularBand.exists_shift_of_support`: moving the second coordinate.
* `Canon.IsAnnularBand.exists_contDiffOn_coord`: a smooth curve in band coordinates.
* `Canon.exists_contDiffOn_inverse_germ`: the inverse of a function of one variable near a point.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

/-- A smooth function vanishing outside an interval shorter than one about the origin is, about
any point, part of a smooth function of period one which vanishes away from it. -/
theorem exists_periodic_of_support {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {ρ : ℝ} (hρ : ρ < 1 / 2)
    (h0 : ∀ t, ρ ≤ |t| → f t = 0) (c : ℝ) :
    ∃ A : ℝ → ℝ, ContDiff ℝ ∞ A ∧ Periodic A 1 ∧ (∀ x, |x - c| < 1 / 2 → A x = f (x - c)) ∧
      ∀ x, A x ≠ 0 → ∃ m : ℤ, |x - m - c| < ρ ∧ A x = f (x - m - c) := by
  set F : ℝ → ℝ := fun t => f (t - 1 / 2) with hF
  have hFev : ∀ᶠ t in 𝓝 (0 : ℝ), F (t + 1) = F t := by
    filter_upwards [Ioo_mem_nhds (show -(1 / 2 - ρ) < (0 : ℝ) by linarith)
      (show (0 : ℝ) < 1 / 2 - ρ by linarith)] with t ht
    simp only [hF]
    rw [h0, h0]
    · exact le_trans (by linarith [ht.2]) (neg_le_abs _)
    · exact le_trans (by linarith [ht.1]) (le_abs_self _)
  set A : ℝ → ℝ := fun x => periodicContinuation one_pos F (x - c + 1 / 2) with hA
  have hper : Periodic A 1 := fun x => by
    simp only [hA]
    rw [show x + 1 - c + 1 / 2 = x - c + 1 / 2 + 1 by ring]
    exact periodicContinuation_periodic one_pos F _
  have hval : ∀ x, |x - c| < 1 / 2 → A x = f (x - c) := fun x hx => by
    simp only [hA]
    rw [periodicContinuation_eq one_pos F
      ⟨by linarith [(abs_lt.1 hx).1], by linarith [(abs_lt.1 hx).2]⟩, hF]
    simp
  refine ⟨A, (contDiff_periodicContinuation one_pos (hf.comp (contDiff_id.sub contDiff_const))
    hFev).comp ((contDiff_id.sub contDiff_const).add contDiff_const), hper, hval, fun x hx => ?_⟩
  set m := ⌊x - c + 1 / 2⌋
  have h1 : x - m - c ∈ Ico (-(1 / 2) : ℝ) (1 / 2) :=
    ⟨by linarith [Int.floor_le (x - c + 1 / 2)], by linarith [Int.lt_floor_add_one (x - c + 1 / 2)]⟩
  have hxm : A x = A (x - m) := by
    conv_rhs => rw [← mul_one (m : ℝ), hper.sub_int_mul_eq]
  rcases h1.1.eq_or_lt with he | he
  · refine absurd ?_ hx
    rw [hxm, hA]
    simp only
    rw [show x - m - c + 1 / 2 = 0 by linarith,
      periodicContinuation_eq one_pos F ⟨le_rfl, one_pos⟩, hF]
    exact h0 _ (le_trans (by linarith) (neg_le_abs _))
  · refine ⟨m, ?_, by rw [hxm, hval _ (abs_lt.2 ⟨he, h1.2⟩)]⟩
    by_contra hn
    exact hx (by rw [hxm, hval _ (abs_lt.2 ⟨he, h1.2⟩), h0 _ (not_lt.1 hn)])

/-- A smooth function of one variable with non-zero derivative at a point has near it a smooth
inverse. -/
theorem exists_contDiffOn_inverse_germ {b : ℝ → ℝ} {W : Set ℝ} (hW : IsOpen W)
    (hb : ContDiffOn ℝ ∞ b W)
    {t : ℝ} (ht : t ∈ W) (hd : deriv b t ≠ 0) :
    ∃ q : ℝ → ℝ, ∃ V : Set ℝ, IsOpen V ∧ b t ∈ V ∧ ContDiffOn ℝ ∞ q V ∧ q (b t) = t ∧
      (∀ᶠ s in 𝓝 t, q (b s) = s) ∧ ∀ᶠ y in 𝓝 (b t), b (q y) = y := by
  have hat : ContDiffAt ℝ ∞ b t := hb.contDiffAt (hW.mem_nhds ht)
  have hf := (hat.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hd
  set e := hat.toOpenPartialHomeomorph b hf (by simp)
  have he : (e : ℝ → ℝ) = b := hat.toOpenPartialHomeomorph_coe hf (by simp)
  have hts : t ∈ e.source := hat.mem_toOpenPartialHomeomorph_source hf (by simp)
  have hbt : b t ∈ e.target := he ▸ e.map_source hts
  have hqt : e.symm (b t) = t := he ▸ e.left_inv hts
  set O := W ∩ deriv b ⁻¹' {0}ᶜ
  have hO : IsOpen O :=
    (hb.continuousOn_deriv_of_isOpen hW (by simp)).isOpen_inter_preimage hW isOpen_compl_singleton
  refine ⟨e.symm, e.target ∩ e.symm ⁻¹' O, e.continuousOn_symm.isOpen_inter_preimage
      e.open_target hO,
    ⟨hbt, show e.symm (b t) ∈ O by rw [hqt]; exact ⟨ht, hd⟩⟩, fun y hy => ?_, hqt, ?_, ?_⟩
  · have h1 : ContDiffAt ℝ ∞ b (e.symm y) := hb.contDiffAt (hW.mem_nhds hy.2.1)
    refine (e.contDiffAt_symm hy.1 (f₀' := ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 (deriv b (e.symm y)) hy.2.2)) ?_ (he.symm ▸ h1)).contDiffWithinAt
    rw [he]
    exact (h1.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hy.2.2
  · filter_upwards [e.eventually_left_inverse hts] with s hs
    rwa [he] at hs
  · filter_upwards [e.eventually_right_inverse hbt] with y hy
    rwa [he] at hy

/-- A germ of a smooth function on an open set is that of a smooth function on the line. -/
theorem exists_contDiff_germ {f : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V)
    {c : ℝ} (hc : c ∈ V) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 c] f := by
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hc)
  let χ : ContDiffBump c := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun z => χ z * f z, contDiff_iff_contDiffAt.2 fun z => ?_, ?_⟩
  · by_cases hz : z ∈ V
    · exact χ.contDiffAt.mul (hf.contDiffAt (hV.mem_nhds hz))
    · have hz' : z ∉ tsupport χ := fun h => hz (hrV (by rwa [χ.tsupport_eq] at h))
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz'] with w hw
      simp [hw]
  · filter_upwards [χ.eventuallyEq_one] with z hz
    simp [hz]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {e : ℝ × ℝ → F}

omit [T2Space F] in
/-- Coordinates of a smooth curve in a band are smooth near the time where they are continuous. -/
theorem IsAnnularBand.exists_contDiffOn_coord (he : IsAnnularBand (𝓡 2) e) {u : ℝ → F}
    (hu : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ u) {t : ℝ} {c : ℝ → ℝ × ℝ} (hc : ContinuousAt c t)
    (hev : u =ᶠ[𝓝 t] e ∘ c) :
    ∃ W, IsOpen W ∧ t ∈ W ∧ ContDiffOn ℝ ∞ c W ∧ ∀ s ∈ W, u s = e (c s) := by
  have hl := he.isLocalDiffeomorph (c t)
  set L := hl.localInverse
  have hut : u t = e (c t) := hev.self_of_nhds
  have htgt : c t ∈ L.target := hl.localInverse_mem_target
  have hsrc : u t ∈ L.source := hut ▸ hl.localInverse_mem_source
  obtain ⟨W, hW, hWo, htW⟩ := eventually_nhds_iff.1
    ((hev.and (hl.localInverse_eventuallyEq_left.comp_tendsto hc)).and
      (hu.continuous.continuousAt.eventually_mem (L.open_source.mem_nhds hsrc)))
  refine ⟨W, hWo, htW, ?_, fun s hs => (hW s hs).1.1⟩
  have h1 : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s => L (u s)) W :=
    L.contMDiffOn_toFun.comp hu.contMDiffOn fun s hs => (hW s hs).2
  refine h1.contDiffOn.congr fun s hs => ?_
  obtain ⟨⟨e1, e2⟩, -⟩ := hW s hs
  show c s = L (u s)
  rw [show u s = e (c s) from e1]
  exact e2.symm

/-- The isotopy of a displacement along a direction which vanishes outside the translates of a box
moves only points of the box. -/
theorem IsAnnularBand.exists_isotopy_box (he : IsAnnularBand (𝓡 2) e) {w : ℝ × ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hper : ∀ q, w (q + (1, 0)) = w q) {x₀ y₀ r : ℝ}
    (hsupp : ∀ q : ℝ × ℝ, w q ≠ 0 → ∃ m : ℤ, |q.1 - m - x₀| < r ∧ |q.2 - y₀| < r)
    (v : ℝ × ℝ) (hpos : ∀ q, 0 < 1 + fderiv ℝ w q v) :
    ∃ g : F → F, (∀ q, g (e q) = e (q + w q • v)) ∧
      (∀ z ∉ e '' Ioo (x₀ - r) (x₀ + r) ×ˢ Ioo (y₀ - r) (y₀ + r), g z = z) ∧
      ∀ P : Set F, (∀ x y, |x - x₀| < r → |y - y₀| < r → w (x, y) ≠ 0 → e (x, y) ∉ P) →
        IsSmoothlyIsotopicToId (𝓡 2) P g := by
  obtain ⟨g, hge, hgout, hgP⟩ := he.exists_isotopy_displace hw hper (r := |y₀| + r)
    (fun q hq => by
      by_contra h
      obtain ⟨m, -, h2⟩ := hsupp q h
      linarith [abs_sub_abs_le_abs_sub q.2 y₀]) v hpos
  have hbox : ∀ q : ℝ × ℝ, w q ≠ 0 →
      ∃ x, |x - x₀| < r ∧ |q.2 - y₀| < r ∧ w (x, q.2) ≠ 0 ∧ e q = e (x, q.2) := fun q hq => by
    obtain ⟨m, h1, h2⟩ := hsupp q hq
    have hp : Periodic w ((1 : ℝ), (0 : ℝ)) := hper
    refine ⟨q.1 - m, h1, h2, ?_, ?_⟩
    · have h := (hp.zsmul m) (q.1 - m, q.2)
      rw [show (q.1 - (m : ℝ), q.2) + m • ((1 : ℝ), (0 : ℝ)) = q by ext <;> simp] at h
      rwa [← h]
    · conv_lhs => rw [show q = (q.1 - m + m, q.2) by simp]
      exact he.apply_add_int _ _ _
  refine ⟨g, hge, fun z hz => ?_, fun P hP => hgP P fun q hqP => ?_⟩
  · by_cases hzr : z ∈ range e
    · obtain ⟨q, rfl⟩ := hzr
      rw [hge]
      by_contra hne
      have hw0 : w q ≠ 0 := fun h => hne (by simp [h])
      obtain ⟨x, h1, h2, -, h4⟩ := hbox q hw0
      exact hz ⟨(x, q.2), ⟨⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩,
        ⟨by linarith [(abs_lt.1 h2).1], by linarith [(abs_lt.1 h2).2]⟩⟩, h4.symm⟩
    · exact hgout z hzr
  · by_contra hw0
    obtain ⟨x, h1, h2, h3, h4⟩ := hbox q hw0
    exact hP x q.2 h1 h2 h3 (h4 ▸ hqP)

/-- The second coordinate is moved near a point by a small function of the first one supported
near the point. -/
theorem IsAnnularBand.exists_shift_of_support (he : IsAnnularBand (𝓡 2) e) (x₀ y₀ : ℝ) {r : ℝ}
    (hr : 0 < r) (hr2 : r ≤ 1 / 2) :
    ∃ η > 0, ∀ (D : ℝ → ℝ) (ρ : ℝ), ContDiff ℝ ∞ D → ρ < 1 / 2 → ρ ≤ r →
      (∀ x, ρ ≤ |x| → D x = 0) → (∀ x, |D x| ≤ η) →
      ∃ g : F → F,
        (∀ x y, |x - x₀| < 1 / 2 → |y - y₀| ≤ r / 2 → g (e (x, y)) = e (x, y + D (x - x₀))) ∧
        (∀ x y, |x - x₀| < 1 / 2 → D (x - x₀) = 0 → g (e (x, y)) = e (x, y)) ∧
        (∀ z ∉ e '' Ioo (x₀ - r) (x₀ + r) ×ˢ Ioo (y₀ - r) (y₀ + r), g z = z) ∧
        ∀ P : Set F, (∀ x y, |x - x₀| < r → |y - y₀| < r → D (x - x₀) ≠ 0 → e (x, y) ∉ P) →
          IsSmoothlyIsotopicToId (𝓡 2) P g := by
  let β : ContDiffBump y₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hβs : ContDiff ℝ ∞ β := β.contDiff
  obtain ⟨C, hC⟩ := (hβs.continuous_deriv (by simp)).bounded_above_of_compact_support
    β.hasCompactSupport.deriv
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨1 / (C + 1), by positivity, fun D ρ hD hρ hρr hD0 hDη => ?_⟩
  obtain ⟨A, hAs, hAp, hAv, hAsupp⟩ := exists_periodic_of_support hD hρ hD0 x₀
  set w : ℝ × ℝ → ℝ := fun q => A q.1 * β q.2 with hw
  have hAb : ∀ x, |A x| ≤ 1 / (C + 1) := fun x => by
    by_cases hx : A x = 0
    · rw [hx, abs_zero]; positivity
    · obtain ⟨m, -, hmv⟩ := hAsupp x hx
      exact hmv ▸ hDη _
  obtain ⟨g, hge, hgout, hgP⟩ := he.exists_isotopy_box (w := w)
    ((hAs.comp contDiff_fst).mul (hβs.comp contDiff_snd)) (fun q => by simp [hw, hAp q.1])
    (x₀ := x₀) (y₀ := y₀) (r := r) (fun q hq => by
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hq
      obtain ⟨m, hm, -⟩ := hAsupp _ h1
      refine ⟨m, hm.trans_le hρr, ?_⟩
      by_contra h
      exact h2 (β.zero_of_le_dist (by rw [Real.dist_eq]; exact not_lt.1 h))) (0, 1) fun q => by
    have hd : HasFDerivAt w (A q.1 • ((ContinuousLinearMap.toSpanSingleton ℝ
        (deriv β q.2)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) +
        β q.2 • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv A q.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ))) q :=
      (((hAs.differentiable (by simp) q.1).hasDerivAt.hasFDerivAt.comp q hasFDerivAt_fst).mul
        ((hβs.differentiable (by simp) q.2).hasDerivAt.hasFDerivAt.comp q hasFDerivAt_snd))
    rw [hd.fderiv]
    have hb : |A q.1 * deriv β q.2| < 1 := by
      rw [abs_mul]
      calc |A q.1| * |deriv β q.2| ≤ 1 / (C + 1) * C :=
            mul_le_mul (hAb _) (hC _) (abs_nonneg _) (by positivity)
        _ < 1 := by rw [one_div_mul_eq_div, div_lt_one (by positivity)]; linarith
    simpa using show 0 < 1 + A q.1 * deriv β q.2 by linarith [(abs_lt.1 hb).1]
  refine ⟨g, fun x y hx hy => ?_, fun x y hx hD => ?_, hgout,
    fun P hP => hgP P fun x y hx hy hxy => hP x y hx hy fun h => hxy ?_⟩
  · rw [hge]
    congr 1
    ext <;> simp [hw, hAv x hx,
      β.one_of_mem_closedBall (show y ∈ Metric.closedBall y₀ (r / 2) by
        rwa [Metric.mem_closedBall, Real.dist_eq])]
  · rw [hge]
    simp [hw, hAv x hx, hD]
  · have hwx : A x = 0 := by
      by_contra hA
      obtain ⟨m, hm, hmv⟩ := hAsupp x hA
      rcases eq_or_ne m 0 with rfl | hm0
      · exact hA (by simpa [h] using hmv)
      · have hsum : |(m : ℝ)| < ρ + r := by
          calc |(m : ℝ)| = |(x - x₀) - (x - m - x₀)| := by ring_nf
            _ ≤ |x - x₀| + |x - m - x₀| := abs_sub _ _
            _ < ρ + r := by linarith
        exact absurd hsum (not_lt.2 (by
          have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
          linarith))
    simp [hw, hwx]

end Canon

end
