/-
Gradient solitons on closed surfaces with positive curvature.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.MountainPass
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceExtremum
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceIdentities
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceLevels
import Canon.Lemmas.Riemannian.Geometrisation.ScalarCurvature
import Canon.Lemmas.Riemannian.Entropy.CoordinateIdentity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Closed gradient solitons of surfaces

On a closed connected surface with `R > 0`, if the Hessian of `L = log R` is pure trace and
`ΔL + R` is a constant `a`, then `R` is constant. No uniformisation and no Gauss–Bonnet: the
squared gradient of `L` is `y(L) = a L - exp L + K`, so the area between levels is linear in the
levels; at the two extremes this slope is `2π` over half the slope of `y`, and each extreme value
is taken once, by the mountain pass principle. The two conditions contradict the strict convexity
of the exponential.

* `Riemannian.Global.exists_ncard_mul_eq`: at a maximum value taken with Hessian `-k g` only, the
  slope of the area of superlevel sets is the number of maxima times `2 V / k`.
* `Riemannian.Global.scal_eq_of_surface_soliton`: the scalar curvature is constant.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

/-- The chord slope of the exponential exceeds the geometric and is below the arithmetic mean. -/
theorem KappaSolutions.two_mul_exp_sub_exp_lt {A B : ℝ} (h : A < B) :
    2 * (Real.exp B - Real.exp A) < (B - A) * (Real.exp A + Real.exp B) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, 0 < x ∧ A + x = B := ⟨B - A, sub_pos.2 h, by ring⟩
  set φ : ℝ → ℝ := fun t => (t - 2) * Real.exp t + t + 2
  have hd : ∀ t, HasDerivAt φ ((t - 1) * Real.exp t + 1) t := fun t => by
    have := ((((hasDerivAt_id t).sub_const 2).fun_mul (Real.hasDerivAt_exp t)).fun_add
      (hasDerivAt_id t)).add_const 2
    exact this.congr_deriv (by simp only [id]; ring)
  have hmono : StrictMonoOn φ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hd t).deriv]
    have h1 := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (neg_ne_zero.2 ht.ne'))
      (Real.exp_pos t)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    linarith
  have h0 := hmono self_mem_Ici hx.le hx
  simp only [φ, Real.exp_zero] at h0
  rw [Real.exp_add]
  nlinarith [Real.exp_pos A]

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}

/-- The Hessian depends on a function near the point alone. -/
theorem hess_congr_of_eventuallyEq {f h : Space n → ℝ} {y : Space n} (e : f =ᶠ[𝓝 y] h)
    (i j : Fin n) : hess g f i j y = hess g h i j y := by
  have hp : ∀ m, pd m f =ᶠ[𝓝 y] pd m h := fun m =>
    e.eventuallyEq_nhds.mono fun z hz => pd_congr hz m
  simp only [hess, cov1, pd_congr (hp j) i, (hp _).self_of_nhds]

end Coord

namespace Global

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x))

/-- If the maximum `B` of `L` is taken only where `Hess L = -k g` and the area between levels just
below `B` is `C` times their difference, then it is taken at finitely many points and `C k` is
`2 V` times their number. -/
theorem exists_ncard_mul_eq [MeasurableSpace M] [BorelSpace M] {L : M → ℝ}
    (hL : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ L) {B : ℝ} (hB : ∀ x, L x ≤ B) {k : ℝ} (hk : 0 < k)
    (hcrit : ∀ p, L p = B → gradInner g L L p = 0 ∧ ∀ i j,
      Coord.hess (chartG g p) (L ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) p).symm) i j (chartPt p) =
        -k * Coord.gram (chartG g p) (chartPt p) i j)
    {δ C : ℝ} (hδ : 0 < δ) (hC : ∀ s t, B - δ < s → s ≤ t → t < B →
      (Riemannian.volumeMeasure g).real (L ⁻¹' Icc s t) = C * (t - s)) :
    {x | L x = B}.Finite ∧
      C * k = {x | L x = B}.ncard * (2 * volume.real (Metric.closedBall (0 : Coord.Space 2) 1)) := by
  have := isFiniteMeasure_volumeMeasure g
  set μ := Riemannian.volumeMeasure g
  set V := volume.real (Metric.closedBall (0 : Coord.Space 2) 1)
  set P : Set M := {x | L x = B}
  have hPc : IsCompact P := (isClosed_eq hL.continuous continuous_const).isCompact
  have hloc : ∀ η, 0 < η → ∀ p ∈ P, ∀ W ∈ 𝓝 p, ∃ O ⊆ W, IsOpen O ∧ p ∈ O ∧
      (∀ x ∈ O, x ≠ p → L x < B) ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        |μ.real (O ∩ L ⁻¹' Icc (B - ε) B) - 2 * V / k * ε| ≤ η * ε := by
    intro η hη p hp W hW
    simpa only [show L p = B from hp] using
      exists_isOpen_measure_superlevel g hL (hcrit p hp).1 hk (hcrit p hp).2 hη hW
  have hfin : P.Finite := by
    choose O _ hO hpO hlt _ using fun p : P => hloc 1 one_pos p.1 p.2 univ univ_mem
    obtain ⟨t, ht⟩ := hPc.elim_finite_subcover O hO fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hpO _⟩
    refine (t.finite_toSet.image Subtype.val).subset fun x hx => ?_
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht hx)
    exact ⟨p, hp, by_contra fun hne => (hlt p x hxp (Ne.symm hne)).ne hx⟩
  refine ⟨hfin, ?_⟩
  set m : ℝ := (P.ncard : ℝ) with hmdef
  obtain ⟨U, hU, hUd⟩ := hfin.t2_separation
  -- the area near the maximum is `m` times that near one point
  have hasymp : ∀ η, 0 < η → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |μ.real (L ⁻¹' Icc (B - ε) B) - m * (2 * V / k) * ε| ≤ m * η * ε := by
    intro η hη
    choose! O hOW hO hpO hlt hOμ using fun p (hp : p ∈ P) =>
      hloc η hη p hp (U p) ((hU p).2.mem_nhds (hU p).1)
    have hcov : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L ⁻¹' Icc (B - ε) B ⊆ ⋃ p ∈ P, O p := by
      rcases (⋃ p ∈ P, O p)ᶜ.eq_empty_or_nonempty with h | h
      · exact Eventually.of_forall fun ε x _ => by_contra fun hx => h.subset hx
      obtain ⟨x₀, hx₀, hmax⟩ := (isOpen_biUnion hO).isClosed_compl.isCompact.exists_isMaxOn h
        hL.continuous.continuousOn
      have hlt₀ : L x₀ < B := (hB x₀).lt_of_ne fun h' =>
        hx₀ (mem_iUnion₂.2 ⟨x₀, h', hpO x₀ h'⟩)
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hlt₀)] with ε hε x hx
      by_contra hxO
      have : L x ≤ L x₀ := hmax hxO
      linarith [hx.1, hε.2]
    filter_upwards [hcov, hfin.eventually_all.2 hOμ] with ε hε hεp
    set S := fun p => O p ∩ L ⁻¹' Icc (B - ε) B
    have hsum : μ.real (L ⁻¹' Icc (B - ε) B) = ∑ p ∈ hfin.toFinset, μ.real (S p) := by
      rw [← measureReal_biUnion_finset (μ := μ) (f := S)]
      · congr 1
        refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun p _ => inter_subset_right)
        obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hε hx)
        exact mem_iUnion₂.2 ⟨p, hfin.mem_toFinset.2 hp, hxp, hx⟩
      · intro p hp q hq hpq
        rw [hfin.coe_toFinset] at hp hq
        exact (hUd hp hq hpq).mono (inter_subset_left.trans (hOW p hp))
          (inter_subset_left.trans (hOW q hq))
      · exact fun p hp => (hO p (hfin.mem_toFinset.1 hp)).measurableSet.inter
          (hL.continuous.measurable measurableSet_Icc)
    have hm : m = ∑ _p ∈ hfin.toFinset, (1 : ℝ) := by
      simp [hmdef, ncard_eq_toFinset_card P hfin]
    rw [hsum, hm, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    simpa only [one_mul] using hεp p (hfin.mem_toFinset.1 hp)
  -- the area below the maximum is linear
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hV : 0 ≤ V := measureReal_nonneg
  have hlin : ∀ ε, 0 < ε → ε < δ → μ.real (L ⁻¹' Icc (B - ε) B) = C * ε := by
    intro ε hε hεδ
    have hC' : ∀ e, 0 < e → e ≤ ε → μ.real (L ⁻¹' Icc (B - ε) (B - e)) = C * (ε - e) :=
      fun e he he' => by
        rw [hC _ _ (by linarith) (by linarith) (by linarith)]
        ring
    have hlim : ∀ c : ℝ, Tendsto (fun e : ℝ => C * (ε - e) + c * e) (𝓝[>] 0) (𝓝 (C * ε)) :=
      fun c => (Continuous.tendsto' (by fun_prop) 0 _ (by ring)).mono_left nhdsWithin_le_nhds
    refine le_antisymm (ge_of_tendsto (hlim (m * (2 * V / k) + m * 1)) ?_)
      (le_of_tendsto (hlim 0) ?_)
    · filter_upwards [hasymp 1 one_pos, Ioo_mem_nhdsGT hε] with e he he'
      have hsplit : L ⁻¹' Icc (B - ε) B ⊆
          L ⁻¹' Icc (B - ε) (B - e) ∪ L ⁻¹' Icc (B - e) B := fun x hx => by
        rcases le_total (L x) (B - e) with h | h
        · exact Or.inl ⟨hx.1, h⟩
        · exact Or.inr ⟨h, hx.2⟩
      have h := (measureReal_mono (μ := μ) hsplit).trans (measureReal_union_le _ _)
      rw [hC' e he'.1 he'.2.le] at h
      have := (abs_le.1 he).2
      linarith
    · filter_upwards [Ioo_mem_nhdsGT hε] with e he
      rw [zero_mul, add_zero, ← hC' e he.1 he.2.le]
      exact measureReal_mono (preimage_mono (Icc_subset_Icc_right (by linarith [he.1])))
  have hle : ∀ η, 0 < η → |C - m * (2 * V / k)| ≤ m * η := by
    intro η hη
    obtain ⟨ε, he, hε⟩ := ((hasymp η hη).and (Ioo_mem_nhdsGT hδ)).exists
    rw [hlin ε hε.1 hε.2, ← sub_mul, abs_mul, abs_of_pos hε.1] at he
    exact le_of_mul_le_mul_right he hε.1
  have hzero : |C - m * (2 * V / k)| ≤ 0 := by
    refine le_of_forall_pos_le_add fun e he => ?_
    have h := hle (e / (m + 1)) (by positivity)
    have : m * (e / (m + 1)) ≤ e := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  rw [abs_nonpos_iff, sub_eq_zero] at hzero
  rw [hzero]
  field_simp

omit [T2Space M] [CompactSpace M] in
/-- On a connected surface with positive scalar curvature, pure-trace Hessian of `L = log R` and
constant `ΔL + R = a` make `|dL|² + R - a L` constant. -/
theorem exists_solitonIntegral [ConnectedSpace M] (hpos : ∀ x, 0 < scal g x) {a : ℝ}
    (hQ : ∀ x, lap g (Real.log ∘ scal g) x + scal g x = a)
    (hE : ∀ x, lap g (Real.log ∘ scal g) x ^ 2 =
      2 * Coord.tensorInner (chartG g x)
        (Coord.hess (chartG g x)
          ((Real.log ∘ scal g) ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) x).symm))
        (Coord.hess (chartG g x)
          ((Real.log ∘ scal g) ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) x).symm)) (chartPt x)) :
    ∃ K, ∀ z, gradInner g (Real.log ∘ scal g) (Real.log ∘ scal g) z + scal g z -
      a * Real.log (scal g z) = K := by
  set L : M → ℝ := Real.log ∘ scal g with hLdef
  have hL : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ L := fun z =>
    (Real.contDiffAt_log.2 (hpos z).ne').contMDiffAt.comp z (contMDiff_scal g z)
  have hLz : ∀ z, L z = Real.log (scal g z) := fun z => rfl
  set G : M → ℝ := fun z => gradInner g L L z + scal g z - a * L z
  have hG : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ G :=
    ((contMDiff_gradInner g hL hL).add (contMDiff_scal g)).sub (contMDiff_const.mul hL)
  have hG0 : ∀ z, gradInner g G G z = 0 := by
    intro z
    set c := chartAt (EuclideanSpace ℝ (Fin 2)) z
    have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin 2)) z
    set m := chartMetric g.inner c
    have hg : IsMetricOn m c.target := isMetricOn_chartMetric g hc
    have hy : chartPt z ∈ c.target := chartPt_mem z
    have hscal : ∀ w ∈ c.target, scal g (c.symm w) = Coord.scal m w := fun w hw => by
      rw [scal_eq g hc (c.map_target hw), c.right_inv hw]
    have hLf : ∀ w ∈ c.target, L ∘ c.symm =ᶠ[𝓝 w] Real.log ∘ Coord.scal m := fun w hw =>
      (c.open_target.eventually_mem hw).mono fun u hu => by
        simp only [Function.comp_apply, hLz, hscal u hu]
    have hGf : G ∘ c.symm =ᶠ[𝓝 (chartPt z)] fun w =>
        Coord.gradInner m (Real.log ∘ Coord.scal m) (Real.log ∘ Coord.scal m) w +
          Coord.scal m w - a * Real.log (Coord.scal m w) := by
      filter_upwards [c.open_target.eventually_mem hy] with w hw
      simp only [G, Function.comp_apply, hLz, hscal w hw]
      rw [gradInner_eq g hc (c.map_target hw) (hL.contMDiffAt.of_le (by simp))
        (hL.contMDiffAt.of_le (by simp)), c.right_inv hw]
      refine congrArg (· - _) (congrArg (· + _) ?_)
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) rfl
        (congrArg₂ (· * ·) (Coord.pd_congr (hLf w hw) i) (Coord.pd_congr (hLf w hw) j))
    have hlap : lap g L z = Coord.lap m (Real.log ∘ Coord.scal m) (chartPt z) :=
      Entropy.lap_congr (hLf _ hy)
    have hH : ∀ i j, Coord.hess m (L ∘ c.symm) i j (chartPt z) =
        Coord.hess m (Real.log ∘ Coord.scal m) i j (chartPt z) :=
      Coord.hess_congr_of_eventuallyEq (hLf _ hy)
    have hEz : lap g L z ^ 2 = 2 * Coord.tensorInner m (Coord.hess m (L ∘ c.symm))
        (Coord.hess m (L ∘ c.symm)) (chartPt z) := hE z
    have hpd : ∀ i, Coord.pd i (G ∘ c.symm) (chartPt z) = 0 := fun i => by
      rw [Coord.pd_congr hGf i]
      refine Coord.pd_solitonIntegral hg hy
        (fun w hw => (hscal w hw) ▸ hpos _) ?_ ?_ i
      · rw [← hlap, hEz]
        simp only [Coord.tensorInner, hH]
      · rw [Coord.harnackQuantity, ← hlap, ← hscal _ hy,
          show c.symm (chartPt z) = z from c.left_inv (mem_chart_source _ z)]
        exact hQ z
    show Coord.gradInner m (G ∘ c.symm) (G ∘ c.symm) (chartPt z) = 0
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [hpd]
  have hconst : IsLocallyConstant G := (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
    set c := chartAt (EuclideanSpace ℝ (Fin 2)) z
    have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin 2)) z
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 c.open_target (c z)
      (c.map_source (mem_chart_source _ z))
    have hf : ContDiffOn ℝ ∞ (G ∘ c.symm) c.target := contDiffOn_comp_symm hc hG
    have hd : ∀ w ∈ c.target, fderiv ℝ (G ∘ c.symm) w = 0 := fun w hw => by
      have h := hG0 (c.symm w)
      rw [gradInner_eq g hc (c.map_target hw) (hG.contMDiffAt.of_le (by simp))
        (hG.contMDiffAt.of_le (by simp)), c.right_inv hw] at h
      refine ContinuousLinearMap.ext fun v => ?_
      rw [Coord.fderiv_apply_eq_sum]
      exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _
        (Coord.pd_eq_zero_of_gradInner_eq_zero (isMetricOn_chartMetric g hc) hw h i)
    filter_upwards [c.open_source.mem_nhds (mem_chart_source _ z),
      (c.continuousAt (mem_chart_source _ z)).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)]
      with w hw hw'
    have h := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (c z) r).isPreconnected
      ((hf.mono hball).differentiableOn (by simp)) (fun u hu => hd u (hball hu))
      (mem_preimage.1 hw') (Metric.mem_ball_self hr)
    simpa [c.left_inv hw, c.left_inv (mem_chart_source _ z)] using h
  exact ⟨G (Classical.arbitrary M), fun z => hconst.apply_eq_of_preconnectedSpace z _⟩

/-- **A closed surface soliton is round.** On a closed connected surface with positive scalar
curvature, if the Hessian of `log R` is pure trace and `Δ log R + R` is constant, then `R` is
constant. -/
theorem scal_eq_of_surface_soliton [ConnectedSpace M] (hpos : ∀ x, 0 < scal g x) {a : ℝ}
    (hQ : ∀ x, lap g (Real.log ∘ scal g) x + scal g x = a)
    (hE : ∀ x, lap g (Real.log ∘ scal g) x ^ 2 =
      2 * Coord.tensorInner (chartG g x)
        (Coord.hess (chartG g x)
          ((Real.log ∘ scal g) ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) x).symm))
        (Coord.hess (chartG g x)
          ((Real.log ∘ scal g) ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) x).symm)) (chartPt x))
    (x y : M) : scal g x = scal g y := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨K, hK⟩ := exists_solitonIntegral g hpos hQ hE
  set L : M → ℝ := Real.log ∘ scal g
  have hexp : ∀ z, Real.exp (L z) = scal g z := fun z => Real.exp_log (hpos z)
  have hL : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ L := fun z =>
    (Real.contDiffAt_log.2 (hpos z).ne').contMDiffAt.comp z (contMDiff_scal g z)
  set Y : ℝ → ℝ := fun s => a * s - Real.exp s + K
  have hgrad : ∀ z, gradInner g L L z = Y (L z) := fun z => by
    have : gradInner g L L z + scal g z - a * L z = K := hK z
    simp only [Y, hexp]
    linarith
  have hlapY : ∀ z, lap g L z = a - Real.exp (L z) := fun z => by
    rw [hexp, ← hQ z]
    ring
  -- the extremes
  obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := M)) hL.continuous.continuousOn
  obtain ⟨q₀, -, hq₀⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := M)) hL.continuous.continuousOn
  set A := L p₀
  set B := L q₀
  have hAle : ∀ z, A ≤ L z := fun z => hp₀ (mem_univ z)
  have hleB : ∀ z, L z ≤ B := fun z => hq₀ (mem_univ z)
  by_contra hxy
  have hAB : A < B := by
    by_contra h
    refine hxy ?_
    rw [← hexp x, ← hexp y]
    congr 1
    linarith [hAle x, hleB x, hAle y, hleB y, not_lt.1 h]
  have hcrit0 : ∀ z, L z = A ∨ L z = B → gradInner g L L z = 0 := fun z hz => by
    set c := chartAt (EuclideanSpace ℝ (Fin 2)) z
    have hcz : c.symm (chartPt z) = z := c.left_inv (mem_chart_source _ z)
    have hext : IsLocalExtr (L ∘ c.symm) (chartPt z) := hz.imp
      (fun h => Eventually.of_forall fun w => by simpa [hcz, h] using hAle _)
      (fun h => Eventually.of_forall fun w => by simpa [hcz, h] using hleB _)
    rw [gradInner, Coord.gradInner]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    simp [Coord.pd, hext.fderiv_eq_zero, c]
  have hYA : Y A = 0 := by rw [← hgrad, hcrit0 p₀ (Or.inl rfl)]
  have hYB : Y B = 0 := by rw [← hgrad, hcrit0 q₀ (Or.inr rfl)]
  have hchord : a * (B - A) = Real.exp B - Real.exp A := by
    simp only [Y] at hYA hYB
    linarith
  have hsA : Real.exp A < a := by
    have h := Real.add_one_lt_exp (sub_ne_zero.2 hAB.ne')
    rw [Real.exp_sub, lt_div_iff₀ (Real.exp_pos A)] at h
    nlinarith
  have hsB : a < Real.exp B := by
    have h := Real.add_one_lt_exp (sub_ne_zero.2 hAB.ne)
    rw [Real.exp_sub, lt_div_iff₀ (Real.exp_pos B)] at h
    nlinarith
  have hYpos : ∀ s ∈ Ioo A B, 0 < Y s := fun s hs => by
    have h := strictConvexOn_exp.secant_strict_mono (mem_univ A) (mem_univ s) (mem_univ B)
      hs.1.ne' hAB.ne' hs.2
    rw [div_lt_div_iff₀ (sub_pos.2 hs.1) (sub_pos.2 hAB)] at h
    have h' : (Real.exp B - Real.exp A) * (s - A) = a * (B - A) * (s - A) := by rw [hchord]
    simp only [Y] at hYA ⊢
    nlinarith
  obtain ⟨C, -, hC⟩ := exists_measure_levels_eq g isOpen_Ioo ordConnected_Ioo
    (nonempty_Ioo.2 hAB) hL (y := Y) (by fun_prop) hYpos (fun z _ => hgrad z)
    (fun z _ => by
      rw [hlapY]
      exact (((hasDerivAt_id (L z)).const_mul a).fun_sub (Real.hasDerivAt_exp _)).add_const K
        |>.congr_deriv (by simp) |>.deriv.symm)
    (fun K hK _ => (hK.isClosed.preimage hL.continuous).isCompact)
  -- the Hessian at the extremes
  have hhess : ∀ z i j, Coord.hess (chartG g z)
      (L ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) z).symm) i j (chartPt z) =
      (a - Real.exp (L z)) / 2 * Coord.gram (chartG g z) (chartPt z) i j := fun z i j => by
    rw [← hlapY z]
    have h := Coord.eq_of_sq_trace_eq (isMetricOn_chartG g z) (chartPt_mem z)
      (Coord.hess (chartG g z) (L ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) z).symm))
      (by rw [Nat.cast_ofNat]; exact hE z) i j
    rw [Nat.cast_ofNat] at h
    exact h
  -- the same for `-L`
  set L' : M → ℝ := fun z => -L z
  have hL' : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ L' := hL.neg
  have hneg : ∀ z, (L' ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) z).symm) =
      (-1 : ℝ) • (L ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) z).symm) := fun z => by
    funext w
    simp [L']
  have hgrad' : ∀ z, gradInner g L' L' z = gradInner g L L z := fun z => by
    have hd := Coord.differentiableAt_of_contDiffOn (chartAt (EuclideanSpace ℝ (Fin 2)) z).open_target
      (contDiffOn_comp_symm (chart_mem_atlas _ z) hL) (chartPt_mem z)
    rw [gradInner, gradInner, hneg, Coord.gradInner_const_smul_right hd,
      Coord.gradInner_comm (isMetricOn_chartG g z),
      Coord.gradInner_const_smul_right hd]
    ring
  obtain ⟨hfinB, hnB⟩ := exists_ncard_mul_eq g hL hleB (k := (Real.exp B - a) / 2) (by linarith)
    (fun p hp => ⟨hcrit0 p (Or.inr hp), fun i j => by rw [hhess, hp]; ring⟩)
    (δ := B - A) (C := C) (sub_pos.2 hAB) (fun s t h1 h2 h3 =>
      hC s t h2 ((Icc_subset_Ioo (by linarith) h3)))
  obtain ⟨hfinA, hnA⟩ := exists_ncard_mul_eq g hL' (B := -A) (fun z => neg_le_neg (hAle z))
    (k := (a - Real.exp A) / 2) (by linarith)
    (fun p hp => by
      have hp' : L p = A := neg_injective hp
      refine ⟨(hgrad' p).trans (hcrit0 p (Or.inl hp')), fun i j => ?_⟩
      rw [hneg, Coord.hess_const_smul (chartAt (EuclideanSpace ℝ (Fin 2)) p).open_target
        (contDiffOn_comp_symm (chart_mem_atlas _ p) hL) (chartPt_mem p), hhess, hp']
      ring)
    (δ := B - A) (C := C) (sub_pos.2 hAB) (fun s t h1 h2 h3 => by
      rw [show L' ⁻¹' Icc s t = L ⁻¹' Icc (-t) (-s) by
        ext z; simp only [L', mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;>
          linarith [h.1, h.2],
        hC _ _ (neg_le_neg h2) (Icc_subset_Ioo (by linarith) (by linarith))]
      ring)
  -- each extreme is taken once
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  have hconn : ∀ {F : Set M}, F.Finite → IsPreconnected Fᶜ := fun hF => by
    simpa [compl_eq_univ_sdiff] using Manifold.isPreconnected_diff_finite (I := 𝓡 2)
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) isOpen_univ isPreconnected_univ
      (fun z _ => BoundarylessManifold.isInteriorPoint) hF
  have hone : ({z | L z = B}).ncard = 1 ∧ ({z | L' z = -A}).ncard = 1 := by
    constructor
    · refine ncard_eq_one.2 ⟨q₀, eq_singleton_iff_unique_mem.2 ⟨rfl, fun q hq => ?_⟩⟩
      refine KappaSolutions.eq_of_maximum hL.continuous hAB hleB hfinB ?_ (fun z hz W hW => ?_)
        hq rfl
      · convert hconn hfinA using 1
        ext z
        simp only [mem_ofPred_eq, mem_compl_iff, L', neg_inj]
        exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (hAle z) (Ne.symm h)⟩
      · exact exists_preconnected_upper g hL (by rw [hgrad]; exact (hYpos _ hz).ne') hW
    · refine ncard_eq_one.2 ⟨p₀, eq_singleton_iff_unique_mem.2 ⟨rfl, fun q hq => ?_⟩⟩
      refine KappaSolutions.eq_of_maximum (a := -B) hL'.continuous (neg_lt_neg hAB)
        (fun z => neg_le_neg (hAle z)) hfinA ?_ (fun z hz W hW => ?_) hq rfl
      · convert hconn hfinB using 1
        ext z
        simp only [mem_ofPred_eq, mem_compl_iff, L', neg_lt_neg_iff]
        exact ⟨fun h => h.ne, fun h => lt_of_le_of_ne (hleB z) h⟩
      · exact exists_preconnected_upper g hL' (by
          rw [hgrad', hgrad]
          exact (hYpos _ ⟨neg_lt_neg_iff.1 hz.2, neg_lt_neg_iff.1 hz.1⟩).ne') hW
  rw [hone.1] at hnB
  rw [hone.2] at hnA
  have hV : 0 < volume.real (Metric.closedBall (0 : Coord.Space 2) 1) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ one_pos).ne'
      measure_closedBall_lt_top.ne
  push_cast at hnA hnB
  have hC0 : C ≠ 0 := fun h => by
    rw [h, zero_mul] at hnB
    linarith
  have hsym : (Real.exp B - a) / 2 = (a - Real.exp A) / 2 :=
    mul_left_cancel₀ hC0 (hnB.trans hnA.symm)
  have hmean := KappaSolutions.two_mul_exp_sub_exp_lt hAB
  nlinarith

end

end Global

end Riemannian
