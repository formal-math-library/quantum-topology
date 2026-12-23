/-
The ends of a curve have the same bounds as the curve.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.PageTerms
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripIndex
import Canon.Lemmas.FloerAnalysis.SquareStrip.TermNorms
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BelowPaths
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.SameEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedLines

/-!
# Bounds at the ends of a curve

The linearised equation on the pages of a curve may need a clock to be invertible. At the ends of
the time the curve comes to rest, and there is no clock any more. The bound is the same, since
functions at late times see the end only.

## Main results

* `FurtherProofs.InstantonKnot.IsGreen.norm_le_of_clockOperator`: static limits of operators with
  clocks.
* `SeibergWitten.VortexSurface.WideCurve.eq_of_stripTerm_eq`: the potential on the pages is
  determined by the operator on the strip.
* `SeibergWitten.VortexSurface.WideCurve.HasLine.exists_clock_end`: **the bounds at an end.**
-/

open Filter FloerAnalysis FloerAnalysis.Orientation Manifold MeasureTheory Set Topology
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {R : SquarePaths H →L[ℝ] SquarePaths H}

/-- **Static limits have no clock**, and the same bound. -/
theorem IsGreen.norm_le_of_clockOperator (hR : IsGreen R) {ς : ℝ} (hς : ς = -1 ∨ ς = 1)
    {b β : ℝ →ᵇ H →L[ℝ] H} (hβ : ∀ t, β t = β 0)
    (hb : ∀ ε > 0, ∃ T, ∀ t, T ≤ ς * t → ‖b t - β 0‖ ≤ ε) {k : ℕ}
    {w : SquarePaths H →L[ℝ] Fin k → ℝ} {C : ℝ} (h : ∀ f, ‖f‖ ≤ C * ‖clockOperator R b w f‖)
    (f : SquarePaths H) : ‖f‖ ≤ C * ‖greenOperator R β f‖ := by
  have hς0 : ς ≠ 0 := by rcases hς with rfl | rfl <;> norm_num
  have hςς : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  let T (c : ℝ) : ℝ →ᵇ H →L[ℝ] H := b.compContinuous ⟨(· + ς * c), by fun_prop⟩
  have h0 (t : ℝ) : Tendsto (fun c => T c t) atTop (𝓝 (β t)) := by
    refine hβ t ▸ Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨r, hr⟩ := hb (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop (r - ς * t)] with c hc
    refine ((dist_eq_norm _ _).trans_le (hr _ ?_)).trans_lt (half_lt_self hε)
    change r ≤ ς * (t + ς * c)
    linarith [show ς * (t + ς * c) = ς * t + c by linear_combination c * hςς]
  have h1 := (tendsto_fibreMul (w := T) (C := ‖b‖) (.of_forall fun c t => b.norm_coe_le_norm _) h0
    (R f)).const_add f
  have h2 : Tendsto (fun c => w (movePath (-(ς * c)) (R f))) atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun i => by
      obtain ⟨v, hv⟩ := (InnerProductSpace.toDual ℝ (SquarePaths H)).surjective
        (ContinuousLinearMap.proj i ∘L w)
      refine ((tendsto_inner_movePath v (R f)).comp (((Homeomorph.mulLeft₀ (-ς)
        (neg_ne_zero.2 hς0)).isClosedEmbedding.tendsto_cocompact).mono_left
          atTop_le_cocompact)).congr fun c => ?_
      refine Eq.trans ?_ (DFunLike.congr_fun hv _)
      simp
  have h3 := (h1.norm.max h2.norm).const_mul C
  rw [norm_zero, max_eq_left (norm_nonneg _)] at h3
  refine ge_of_tendsto' h3 fun c => ?_
  have h4 := h (movePath (-(ς * c)) f)
  have h5 : clockOperator R b w (movePath (-(ς * c)) f) =
      (greenOperator R b (movePath (-(ς * c)) f), w (R (movePath (-(ς * c)) f))) := rfl
  rwa [h5, Prod.norm_def, hR.greenOperator_movePath, hR.apply_movePath,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h4

/-- Invertible operators need no clock. -/
theorem exists_clock_of_surjective {b : ℝ →ᵇ H →L[ℝ] H} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ f, ‖f‖ ≤ A * ‖greenOperator R b f‖) (hs : Function.Surjective (greenOperator R b)) :
    ∃ k ≤ 1, ∃ w : SquarePaths H →L[ℝ] Fin k → ℝ, ‖w‖ ≤ A ∧ let T := clockOperator R b w
      T.IsInvertible ∧ ∀ x, ‖x‖ ≤ A * ‖T x‖ := by
  refine ⟨0, zero_le_one, 0, norm_zero.trans_le hA, ⟨.ofBijective _
    (LinearMap.ker_eq_bot'.2 fun x hx => ?_) (LinearMap.range_eq_top.2 fun y => ?_),
    ContinuousLinearEquiv.coe_ofBijective ..⟩, fun x => (h x).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le (clockOperator R b 0 x)) hA)⟩
  · have h1 : greenOperator R b x = 0 := congrArg Prod.fst hx
    have h2 := h x
    rw [h1, norm_zero, mul_zero] at h2
    exact norm_le_zero_iff.1 h2
  · obtain ⟨x, hx⟩ := hs y.1
    exact ⟨x, Prod.ext hx (Subsingleton.elim _ _)⟩

end FurtherProofs.InstantonKnot

namespace SeibergWitten.VortexSurface

section Terms

variable {Y : Type*} {g : ℕ} {X X' : WideCurve Y g} {Z : StripSize g}

/-- The walls do not see functions on the pages. -/
private theorem sliceTerm_wall_apply {m c : Fin g → ℝ × ℝ →ᵇ ℝ}
    (h : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, m j (s, t) = 0 ∧ c j (s, t) = 0) {α β : ℝ} (t : ℝ)
    (f : IntervalFunctions g 0 1) :
    sliceTerm α β (wallField m c) t (changeInterval 0 1 α β f) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul (p := 2) (timeSlice (wallField m c) t) (changeInterval 0 1 α β f),
    coeFn_changeInterval (α := α) (β := β) f, Lp.coeFn_zero (EuclideanSpace ℂ (Fin g)) 2
      (volume.restrict (Icc α β))] with s h1 h2 h3
  rw [sliceTerm_apply, h1, h2, h3, timeSlice_apply, wallField_apply]
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · simp only [fun j => (h j s hs t).1, fun j => (h j s hs t).2]
    ext j
    simp [wallMap_apply]
  · rw [indicator_of_notMem hs, map_zero]
    rfl

/-- **The potential on the pages** is determined by the operator on the strip. -/
theorem WideCurve.eq_of_stripTerm_eq
    (hX : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, X.m j (s, t) = 0 ∧ X.c j (s, t) = 0)
    (hX' : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, X'.m j (s, t) = 0 ∧ X'.c j (s, t) = 0)
    (hI : Icc 0 1 ⊆ Icc Z.α Z.β) {t t' : ℝ} (h : X.stripTerm Z t = X'.stripTerm Z t') {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : X.S (s, t / Z.c) = X'.S (s, t' / Z.c) := by
  have h1 : fibreMul (volume.restrict (Icc (0 : ℝ) 1)) 2
      (timeSlice X.S (t / Z.c) - timeSlice X'.S (t' / Z.c)) = 0 := by
    refine ContinuousLinearMap.ext fun f => ?_
    have h2 := DFunLike.congr_fun h (changeInterval 0 1 Z.α Z.β f)
    have h3 : sliceTerm Z.α Z.β (wallField X.m X.c) (t / Z.c) (changeInterval 0 1 Z.α Z.β f) +
        pageStripTerm Z.α Z.β X.S (t / Z.c) (changeInterval 0 1 Z.α Z.β f) =
        sliceTerm Z.α Z.β (wallField X'.m X'.c) (t' / Z.c) (changeInterval 0 1 Z.α Z.β f) +
          pageStripTerm Z.α Z.β X'.S (t' / Z.c) (changeInterval 0 1 Z.α Z.β f) := h2
    rw [sliceTerm_wall_apply hX, sliceTerm_wall_apply hX', zero_add, zero_add,
      pageStripTerm_apply, pageStripTerm_apply] at h3
    have h4 := congrArg (changeInterval Z.α Z.β 0 1) h3
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub,
      changeInterval_changeInterval hI] at h4
    rw [map_sub, sub_apply, zero_apply, sub_eq_zero]
    exact sub_left_injective h4
  have h2 := norm_le_norm_fibreMul_restrict zero_lt_one
    (timeSlice X.S (t / Z.c) - timeSlice X'.S (t' / Z.c)) hs
  rw [h1, norm_zero] at h2
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)

end Terms

/-- Near potentials on the pages. -/
private theorem norm_pageStripTerm_sub_le {g : ℕ} {ε t t' : ℝ}
    {S S' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)} (hε : 0 ≤ ε)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ‖S (s, t) - S' (s, t')‖ ≤ ε) :
    ‖pageStripTerm 0 1 S t - pageStripTerm 0 1 S' t'‖ ≤ ε := by
  have h1 : ‖(sliceTerm 0 1 S t : IntervalFunctions g 0 1 →L[ℝ] _) - sliceTerm 0 1 S' t'‖ ≤ ε := by
    rw [sliceTerm_apply, sliceTerm_apply, ← map_sub]
    exact norm_fibreMul_restrict_le hε h
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun x => ?_
  have h2 : (pageStripTerm 0 1 S t - pageStripTerm 0 1 S' t') x = changeInterval 0 1 0 1
      ((sliceTerm 0 1 S t - sliceTerm 0 1 S' t') (changeInterval 0 1 0 1 x)) := by
    rw [pageStripTerm_apply, pageStripTerm_apply, sub_sub_sub_cancel_right]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
  have h3 (y : IntervalFunctions g 0 1) : ‖(changeInterval 0 1 0 1 y : IntervalFunctions g 0 1)‖ ≤
      ‖y‖ := by
    simpa using (changeInterval (d := g) 0 1 0 1).le_of_opNorm_le norm_changeInterval_le y
  rw [h2]
  exact (h3 _).trans (ContinuousLinearMap.le_of_opNorm_le_of_le _ h1 (h3 x))

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g m n : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {Z : StripSize g} {f : ℂ → ℝ} {θ : ℝ → Y → ℝ}
  {G : Fin m → ℝ → ℝ → Y → SpinorPair} {W : ℝ → Fin n → ℝ → Y → SpinorPair}
  {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {ς : ℝ} {X X₀ R : WideCurve Y g}

/-- **The curves with the end of a line** have the bounds of the line. -/
theorem WideCurve.HasLine.exists_clock_end (h : X.HasLine he u Z f θ G W A φ z)
    (hς : ς = -1 ∨ ς = 1) (hX : X.IsEnd he u Z ς X₀) (hR : X₀.HasSameEnd he u Z R)
    (hI : Icc 0 1 ⊆ Icc Z.α Z.β) (hRt : ∀ t, R.stripTerm Z t = R.stripTerm Z 0)
    (hRS : ∀ s ∉ Icc (0 : ℝ) 1, ∀ t, ‖R.S (s, t)‖ ≤ Z.A)
    (hs : Function.Surjective (greenOperator (timeGreen (intervalInverse 0 1))
      (pageStripTerm 0 1 R.S))) :
    ‖R.S‖ ≤ Z.A ∧ ∃ k ≤ 1, ∃ w : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin k → ℝ, ‖w‖ ≤ Z.A ∧
      let T := clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 R.S) w
      T.IsInvertible ∧ ∀ x, ‖x‖ ≤ Z.A * ‖T x‖ := by
  obtain ⟨A₁, hR₁⟩ := hR.isWide'
  have hwall {X : WideCurve Y g} {A : ℝ}
      (h : X.IsWide he u Z.K Z.κ A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (j : Fin g) (s : ℝ)
      (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) : X.m j (s, t) = 0 ∧ X.c j (s, t) = 0 := by
    obtain ⟨_, _, _, h1⟩ := h.exists_isSlowWall
    exact ((h1 j).1.isThinWall t).page hs
  have hA : 0 ≤ Z.A := (norm_nonneg _).trans h.isWide.norm_le
  -- the potential
  have h1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t t' : ℝ) : R.S (s, t) = X₀.S (s, t') := by
    have h2 : R.stripTerm Z (t * Z.c) = X₀.stripTerm Z (t' * Z.c) := by
      rw [hRt, hX.stripTerm_eq, hR.stripTerm_eq]
    have h3 := eq_of_stripTerm_eq (hwall hR₁) (hwall hX.isWide) hI h2 hs
    rwa [mul_div_cancel_right₀ _ Z.c_pos.ne', mul_div_cancel_right₀ _ Z.c_pos.ne'] at h3
  refine ⟨(BoundedContinuousFunction.norm_le hA).2 fun ⟨s, t⟩ => ?_,
    exists_clock_of_surjective hA (fun f => ?_) hs⟩
  · by_cases hs : s ∈ Icc (0 : ℝ) 1
    · rw [h1 s hs t 0]
      exact (X₀.S.norm_coe_le_norm _).trans hX.isWide.norm_le
    · exact hRS s hs t
  -- the operator on the pages
  obtain ⟨k, -, w, -, -, h3⟩ := h.exists_clock
  refine isGreen_interval.norm_le_of_clockOperator hς (fun t => pageStripTerm_congr fun s hs =>
    (h1 s hs t 0).trans (h1 s hs 0 0).symm) (fun ε hε => ?_) h3 f
  obtain ⟨T, hT⟩ := hX.exists_norm_coefficient_le hε
  refine ⟨T, fun t ht => norm_pageStripTerm_sub_le hε.le fun s hs => ?_⟩
  rw [h1 s hs 0 t]
  exact (hT ⟨s, t⟩ ht).1 hs

end SeibergWitten.VortexSurface
