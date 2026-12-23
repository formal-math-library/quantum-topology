import Canon.Lemmas.Supplements.SkeinClasses.SlowStep
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Canon.Lemmas.MixedLemmas.Skein.DrawnBands
import Canon.Lemmas.MixedLemmas.Skein.ProjectedBands

/-!
# Flat bands under motions that keep the heights

A rectangle over a surface whose projection is an embedding is untwisted. It remains untwisted when
a diffeomorphism that keeps the heights is applied to it, if its ends are horizontal: the heights
are deformed to a function of the distance from the first end that changes so slowly that the
projection remains immersed.

## Main result

* `Supplements.isUntwistedBand_of_apply_snd`: such a rectangle is untwisted.
-/

open Set Filter Function Manifold Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace Supplements

/-- The product of a line and the rectangle. -/
private abbrev bandSlab : Set (ℝ × ℝ × ℝ) := univ ×ˢ bandRect

private theorem uniqueDiffOn_bandSlab : UniqueDiffOn ℝ bandSlab :=
  uniqueDiffOn_univ.prod (uniqueMDiffOn_iff_uniqueDiffOn.1 TangleStack.uniqueMDiffOn_bandRect)

/-- The determinant of two vectors of the plane. -/
private def planeDet (x y : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 * y 1 - x 1 * y 0

variable {X : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ s₀ : ℝ}

/-- A motion that keeps an end of the rectangle in the boundary line moves it along this line. -/
private theorem eventually_fderivWithin_apply_zero_eq_zero (hs : s₀ ∈ Icc (-1 : ℝ) 1)
    (hX : ContDiffWithinAt ℝ 1 X bandSlab (t₀, 0, s₀))
    (hb : ∀ᶠ q in 𝓝[bandSlab] (t₀, 0, s₀), q.2.1 = 0 → X q 0 = 0) :
    ∀ᶠ q in 𝓝[bandSlab] (t₀, 0, s₀), q.2.1 = 0 →
      ∀ w : ℝ × ℝ, fderivWithin ℝ X bandSlab q (w.1, 0, w.2) 0 = 0 := by
  have h0 : ((t₀, 0, s₀) : ℝ × ℝ × ℝ) ∈ bandSlab := ⟨trivial, ⟨le_rfl, zero_le_one⟩, hs⟩
  have h1 := hX.eventually (by simp)
  rw [insert_eq_of_mem h0] at h1
  filter_upwards [h1, eventually_eventually_nhdsWithin.2 hb, self_mem_nhdsWithin]
    with q hq1 hq2 hq3 hq w
  obtain ⟨t, r, s⟩ := q
  obtain rfl : r = 0 := hq
  let j : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hj : MapsTo j (univ ×ˢ Icc (-1 : ℝ) 1) bandSlab := fun p hp =>
    ⟨trivial, ⟨le_rfl, zero_le_one⟩, hp.2⟩
  have hT : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))
  have h2 : HasFDerivWithinAt (fun p => X (j p) 0) _ (univ ×ˢ Icc (-1 : ℝ) 1) (t, s) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt (t, s)
      (((hq1.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp (t, s)
        j.hasFDerivWithinAt hj)))
  have h3 : HasFDerivWithinAt (fun p => X (j p) 0) (0 : ℝ × ℝ →L[ℝ] ℝ)
      (univ ×ˢ Icc (-1 : ℝ) 1) (t, s) := by
    refine (hasFDerivWithinAt_const (0 : ℝ) _ _).congr_of_eventuallyEq ?_
      (hq2.self_of_nhdsWithin hq3 rfl)
    filter_upwards [(j.continuous.continuousWithinAt.tendsto_nhdsWithin hj).eventually hq2]
      with p hp
    exact hp rfl
  exact DFunLike.congr_fun ((hT (t, s) ⟨trivial, hq3.2.2⟩).eq h2 h3) w

/-- **Slow changes of the time.** A motion of the rectangle that keeps its end in the boundary line
remains immersed near this end, when its time varies slowly along the rectangle. -/
private theorem eventually_eq_zero_of_fderivWithin_eq_zero (hs : s₀ ∈ Icc (-1 : ℝ) 1)
    (hX : ContDiffWithinAt ℝ ∞ X bandSlab (t₀, 0, s₀))
    (hb : ∀ᶠ q in 𝓝[bandSlab] (t₀, 0, s₀), q.2.1 = 0 → X q 0 = 0)
    (hi : ∀ v : ℝ × ℝ, fderivWithin ℝ X bandSlab (t₀, 0, s₀) (0, v) = 0 → v = 0) :
    ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (0, t₀, 0, s₀), z.2 ∈ bandSlab → ∀ c : ℝ, |c| * z.2.2.1 ≤ z.1 →
      ∀ v : ℝ × ℝ, fderivWithin ℝ X bandSlab z.2 (c * v.1, v) = 0 → v = 0 := by
  have h0 : ((t₀, 0, s₀) : ℝ × ℝ × ℝ) ∈ bandSlab := ⟨trivial, ⟨le_rfl, zero_le_one⟩, hs⟩
  set A := fderivWithin ℝ X bandSlab
  have hA : ContDiffWithinAt ℝ 1 A bandSlab (t₀, 0, s₀) :=
    hX.fderivWithin_right uniqueDiffOn_bandSlab (by norm_cast) h0
  have hc (i : Fin 2) (w : ℝ × ℝ × ℝ) :
      ContDiffWithinAt ℝ 1 (fun q => A q w i) bandSlab (t₀, 0, s₀) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp_contDiffWithinAt _
      (hA.clm_apply contDiffWithinAt_const)
  have hdet (w w' : ℝ × ℝ × ℝ) :
      ContDiffWithinAt ℝ 1 (fun q => planeDet (A q w) (A q w')) bandSlab (t₀, 0, s₀) :=
    ((hc 0 w).mul (hc 1 w')).sub ((hc 1 w).mul (hc 0 w'))
  set E := fun q => planeDet (A q (1, 0, 0)) (A q (0, 0, 1))
  set D := fun q => planeDet (A q (0, 1, 0)) (A q (0, 0, 1))
  have hlin (q a b c) (i : Fin 2) : A q (a, b, c) i =
      a * A q (1, 0, 0) i + b * A q (0, 1, 0) i + c * A q (0, 0, 1) i := by
    have h1 : ((a, b, c) : ℝ × ℝ × ℝ) = a • (1, 0, 0) + b • (0, 1, 0) + c • (0, 0, 1) := by
      simp
    rw [h1, map_add, map_add, map_smul, map_smul, map_smul]
    rfl
  have hD : D (t₀, 0, s₀) ≠ 0 := fun h => by
    have h1 (b c : ℝ) (h0 : b * A (t₀, 0, s₀) (0, 1, 0) 0 + c * A (t₀, 0, s₀) (0, 0, 1) 0 = 0)
        (h1 : b * A (t₀, 0, s₀) (0, 1, 0) 1 + c * A (t₀, 0, s₀) (0, 0, 1) 1 = 0) :
        b = 0 ∧ c = 0 := by
      refine Prod.mk.inj (hi (b, c) ?_)
      ext i
      fin_cases i
      · exact (hlin _ 0 b c 0).trans (by simpa using h0)
      · exact (hlin _ 0 b c 1).trans (by simpa using h1)
    simp only [D, planeDet] at h
    obtain ⟨-, h2⟩ := h1 (A (t₀, 0, s₀) (0, 0, 1) 0) (-A (t₀, 0, s₀) (0, 1, 0) 0) (by ring)
      (by linear_combination -h)
    obtain ⟨-, h3⟩ := h1 (A (t₀, 0, s₀) (0, 0, 1) 1) (-A (t₀, 0, s₀) (0, 1, 0) 1)
      (by linear_combination h) (by ring)
    exact one_ne_zero (h1 1 0 (by linear_combination -h2) (by linear_combination -h3)).1
  have hconv : Convex ℝ bandSlab := convex_univ.prod ((convex_Icc _ _).prod (convex_Icc _ _))
  obtain ⟨K, T, hT, hK⟩ := (hdet (1, 0, 0) (0, 0, 1)).exists_lipschitzOnWith hconv
  have hp : Tendsto (fun q : ℝ × ℝ × ℝ => (q.1, (0 : ℝ), q.2.2)) (𝓝[bandSlab] (t₀, 0, s₀))
      (𝓝[bandSlab] (t₀, 0, s₀)) := by
    refine ContinuousWithinAt.tendsto_nhdsWithin (f := fun q : ℝ × ℝ × ℝ => (q.1, (0 : ℝ), q.2.2))
      (by fun_prop) fun q hq => ⟨trivial, ⟨le_rfl, zero_le_one⟩, hq.2.2⟩
  have hev : ∀ᶠ q in 𝓝[bandSlab] (t₀, 0, s₀), |D (t₀, 0, s₀)| / 2 < |D q| ∧
      |E q| ≤ K * q.2.1 := by
    have h1 := eventually_fderivWithin_apply_zero_eq_zero hs
      (hX.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hb
    filter_upwards [hT, hp.eventually hT, hp.eventually h1, self_mem_nhdsWithin,
      (hdet (0, 1, 0) (0, 0, 1)).continuousWithinAt.abs.eventually
        (lt_mem_nhds (half_lt_self (abs_pos.2 hD)))] with q h2 h3 h4 h5 h6
    refine ⟨h6, ?_⟩
    have h7 : E (q.1, 0, q.2.2) = 0 := by
      have h8 := h4 rfl (1, 0)
      have h9 := h4 rfl (0, 1)
      simp only [E, planeDet, A, h8, h9, zero_mul, mul_zero, sub_zero]
    have h8 : dist (E q) (E (q.1, 0, q.2.2)) ≤ _ := hK.dist_le_mul q h2 _ h3
    rw [h7, Real.dist_eq, sub_zero] at h8
    refine h8.trans_eq ?_
    congr 1
    simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    rw [max_eq_left (abs_nonneg q.2.1), max_eq_right (abs_nonneg _), abs_of_nonneg h5.2.1.1]
  have hev' : ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (0, t₀, 0, s₀), K * z.1 < |D (t₀, 0, s₀)| / 2 := by
    refine (Continuous.tendsto (by fun_prop) _).eventually (gt_mem_nhds ?_)
    rw [mul_zero]
    exact half_pos (abs_pos.2 hD)
  filter_upwards [hev', (continuous_snd.tendsto ((0 : ℝ), t₀, (0 : ℝ), s₀)).eventually
    (eventually_nhdsWithin_iff.1 hev)] with z h1 h2 hz c hc v hv
  obtain ⟨h3, h4⟩ := h2 hz
  obtain ⟨v, w⟩ := v
  have h5 (i : Fin 2) : c * v * A z.2 (1, 0, 0) i + v * A z.2 (0, 1, 0) i +
      w * A z.2 (0, 0, 1) i = 0 := by
    rw [← hlin]
    exact congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x i) hv
  have h6 : |c * E z.2| < |D z.2| := by
    rw [abs_mul]
    calc
      _ ≤ |c| * (K * z.2.2.1) := mul_le_mul_of_nonneg_left h4 (abs_nonneg c)
      _ = K * (|c| * z.2.2.1) := mul_left_comm _ _ _
      _ ≤ K * z.1 := mul_le_mul_of_nonneg_left hc K.2
      _ < _ := h1.trans h3
  have h7 : v * (c * E z.2 + D z.2) = 0 := by
    simp only [E, D, planeDet]
    linear_combination A z.2 (0, 0, 1) 1 * h5 0 - A z.2 (0, 0, 1) 0 * h5 1
  have h8 : v = 0 := (mul_eq_zero.1 h7).resolve_right fun h9 => by
    rw [eq_neg_of_add_eq_zero_left h9, abs_neg] at h6
    exact h6.false
  subst h8
  refine Prod.ext rfl (by_contra fun hw : w ≠ 0 => ?_)
  have h9 (i : Fin 2) : A z.2 (0, 0, 1) i = 0 := by simpa [hw] using h5 i
  simp only [D, planeDet, h9, mul_zero, sub_zero, abs_zero] at h3
  exact h3.not_ge (by positivity)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A motion of the rectangle in a surface that keeps its first end in the boundary remains immersed
near this end, when its time varies slowly along the rectangle. -/
private theorem exists_pos_forall_eq_zero_of_mfderivWithin_eq_zero {W : ℝ × ℝ × ℝ → F}
    (hW : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ W bandSlab)
    (hb : ∀ q ∈ bandSlab, q.2.1 = 0 → (𝓡∂ 2).IsBoundaryPoint (W q))
    (hi : ∀ q ∈ bandSlab, ∀ v : ℝ × ℝ,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) W bandSlab q (0, v) = 0 → v = 0) {T : Set ℝ}
    (hT : IsCompact T) :
    ∃ δ > 0, ∀ t ∈ T, ∀ p ∈ bandRect, p.1 ≤ δ → ∀ c : ℝ, |c| * p.1 ≤ δ → ∀ v : ℝ × ℝ,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) W bandSlab (t, p) (c * v.1, v) = 0 → v = 0 := by
  have key : ∀ᶠ x : ℝ × ℝ in 𝓝 (0, 0), ∀ y ∈ T ×ˢ Icc (-1 : ℝ) 1, (x.2, y.2) ∈ bandRect →
      ∀ c : ℝ, |c| * x.2 ≤ x.1 → ∀ v : ℝ × ℝ,
        mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) W bandSlab (y.1, x.2, y.2) (c * v.1, v) = 0 →
          v = 0 := by
    refine (hT.prod isCompact_Icc).eventually_forall_of_forall_eventually fun y hy => ?_
    obtain ⟨t₀, s₀⟩ := y
    have h0 : ((t₀, 0, s₀) : ℝ × ℝ × ℝ) ∈ bandSlab := ⟨trivial, ⟨le_rfl, zero_le_one⟩, hy.2⟩
    set e := extChartAt (𝓡∂ 2) (W (t₀, 0, s₀))
    have hsrc : ∀ᶠ q in 𝓝[bandSlab] (t₀, 0, s₀), W q ∈ e.source :=
      (hW _ h0).continuousWithinAt.eventually (extChartAt_source_mem_nhds _)
    -- the differential in the chart
    have hd : ∀ q ∈ bandSlab, W q ∈ e.source → ∀ v, fderivWithin ℝ (e ∘ W) bandSlab q v =
        mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (W q)
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) W bandSlab q v) := fun q hq hqe v => by
      rw [← mfderivWithin_eq_fderivWithin, mfderiv_comp_mfderivWithin q
        (mdifferentiableAt_extChartAt (by simpa [e] using hqe)) ((hW q hq).mdifferentiableWithinAt
          (by simp)) (uniqueDiffOn_bandSlab q hq).uniqueMDiffWithinAt]
      rfl
    have hX : ContDiffWithinAt ℝ ∞ (e ∘ W) bandSlab (t₀, 0, s₀) :=
      (contMDiffAt_extChartAt.comp_contMDiffWithinAt _ (hW _ h0)).contDiffWithinAt
    have hloc := eventually_eq_zero_of_fderivWithin_eq_zero hy.2 hX ?_ fun v hv => ?_
    · have hc : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1.1, z.2.1, z.1.2, z.2.2))
          (𝓝 ((0, 0), t₀, s₀)) (𝓝 (0, t₀, 0, s₀)) := Continuous.tendsto (by fun_prop) _
      filter_upwards [hc.eventually hloc, (continuous_snd.tendsto _).comp hc |>.eventually
        (eventually_nhdsWithin_iff.1 hsrc)] with z h1 h2 hz c hcz v hv
      exact h1 ⟨trivial, hz⟩ c hcz v ((hd (z.2.1, z.1.2, z.2.2) ⟨trivial, hz⟩
        (h2 ⟨trivial, hz⟩) _).trans ((congrArg _ hv).trans (map_zero _)))
    · filter_upwards [hsrc, self_mem_nhdsWithin] with q h1 h2 h3
      exact (HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (by simpa [e] using h1)).1
        (hb q h2 h3)
    · rw [hd _ h0 (mem_extChartAt_source _)] at hv
      exact hi _ h0 v ((isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)).injective
        (hv.trans (map_zero _).symm))
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨ε / 2, half_pos hε, fun t ht p hp h1 c hc v hv => ?_⟩
  refine h (y := (ε / 2, p.1)) ?_ (t, p.2) ⟨ht, hp.2⟩ hp c hc v hv
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos (half_pos hε),
    abs_of_nonneg hp.1.1]
  exact max_lt (half_lt_self hε) (h1.trans_lt (half_lt_self hε))

/-- **A flat rectangle moved at each height by a diffeomorphism is untwisted** if its ends are
horizontal. -/
theorem isUntwistedBand_of_apply_snd
    {Ψ : (F × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (F × ℝ)}
    (hΨ : ∀ x, (Ψ x).2 = x.2) {a : ℝ × ℝ → F} {h : ℝ × ℝ → ℝ}
    (ha : IsBandSystem (𝓡∂ 2) (Fin.elim0 : Fin 0 → ℝ × ℝ → F) fun _ : Fin 1 => a)
    (hh : ContDiffOn ℝ ∞ h bandRect)
    (he : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → h p = h (p.1, 0)) :
    IsUntwistedBand (𝓡∂ 2) fun p => Ψ (a p, h p) := by
  have hsnd : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ (fun q => a q.2) bandSlab :=
    (ha.2.1 0).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
  let W : ℝ × ℝ × ℝ → F := fun q => (Ψ (a q.2, q.1)).1
  have hW : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ W bandSlab :=
    contMDiff_fst.comp_contMDiffOn (Ψ.contMDiff.comp_contMDiffOn
      (hsnd.prodMk contDiff_fst.contMDiff.contMDiffOn))
  -- the rectangles over the given one
  have hband {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g bandRect) :
      IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ)
        fun _ : Fin 1 => fun p => Ψ (a p, g p) := by
    have h1 : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ)
        fun _ : Fin 1 => fun p => (a p, g p) :=
      MixedLemmas.Skein.isBandSystem_of_fst (by convert ha using 2) (fun i => i.elim0)
        (fun i => i.elim0) fun _ => hg.contMDiffOn
    convert h1.comp_diffeomorph Ψ using 2
  have hdW : ∀ q ∈ bandSlab, MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) W bandSlab q :=
    fun q hq => (hW q hq).mdifferentiableWithinAt (by simp)
  have hb : ∀ q ∈ bandSlab, q.2.1 = 0 → (𝓡∂ 2).IsBoundaryPoint (W q) := fun q hq h0 => by
    have h1 := ((hband (contDiffOn_const (c := q.1))).2.2.2.2.1 0 q.2 hq.2).2 (.inl h0)
    exact TangleStack.mem_boundary_prod_real_iff.1 h1
  -- the differential of a rectangle over the given one
  have hd {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {g' : ℝ × ℝ →L[ℝ] ℝ} (hp : p ∈ bandRect)
      (hg : HasFDerivWithinAt g g' bandRect p) (v : ℝ × ℝ) :
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun p => (Ψ (a p, g p)).1) bandRect p v =
        mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) W bandSlab (g p, p) (g' v, v) := by
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun p => (g p, p)) bandRect p
        (g'.prod (.id ℝ (ℝ × ℝ))) :=
      (hg.prodMk (hasFDerivWithinAt_id p bandRect)).hasMFDerivWithinAt
    exact DFunLike.congr_fun ((HasMFDerivWithinAt.comp (f := fun p => (g p, p)) p
      (hdW (g p, p) ⟨trivial, hp⟩).hasMFDerivWithinAt h1 fun q hq => ⟨trivial, hq⟩).mfderivWithin
        (TangleStack.uniqueMDiffOn_bandRect p hp)) v
  have hi : ∀ q ∈ bandSlab, ∀ v : ℝ × ℝ,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) W bandSlab q (0, v) = 0 → v = 0 := fun q hq v hv => by
    have h1 := hband (contDiffOn_const (c := q.1))
    have h2 := MixedLemmas.Skein.injective_mfderivWithin_fst_of_graph hq.2
      (TangleStack.uniqueMDiffOn_bandRect q.2 hq.2)
      (((h1.2.1 0) q.2 hq.2).mdifferentiableWithinAt (by simp))
      (η := fun _ => q.1) mdifferentiableAt_const (fun p _ => hΨ _) (h1.2.2.1 0 q.2 hq.2)
    refine h2 (((hd hq.2 (hasFDerivWithinAt_const q.1 q.2 _) v).trans hv).trans (map_zero _).symm)
  obtain ⟨δ, hδ, hW'⟩ := exists_pos_forall_eq_zero_of_mfderivWithin_eq_zero hW hb hi
    (isCompact_uIcc (a := h (0, 0)) (b := h (1, 0)))
  obtain ⟨σ, hσ, hσ0, hσ1, hσm, hσd⟩ := exists_slow_step (h (0, 0)) (h (1, 0))
    (lt_min hδ one_pos)
  refine ⟨fun u _ p => Ψ (a p, (1 - u) * h p + u * σ p.1), ⟨fun i => i.elim0, fun _ => ?_⟩,
    fun u _ => hband ?_, fun u _ p hp hpe => ?_, fun p _ => by simp, fun p hp => ?_⟩
  · refine Ψ.contMDiff.comp_contMDiffOn (hsnd.prodMk (ContDiffOn.contMDiffOn ?_))
    exact ((contDiff_const.sub contDiff_fst).contDiffOn.mul
      (hh.comp contDiff_snd.contDiffOn fun q hq => hq.2)).add
        (contDiff_fst.mul (hσ.comp (contDiff_fst.comp contDiff_snd))).contDiffOn
  · exact (contDiffOn_const.mul hh).add (contDiff_const.mul (hσ.comp contDiff_fst)).contDiffOn
  · have h1 : σ p.1 = h p := by
      rw [he p hp hpe]
      rcases hpe with h0 | h0 <;> rw [h0]
      exacts [hσ0, hσ1 1 (min_le_right _ _)]
    beta_reduce
    rw [h1, ← add_mul, sub_add_cancel, one_mul]
  · have h1 : HasFDerivWithinAt (fun q : ℝ × ℝ => σ q.1)
        (deriv σ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) bandRect p :=
      ((hσ.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p
        hasFDerivAt_fst).hasFDerivWithinAt
    have h2 (v : ℝ × ℝ) (hv : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (Ψ (a q, σ q.1)).1)
        bandRect p v = 0) : v = 0 := by
      have h3 := (hd hp h1 v).symm.trans hv
      rcases le_or_gt p.1 (min δ 1) with h4 | h4
      · refine hW' (σ p.1) (hσm _) p hp (h4.trans (min_le_left _ _)) (deriv σ p.1) ?_ v h3
        have h5 := hσd p.1
        rw [abs_of_nonneg hp.1.1] at h5
        exact h5.trans (min_le_left _ _)
      · have h5 : deriv σ p.1 = 0 := by
          refine (EventuallyEq.deriv_eq (f := fun _ => h (1, 0)) ?_).trans (deriv_const _ _)
          filter_upwards [lt_mem_nhds h4] with x hx
          exact hσ1 x (le_of_lt hx)
        refine hi (σ p.1, p) ⟨trivial, hp⟩ v ?_
        rw [h5, zero_smul] at h3
        exact h3
    have h3 : (fun q => (Ψ (a q, (1 - 1) * h q + 1 * σ q.1)).1) = fun q => (Ψ (a q, σ q.1)).1 := by
      simp
    beta_reduce
    rw [h3]
    exact (injective_iff_map_eq_zero _).2 h2

end Supplements
