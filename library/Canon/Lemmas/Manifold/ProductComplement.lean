/-
The complement of the zero set of a function without other critical points is a product.
-/
import Canon.Lemmas.Checks.Sutured.Handles.StopTime
import Canon.Lemmas.Manifold.CurveExit
import Canon.Lemmas.Manifold.DescendingField
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Product complements

Let `r ≥ 0` be a smooth function on a compact manifold with boundary which at each point outside its
zero set decreases along some tangent vector, an inward one at boundary points.  Then the complement
of the zero set is the product of its boundary with `[0, 1)`.  The product lines are the integral
curves of a field along which `r` decreases: they start at the boundary, and they never reach the
zero set, where the field vanishes.

## Main results

* `Manifold.IsDescentField.exists_homeomorph_compl_zero`: the product.
* `Manifold.exists_homeomorph_compl_of_function`: the same for a function with values in `[0, 1]`
  without critical points outside its zero set, whose restriction to the boundary has no critical
  values but `0` and `1`.
-/

open Set Filter Checks.Handles
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {u : ∀ x : M, TangentSpace I x} {r : M → ℝ} {c : ℝ → M} {S : Set ℝ} {s : ℝ}

/-- The derivative of a function along an integral curve. -/
theorem hasDerivWithinAt_comp_curve (hr : MDifferentiable I 𝓘(ℝ, ℝ) r)
    (hc : IsMIntegralCurveOn c u S) (hs : s ∈ S) :
    HasDerivWithinAt (fun t => r (c t)) (mvfderiv I r (c s) (u (c s))) S s := by
  have h := (hr (c s)).hasMFDerivAt.comp_hasMFDerivWithinAt s (hc s hs)
  rw [hasMFDerivWithinAt_iff_hasFDerivWithinAt] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
  show mfderiv I 𝓘(ℝ, ℝ) r (c s) ((1 : ℝ) • u (c s)) =
    (1 : ℝ) • mfderiv I 𝓘(ℝ, ℝ) r (c s) (u (c s))
  rw [map_smul]

end Curve

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] {r : M → ℝ}
  {u : ∀ x : M, TangentSpace (𝓡∂ n) x} {x y : M} {t : ℝ}

/-- The smooth function `r ≥ 0` decreases along the smooth field `u` outside its zero set, where the
field points inward at the boundary, and the field vanishes on the zero set. -/
structure IsDescentField (r : M → ℝ) (u : ∀ x : M, TangentSpace (𝓡∂ n) x) : Prop where
  nonneg : ∀ x, 0 ≤ r x
  contMDiff : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ r
  field : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ n) M)
  zero : ∀ x, r x = 0 → u x = 0
  neg : ∀ x, r x ≠ 0 → mvfderiv (𝓡∂ n) r x (u x) < 0
  inward : ∀ x ∈ (𝓡∂ n).boundary M, r x ≠ 0 → 0 < @id (EuclideanSpace ℝ (Fin n)) (u x) 0

namespace IsDescentField

variable (h : IsDescentField r u)

include h

/-- The function does not increase along a curve. -/
theorem le (ht : 0 ≤ t) (hxy : CurveReaches u x t y) : r y ≤ r x := by
  obtain ⟨c, hc, rfl, rfl⟩ := hxy
  rw [uIcc_of_le ht] at hc
  have hr := h.contMDiff.mdifferentiable (by simp)
  have hd (s) (hs : s ∈ Icc 0 t) := hasDerivWithinAt_comp_curve hr hc hs
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).mono interior_subset) (fun s _ => ?_)
    (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  by_cases h0 : r (c s) = 0
  · rw [h.zero _ h0, map_zero]
  · exact (h.neg _ h0).le

/-- A curve reaches no boundary point outside the zero set after a positive time. -/
theorem not_reaches (ht : 0 < t) (hy : y ∈ (𝓡∂ n).boundary M) (hy0 : r y ≠ 0) :
    ¬ CurveReaches u x t y := by
  rintro ⟨c, hc, rfl, rfl⟩
  have : IsManifold (𝓡∂ n) 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [uIcc_of_le ht.le] at hc
  have hd : HasDerivWithinAt (extChartAt (𝓡∂ n) (c t) ∘ c)
      (@id (EuclideanSpace ℝ (Fin n)) (u (c t))) (Icc 0 t) t :=
    (hc.hasDerivWithinAt (t₀ := t) (right_mem_Icc.2 ht.le) (mem_extChartAt_source _)).congr_deriv
      (tangentCoordChange_self (mem_extChartAt_source _))
  have hg := (EuclideanSpace.proj (0 : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
  have hmin : IsLocalMinOn (fun s => extChartAt (𝓡∂ n) (c t) (c s) 0) (Icc 0 t) t :=
    Eventually.of_forall fun s =>
      (BoundaryChartChange.extChartAt_apply_zero_of_mem_boundary (mem_chart_source _ _) hy).trans_le
        (chartAt (EuclideanHalfSpace n) (c t) (c s)).2
  have h1 := hmin.hasFDerivWithinAt_nonneg hg.hasFDerivWithinAt (y := -t)
    (mem_posTangentConeAt_of_segment_subset (by
      rw [add_neg_cancel, segment_symm, segment_eq_Icc ht.le]))
  have h2 := h.inward _ hy hy0
  have h3 : 0 ≤ -t * @id (EuclideanSpace ℝ (Fin n)) (u (c t)) 0 := h1
  nlinarith

variable [CompactSpace M] [T2Space M]

/-- Curves through the zero set are constant. -/
theorem eq_of_zero (hx : r x = 0) (hxy : CurveReaches u x t y) : y = x :=
  hxy.eq h.field
    ⟨fun _ => x, (isMIntegralCurve_const (h.zero x hx)).isMIntegralCurveOn _, rfl, rfl⟩

/-- Curves do not enter the zero set. -/
theorem ne_zero_iff (hxy : CurveReaches u x t y) : r y ≠ 0 ↔ r x ≠ 0 := by
  refine not_congr ⟨fun hy => ?_, fun hx => ?_⟩
  · rwa [h.eq_of_zero hy hxy.symm]
  · rwa [h.eq_of_zero hx hxy]

omit h [CompactSpace M] [T2Space M] in
/-- From an interior point a curve runs for a short time. -/
theorem exists_short (hu : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ fun x =>
    (⟨x, u x⟩ : TangentBundle (𝓡∂ n) M)) (hx : x ∈ (𝓡∂ n).interior M) :
    ∃ ε > 0, ∃ y, CurveReaches u x ε y := by
  have : IsManifold (𝓡∂ n) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨c, rfl, hc⟩ := exists_isMIntegralCurveAt_of_contMDiffAt (t₀ := 0)
    ((hu.of_le (by simp)).contMDiffAt) hx
  obtain ⟨ε, hε, hc⟩ := isMIntegralCurveAt_iff'.1 hc
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  exact ⟨ε / 2, half_pos hε, c (ε / 2), by
    simpa using CurveReaches.of_curve hc (convex_ball _ _).ordConnected (Metric.mem_ball_self hε)
      hmem⟩

/-- The curves go on for ever. -/
theorem exists_reaches (x : M) (ht : 0 ≤ t) : ∃ y, CurveReaches u x t y := by
  have key : ∀ y ∈ (𝓡∂ n).interior M, ∃ z, CurveReaches u y t z := fun y hy => by
    rcases exists_endless_or_exit h.field ((𝓡∂ n).isOpen_interior (n := ∞) (by simp))
      (fun z hz => exists_short h.field hz) hy with ⟨c, hc, rfl, -⟩ | ⟨c, τ, hτ, hc, rfl, -, hcτ⟩
    · exact ⟨c t, by
        simpa using CurveReaches.of_curve hc ordConnected_Ici self_mem_Ici (mem_Ici.2 ht)⟩
    · have h1 : CurveReaches u (c 0) τ (c τ) := by
        simpa using CurveReaches.of_curve hc ordConnected_Icc (left_mem_Icc.2 hτ.le)
          (right_mem_Icc.2 hτ.le)
      rcases eq_or_ne (r (c τ)) 0 with h0 | h0
      · exact absurd (h.eq_of_zero h0 h1.symm ▸ hy) hcτ
      · exact absurd h1 (h.not_reaches hτ
          (((𝓡∂ n).isInteriorPoint_or_isBoundaryPoint _).resolve_left hcτ) h0)
  have hne : (𝓝[(𝓡∂ n).interior M] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 ((𝓡∂ n).dense_interior (M := M) x)
  choose! z hz using key
  obtain ⟨w, hw, -⟩ := exists_curveReaches_of_tendsto h.field (l := 𝓝[(𝓡∂ n).interior M] x)
    (qs := id) (ys := z) (ts := fun _ => t) (eventually_mem_nhdsWithin.mono hz)
    (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
  exact ⟨w, hw⟩

/-- Away from the zero set the function decreases at a positive rate. -/
theorem exists_speed {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y t, 0 ≤ t → ε ≤ r y → CurveReaches u x t y → δ * t ≤ r x - r y := by
  have hr := h.contMDiff.mdifferentiable (by simp)
  have hD : Continuous fun x => mvfderiv (𝓡∂ n) r x (u x) :=
    ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp
      ((h.contMDiff.contMDiff_tangentMap le_rfl).comp h.field)).continuous
  obtain ⟨δ, hδ, hK⟩ : ∃ δ > 0, ∀ x, ε ≤ r x → mvfderiv (𝓡∂ n) r x (u x) ≤ -δ := by
    rcases {x | ε ≤ r x}.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => absurd hx (eq_empty_iff_forall_notMem.1 he x)⟩
    · obtain ⟨x, hx, hmax⟩ := (isClosed_le continuous_const hr.continuous).isCompact.exists_isMaxOn
        hne hD.continuousOn
      exact ⟨_, neg_pos.2 (h.neg x (hε.trans_le hx).ne'), fun y hy => (hmax hy).trans_eq
        (neg_neg _).symm⟩
  refine ⟨δ, hδ, fun x y t ht hy hxy => ?_⟩
  have hle (s) (hs : s ∈ Icc 0 t) (z) (hz : CurveReaches u x s z) : ε ≤ r z :=
    hy.trans (h.le (sub_nonneg.2 hs.2) (curveReaches_between h.field hz hxy))
  obtain ⟨c, hc, rfl, rfl⟩ := hxy
  rw [uIcc_of_le ht] at hc
  have hd (s) (hs : s ∈ Icc 0 t) :=
    (hasDerivWithinAt_comp_curve hr hc hs).add ((hasDerivWithinAt_id s (Icc 0 t)).const_mul δ)
  have := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).mono interior_subset) (fun s hs => ?_)
    (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  · simp only [Pi.add_apply, id_eq, mul_zero, add_zero] at this
    linarith
  · have hs := interior_subset hs
    linarith [hK _ (hle s hs (c s) (by
      simpa using CurveReaches.of_curve hc ordConnected_Icc (left_mem_Icc.2 ht) hs))]

/-- Outside the zero set every curve comes from the boundary. -/
theorem exists_boundary (hx : r x ≠ 0) :
    ∃ t, 0 ≤ t ∧ ∃ y ∈ (𝓡∂ n).boundary M, CurveReaches u y t x := by
  rcases (𝓡∂ n).isInteriorPoint_or_isBoundaryPoint x with hi | hb
  swap
  · obtain ⟨y, hxy⟩ := h.exists_reaches x le_rfl
    obtain ⟨c, -, h0, h1⟩ := id hxy
    exact ⟨0, le_rfl, x, hb, by rwa [h1.symm.trans h0] at hxy⟩
  have hback {y : M} {t : ℝ} (h : CurveReaches (fun z => -u z) x t y) : CurveReaches u y t x := by
    simpa using h.neg.symm
  have hu : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ fun x => (⟨x, -u x⟩ : TangentBundle (𝓡∂ n) M) := by
    simpa using h.field.const_smul_section (a := (-1 : ℝ))
  rcases exists_endless_or_exit hu ((𝓡∂ n).isOpen_interior (n := ∞) (by simp))
    (fun z hz => exists_short hu hz) hi with ⟨c, hc, rfl, -⟩ | ⟨c, τ, hτ, hc, rfl, -, hcτ⟩
  · obtain ⟨δ, hδ, hsp⟩ := h.exists_speed ((h.nonneg _).lt_of_ne' hx)
    obtain ⟨B, hB⟩ := (isCompact_range h.contMDiff.continuous).bddAbove
    obtain ⟨N, hN⟩ := exists_nat_gt ((B - r (c 0)) / δ)
    have h1 := hsp (c N) (c 0) N N.cast_nonneg le_rfl (hback (by
      simpa using CurveReaches.of_curve hc ordConnected_Ici self_mem_Ici (mem_Ici.2 N.cast_nonneg)))
    rw [div_lt_iff₀ hδ] at hN
    linarith [hB (mem_range_self (c N))]
  · exact ⟨τ, hτ.le, c τ, ((𝓡∂ n).isInteriorPoint_or_isBoundaryPoint _).resolve_left hcτ,
      hback (by
        simpa using CurveReaches.of_curve hc ordConnected_Icc (left_mem_Icc.2 hτ.le)
          (right_mem_Icc.2 hτ.le))⟩

/-- It does so from one point at one time. -/
theorem eq_of_reaches {y' : M} {t' : ℝ} (hx : r x ≠ 0) (hy : y ∈ (𝓡∂ n).boundary M)
    (hy' : y' ∈ (𝓡∂ n).boundary M) (hyx : CurveReaches u y t x) (hyx' : CurveReaches u y' t' x) :
    y = y' ∧ t = t' := by
  wlog htt : t ≤ t' generalizing y y' t t'
  · exact (this hy' hy hyx' hyx (not_le.1 htt).le).imp Eq.symm Eq.symm
  have h1 := hyx'.trans h.field hyx.symm
  rcases htt.eq_or_lt with rfl | htt
  · rw [add_neg_cancel] at h1
    obtain ⟨c, -, rfl, rfl⟩ := h1
    exact ⟨rfl, rfl⟩
  · exact absurd h1 (h.not_reaches (by linarith) hy ((h.ne_zero_iff hyx).1 hx))

/-- The starting point and the time of a curve from the boundary depend continuously on its end. -/
theorem continuous_start {T : {x // r x ≠ 0} → ℝ} {σ : {x // r x ≠ 0} → M} (hT : ∀ x, 0 ≤ T x)
    (hσ : ∀ x, σ x ∈ (𝓡∂ n).boundary M) (hx : ∀ x, CurveReaches u (σ x) (T x) x) :
    Continuous T ∧ Continuous σ := by
  have hu : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ fun x => (⟨x, -u x⟩ : TangentBundle (𝓡∂ n) M) := by
    simpa using h.field.const_smul_section (a := (-1 : ℝ))
  have hback {x y : M} {t : ℝ} : CurveReaches (fun z => -u z) x t y ↔ CurveReaches u y t x :=
    ⟨fun h => by simpa using h.neg.symm, fun h => by simpa using h.neg.symm⟩
  suffices hc : ∀ x, ContinuousAt T x ∧ ContinuousAt σ x from
    ⟨continuous_iff_continuousAt.2 fun x => (hc x).1,
      continuous_iff_continuousAt.2 fun x => (hc x).2⟩
  intro x₀
  have hpos := (h.nonneg x₀).lt_of_ne' x₀.2
  set K : Set M := {x | r x₀ / 2 ≤ r x}
  have hK0 {x : M} (hx : x ∈ K) : r x ≠ 0 := ((half_pos hpos).trans_le hx).ne'
  have hKc : IsClosed K := isClosed_le continuous_const h.contMDiff.continuous
  have hKn : K ∈ 𝓝 x₀.1 :=
    (h.contMDiff.continuous.continuousAt.eventually_const_lt (half_lt_self hpos)).mono
      fun x hx => hx.le
  have hbd : IsClosed ((𝓡∂ n).boundary M) := (𝓡∂ n).isClosed_boundary (n := ∞) (by simp)
  obtain ⟨τ, hτ, hτ'⟩ := exists_stopTime hu (K := K) (N := univ) (F := (𝓡∂ n).boundary M ∩ K)
    isClosed_univ (hbd.inter hKc) (fun _ _ _ _ _ _ => mem_univ _)
    (fun z hz y _ t ht hzy => h.not_reaches ht hz.1 (hK0 hz.2) (hback.1 hzy))
    (fun x hxK => ⟨_, hT ⟨x, hK0 hxK⟩, _, ⟨⟨hσ ⟨x, hK0 hxK⟩,
      le_trans hxK (h.le (hT _) (hx ⟨x, hK0 hxK⟩))⟩, mem_univ _⟩, hback.2 (hx ⟨x, hK0 hxK⟩)⟩)
  obtain ⟨G, hG, hG'⟩ := exists_flowMap hu continuousOn_id hτ
    (fun x hx => (hτ' x hx).2.imp fun y hy => hy.2)
  have he (x : {x // r x ≠ 0}) (hxK : x.1 ∈ K) : σ x = G x ∧ T x = τ x := by
    obtain ⟨-, y, hy, hxy⟩ := hτ' x hxK
    rw [← hxy.eq hu (hG' x hxK)]
    exact h.eq_of_reaches x.2 (hσ x) hy.1.1 (hx x) (hback.1 hxy)
  have hnear : ∀ᶠ x : {x // r x ≠ 0} in 𝓝 x₀, x.1 ∈ K := continuousAt_subtype_val hKn
  exact ⟨((hτ.continuousAt hKn).comp continuousAt_subtype_val).congr
      (hnear.mono fun x hx => (he x hx).2.symm),
    ((hG.continuousAt hKn).comp continuousAt_subtype_val).congr
      (hnear.mono fun x hx => (he x hx).1.symm)⟩

/-- **Product complements.**  The complement of the zero set is the product of its boundary with a
half-open interval. -/
theorem exists_homeomorph_compl_zero :
    ∃ φ : {x // r x ≠ 0} ≃ₜ {x // x ∈ (𝓡∂ n).boundary M ∧ r x ≠ 0} × Ico (0 : ℝ) 1,
      ∀ x p, x.1 = p.1 → φ x = (p, ⟨0, le_rfl, zero_lt_one⟩) := by
  choose T hT σ hσ hx using fun x : {x // r x ≠ 0} => h.exists_boundary x.2
  obtain ⟨hTc, hσc⟩ := h.continuous_start hT hσ hx
  have ht (s : Ico (0 : ℝ) 1) : 0 ≤ (s : ℝ) / (1 - s) := div_nonneg s.2.1 (sub_pos.2 s.2.2).le
  obtain ⟨G, hG, hG'⟩ := exists_flowMap h.field
    (X := {x // x ∈ (𝓡∂ n).boundary M ∧ r x ≠ 0} × Ico (0 : ℝ) 1) (A := univ)
    (x := fun q => q.1.1) (t := fun q => q.2.1 / (1 - q.2.1)) (by fun_prop)
    (by
      refine (Continuous.div (by fun_prop) (by fun_prop) fun q => ?_).continuousOn
      exact (sub_pos.2 q.2.2.2).ne')
    fun q _ => h.exists_reaches _ (ht q.2)
  have hT1 (x) : 0 < 1 + T x := add_pos_of_pos_of_nonneg one_pos (hT x)
  have hinv (x) : T x / (1 + T x) / (1 - T x / (1 + T x)) = T x := by
    have := (hT1 x).ne'
    field_simp
    ring
  let φ : {x // r x ≠ 0} ≃ₜ {x // x ∈ (𝓡∂ n).boundary M ∧ r x ≠ 0} × Ico (0 : ℝ) 1 :=
    { toFun := fun x => (⟨σ x, hσ x, (h.ne_zero_iff (hx x)).1 x.2⟩, ⟨T x / (1 + T x),
        div_nonneg (hT x) (hT1 x).le, (div_lt_one (hT1 x)).2 (lt_one_add _)⟩)
      invFun := fun q => ⟨G q, (h.ne_zero_iff (hG' q (mem_univ q))).2 q.1.2.2⟩
      left_inv := fun x => Subtype.ext (by
        have := hG' (⟨σ x, hσ x, (h.ne_zero_iff (hx x)).1 x.2⟩, ⟨T x / (1 + T x),
          div_nonneg (hT x) (hT1 x).le, (div_lt_one (hT1 x)).2 (lt_one_add _)⟩) (mem_univ _)
        rw [hinv] at this
        exact this.eq h.field (hx x))
      right_inv := fun q => by
        have hq := hG' q (mem_univ q)
        have hne := (h.ne_zero_iff hq).2 q.1.2.2
        obtain ⟨h1, h2⟩ := h.eq_of_reaches hne (hσ ⟨G q, hne⟩) q.1.2.1 (hx ⟨G q, hne⟩) hq
        refine Prod.ext (Subtype.ext h1) (Subtype.ext ?_)
        have h3 : (1 : ℝ) - q.2 ≠ 0 := (sub_pos.2 q.2.2.2).ne'
        show T ⟨G q, hne⟩ / (1 + T ⟨G q, hne⟩) = q.2
        rw [h2]
        field_simp
        ring
      continuous_toFun := by
        refine (hσc.subtype_mk _).prodMk (Continuous.subtype_mk ?_ _)
        exact hTc.div (continuous_const.add hTc) fun x => (hT1 x).ne'
      continuous_invFun := (continuousOn_univ.1 hG).subtype_mk _ }
  refine ⟨φ, fun x p hxp => φ.symm.injective (Subtype.ext ?_)⟩
  rw [φ.symm_apply_apply, hxp]
  obtain ⟨c, -, h0, h1⟩ := hG' (p, ⟨0, le_rfl, zero_lt_one⟩) (mem_univ _)
  rw [zero_div] at h1
  exact h0.symm.trans h1

end IsDescentField

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- At a boundary point a function decreases along an inward vector if it decreases or increases
along the boundary, or if it has its greatest value there and the point is not critical. -/
theorem exists_inward (hr : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) r x)
    (hx : (mvfderiv (𝓡∂ n) r x ≠ 0 ∧ ∀ y, r y ≤ r x) ∨ ∃ v : TangentSpace (𝓡∂ n) x,
      @id (EuclideanSpace ℝ (Fin n)) v 0 = 0 ∧ mvfderiv (𝓡∂ n) r x v ≠ 0) :
    ∃ v : TangentSpace (𝓡∂ n) x, mvfderiv (𝓡∂ n) r x v < 0 ∧
      0 < @id (EuclideanSpace ℝ (Fin n)) v 0 := by
  let e : TangentSpace (𝓡∂ n) x := (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n))
  let ℓ : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  have he : ℓ e = 1 := by
    show (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)) 0 = 1
    simp
  set D := mvfderiv (𝓡∂ n) r x with hD
  suffices h : (∃ v, D v < 0 ∧ 0 < ℓ v) ∨ ∃ v, ℓ v = 0 ∧ D v ≠ 0 by
    refine h.elim id fun ⟨v, hv0, hv⟩ => ?_
    obtain ⟨w, hw0, hw⟩ : ∃ w, ℓ w = 0 ∧ D w < 0 := by
      rcases lt_or_gt_of_ne hv with hv | hv
      · exact ⟨v, hv0, hv⟩
      · exact ⟨-v, by rw [map_neg, hv0, neg_zero], by rwa [map_neg, neg_lt_zero]⟩
    have hpos : 0 < 2 * (1 + |D e|) := by positivity
    have hδ : 0 < -D w / (2 * (1 + |D e|)) := div_pos (neg_pos.2 hw) hpos
    refine ⟨w + (-D w / (2 * (1 + |D e|))) • e, ?_, ?_⟩
    · have h3 : -D w / (2 * (1 + |D e|)) * (2 * (1 + |D e|)) = -D w := div_mul_cancel₀ _ hpos.ne'
      rw [map_add, map_smul, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (D e)) hδ.le]
    · have h3 : 0 < ℓ (w + (-D w / (2 * (1 + |D e|))) • e) := by
        rwa [map_add, map_smul, hw0, he, zero_add, smul_eq_mul, mul_one]
      exact h3
  refine hx.elim (fun ⟨h0, hmax⟩ => ?_) Or.inr
  have hle : D e ≤ 0 := by
    have hloc : IsLocalMaxOn (writtenInExtChartAt (𝓡∂ n) 𝓘(ℝ, ℝ) x r) (range (𝓡∂ n))
        (extChartAt (𝓡∂ n) x x) := Eventually.of_forall fun y => by
      show r ((extChartAt (𝓡∂ n) x).symm y) ≤ r ((extChartAt (𝓡∂ n) x).symm (extChartAt _ x x))
      rw [extChartAt_to_inv]
      exact hmax _
    have hmem : extChartAt (𝓡∂ n) x x ∈ range (𝓡∂ n) := mem_range_self _
    refine hloc.hasFDerivWithinAt_nonpos hr.hasMFDerivAt.2
      (mem_posTangentConeAt_of_segment_subset ((𝓡∂ n).convex_range.segment_subset hmem ?_))
    rw [range_modelWithCornersEuclideanHalfSpace] at hmem ⊢
    exact add_nonneg hmem (he ▸ zero_le_one)
  rcases hle.lt_or_eq with h | h
  · exact Or.inl ⟨e, h, he ▸ zero_lt_one⟩
  · obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 h0
    refine Or.inr ⟨v - ℓ v • e, ?_, ?_⟩
    · rw [map_sub, map_smul, he, smul_eq_mul, mul_one, sub_self]
    · rwa [map_sub, map_smul, h, smul_zero, sub_zero]

/-- **Regular neighbourhoods have product complements.**  Let a smooth function `r` on a compact
manifold with collared boundary have values in `[0, 1]`, vanish on `G` alone and have no critical
point outside `G`, and let its restriction to the boundary have no critical values but `0` and `1`.
Then the complement of `G` is the product of its boundary with `[0, 1)`. -/
theorem exists_homeomorph_compl_of_function [CompactSpace M] [T2Space M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ F H} [J.Boundaryless] {B : Type*} [TopologicalSpace B] [CompactSpace B]
    [ChartedSpace H B] {c : EuclideanHalfSpace 1 × B → M} {G : Set M}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) (𝓡∂ n) ∞ c) (hinj : Function.Injective c)
    (hbd : (𝓡∂ n).boundary M = c '' {q | halfLineCoord q.1 = 0})
    (hr : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ r) (h0 : ∀ x, 0 ≤ r x) (h1 : ∀ x, r x ≤ 1)
    (hG : ∀ x, r x = 0 ↔ x ∈ G) (hcrit : ∀ x ∉ G, mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) r x ≠ 0)
    (hb : ∀ p, mfderiv J 𝓘(ℝ, ℝ) (fun p => r (c (halfLineMk 0, p))) p = 0 →
      r (c (halfLineMk 0, p)) = 0 ∨ r (c (halfLineMk 0, p)) = 1) :
    ∃ h : {x // x ∉ G} ≃ₜ {p : B // c (halfLineMk 0, p) ∉ G} × Ico (0 : ℝ) 1,
      ∀ x p, x.1 = c (halfLineMk 0, p.1) → h x = (p, ⟨0, le_rfl, zero_lt_one⟩) := by
  have hrd := hr.mdifferentiable (by simp)
  have hv (x) (hx : r x ≠ 0) : ∃ v : TangentSpace (𝓡∂ n) x, mvfderiv (𝓡∂ n) r x v < 0 ∧
      (x ∈ (𝓡∂ n).boundary M → 0 < @id (EuclideanSpace ℝ (Fin n)) v 0) := by
    have hxG := (hG x).not.1 hx
    by_cases hxb : x ∈ (𝓡∂ n).boundary M
    swap
    · obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (hcrit x hxG)
      rcases lt_or_gt_of_ne (show mvfderiv (𝓡∂ n) r x v ≠ 0 from hv) with hv | hv
      · exact ⟨v, hv, fun h => absurd h hxb⟩
      · exact ⟨-v, by rwa [map_neg, neg_lt_zero], fun h => absurd h hxb⟩
    obtain ⟨⟨s, p⟩, hs, rfl⟩ := hbd.subset hxb
    obtain rfl : s = halfLineMk 0 := halfLine_ext (hs.trans (by simp))
    refine (exists_inward (hrd _) ?_).imp fun v hv => ⟨hv.1, fun _ => hv.2⟩
    by_cases hx1 : r (c (halfLineMk 0, p)) = 1
    · exact Or.inl ⟨hcrit _ hxG, fun y => (h1 y).trans_eq hx1.symm⟩
    · have hj : MDifferentiableAt J (𝓡∂ n) (fun p => c (halfLineMk 0, p)) p :=
        ((hc.contMDiff.mdifferentiable (by simp)) _).comp p
          (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
      obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 (mt (hb p) (not_or.2 ⟨hx, hx1⟩))
      refine Or.inr ⟨mfderiv J (𝓡∂ n) (fun p => c (halfLineMk 0, p)) p w,
        mfderiv_apply_zero_eq_zero hj BoundarylessManifold.isInteriorPoint hxb w, fun h => hw ?_⟩
      have h2 := mfderiv_comp p (hrd (c (halfLineMk 0, p))) hj
      exact (DFunLike.congr_fun h2 w).trans h
  obtain ⟨u, hu, hu0, hur⟩ := exists_descendingField hr h0 hv
  have h : IsDescentField r u := ⟨h0, hr, hu, hu0, fun x hx => (hur x hx).1,
    fun x hb hx => (hur x hx).2 hb⟩
  obtain ⟨φ, hφ⟩ := h.exists_homeomorph_compl_zero
  have hj : Topology.IsEmbedding fun p : {p : B // c (halfLineMk 0, p) ∉ G} =>
      c (halfLineMk 0, p.1) :=
    ((hc.contMDiff.continuous.comp (Continuous.prodMk_right (halfLineMk 0))).isClosedEmbedding
      (hinj.comp (Prod.mk_right_injective _))).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have hrange : range (fun p : {p : B // c (halfLineMk 0, p) ∉ G} => c (halfLineMk 0, p.1)) =
      {x | x ∈ (𝓡∂ n).boundary M ∧ r x ≠ 0} := by
    rw [hbd]
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨⟨_, by simp, rfl⟩, (hG _).not.2 p.2⟩
    · rintro ⟨⟨⟨s, p⟩, hs, rfl⟩, hx⟩
      obtain rfl : s = halfLineMk 0 := halfLine_ext (hs.trans (by simp))
      exact ⟨⟨p, (hG _).not.1 hx⟩, rfl⟩
  let ψ := hj.toHomeomorph.trans (Homeomorph.setCongr hrange)
  refine ⟨((Homeomorph.setCongr (Set.ext fun x => (hG x).not.symm)).trans φ).trans
    (ψ.symm.prodCongr (Homeomorph.refl _)), fun x p hxp => ?_⟩
  have h1 := hφ ⟨x.1, (hG x).not.2 x.2⟩ (ψ p) hxp
  show (ψ.symm (φ ⟨x.1, _⟩).1, (φ ⟨x.1, _⟩).2) = _
  rw [h1, ψ.symm_apply_apply]

end Manifold

end
