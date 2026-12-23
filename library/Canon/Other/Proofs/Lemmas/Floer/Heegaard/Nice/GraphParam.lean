import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Frame
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.QuadrantGerm
import Mathlib.Topology.Order.IntermediateValue

/-!
# The times of a circle in a chart in which it is a graph

If in a chart onto the plane a family of circles is a graph, the graph is a piece of one circle,
passed monotonically in less than a period; the band along it has the direction of the graph and
its sides in that order.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_graphTime`;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.GraphTime.eventually_side`.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

open Nice

open Examples (E2)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} (F : H.CurveFrame o)

/-- The times `T x` of the points over `x` of the graph of `φ` in the chart `c` on the circle `i`
of family `a`, increasing with `x` in direction `σ`. -/
structure GraphTime (a : Bool) (i : Fin m) (c : OpenPartialHomeomorph S E2) (φ : ℝ → ℝ)
    (σ : Bool) (T : ℝ → ℝ) : Prop where
  continuous : Continuous T
  strictMono : StrictMono fun x => sgn σ * T x
  core_eq : ∀ x, F.core a i (T x) = c.symm !₂[x, φ x]
  abs_sub_lt : ∀ x y, |T x - T y| < 1
  exists_eq : ∀ i' t, F.core a i' t ∈ c.source → i' = i ∧ ∃ x, ∃ n : ℤ, t = T x + n

/-- A graph of a family in a chart is passed by one circle, monotonically, through a given
time at which it is in the chart. -/
theorem exists_graphTime {a : Bool} {i : Fin m} {c : OpenPartialHomeomorph S E2}
    (hct : c.target = univ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hline : ∀ z ∈ c.source, z ∈ H.circleUnion a ↔ c z 1 = φ (c z 0)) {t₀ : ℝ}
    (ht₀ : F.core a i t₀ ∈ c.source) :
    ∃ σ T, F.GraphTime a i c φ σ T ∧ T (c (F.core a i t₀) 0) = t₀ := by
  set γ : ℝ → S := fun x => c.symm !₂[x, φ x] with hγd
  have hγ : Continuous γ := by
    refine (continuousOn_univ.1 (hct ▸ c.continuousOn_symm)).comp ?_
    fun_prop
  have hγs : ∀ x, γ x ∈ c.source := fun x => c.map_target (hct ▸ mem_univ _)
  have hγc : ∀ x, c (γ x) = !₂[x, φ x] := fun x => c.right_inv (hct ▸ mem_univ _)
  have hγu : ∀ x, γ x ∈ H.circleUnion a := fun x => (hline _ (hγs x)).2 (by simp [hγc])
  have hback : ∀ {j t}, F.core a j t ∈ c.source → γ (c (F.core a j t) 0) = F.core a j t :=
    fun {j t} h => by
    have h1 := (hline _ h).1 (F.core_mem_circleUnion a j t)
    show c.symm !₂[c (F.core a j t) 0, φ (c (F.core a j t) 0)] = _
    conv_rhs => rw [← c.left_inv h]
    congr 1
    ext l; fin_cases l <;> simp [h1]
  have hi : ∀ x, γ x ∈ H.circle a i := by
    set A := {x | γ x ∈ H.circle a i}
    have hA : IsClopen A := by
      refine ⟨(F.isCompact_circle a i).isClosed.preimage hγ, ?_⟩
      have e : A = (⋃ j : {j // j ≠ i}, γ ⁻¹' H.circle a j)ᶜ := by
        ext x
        simp only [A, mem_compl_iff, mem_iUnion, mem_preimage, not_exists, mem_ofPred_eq]
        refine ⟨fun h j hj => Set.disjoint_left.1 (F.disjoint a j.2) hj h, fun h => ?_⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hγu x)
        by_cases e : j = i
        · exact e ▸ hj
        · exact absurd hj (h ⟨j, e⟩)
      rw [e]
      exact (isClosed_iUnion_of_finite fun j : {j // j ≠ i} =>
        (F.isCompact_circle a j).isClosed.preimage hγ).isOpen_compl
    have hmem : c (F.core a i t₀) 0 ∈ A := by
      show γ (c (F.core a i t₀) 0) ∈ H.circle a i
      rw [hback ht₀]
      exact F.core_mem_circle a i t₀
    intro x
    show x ∈ A
    rw [hA.eq_univ ⟨_, hmem⟩]
    trivial
  -- the circle leaves the chart
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, F.core a i t₁ ∉ c.source := by
    by_contra! hall
    have hsub : H.circle a i ⊆ c.source := by
      rw [← F.range_core a i]
      rintro _ ⟨t, rfl⟩
      exact hall t
    have hc := ((F.isCompact_circle a i).image_of_continuousOn
      ((PiLp.continuous_apply 2 _ (0 : Fin 2)).comp_continuousOn (c.continuousOn.mono hsub)))
    have e : ((fun v : E2 => v 0) ∘ c) '' H.circle a i = univ :=
      eq_univ_of_forall fun x => ⟨γ x, hi x, by simp [hγc]⟩
    exact noncompact_univ ℝ (e ▸ hc)
  set b := t₁ + ⌊t₀ - t₁⌋
  have hbn : ∀ n : ℤ, F.core a i (b + n) ∉ c.source := fun n => by
    show F.band a i (t₁ + ⌊t₀ - t₁⌋ + n, 0) ∉ _
    rw [F.band_add_int, F.band_add_int]
    exact ht₁
  have ht₀b : t₀ ∈ Ioo b (b + 1) := by
    have h1 := Int.floor_le (t₀ - t₁)
    have h2 := Int.lt_floor_add_one (t₀ - t₁)
    refine ⟨lt_of_le_of_ne (by simp only [b]; linarith) fun e => ?_, by simp only [b]; linarith⟩
    exact hbn 0 (by simpa [e] using ht₀)
  have hex : ∀ x, ∃ t ∈ Ioo b (b + 1), F.core a i t = γ x := by
    intro x
    have hx := hi x
    rw [← F.range_core a i] at hx
    obtain ⟨t, ht⟩ := hx
    refine ⟨t - ⌊t - b⌋, ⟨lt_of_le_of_ne (by linarith [Int.floor_le (t - b)]) fun e => ?_,
      by linarith [Int.lt_floor_add_one (t - b)]⟩, ?_⟩
    · refine hbn ⌊t - b⌋ ?_
      rw [show b + ⌊t - b⌋ = t by linarith]
      show F.band a i (t, 0) ∈ c.source
      rw [show F.band a i (t, 0) = γ x from ht]
      exact hγs x
    · show F.band a i (t - ⌊t - b⌋, 0) = γ x
      rw [← F.band_add_int a i (t - ⌊t - b⌋) 0 ⌊t - b⌋, sub_add_cancel]
      exact ht
  choose T hT hTc using hex
  have huniq : ∀ x, ∀ t ∈ Ioo b (b + 1), F.core a i t = γ x → t = T x := fun x t ht he => by
    obtain ⟨-, n, hn⟩ := F.eq_of_core_eq (he.trans (hTc x).symm)
    have h1 := hT x
    have hlo : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [h1.1, h1.2, ht.1, ht.2]
    have hhi : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h1.1, h1.2, ht.1, ht.2]
    rw [Int.cast_lt] at hlo hhi
    obtain rfl : n = 0 := by omega
    simpa using hn.symm
  have hTinj : Injective T := fun x y h => by
    have e := congrArg (fun z => c z 0) ((hTc x).symm.trans (h ▸ hTc y))
    simpa [hγc] using e
  have hcont : Continuous T := by
    refine continuous_iff_isClosed.2 fun C hC => ?_
    have e : T ⁻¹' C = γ ⁻¹' (F.core a i '' (C ∩ Icc b (b + 1))) := by
      ext x
      refine ⟨fun h => ⟨T x, ⟨h, Ioo_subset_Icc_self (hT x)⟩, hTc x⟩, ?_⟩
      rintro ⟨s, ⟨hsC, hsb, hsb'⟩, hs⟩
      have hne : ∀ n : ℤ, s ≠ b + n := fun n e => hbn n (e ▸ hs.symm ▸ hγs x)
      have h0 := hne 0
      have h1 := hne 1
      simp only [Int.cast_zero, add_zero, Int.cast_one] at h0 h1
      exact show T x ∈ C from huniq x s ⟨lt_of_le_of_ne hsb (Ne.symm h0),
        lt_of_le_of_ne hsb' h1⟩ hs ▸ hsC
    rw [e]
    exact ((isCompact_Icc.inter_left hC).image
      ((F.continuous_band a i).comp (Continuous.prodMk_left (0 : ℝ)))).isClosed.preimage hγ
  obtain ⟨σ, hσ⟩ : ∃ σ : Bool, StrictMono fun x => sgn σ * T x := by
    rcases Continuous.strictMono_of_inj hcont hTinj with h | h
    · exact ⟨true, by simpa using h⟩
    · exact ⟨false, fun x y hxy => by simpa using h hxy⟩
  refine ⟨σ, T, ⟨hcont, hσ, hTc, fun x y => ?_, fun i' t ht => ?_⟩,
    (huniq _ t₀ ht₀b (hback ht₀).symm).symm⟩
  · rw [abs_lt]
    constructor <;> linarith [(hT x).1, (hT x).2, (hT y).1, (hT y).2]
  · obtain ⟨rfl, n, hn⟩ := F.eq_of_core_eq ((hTc _).trans (hback ht))
    exact ⟨rfl, _, n, hn⟩

variable {F} {a : Bool} {i : Fin m} {c : OpenPartialHomeomorph S E2} {φ : ℝ → ℝ} {σ : Bool}
  {T : ℝ → ℝ}

omit [T2Space S] in
/-- The times of a graph in the order of the graph. -/
theorem GraphTime.sgn_mul_sub_pos (h : F.GraphTime a i c φ σ T) {x y : ℝ} (hxy : x < y) :
    0 < sgn σ * (T y - T x) := by
  have : sgn σ * T x < sgn σ * T y := h.strictMono hxy
  linarith

omit [T2Space S] in
/-- The times near one of them come from nearby points of the graph. -/
theorem GraphTime.eventually_exists (h : F.GraphTime a i c φ σ T) {x₀ : ℝ} {P : ℝ → Prop}
    (hP : ∀ᶠ x in 𝓝 x₀, P x) :
    ∀ᶠ u in 𝓝[≠] 0, ∃ x, P x ∧ T x = T x₀ + u ∧ 0 < sgn σ * u * (x - x₀) := by
  obtain ⟨e, he, hPe⟩ := Metric.eventually_nhds_iff.1 hP
  set l := x₀ - e / 2
  set r := x₀ + e / 2
  have hl := h.sgn_mul_sub_pos (show l < x₀ by simp only [l]; linarith)
  have hr := h.sgn_mul_sub_pos (show x₀ < r by simp only [r]; linarith)
  have hsub : uIcc (T l) (T r) ⊆ T '' Icc l r := by
    rw [← uIcc_of_le (show l ≤ r by simp only [l, r]; linarith)]
    exact intermediate_value_uIcc h.continuous.continuousOn
  have hnhds : uIcc (T l) (T r) ∈ 𝓝 (T x₀) := by
    cases σ <;> simp only [sgn_true, sgn_false] at hl hr
    · rw [uIcc_of_ge (by linarith)]
      exact Icc_mem_nhds (by linarith) (by linarith)
    · rw [uIcc_of_le (by linarith)]
      exact Icc_mem_nhds (by linarith) (by linarith)
  have ht : Tendsto (fun u : ℝ => T x₀ + u) (𝓝[≠] 0) (𝓝 (T x₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.add continuous_id).tendsto' 0 _
      (add_zero _))
  filter_upwards [ht.eventually hnhds, self_mem_nhdsWithin] with u hu (hu0 : u ≠ 0)
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := hsub hu
  simp only [l, r] at hx1 hx2
  refine ⟨x, hPe (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith), hx, ?_⟩
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · have := h.sgn_mul_sub_pos hlt
    rw [hx] at this
    nlinarith
  · exact absurd (by linarith : u = 0) hu0
  · have := h.sgn_mul_sub_pos hgt
    rw [hx] at this
    nlinarith

omit [T2Space S] in
/-- Beside a point of a graph in a positive chart the side of the band in the direction of the
graph is the upper one. -/
theorem GraphTime.eventually_side (h : F.GraphTime a i c φ σ T) (hc : IsPositiveChart o c)
    (hct : c.target = univ) (hφ : ContDiff ℝ ∞ φ)
    (hline : ∀ z ∈ c.source, z ∈ H.circleUnion a ↔ c z 1 = φ (c z 0)) (x₀ : ℝ) :
    ∀ᶠ q in 𝓝 (T x₀, (0 : ℝ)), F.band a i q ∈ c.source ∧
      (q.2 ≠ 0 → 0 < sgn σ * q.2 * (c (F.band a i q) 1 - φ (c (F.band a i q) 0))) := by
  set d := c ≫ₕ (graphShear φ hφ.continuous x₀).toOpenPartialHomeomorph with hd
  have hdp : IsPositiveChart o d := hc.trans (isPositiveChart_graphShear hφ x₀)
  have hγc : ∀ x, c (c.symm !₂[x, φ x]) = !₂[x, φ x] := fun x => c.right_inv (hct ▸ mem_univ _)
  have hγs : ∀ x, F.core a i (T x) ∈ c.source := fun x =>
    h.core_eq x ▸ c.map_target (hct ▸ mem_univ _)
  have hds : ∀ {z}, z ∈ c.source → z ∈ d.source := fun hz => ⟨hz, trivial⟩
  have hd0 : d (F.band a i (T x₀, 0)) = 0 := by
    show graphShear φ hφ.continuous x₀ (c (F.core a i (T x₀))) = 0
    rw [h.core_eq, hγc, graphShear_apply]
    ext l; fin_cases l <;> simp
  obtain ⟨s, hs⟩ := (F.isOrientedBand a i).exists_sign hdp (ContinuousLinearMap.id ℝ E2)
    (by simp [ContinuousLinearMap.det]) (hds (hγs x₀)) hd0 (by
      filter_upwards [((F.continuous_band a i).comp (Continuous.prodMk_left (0 : ℝ))).continuousAt
        (x := T x₀) |>.preimage_mem_nhds (c.open_source.mem_nhds (hγs x₀))] with t ht
      show graphShear φ hφ.continuous x₀ (c (F.core a i t)) 1 = 0
      rw [graphShear_apply]
      simpa [sub_eq_zero] using (hline _ ht).1 (F.core_mem_circleUnion a i t))
  simp only [ContinuousLinearMap.id_apply] at hs
  have hd1 : ∀ z, d z 1 = c z 1 - φ (c z 0) := fun z => by simp [hd, graphShear_apply]
  have hd0' : ∀ z, d z 0 = c z 0 - x₀ := fun z => by simp [hd, graphShear_apply]
  obtain ⟨u, ⟨hu, x, -, hxT, hxu⟩, -⟩ :=
    ((hs.and (h.eventually_exists (x₀ := x₀) (P := fun _ => True) (by simp))).and
      self_mem_nhdsWithin).exists
  obtain rfl : s = σ := by
    have hlim : Tendsto (fun w : ℝ => sgn s * u * (d (F.band a i (T x₀ + u, w)) 0)) (𝓝[≠] 0)
        (𝓝 (sgn s * u * (x - x₀))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have e : x - x₀ = d (F.band a i (T x₀ + u, 0)) 0 := by
        rw [hd0', ← hxT]
        show _ = c (F.core a i (T x)) 0 - x₀
        rw [h.core_eq, hγc]
        simp
      rw [e]
      refine (continuousAt_const.mul ((PiLp.continuous_apply 2 _ (0 : Fin 2)).continuousAt.comp
        ((d.continuousAt ?_).comp_of_eq
          ((F.continuous_band a i).comp (Continuous.prodMk_right _)).continuousAt rfl))).tendsto
      rw [← hxT]
      exact hds (hγs x)
    have hle : 0 ≤ sgn s * u * (x - x₀) :=
      ge_of_tendsto hlim (hu.mono fun w hw => hw.2.1.le)
    by_contra hne
    have : sgn s = -sgn σ := by cases s <;> cases σ <;> simp_all
    rw [this] at hle
    linarith
  -- the sign is constant on the two halves of a small rectangle
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 (c.open_source.preimage (F.continuous_band a i))
    (T x₀, 0) (hγs x₀)
  set g : ℝ × ℝ → ℝ := fun q => sgn s * q.2 * d (F.band a i q) 1
  have hgc : ContinuousOn g (ball (T x₀, 0) e) :=
    (continuousOn_const.mul continuousOn_snd).mul ((PiLp.continuous_apply 2 _ 1).comp_continuousOn
      (d.continuousOn.comp (F.continuous_band a i).continuousOn fun q hq => hds (hball hq)))
  have hgne : ∀ q ∈ ball (T x₀, (0 : ℝ)) e, q.2 ≠ 0 → g q ≠ 0 := by
    intro q hq hq0 hg
    have h1 : d (F.band a i q) 1 = 0 :=
      (mul_eq_zero.1 hg).resolve_left (mul_ne_zero (by cases s <;> simp) hq0)
    rw [hd1, sub_eq_zero] at h1
    obtain ⟨i', t, ht⟩ := F.exists_core_eq ((hline _ (hball hq)).2 h1)
    obtain ⟨rfl, y, n, -⟩ := h.exists_eq i' t (ht.symm ▸ hball hq)
    exact hq0 (F.eq_of_band_eq (show F.band a i' (t, 0) = F.band a i' (q.1, q.2) from ht)).1.symm
  have hpos : ∀ b : Bool, ∀ q ∈ ball (T x₀, (0 : ℝ)) e, 0 < sgn b * q.2 → 0 < g q := by
    intro b q hq hqb
    set R := ball (T x₀, (0 : ℝ)) e ∩ {q | 0 < sgn b * q.2}
    have hR : IsPreconnected R := ((convex_ball _ _).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage (sgn b • LinearMap.snd ℝ ℝ ℝ))).isPreconnected
    have hsmall : ∀ᶠ u' : ℝ in 𝓝[≠] 0, |u'| < e :=
      eventually_of_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) he)) fun x hx => by
        simpa [Real.dist_eq] using hx
    obtain ⟨u', hu', hu'e⟩ := (hs.and hsmall).exists
    obtain ⟨w, ⟨hw, hwpos⟩, hwe⟩ := ((((CurveFrame.tendsto_sgn_mul b).eventually hu').and
      (CurveFrame.eventually_sgn_mul_pos b)).and (Ioo_mem_nhdsGT he)).exists
    have hw0 : (T x₀ + u', sgn b * w) ∈ R := by
      refine ⟨?_, hwpos⟩
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, add_sub_cancel_left,
        sub_zero, abs_mul, show |sgn b| = 1 by cases b <;> simp, one_mul, abs_of_pos hwe.1]
      exact ⟨hu'e, hwe.2⟩
    by_contra! hle
    obtain ⟨z, hz, hz0⟩ := hR.intermediate_value (show q ∈ R from ⟨hq, hqb⟩) hw0
      (hgc.mono inter_subset_left) ⟨hle, hw.2.2.le⟩
    exact hgne z hz.1 (fun e0 => by simpa [e0] using hz.2) hz0
  filter_upwards [Metric.ball_mem_nhds _ he] with q hq
  refine ⟨hball hq, fun hq0 => ?_⟩
  obtain ⟨b, hb⟩ := exists_sgn_mul_pos hq0
  have := hpos b q hq hb
  simp only [g, hd1] at this
  exact this

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

end
