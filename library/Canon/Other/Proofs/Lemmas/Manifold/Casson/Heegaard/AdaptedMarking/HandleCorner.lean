import Canon.Other.Proofs.Lemmas.Skein.Torus.AngleLink
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcTwist
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleCrossing
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HoleCut

/-!
# The corner of the first handle that looks to the base point

Along the curve across the first hole and, backwards, along the circle about it, the corner
between the two halves of negative parameters lies to the left of the hole and outside the circle.
From there the base point is reached in the upper front quarter without meeting the two curves.

## Main results

* `Canon.StandardSurface.exists_corner`
-/

noncomputable section

open Set Filter Metric
open scoped unitInterval Topology Manifold
open Canon.Skein.Torus (angleMap angleMap_one_eq_iff)

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- The first hole is centred at three. -/
theorem holeAbscissa_zero : holeAbscissa 0 = 3 := by simp [holeAbscissa]

/-- The middle circle about the first hole. -/
theorem middleRadius_zero_one : centreBetween 0 1 = 3 ∧ middleRadius 0 1 = 3 / 2 := by
  norm_num [centreBetween, middleRadius, innerRadius, outerRadius]

/-- The upper front points over the centre of the first hole lie on the curve across it. -/
theorem mem_range_arcCurve (hg : 0 < g) {p : Surface g} (hz : 0 ≤ incl p 2) (hy : 0 ≤ incl p 1)
    (hx : incl p 0 = holeAbscissa 0) : p ∈ (arcCurve g true hg).range := by
  have hc : arcAbscissa 0 0 = holeAbscissa 0 := by simp [arcAbscissa]
  obtain ⟨-, hab, -, hB⟩ := holeEdge_lt_rim hg (abs_arcAbscissa (k := 0) 0)
  rw [hc] at hab hB
  have hlo : holeEdge 0 (holeAbscissa 0) ≤ incl p 1 := by
    have h := inRegion_plane p (some ⟨0, hg⟩)
    simp [factor, plane, hx, holeAbscissa] at h
    rw [holeEdge, Real.sqrt_le_left hy]
    simp [holeAbscissa]
    nlinarith
  have hhi : incl p 1 ≤ rim g (holeAbscissa 0) := by
    have h := inRegion_plane p none
    simp [factor, plane, hx] at h
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hr : 0 < arcRadius g 0 (holeAbscissa 0) := by unfold arcRadius; linarith
  set e := (incl p 1 - arcMiddle g 0 (holeAbscissa 0)) / arcRadius g 0 (holeAbscissa 0) with he
  have he1 : -1 ≤ e ∧ e ≤ 1 := by
    rw [he, le_div_iff₀ hr, div_le_one hr]
    simp only [arcMiddle, arcRadius]
    constructor <;> linarith
  set θ := Real.arccos e / (2 * Real.pi) with hθ
  have hψ : 2 * Real.pi * θ = Real.arccos e := by rw [hθ]; field_simp
  refine ⟨θ, ?_⟩
  show arcBand g 0 true (θ, 0) = p
  have hz' : 0 ≤ sign true * incl (arcBand g 0 true (θ, 0)) 2 := by
    simp only [incl_arcBand hg, arcPoint, Matrix.cons_val, sign, if_true, one_mul]
    refine mul_nonneg (mul_nonneg ?_ ?_) (Real.sqrt_nonneg _)
    · rw [hc]; exact hr.le
    · rw [hψ, Real.sin_arccos]; exact Real.sqrt_nonneg _
  rw [← lift_plane (p := p) (b := true) (by simpa [sign] using hz),
    ← lift_plane (p := arcBand g 0 true (θ, 0)) (b := true) hz']
  have h2 : (arcPlane g 0 (θ, 0)).2 = incl p 1 := by
    simp only [arcPlane, hc, hψ]
    rw [Real.cos_arccos he1.1 he1.2, he]
    field_simp
    ring
  congr 1
  refine Prod.ext ?_ ?_
  · simp [plane, incl_arcBand hg, arcPoint, arcPlane, hc, hx]
  · simp [plane, incl_arcBand hg, arcPoint, h2, sign]

/-- The upper front points over the middle circle about the first hole lie on its lift. -/
theorem mem_range_rangeCurve (hg : 0 < g) {p : Surface g} (hz : 0 ≤ incl p 2)
    (hy : 0 ≤ incl p 1) (hd : (incl p 0 - 3) ^ 2 + incl p 1 ^ 2 = 9 / 4) :
    p ∈ (rangeCurve g zero_lt_one hg).range := by
  obtain ⟨hc, hM⟩ := middleRadius_zero_one
  set e := (3 - incl p 0) / (3 / 2) with he
  have he1 : -1 ≤ e ∧ e ≤ 1 := by
    rw [he, le_div_iff₀ (by norm_num), div_le_one (by norm_num)]
    constructor <;> nlinarith [sq_nonneg (incl p 1)]
  set u := -Real.arccos e / (2 * Real.pi) with hu
  have hψ : 2 * Real.pi * u = -Real.arccos e := by rw [hu]; field_simp
  refine ⟨u, ?_⟩
  show rangeCurve g zero_lt_one hg u = p
  rw [← lift_plane (p := p) (b := true) (by simpa [sign] using hz),
    ← lift_plane (p := rangeCurve g zero_lt_one hg u) (b := true)
      (by simp [incl_rangeCurve, rangePoint, sign, Real.sqrt_nonneg])]
  congr 1
  simp only [plane, incl_rangeCurve, rangePoint, rangePlane, hψ, hc, hM, Real.cos_neg,
    Real.sin_neg, Real.cos_arccos he1.1 he1.2, Real.sin_arccos, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine Prod.ext ?_ ?_
  · rw [he]; ring
  · have e2 : 1 - e ^ 2 = (incl p 1 / (3 / 2)) ^ 2 := by
      rw [he]; field_simp; linarith
    rw [e2, Real.sqrt_sq (by positivity)]
    ring

/-- An upper front point left of the first hole and outside its circle is joined to the base point
in that quarter, off the circle and the curve across the hole. -/
theorem joinedIn_outside (hg : 0 < g) {p : Surface g} (hz : 0 ≤ incl p 2) (hy : 0 ≤ incl p 1)
    (hx : incl p 0 < 3) (hd : 9 / 4 < (incl p 0 - 3) ^ 2 + incl p 1 ^ 2) :
    JoinedIn (quarter g (true, true) ∩ ((arcCurve g true hg).range ∪
      (rangeCurve g zero_lt_one hg).range)ᶜ) p (base g) := by
  obtain ⟨hc, hM⟩ := middleRadius_zero_one
  have hV : ∀ q : Surface g, q ∈ quarter g (true, true) → incl q 0 < 3 →
      9 / 4 < (incl q 0 - 3) ^ 2 + incl q 1 ^ 2 ∨ incl q 2 = 0 →
      q ∈ quarter g (true, true) ∩ ((arcCurve g true hg).range ∪
        (rangeCurve g zero_lt_one hg).range)ᶜ := by
    refine fun q hq hq0 hq2 => ⟨hq, ?_⟩
    rintro (h | ⟨r, rfl⟩)
    · rw [(arcCurve_coord (s := true) hg h).1, holeAbscissa_zero] at hq0
      exact lt_irrefl _ hq0
    · have hd : sqDist 0 1 (rangePlane 0 1 r) = middleRadius 0 1 ^ 2 := by
        simp only [sqDist, rangePlane]
        linear_combination middleRadius 0 1 ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * r)
      rcases hq2 with h | h
      · simp [incl_rangeCurve, rangePoint] at h
        simp [sqDist, hc, hM] at hd
        linarith
      · simp [incl_rangeCurve, rangePoint] at h
        linarith [profile_rangePlane_pos (g := g) zero_lt_one hg r,
          (Real.sqrt_eq_zero'.1 h)]
  have hR := inRegion_plane p none
  simp [factor, plane] at hR
  have hxR : |incl p 0| ≤ 3 * (g : ℝ) + 2 :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (incl p 1)]) (by positivity)
  have hyr : incl p 1 ≤ rim g (incl p 0) := Real.le_sqrt_of_sq_le (by linarith)
  let y : I → ℝ := fun t => (1 - (t : ℝ)) * incl p 1 + t * rim g (incl p 0)
  have hy1 : ∀ t, incl p 1 ≤ y t ∧ y t ≤ rim g (incl p 0) := fun t => by
    constructor <;> nlinarith [t.2.1, t.2.2]
  have hreg : ∀ t, InRegion g (incl p 0, y t) := fun t => by
    refine inRegion_of_le (w := plane p) (inRegion_plane p) ?_ ?_
    · simp only [plane]
      rw [abs_of_nonneg hy, abs_of_nonneg (hy.trans (hy1 t).1)]
      exact (hy1 t).1
    · rw [abs_of_nonneg (hy.trans (hy1 t).1)]
      exact (hy1 t).2
  refine JoinedIn.trans (y := lift g true (incl p 0, sign true * rim g (incl p 0)))
    ⟨{ toFun := fun t => lift g true (incl p 0, y t)
       continuous_toFun := continuous_lift true (by unfold y; fun_prop) hreg
       source' := ?_
       target' := ?_ }, fun t => ?_⟩ ?_
  · convert lift_plane (p := p) (b := true) (by simpa [sign] using hz) using 2
    simp [y, plane]
  · simp [y, sign]
  · have h0 := incl_lift (g := g) true (hreg t)
    refine hV _ (lift_mem (q := (true, true)) (hreg t) ?_) ?_ (Or.inl ?_)
    · simpa [sign] using hy.trans (hy1 t).1
    · simpa [h0] using hx
    · simp only [h0, Matrix.cons_val_zero, Matrix.cons_val_one, Path.coe_mk_mk]
      nlinarith [(hy1 t).1]
  · have hb := joinedIn_rim_segment (g := g) (x₀ := incl p 0) (x₁ := -(3 * (g : ℝ) + 2)) hxR
      (by rw [abs_neg, abs_of_nonneg (by positivity)]) true true false
    rw [lift_rim_base] at hb
    refine hb.mono fun q hq => hV q hq.1.1 ?_ (Or.inr ?_)
    · refine lt_of_le_of_lt ?_ hx
      exact hq.2.2.trans (max_le le_rfl (by linarith [(abs_le.1 hxR).1]))
    · have h₁ := hq.1.1.2
      have h₂ := hq.1.2.2
      simp [sign] at h₁ h₂
      linarith

/-- Points with an angle less than a half turn in size are not the puncture. -/
theorem angleMap_ne_puncture {a b : ℝ} (h : |a| < Real.pi) :
    angleMap 1 (a, b) ≠ Skein.Torus.puncture := fun e => by
  rw [Skein.Torus.puncture_eq_angleMap, angleMap_one_eq_iff] at e
  obtain ⟨⟨k, hk⟩, -⟩ := e
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hk' : (-1 : ℝ) < k ∧ (k : ℝ) < 0 := by
    simp only at hk
    constructor <;> nlinarith [Real.pi_pos]
  have : -1 < k ∧ k < 0 := by exact_mod_cast hk'
  omega

/-- Points of the first axis are not the puncture. -/
theorem angleMap_axis_ne_puncture (a : ℝ) : angleMap 1 (a, 0) ≠ Skein.Torus.puncture := fun e => by
  rw [Skein.Torus.puncture_eq_angleMap, angleMap_one_eq_iff] at e
  obtain ⟨-, k, hk⟩ := e
  have : (2 * (k : ℝ) + 1) = 0 := by
    simp only at hk
    nlinarith [Real.pi_pos]
  have : 2 * k + 1 = 0 := by exact_mod_cast this
  omega

/-- Of a map of the punctured torus with the two curves on its axes, the corner of the negative
angles is joined to the base point off the two curves, in the upper front quarter, where a piece
of its diagonal runs too. -/
theorem exists_corner (hg : 0 < g) {γ η : SimpleClosedCurve (𝓡 2) (Surface g)} {u t : ℝ}
    (hγ : ∀ r, γ r = arcCurve g true hg (r + t))
    (hη : ∀ r, η r = rangeCurve g zero_lt_one hg (r + u)) (h0 : γ 0 = η 0)
    {f : Torus → Surface g} (hf : ContinuousOn f {Skein.Torus.puncture}ᶜ)
    (hinj : InjOn f {Skein.Torus.puncture}ᶜ)
    (hf₁ : ∀ r : ℝ, f (angleMap 1 (2 * Real.pi * r, 0)) = γ r)
    (hf₂ : ∀ r : ℝ, f (angleMap 1 (0, 2 * Real.pi * r)) = η (-r)) :
    ∃ δ ∈ Ioo (0 : ℝ) Real.pi,
      (∀ s ∈ Icc 0 δ, f (angleMap 1 (-s, -s)) ∈ quarter g (true, true)) ∧
      ∃ u₁ : Path (f (angleMap 1 (-δ, -δ))) (base g), ∀ r,
        u₁ r ∈ quarter g (true, true) ∩ (γ.range ∪ η.range)ᶜ := by
  obtain ⟨hc, hM⟩ := middleRadius_zero_one
  have hrγ : γ.range = (arcCurve g true hg).range := by
    ext p
    exact ⟨fun ⟨r, hr⟩ => ⟨r + t, (hγ r).symm.trans hr⟩,
      fun ⟨r, hr⟩ => ⟨r - t, (hγ _).trans ((congrArg _ (sub_add_cancel r t)).trans hr)⟩⟩
  have hrη : η.range = (rangeCurve g zero_lt_one hg).range := by
    ext p
    exact ⟨fun ⟨r, hr⟩ => ⟨r + u, (hη r).symm.trans hr⟩,
      fun ⟨r, hr⟩ => ⟨r - u, (hη _).trans ((congrArg _ (sub_add_cancel r u)).trans hr)⟩⟩
  -- the coordinates along the two curves
  have ht : arcAbscissa 0 0 = holeAbscissa 0 := by simp [arcAbscissa]
  set m := arcMiddle g 0 (holeAbscissa 0)
  set ρ := arcRadius g 0 (holeAbscissa 0) with hρd
  have hγy : ∀ r, incl (γ r) 0 = 3 ∧ incl (γ r) 1 = m + ρ * Real.cos (2 * Real.pi * (r + t)) :=
    fun r => by
    rw [hγ]
    show incl (arcBand g 0 true (r + t, 0)) 0 = 3 ∧ _
    simp [arcCurve, incl_arcBand hg, arcPoint, arcPlane, ht, sign, holeAbscissa_zero, m, ρ]
  have hηx : ∀ r, incl (η r) 0 = 3 - 3 / 2 * Real.cos (2 * Real.pi * (r + u)) ∧
      incl (η r) 1 = -(3 / 2 * Real.sin (2 * Real.pi * (r + u))) := fun r => by
    rw [hη]
    simp [incl_rangeCurve, rangePoint, rangePlane, hc, hM]
  have hρ : 0 < ρ := by
    obtain ⟨-, hab, -, -⟩ := holeEdge_lt_rim hg (abs_arcAbscissa (k := 0) 0)
    rw [ht] at hab
    rw [hρd, arcRadius]
    linarith
  have hP1 : 0 < incl (γ 0) 1 := by
    simpa [sign] using (arcCurve_coord (s := true) hg (p := γ 0) ⟨_, (hγ 0).symm⟩).2
  have hP2 : 0 < incl (γ 0) 2 := by
    rw [h0, hη]
    simp [incl_rangeCurve, rangePoint, profile_rangePlane_pos zero_lt_one hg]
  have hcu : Real.cos (2 * Real.pi * u) = 0 := by
    have e := (hγy 0).1
    rw [h0, (hηx 0).1, zero_add] at e
    linarith
  have hsu : Real.sin (2 * Real.pi * u) = -1 := by
    have e := hP1
    rw [h0, (hηx 0).2, zero_add] at e
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * u),
      sq_nonneg (Real.sin (2 * Real.pi * u) + 1)]
  have hy0 : m + ρ * Real.cos (2 * Real.pi * t) = 3 / 2 := by
    have e := (hγy 0).2
    rw [h0, (hηx 0).2] at e
    simp only [zero_add, hsu] at e
    linarith
  have hst : 0 < Real.sin (2 * Real.pi * t) := by
    have e := hP2
    rw [hγ, zero_add, show arcCurve g true hg t = arcBand g 0 true (t, 0) from rfl,
      incl_arcBand hg] at e
    simp [arcPoint, ht] at e
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos hρ.le (not_lt.1 hn)
    exact absurd e (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (by simpa [ρ] using this)
      (Real.sqrt_nonneg _)))
  -- a small square of negative angles
  set G : ℝ × ℝ → Surface g := fun s => f (angleMap 1 (-s.1, -s.2))
  have hG0 : G 0 = γ 0 := by simpa [G] using hf₁ 0
  have hne : ∀ s : ℝ × ℝ, dist s 0 < Real.pi →
      angleMap 1 (-s.1, -s.2) ≠ Skein.Torus.puncture := fun s hs => by
    rw [Prod.dist_eq, max_lt_iff] at hs
    exact angleMap_ne_puncture (by simpa [Real.dist_eq] using hs.1)
  have hGc : ContinuousOn G (ball 0 Real.pi) := by
    refine hf.comp ?_ fun s hs => hne s hs
    exact ((Skein.Torus.contMDiff_angleMap 1).continuous.comp (by fun_prop)).continuousOn
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ × ℝ), (0 < incl (G s) 1 ∧ 0 < incl (G s) 2) ∧
      0 < Real.sin (2 * Real.pi * t - s.1 / 2) ∧ dist s 0 < Real.pi := by
    have hc : ContinuousAt G 0 := hGc.continuousAt (ball_mem_nhds _ Real.pi_pos)
    have hi : ∀ i, ContinuousAt (fun s => incl (G s) i) 0 := fun i =>
      (continuous_incl_apply i).continuousAt.comp hc
    refine (((hi 1).eventually (lt_mem_nhds (by simpa [hG0] using hP1))).and
      ((hi 2).eventually (lt_mem_nhds (by simpa [hG0] using hP2)))).and
      (Eventually.and ?_ (ball_mem_nhds _ Real.pi_pos))
    have hs : ContinuousAt (fun s : ℝ × ℝ => Real.sin (2 * Real.pi * t - s.1 / 2)) 0 := by fun_prop
    exact hs.eventually (lt_mem_nhds (by simpa using hst))
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min (ε / 2) 1 with hδd
  have hδ : 0 < δ := lt_min (by linarith) one_pos
  have hδπ : δ < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi])
  have hsq : ∀ s : ℝ × ℝ, s.1 ∈ Icc 0 δ → s.2 ∈ Icc 0 δ → dist s 0 < ε := fun s h1 h2 => by
    have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_ <;> simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
    · rw [abs_of_nonneg h1.1]; linarith [h1.2]
    · rw [abs_of_nonneg h2.1]; linarith [h2.2]
  have hturn : ∀ (a : ℝ) (k : ℤ), a ∈ Ioc 0 δ → a ≠ (k : ℝ) * (2 * Real.pi) := fun a k ha e => by
    have h1 : 0 < (k : ℝ) ∧ (k : ℝ) < 1 := by
      constructor <;> nlinarith [ha.1, ha.2, Real.pi_pos]
    have : 0 < k ∧ k < 1 := by exact_mod_cast h1
    omega
  have hpre : ∀ {A : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ} {c : ℝ} {a b : ℝ × ℝ}, Convex ℝ A →
      ContinuousOn F A → (∀ s ∈ A, F s ≠ c) → a ∈ A → b ∈ A → F a < c → F b < c :=
    fun hA hF hne ha hb hac => lt_of_not_ge fun hbc => by
      obtain ⟨s, hs, e⟩ := hA.isPreconnected.intermediate_value ha hb hF ⟨hac.le, hbc⟩
      exact hne s hs e
  have hball : ∀ s : ℝ × ℝ, s.1 ∈ Icc 0 δ → s.2 ∈ Icc 0 δ → s ∈ ball 0 Real.pi :=
    fun s h1 h2 => (hεs (hsq s h1 h2)).2.2
  have hxlt : incl (G (δ, δ)) 0 < 3 := by
    refine hpre (A := Icc 0 δ ×ˢ Ioc 0 δ) (a := (0, δ)) (b := (δ, δ))
      ((convex_Icc _ _).prod (convex_Ioc _ _))
      ((continuous_incl_apply 0).comp_continuousOn (hGc.mono fun s hs =>
        hball s hs.1 (Ioc_subset_Icc_self hs.2))) (fun s hs e => ?_)
      ⟨left_mem_Icc.2 hδ.le, right_mem_Ioc.2 hδ⟩ ⟨right_mem_Icc.2 hδ.le, right_mem_Ioc.2 hδ⟩ ?_
    · obtain ⟨h1, h2⟩ := (hεs (hsq s hs.1 (Ioc_subset_Icc_self hs.2))).1
      have hm := mem_range_arcCurve hg h2.le h1.le (e.trans holeAbscissa_zero.symm)
      rw [← hrγ] at hm
      obtain ⟨r, hr⟩ := hm
      rw [← hf₁] at hr
      obtain ⟨-, k, hk⟩ := angleMap_one_eq_iff.1 (hinj
        (fun hp => angleMap_axis_ne_puncture _ (mem_singleton_iff.1 hp))
        (hne s (hball s hs.1 (Ioc_subset_Icc_self hs.2))) hr)
      exact hturn s.2 k hs.2 (by simp only at hk; linarith)
    · have e : G (0, δ) = η (δ / (2 * Real.pi)) := by
        have := hf₂ (-(δ / (2 * Real.pi)))
        rw [neg_neg] at this
        rw [← this]
        simp only [G, neg_zero]
        congr 2
        field_simp
      simp only [Function.comp_apply]
      rw [e, (hηx _).1, mul_add, Real.cos_add, hcu, hsu,
        show 2 * Real.pi * (δ / (2 * Real.pi)) = δ by field_simp]
      nlinarith [Real.sin_pos_of_pos_of_lt_pi hδ hδπ]
  have hdlt : 9 / 4 < (incl (G (δ, δ)) 0 - 3) ^ 2 + incl (G (δ, δ)) 1 ^ 2 := by
    suffices -((incl (G (δ, δ)) 0 - 3) ^ 2 + incl (G (δ, δ)) 1 ^ 2) < -(9 / 4) by linarith
    refine hpre (A := Ioc 0 δ ×ˢ Icc 0 δ) (a := (δ, 0)) (b := (δ, δ))
      (F := fun s => -((incl (G s) 0 - 3) ^ 2 + incl (G s) 1 ^ 2))
      ((convex_Ioc _ _).prod (convex_Icc _ _)) ?_ (fun s hs e => ?_)
      ⟨right_mem_Ioc.2 hδ, left_mem_Icc.2 hδ.le⟩ ⟨right_mem_Ioc.2 hδ, right_mem_Icc.2 hδ.le⟩ ?_
    · have hcG : ∀ i, ContinuousOn (fun s => incl (G s) i) (Ioc 0 δ ×ˢ Icc 0 δ) := fun i =>
        (continuous_incl_apply i).comp_continuousOn
          (hGc.mono fun s hs => hball s (Ioc_subset_Icc_self hs.1) hs.2)
      exact ((((hcG 0).sub continuousOn_const).pow 2).add ((hcG 1).pow 2)).neg
    · obtain ⟨h1, h2⟩ := (hεs (hsq s (Ioc_subset_Icc_self hs.1) hs.2)).1
      have hm := mem_range_rangeCurve hg h2.le h1.le (by linarith)
      rw [← hrη] at hm
      obtain ⟨r, hr⟩ := hm
      have h2' := hf₂ (-r)
      rw [neg_neg] at h2'
      rw [← h2'] at hr
      obtain ⟨⟨k, hk⟩, -⟩ := angleMap_one_eq_iff.1 (hinj
        (fun hp => angleMap_ne_puncture (by simpa using Real.pi_pos) (mem_singleton_iff.1 hp))
        (hne s (hball s (Ioc_subset_Icc_self hs.1) hs.2)) hr)
      exact hturn s.1 k hs.1 (by simp only at hk; linarith)
    · have e : G (δ, 0) = γ (-(δ / (2 * Real.pi))) := by
        rw [← hf₁]
        simp only [G, neg_zero]
        congr 2
        field_simp
      simp only [e, (hγy _).1, (hγy _).2]
      have hδ' := (hεs (hsq (δ, 0) ⟨hδ.le, le_rfl⟩ ⟨le_rfl, hδ.le⟩)).2.1
      have hcos : Real.cos (2 * Real.pi * t) <
          Real.cos (2 * Real.pi * (-(δ / (2 * Real.pi)) + t)) := by
        rw [show 2 * Real.pi * (-(δ / (2 * Real.pi)) + t) = 2 * Real.pi * t - δ by
          field_simp; ring]
        have e2 := Real.cos_sub_cos (2 * Real.pi * t - δ) (2 * Real.pi * t)
        rw [show (2 * Real.pi * t - δ + 2 * Real.pi * t) / 2 = 2 * Real.pi * t - δ / 2 by ring,
          show (2 * Real.pi * t - δ - 2 * Real.pi * t) / 2 = -(δ / 2) by ring, Real.sin_neg] at e2
        nlinarith [Real.sin_pos_of_pos_of_lt_pi (show 0 < δ / 2 by linarith)
          (show δ / 2 < Real.pi by linarith)]
      nlinarith [mul_lt_mul_of_pos_left hcos hρ]
  obtain ⟨hy, hz⟩ := (hεs (hsq (δ, δ) ⟨hδ.le, le_rfl⟩ ⟨hδ.le, le_rfl⟩)).1
  refine ⟨δ, ⟨hδ, hδπ⟩, fun s hs => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := (hεs (hsq (s, s) hs hs)).1
    exact ⟨by simpa [sign] using h1.le, by simpa [sign] using h2.le⟩
  · obtain ⟨u₁, hu₁⟩ := joinedIn_outside hg hz.le hy.le hxlt hdlt
    exact ⟨u₁, fun r => by rw [hrγ, hrη]; exact hu₁ r⟩

end Canon.StandardSurface

end
