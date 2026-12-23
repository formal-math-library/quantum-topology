/-
The parity of the meetings of two arcs of the triangle with common ends.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.ChordCrossing.Parity
import Canon.Lemmas.QuantumTrace.SLn.Classical.ChordCrossing.SideSign
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Arcs with common ends

Two arcs of a triangle with a common end, at which their velocities into the triangle are
independent, keep their meetings when the end of the first is pushed along the side in the
direction given by the sign of the crossing of these velocities.  So the parity of the meetings is
given by the ends, a common end being compared by that sign.

## Main statement

* `Surface.ncard_arcMeetings_eq_sum_tieBit`.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace Surface

/-- The direction along the side `k`, from the vertex `k` to the vertex `k + 1`. -/
def sideDir (k : Fin 3) : Fin 3 → ℝ := Pi.single (k + 1) 1 - Pi.single k 1

/-- The comparison of two ends, the sign `D` deciding at a common point. -/
def tieBit {F : Type*} (f : F) (p q : Fin 3 × ℝ) (D : ℝ) : ZMod 2 :=
  if p = q then (if D < 0 then 1 else 0) else endLT ((f, p.1), p.2) ((f, q.1), q.2)

/-- The direction of side `k` is `1` at `k + 1`, `0` at `k + 2` and `-1` at `k`. -/
private theorem sideDir_apply (k : Fin 3) :
    sideDir k (k + 1) = 1 ∧ sideDir k (k + 2) = 0 ∧ sideDir k k = -1 := by
  fin_cases k <;> simp [sideDir]

/-- The coordinates of a side direction add up to zero. -/
private theorem sum_sideDir (k : Fin 3) : sideDir k 0 + sideDir k 1 + sideDir k 2 = 0 := by
  fin_cases k <;> simp [sideDir]

/-- Each coordinate of a side direction has absolute value at most one. -/
private theorem abs_sideDir_le (k i : Fin 3) : |sideDir k i| ≤ 1 := by
  fin_cases k <;> fin_cases i <;> simp [sideDir]

/-- Moving along the side by `δ` adds `δ` to the parameter. -/
private theorem sideAt_add_smul_sideDir (k : Fin 3) (t δ : ℝ) :
    sideAt k t + δ • sideDir k = sideAt k (t + δ) := by
  funext i
  fin_cases k <;> fin_cases i <;> simp [sideAt, sideDir] <;> ring

/-- Near a common end the pushed first arc misses the second. -/
private theorem exists_pos_ne_of_tie {u v : ℝ → Fin 3 → ℝ} {k : Fin 3} {a b : Fin 3 → ℝ}
    (hu : HasDerivWithinAt u a (Icc 0 1) 0) (hv : HasDerivWithinAt v b (Icc 0 1) 0)
    (hum : ∀ s ∈ Icc (0 : ℝ) 1, u s ∈ idealTriangle)
    (hvm : ∀ s ∈ Icc (0 : ℝ) 1, v s ∈ idealTriangle) (h0 : u 0 = v 0) (hk : u 0 (k + 2) = 0)
    (hD : sideDet a b ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ δ : ℝ, 0 < δ * sideDet a b → ∀ θ ∈ Ioc 0 r, ∀ s ∈ Ioc 0 r,
      ∀ c ∈ Icc (0 : ℝ) 1, u θ + (δ * c) • sideDir k ≠ v s := by
  have hne : ∀ {w : ℝ → Fin 3 → ℝ} {d : Fin 3 → ℝ}, HasDerivWithinAt w d (Icc 0 1) 0 →
      Tendsto (slope w 0) (𝓝[>] 0) (𝓝 d) := by
    intro w d hw
    have h1 := hasDerivWithinAt_iff_tendsto_slope.1 hw
    refine h1.mono_left ?_
    rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one' ℝ)]
    exact nhdsWithin_mono _ fun x hx => ⟨⟨hx.1.le, hx.2⟩, hx.1.ne'⟩
  have hlim : Tendsto (fun z : ℝ × ℝ => sideDet (slope u 0 z.1) (slope v 0 z.2))
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (sideDet a b)) := by
    have hc : Continuous fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => sideDet z.1 z.2 := by
      unfold sideDet
      fun_prop
    exact (hc.tendsto (a, b)).comp (((hne hu).comp tendsto_fst).prodMk_nhds
      ((hne hv).comp tendsto_snd))
  have hev : ∀ᶠ z in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)),
      0 < sideDet a b * sideDet (slope u 0 z.1) (slope v 0 z.2) :=
    (hlim.const_mul (sideDet a b)).eventually (lt_mem_nhds (mul_self_pos.2 hD))
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 hev
  obtain ⟨r₁, hr₁, hr₁'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hP
  obtain ⟨r₂, hr₂, hr₂'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hQ
  refine ⟨min 1 (min r₁ r₂), lt_min one_pos (lt_min hr₁ hr₂), min_le_left _ _,
    fun δ hδ θ hθ s hs c hc he => ?_⟩
  have hθ1 : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.trans (min_le_left _ _)⟩
  have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans (min_le_left _ _)⟩
  have hpos := hPQ (hr₁' ⟨hθ.1, hθ.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩)
    (hr₂' ⟨hs.1, hs.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩)
  obtain ⟨-, hsum0⟩ := idealTriangle_coords (hum 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨hnn, hsumθ⟩ := idealTriangle_coords (hum θ hθ1)
  have hΔ : sideDet (u θ - u 0) (v s - v 0) =
      θ * s * sideDet (slope u 0 θ) (slope v 0 s) := by
    have hθ0 := hθ.1.ne'
    have hs0 := hs.1.ne'
    simp only [sideDet, slope_def_module, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sub_zero]
    field_simp
  rw [← he, ← h0] at hΔ
  obtain ⟨hd1, hd2, -⟩ := sideDir_apply k
  have hs1' : (u θ - u 0) 0 + (u θ - u 0) 1 + (u θ - u 0) 2 = 0 := by
    simp only [Pi.sub_apply]; linarith
  have hs2' : (u θ + (δ * c) • sideDir k - u 0) 0 + (u θ + (δ * c) • sideDir k - u 0) 1 +
      (u θ + (δ * c) • sideDir k - u 0) 2 = 0 := by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hsumθ - hsum0 + δ * c * sum_sideDir k
  rw [sideDet_eq hs1' hs2' k] at hΔ
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd1, hd2, hk] at hΔ
  have hL := mul_pos (mul_pos hθ.1 hs.1) hpos
  have hR := mul_nonneg (mul_nonneg hδ.le hc.1) (hnn (k + 2))
  have e : θ * s * (sideDet a b * sideDet (slope u 0 θ) (slope v 0 s)) =
      -(δ * sideDet a b * c * u θ (k + 2)) := by linear_combination -(sideDet a b) * hΔ
  linarith

/-- The bump `max 0 (1 - 2 θ / η)`. -/
private def bump (η θ : ℝ) : ℝ := max 0 (1 - 2 * θ / η)

/-- The bump takes values between `0` and `1` at nonnegative arguments. -/
private theorem bump_mem {η θ : ℝ} (hη : 0 < η) (hθ : 0 ≤ θ) : bump η θ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by
    have : 0 ≤ 2 * θ / η := by positivity
    linarith)⟩

/-- The bump vanishes from `η / 2` on. -/
private theorem bump_eq_zero {η θ : ℝ} (hη : 0 < η) (hθ : η / 2 ≤ θ) : bump η θ = 0 := by
  refine max_eq_left ?_
  have : 1 ≤ 2 * θ / η := by rw [le_div_iff₀ hη]; linarith
  linarith

/-- The parameter counted from the end `i`. -/
private def fromEnd (i : Fin 2) (θ : ℝ) : ℝ := if i = 0 then θ else 1 - θ

/-- **Crossing parity with common ends.**  Two arcs, transversal where they meet, with independent
velocities into the triangle at their common ends, meet at a number of points congruent to the
number of increasing pairs of ends, common ends being compared by the sign of the velocities. -/
theorem ncard_arcMeetings_eq_sum_tieBit {F : Type*} (f : F) {u v : ℝ → Fin 3 → ℝ}
    {p q : Fin 2 → Fin 3 × ℝ} (hu : IsTriangleArc u (p 0) (p 1)) (hv : IsTriangleArc v (q 0) (q 1))
    (hp : p 0 ≠ p 1) (hq : q 0 ≠ q 1) (htr : IsArcTransversal u v) {a b : Fin 2 → Fin 3 → ℝ}
    (ha : ∀ i, HasDerivWithinAt (fun θ => u (if i = 0 then θ else 1 - θ)) (a i) (Icc 0 1) 0)
    (hb : ∀ i, HasDerivWithinAt (fun θ => v (if i = 0 then θ else 1 - θ)) (b i) (Icc 0 1) 0)
    (htie : ∀ i j, p i = q j → sideDet (a i) (b j) ≠ 0) :
    (arcMeetings u v).Finite ∧ ((arcMeetings u v).ncard : ZMod 2) =
      ∑ i, ∑ j, tieBit f (p i) (q j) (sideDet (a i) (b j)) := by
  classical
  have hfe : ∀ i : Fin 2, ∀ θ : ℝ, fromEnd i θ = if i = 0 then θ else 1 - θ := fun i θ => rfl
  have hfmem : ∀ (i : Fin 2) {θ : ℝ}, θ ∈ Icc (0 : ℝ) 1 → fromEnd i θ ∈ Icc (0 : ℝ) 1 := by
    intro i θ hθ
    rw [hfe]
    split_ifs
    exacts [hθ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩]
  set X : Fin 2 → Fin 3 → ℝ := fun i => sideAt (p i).1 (p i).2 with hX
  have hpσ : ∀ i, (p i).2 ∈ Ioo (0 : ℝ) 1 := by
    intro i; fin_cases i
    exacts [hu.start_mem, hu.stop_mem]
  have hqσ : ∀ j, (q j).2 ∈ Ioo (0 : ℝ) 1 := by
    intro j; fin_cases j
    exacts [hv.start_mem, hv.stop_mem]
  have hu0 : ∀ i, u (fromEnd i 0) = X i := by
    intro i; fin_cases i
    · simpa [hfe, hX] using hu.start
    · simpa [hfe, hX] using hu.stop
  have hv0 : ∀ j, v (fromEnd j 0) = sideAt (q j).1 (q j).2 := by
    intro j; fin_cases j
    · simpa [hfe] using hv.start
    · simpa [hfe] using hv.stop
  -- a boundary point determines its side and position
  have hside : ∀ {x y : Fin 3 × ℝ}, x.2 ∈ Ioo (0 : ℝ) 1 → y.2 ∈ Ioo (0 : ℝ) 1 →
      sideAt x.1 x.2 = sideAt y.1 y.2 → x = y := by
    intro x y hx hy he
    have hm := sideAt_mem x.1 hx.1 hx.2
    have hab : x.1 = y.1 := side_unique hm (sideAt_add_two _ _)
      ((congrFun he _).trans (sideAt_add_two _ _))
    refine Prod.ext hab ?_
    have h := congrFun he (x.1 + 1)
    rwa [sideAt_add_one, hab, sideAt_add_one] at h
  have hqinj : ∀ {j j'}, q j = q j' → j = j' := by
    intro j j' h
    fin_cases j <;> fin_cases j'
    exacts [rfl, absurd h hq, absurd h.symm hq, rfl]
  -- the direction in which an end is pushed
  let e : Fin 2 → ℝ := fun i =>
    if h : ∃ j, p i = q j then (if 0 < sideDet (a i) (b h.choose) then 1 else -1) else 0
  have he_tie : ∀ i j, p i = q j → (e i = 1 ∨ e i = -1) ∧ 0 < e i * sideDet (a i) (b j) := by
    intro i j hij
    have h : ∃ j, p i = q j := ⟨j, hij⟩
    have hj : h.choose = j := hqinj (h.choose_spec.symm.trans hij)
    simp only [e, dif_pos h, hj]
    rcases lt_or_gt_of_ne (htie i j hij) with h1 | h1
    · rw [if_neg h1.not_gt]
      exact ⟨Or.inr rfl, by linarith⟩
    · rw [if_pos h1]
      exact ⟨Or.inl rfl, by linarith⟩
  have he_le : ∀ i, |e i| ≤ 1 := by
    intro i
    by_cases h : ∃ j, p i = q j
    · obtain ⟨j, hj⟩ := h
      rcases (he_tie i j hj).1 with h1 | h1 <;> simp [h1]
    · rw [show e i = 0 from dif_neg h, abs_zero]
      exact zero_le_one
  have he_zero : ∀ i, (∀ j, p i ≠ q j) → e i = 0 := fun i h => dif_neg (not_exists.2 h)
  -- the margins of the ends
  set μ : Fin 2 → ℝ := fun i => min (p i).2 (1 - (p i).2) with hμ
  have hμpos : ∀ i, 0 < μ i := fun i => lt_min (hpσ i).1 (by linarith [(hpσ i).2])
  -- the first arc stays near its end, the second keeps away from a common end
  have hwin : ∀ i, ∃ η d : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ 0 < d ∧
      (∀ θ ∈ Icc 0 η, dist (u (fromEnd i θ)) (X i) < μ i / 2) ∧
      ∀ δ : ℝ, 0 < δ → δ < d → ∀ θ ∈ Ioc 0 η, ∀ c ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1,
        (∃ j, p i = q j) → u (fromEnd i θ) + (δ * e i * c) • sideDir (p i).1 ≠ v s := by
    intro i
    have huc : ContinuousWithinAt (fun θ => u (fromEnd i θ)) (Icc 0 1) 0 :=
      (ha i).continuousWithinAt
    have hnear : ∀ ρ > 0, ∃ η > 0, η ≤ 1 / 4 ∧ ∀ θ ∈ Icc 0 η, dist (u (fromEnd i θ)) (X i) < ρ := by
      intro ρ hρ
      obtain ⟨η, hη, hη'⟩ := Metric.continuousWithinAt_iff.1 huc ρ hρ
      refine ⟨min (η / 2) (1 / 4), lt_min (half_pos hη) (by norm_num), min_le_right _ _,
        fun θ hθ => ?_⟩
      have h1 := hθ.2.trans (min_le_left _ _)
      have h2 := hθ.2.trans (min_le_right _ _)
      have h3 := hη' ⟨hθ.1, by linarith⟩ (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ.1]; linarith)
      rwa [hu0] at h3
    obtain ⟨η₀, hη₀, hη₀', hη₀d⟩ := hnear (μ i / 2) (half_pos (hμpos i))
    by_cases htie' : ∃ j, p i = q j
    swap
    · exact ⟨η₀, 1, hη₀, hη₀', one_pos, hη₀d,
        fun _ _ _ _ _ _ _ _ _ h => absurd h htie'⟩
    obtain ⟨j, hij⟩ := htie'
    obtain ⟨r, hr, hr1, hloc⟩ := exists_pos_ne_of_tie (ha i) (hb j)
      (fun s hs => hu.mem _ (hfmem i hs)) (fun s hs => hv.mem _ (hfmem j hs))
      (k := (p i).1) ((hu0 i).trans (by rw [hX]; simp only [hij]; exact (hv0 j).symm))
      (show u (fromEnd i 0) _ = 0 by rw [hu0, hX]; exact sideAt_add_two _ _) (htie i j hij)
    -- away from the end the second arc has a distance from the point
    have hvc : ContinuousOn (fun s => dist (v (fromEnd j s)) (X i)) (Icc r 1) := by
      refine continuous_dist.comp_continuousOn (ContinuousOn.prodMk ?_ continuousOn_const)
      refine hv.continuousOn.comp ?_ fun s hs => hfmem j ⟨hr.le.trans hs.1, hs.2⟩
      unfold fromEnd
      split_ifs <;> fun_prop
    obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hr1) hvc
    have hρ : 0 < dist (v (fromEnd j s₀)) (X i) := by
      refine dist_pos.2 fun heq => ?_
      rcases hs₀.2.eq_or_lt with h1 | h1
      · obtain ⟨j', hj', hne⟩ : ∃ j', fromEnd j s₀ = fromEnd j' 0 ∧ j' ≠ j := by
          fin_cases j
          · exact ⟨1, by simp [hfe, h1], by decide⟩
          · exact ⟨0, by simp [hfe, h1], by decide⟩
        rw [hj', hv0] at heq
        exact hne (hqinj ((hside (hqσ j') (hpσ i) heq).trans hij))
      · have hmem : fromEnd j s₀ ∈ Ioo (0 : ℝ) 1 := by
          rw [hfe]
          split_ifs
          exacts [⟨hr.trans_le hs₀.1, h1⟩, ⟨by linarith, by linarith [hr.trans_le hs₀.1]⟩]
        have := hv.pos _ hmem ((p i).1 + 2)
        rw [heq, hX] at this
        simp at this
    obtain ⟨η₁, hη₁, -, hη₁d⟩ := hnear (dist (v (fromEnd j s₀)) (X i) / 2) (half_pos hρ)
    refine ⟨min η₀ (min η₁ r), dist (v (fromEnd j s₀)) (X i) / 2,
      lt_min hη₀ (lt_min hη₁ hr), (min_le_left _ _).trans hη₀', half_pos hρ,
      fun θ hθ => hη₀d θ ⟨hθ.1, hθ.2.trans (min_le_left _ _)⟩, ?_⟩
    intro δ hδ hδd θ hθ c hc s hs _ heq
    -- the parameter of the second arc counted from the common end
    obtain ⟨s', hs', hss⟩ : ∃ s' ∈ Ioo (0 : ℝ) 1, fromEnd j s' = s := by
      rcases eq_or_ne j 0 with rfl | hj
      · exact ⟨s, hs, by simp [hfe]⟩
      · exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp [hfe, hj]⟩
    rw [← hss] at heq
    rcases le_or_gt s' r with h1 | h1
    · refine hloc (δ * e i) ?_ θ ⟨hθ.1, hθ.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
        s' ⟨hs'.1, h1⟩ c hc heq
      rw [mul_assoc]
      exact mul_pos hδ (he_tie i j hij).2
    · have h2 := hη₁d θ ⟨hθ.1.le, hθ.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
      have h3 : dist (u (fromEnd i θ) + (δ * e i * c) • sideDir (p i).1) (u (fromEnd i θ)) ≤ δ := by
        refine (dist_pi_le_iff hδ.le).2 fun l => ?_
        rw [Real.dist_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
          abs_of_pos hδ, abs_of_nonneg hc.1]
        calc δ * |e i| * c * |sideDir (p i).1 l| ≤ δ * 1 * 1 * 1 := by
              gcongr
              all_goals first
                | exact he_le i
                | exact hc.1
                | exact hc.2
                | exact abs_sideDir_le _ _
          _ = δ := by ring
      have h4 : dist (v (fromEnd j s₀)) (X i) ≤ dist (v (fromEnd j s')) (X i) :=
        hmin ⟨h1.le, hs'.2.le⟩
      rw [heq] at h3
      have h5 := dist_triangle (v (fromEnd j s')) (u (fromEnd i θ)) (X i)
      linarith
  choose η d hη hη4 hd hnear hmiss using hwin
  -- a small size
  obtain ⟨ε, hε, hεd, hεμ, hεq, hεp⟩ : ∃ ε : ℝ, 0 < ε ∧ (∀ i, ε < d i) ∧
      (∀ i, ε < μ i / 2) ∧ (∀ i j, (p i).2 ≠ (q j).2 → ε < |(p i).2 - (q j).2|) ∧
      ((p 0).2 ≠ (p 1).2 → 2 * ε < |(p 0).2 - (p 1).2|) := by
    have small : ∀ {x : ℝ}, 0 < x → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < x := fun hx =>
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hx)
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ (∀ i, ε < d i) ∧
        (∀ i, ε < μ i / 2) ∧ (∀ i j, (p i).2 ≠ (q j).2 → ε < |(p i).2 - (q j).2|) ∧
        ((p 0).2 ≠ (p 1).2 → 2 * ε < |(p 0).2 - (p 1).2|) := by
      refine (eventually_mem_nhdsWithin).and ((eventually_all.2 fun i => small (hd i)).and
        ((eventually_all.2 fun i => small (half_pos (hμpos i))).and
          ((eventually_all.2 fun i => eventually_all.2 fun j => ?_).and ?_)))
      · by_cases h : (p i).2 = (q j).2
        · exact Eventually.of_forall fun _ h' => absurd h h'
        · exact (small (abs_pos.2 (sub_ne_zero.2 h))).mono fun _ h' _ => h'
      · by_cases h : (p 0).2 = (p 1).2
        · exact Eventually.of_forall fun _ h' => absurd h h'
        · exact (small (half_pos (abs_pos.2 (sub_ne_zero.2 h)))).mono fun _ h' _ => by linarith
    exact h1.exists
  -- the pushed arc
  let w : ℝ → Fin 3 → ℝ := fun θ => u θ + (ε * e 0 * bump (η 0) θ) • sideDir (p 0).1 +
    (ε * e 1 * bump (η 1) (1 - θ)) • sideDir (p 1).1
  let p' : Fin 2 → Fin 3 × ℝ := fun i => ((p i).1, (p i).2 + ε * e i)
  have hwe : ∀ i, ∀ θ ∈ Icc 0 (η i), w (fromEnd i θ) =
      u (fromEnd i θ) + (ε * e i * bump (η i) θ) • sideDir (p i).1 := by
    intro i θ hθ
    fin_cases i
    · have : bump (η 1) (1 - θ) = 0 :=
        bump_eq_zero (hη 1) (by have := hθ.2; linarith [hη4 1, hη4 0, show θ ≤ η 0 from this])
      simp [w, hfe, this]
    · have : bump (η 0) (1 - θ) = 0 :=
        bump_eq_zero (hη 0) (by have := hθ.2; linarith [hη4 1, hη4 0, show θ ≤ η 1 from this])
      simp [w, hfe, this]
  have hwu : ∀ θ, η 0 / 2 ≤ θ → θ ≤ 1 - η 1 / 2 → w θ = u θ := by
    intro θ h1 h2
    simp [w, bump_eq_zero (hη 0) h1, bump_eq_zero (hη 1) (show η 1 / 2 ≤ 1 - θ by linarith)]
  have hcover : ∀ θ ∈ Icc (0 : ℝ) 1, (η 0 / 2 < θ ∧ θ < 1 - η 1 / 2) ∨
      ∃ i, ∃ θ' ∈ Icc 0 (η i), fromEnd i θ' = θ := by
    intro θ hθ
    by_cases h1 : θ ≤ η 0 / 2
    · exact Or.inr ⟨0, θ, ⟨hθ.1, by linarith [hη 0]⟩, by simp [hfe]⟩
    by_cases h2 : 1 - η 1 / 2 ≤ θ
    · exact Or.inr ⟨1, 1 - θ, ⟨by linarith [hθ.2], by linarith [hη 1]⟩, by simp [hfe]⟩
    exact Or.inl ⟨not_le.1 h1, not_le.1 h2⟩
  have hwpos : ∀ i, ∀ θ ∈ Icc 0 (η i),
      (∀ l, l ≠ (p i).1 + 2 → 0 < w (fromEnd i θ) l) ∧
      w (fromEnd i θ) ((p i).1 + 2) = u (fromEnd i θ) ((p i).1 + 2) ∧
      w (fromEnd i θ) 0 + w (fromEnd i θ) 1 + w (fromEnd i θ) 2 = 1 := by
    intro i θ hθ
    rw [hwe i θ hθ]
    have hb' := bump_mem (hη i) hθ.1
    refine ⟨fun l hl => ?_, by simp [(sideDir_apply (p i).1).2.1], ?_⟩
    · have h1 := (dist_le_pi_dist (u (fromEnd i θ)) (X i) l).trans_lt (hnear i θ hθ)
      rw [Real.dist_eq, abs_lt] at h1
      have hX' : μ i ≤ X i l := by
        simp only [hX, hμ]
        unfold sideAt
        rw [if_neg hl]
        split_ifs
        exacts [min_le_left _ _, min_le_right _ _]
      have h2 : |ε * e i * bump (η i) θ * sideDir (p i).1 l| ≤ ε := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε, abs_of_nonneg hb'.1]
        calc ε * |e i| * bump (η i) θ * |sideDir (p i).1 l| ≤ ε * 1 * 1 * 1 := by
              gcongr
              all_goals first
                | exact he_le i
                | exact hb'.1
                | exact hb'.2
                | exact abs_sideDir_le _ _
          _ = ε := by ring
      have h3 := (abs_le.1 h2).1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hεμ i, h1.1]
    · have hs := (idealTriangle_coords (hu.mem (fromEnd i θ)
        (hfmem i ⟨hθ.1, hθ.2.trans ((hη4 i).trans (by norm_num))⟩))).2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hs + ε * e i * bump (η i) θ * sum_sideDir (p i).1
  have hend : ∀ i, w (fromEnd i 0) = sideAt (p' i).1 (p' i).2 := by
    intro i
    rw [hwe i 0 ⟨le_rfl, (hη i).le⟩, hu0]
    have : bump (η i) 0 = 1 := by simp [bump]
    rw [this, mul_one]
    exact sideAt_add_smul_sideDir _ _ _
  have hp'σ : ∀ i, (p' i).2 ∈ Ioo (0 : ℝ) 1 := by
    intro i
    have h1 : |ε * e i| ≤ ε := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le (he_le i)
    have h2 := abs_le.1 h1
    have h3 := hεμ i
    have h4 := hμpos i
    simp only [hμ] at h3 h4
    constructor <;> simp only [p'] <;>
      linarith [min_le_left (p i).2 (1 - (p i).2), min_le_right (p i).2 (1 - (p i).2)]
  have hw : IsTriangleArc w (p' 0) (p' 1) := by
    refine ⟨?_, fun θ hθ => ?_, fun θ hθ l => ?_, by simpa [hfe] using hend 0,
      by simpa [hfe] using hend 1, hp'σ 0, hp'σ 1⟩
    · have hcb : ∀ η, Continuous fun θ : ℝ => bump η θ := fun η => by
        unfold bump
        fun_prop
      exact (hu.continuousOn.add (((continuous_const.mul (hcb _)).smul
        continuous_const).continuousOn)).add (((continuous_const.mul ((hcb _).comp
        (continuous_const.sub continuous_id))).smul continuous_const).continuousOn)
    · rcases hcover θ hθ with ⟨h1, h2⟩ | ⟨i, θ', hθ', rfl⟩
      · rw [hwu θ h1.le h2.le]
        exact hu.mem θ hθ
      obtain ⟨h1, h2, h3⟩ := hwpos i θ' hθ'
      have hnn := (idealTriangle_coords (hu.mem _ hθ)).1 ((p i).1 + 2)
      refine mem_idealTriangle_iff.2 ⟨fun l => ?_, by simpa [Fin.sum_univ_three] using h3,
        fun l => ?_⟩
      · by_cases hl : l = (p i).1 + 2
        · rw [hl, h2]; exact hnn
        · exact (h1 l hl).le
      · have hA := h1 (p i).1 (by generalize (p i).1 = A; revert A; decide)
        have hB := h1 ((p i).1 + 1) (by generalize (p i).1 = A; revert A; decide)
        have hC : 0 ≤ w (fromEnd i θ') ((p i).1 + 2) := h2 ▸ hnn
        generalize (p i).1 = A at hA hB hC
        fin_cases A <;> fin_cases l <;> simp at hA hB hC ⊢ <;> linarith
    · rcases hcover θ (Ioo_subset_Icc_self hθ) with ⟨h1, h2⟩ | ⟨i, θ', hθ', rfl⟩
      · rw [hwu θ h1.le h2.le]
        exact hu.pos θ hθ l
      by_cases hl : l = (p i).1 + 2
      · rw [hl, (hwpos i θ' hθ').2.1]
        exact hu.pos _ hθ _
      · exact (hwpos i θ' hθ').1 l hl
  -- no meeting is changed
  have hkeep : ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, (w θ = v s ∨ u θ = v s) →
      w =ᶠ[𝓝 θ] u := by
    intro θ hθ s hs he
    have key : ∀ i, (∀ j, p i ≠ q j) ∨ ¬ ∃ θ' ∈ Ioc 0 (η i), fromEnd i θ' = θ := by
      intro i
      by_cases hi : ∃ j, p i = q j
      swap
      · exact Or.inl fun j hj => hi ⟨j, hj⟩
      refine Or.inr fun ⟨θ', hθ', hθθ⟩ => ?_
      subst hθθ
      rcases he with he | he
      · exact hmiss i ε hε (hεd i) θ' hθ' _ (bump_mem (hη i) hθ'.1.le) s hs hi
          (hwe i θ' ⟨hθ'.1.le, hθ'.2⟩ ▸ he)
      · exact hmiss i ε hε (hεd i) θ' hθ' 0 (left_mem_Icc.2 zero_le_one) s hs hi (by simpa using he)
    have h0 : ∀ᶠ x in 𝓝 θ, (ε * e 0 * bump (η 0) x) = 0 := by
      rcases key 0 with h | h
      · exact Eventually.of_forall fun x => by rw [he_zero 0 h]; ring
      · have hlt : η 0 < θ := by
          by_contra hle
          exact h ⟨θ, ⟨hθ.1, not_lt.1 hle⟩, by simp [hfe]⟩
        filter_upwards [Ioi_mem_nhds hlt] with x hx
        rw [bump_eq_zero (hη 0) (by linarith [hη 0, show η 0 < x from hx]), mul_zero]
    have h1 : ∀ᶠ x in 𝓝 θ, (ε * e 1 * bump (η 1) (1 - x)) = 0 := by
      rcases key 1 with h | h
      · exact Eventually.of_forall fun x => by rw [he_zero 1 h]; ring
      · have hlt : θ < 1 - η 1 := by
          by_contra hle
          exact h ⟨1 - θ, ⟨by linarith [hθ.2], by linarith [not_lt.1 hle]⟩, by simp [hfe]⟩
        filter_upwards [Iio_mem_nhds hlt] with x hx
        rw [bump_eq_zero (hη 1) (by linarith [hη 1, show x < 1 - η 1 from hx]), mul_zero]
    filter_upwards [h0, h1] with x hx0 hx1
    simp [w, hx0, hx1]
  have hmeet : arcMeetings u v = arcMeetings w v := by
    ext z
    refine ⟨fun h => ⟨h.1, h.2.1, ?_⟩, fun h => ⟨h.1, h.2.1, ?_⟩⟩
    · exact (hkeep _ h.1 _ h.2.1 (Or.inr h.2.2)).self_of_nhds.trans h.2.2
    · exact (hkeep _ h.1 _ h.2.1 (Or.inl h.2.2)).self_of_nhds.symm.trans h.2.2
  have htr' : IsArcTransversal w v := by
    intro θ hθ s hs he
    have hev := hkeep θ hθ s hs (Or.inl he)
    obtain ⟨a', b', ha', hb', hab⟩ := htr θ hθ s hs (hev.self_of_nhds.symm.trans he)
    exact ⟨a', b', ha'.congr_of_eventuallyEq hev, hb', hab⟩
  have hpq : ∀ i j, p' i ≠ q j := by
    intro i j heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [p'] at h1 h2
    by_cases h : (p i).2 = (q j).2
    · rcases (he_tie i j (Prod.ext h1 h)).1 with h3 | h3 <;> rw [h3] at h2 <;> linarith
    · have h3 := hεq i j h
      have h4 : |ε * e i| ≤ ε := by
        rw [abs_mul, abs_of_pos hε]
        exact mul_le_of_le_one_right hε.le (he_le i)
      rw [show (p i).2 - (q j).2 = -(ε * e i) by linarith, abs_neg] at h3
      linarith
  have hp' : p' 0 ≠ p' 1 := by
    intro heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [p'] at h1 h2
    have h3 := hεp fun h => hp (Prod.ext h1 h)
    rw [show (p 0).2 - (p 1).2 = ε * e 1 - ε * e 0 by linarith, ← mul_sub, abs_mul,
      abs_of_pos hε] at h3
    nlinarith [abs_sub (e 1) (e 0), he_le 0, he_le 1]
  have hnd : [p' 0, p' 1, q 0, q 1].Nodup := by
    simp [hp', hpq 0 0, hpq 0 1, hpq 1 0, hpq 1 1, hq]
  obtain ⟨hfin, hcount⟩ := ncard_arcMeetings_eq_crossParity f hw hv hnd htr'
  refine ⟨hmeet ▸ hfin, ?_⟩
  rw [hmeet, hcount]
  have hbit : ∀ i j, endLT ((f, (p' i).1), (p' i).2) ((f, (q j).1), (q j).2) =
      tieBit f (p i) (q j) (sideDet (a i) (b j)) := by
    intro i j
    unfold tieBit
    by_cases hij : p i = q j
    · rw [if_pos hij, show (p' i).1 = (q j).1 from (congrArg Prod.fst hij : (p i).1 = (q j).1),
        endLT_self_side]
      have h2 : (q j).2 = (p i).2 := (congrArg Prod.snd hij).symm
      have hpos := (he_tie i j hij).2
      rcases (he_tie i j hij).1 with h3 | h3 <;> simp only [p', h2, h3] at hpos ⊢
      · rw [if_neg (by linarith), if_neg (by linarith)]
      · rw [if_pos (by linarith), if_pos (by linarith)]
    · rw [if_neg hij]
      by_cases h1 : (p i).1 = (q j).1
      · rw [show (p' i).1 = (q j).1 from h1, endLT_self_side, endLT_self_side]
        have h2 : (p i).2 ≠ (q j).2 := fun h => hij (Prod.ext h1 h)
        have h3 := hεq i j h2
        have h4 : |ε * e i| ≤ ε := by
          rw [abs_mul, abs_of_pos hε]
          exact mul_le_of_le_one_right hε.le (he_le i)
        have h5 := abs_le.1 h4
        refine if_congr ?_ rfl rfl
        rcases h2.lt_or_gt with h6 | h6
        · rw [abs_of_neg (sub_neg.2 h6)] at h3
          exact iff_of_true (by simp only [p']; linarith) h6
        · rw [abs_of_pos (sub_pos.2 h6)] at h3
          exact iff_of_false (by simp only [p']; linarith) h6.not_gt
      · exact endLT_of_ne (fun h => h1 (congrArg Prod.snd h)) _ _ _ _
  simp only [crossParity, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Fin.sum_univ_two, hbit]

end Surface
