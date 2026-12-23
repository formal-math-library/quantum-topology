import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.DirectedMotion
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.NormalAngle
import Canon.Other.Proofs.Lemmas.Knot.Polygon.SpokeLinking

/-!
# Level directions along polygons

A level direction along a polygon is a horizontal unit field that makes acute angles with the
edges at each point. It separates nearby points of the polygon and of its roundings, so both are
joined by a motion with one direction. Angles against the level normal then count the linking
number with the shifted polygon: the self-writhe plus the turns.

## Main definitions

* `Canon.Polygon.IsLevelDirection`

## Main results

* `Canon.Polygon.IsLevelDirection.exists_directed`
* `Canon.Polygon.IsLevelDirection.exists_loopLinking_angleField`
-/

noncomputable section

open Set Filter Function
open scoped Topology Real RealInnerProductSpace

namespace Canon

/-- Euclidean three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A horizontal field at acute angles to the velocity may replace the velocity: the turns of an
angle against its level normal are added to the blackboard linking number. -/
theorem IsShadowImmersed.eventually_loopLinking_angleField_of_acute {γ : ℝ → Space}
    (hγ : IsShadowImmersed γ) (hinj : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n) {t₀ : ℝ}
    (h₀ : ∀ s, γ s 0 = γ t₀ 0 → γ s 1 = γ t₀ 1 → ∃ n : ℤ, s = t₀ + n) {K : ℤ}
    (hK : HasPushOffLinking γ (blackboardField γ) K) {v : ℝ → Space} (hvc : Continuous v)
    (hvp : Periodic v 1) (hv1 : ∀ t, ‖v t‖ = 1) (hv2 : ∀ t, v t 2 = 0)
    (hpos : ∀ t, 0 < ⟪v t, deriv γ t⟫) {θ : ℝ → ℝ} (hθ : Continuous θ) {k : ℤ}
    (hθp : ∀ t, θ (t + 1) = θ t + 2 * π * k) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      loopLinking γ (fun t => γ t + s • angleField (levelNormal (v t)) (v t) (θ t)) = K + k := by
  have hd := hγ.contDiff_deriv.continuous
  have hd0 : ∀ t, 0 < ‖deriv γ t‖ := fun t =>
    norm_pos_iff.2 fun e => by simpa [e] using hγ.sq_pos t
  let a : ℝ → ℝ := fun u => min 1 (max 0 u)
  have ha : ∀ u, 0 ≤ a u ∧ a u ≤ 1 := fun u =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  let V : ℝ → ℝ → Space := fun u t => (1 - a u) • v t + a u • (‖deriv γ t‖⁻¹ • deriv γ t)
  have hac : Continuous a := continuous_const.min (continuous_const.max continuous_id)
  have hVc : Continuous (uncurry V) :=
    ((continuous_const.sub (hac.comp continuous_fst)).smul (hvc.comp continuous_snd)).add
      ((hac.comp continuous_fst).smul
        (((hd.norm.inv₀ fun t => (hd0 t).ne').smul hd).comp continuous_snd))
  have hVd : ∀ u t, 0 < ⟪V u t, deriv γ t⟫ ∧ 0 < ⟪v t, V u t⟫ := fun u t => by
    have e : ‖deriv γ t‖⁻¹ * ⟪deriv γ t, deriv γ t⟫ = ‖deriv γ t‖ := by
      rw [real_inner_self_eq_norm_sq]; field_simp
    simp only [V, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, e,
      real_inner_self_eq_norm_sq (v t), hv1 t, one_pow, mul_one]
    rcases (ha u).1.eq_or_lt with h0 | h0
    · simp [← h0, hpos t]
    · exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (ha u).2) (hpos t).le)
          (mul_pos h0 (hd0 t)), add_pos_of_nonneg_of_pos (sub_nonneg.2 (ha u).2)
          (mul_pos h0 (mul_pos (inv_pos.2 (hd0 t)) (hpos t)))⟩
  have hV0 : ∀ u t, 0 < ‖V u t‖ := fun u t =>
    norm_pos_iff.2 fun e => by simpa [e] using (hVd u t).1
  let vu : ℝ → ℝ → Space := fun u t => ‖V u t‖⁻¹ • V u t
  have hvu1 : ∀ u t, ‖vu u t‖ = 1 := fun u t => by
    simp [vu, norm_smul, inv_mul_cancel₀ (hV0 u t).ne']
  have hvuc : Continuous (uncurry vu) := (hVc.norm.inv₀ fun z => (hV0 z.1 z.2).ne').smul hVc
  have hvush : ∀ u t, 0 < vu u t 0 ^ 2 + vu u t 1 ^ 2 := fun u t => by
    have h : 0 < ⟪v t, vu u t⟫ := by
      simp only [vu, real_inner_smul_right]
      exact mul_pos (inv_pos.2 (hV0 u t)) (hVd u t).2
    rw [inner_eq_sum, hv2 t, zero_mul, add_zero] at h
    nlinarith [sq_nonneg (v t 0 - vu u t 0), sq_nonneg (v t 1 - vu u t 1), sq_nonneg (v t 0),
      sq_nonneg (v t 1), mul_pos h h, sq_nonneg (v t 0 * vu u t 1 - v t 1 * vu u t 0)]
  have hvup : ∀ u, Periodic (vu u) 1 := fun u t => by
    simp [vu, V, hvp t, hγ.periodic_deriv t]
  obtain ⟨c, hc, r, hr, hdir⟩ := exists_separates_of_acute (Γ := fun _ (_ : Unit) => γ)
    (w := fun u _ => vu u) (fun _ => hd.comp continuous_snd)
    (fun _ _ => hγ.smooth.differentiable (by simp)) (fun _ _ => hγ.periodic) (fun _ => hvuc)
    (fun u _ => hvup u) fun u _ _ t => by
      simp only [vu, real_inner_smul_left]
      exact mul_pos (inv_pos.2 (hV0 u t)) (hVd u t).1
  obtain ⟨s₁, hs₁, hB⟩ := exists_forall_loopLinking_eq_of_directed (H := fun _ => γ) (v := vu)
    (w := fun u t => angleField (levelNormal (vu u t)) (vu u t) (θ t))
    (hγ.smooth.continuous.comp continuous_snd) (fun _ => hγ.periodic) (fun _ _ => hinj) hc hr
    (fun u hu s t hst => le_abs_of_mul_sq_le (hdir u hu () s t hst))
    (continuous_angleField (continuous_levelNormal hvuc fun z => hvush z.1 z.2) hvuc
      (hθ.comp continuous_snd))
    (fun u t => by
      simp [hvup u t, hθp t, angleField, mul_comm (2 * π), Real.cos_add_int_mul_two_pi,
        Real.sin_add_int_mul_two_pi])
    (fun u _ t => inner_angleField (inner_levelNormal _) _)
    (fun u _ t e => by
      have := norm_angleField (hvu1 u t) (norm_levelNormal (hvush u t)) (inner_levelNormal _) (θ t)
      simp [e] at this)
  filter_upwards [hγ.eventually_loopLinking_angleField hinj h₀ hK hθ hθp,
    Ioc_mem_nhdsGT hs₁] with s hs hs1
  have e := hB s hs1
  have h0 : vu 0 = v := funext fun t => by simp [vu, V, a, hv1 t]
  have h1 : vu 1 = fun t => ‖deriv γ t‖⁻¹ • deriv γ t := funext fun t => by
    simp [vu, V, a, norm_smul, inv_mul_cancel₀ (hd0 t).ne']
  simp only [h0, h1] at e
  rw [e, ← hs]
  congr 1
  funext t
  rw [levelNormal_smul (inv_pos.2 (hd0 t))]

namespace Polygon

/-- A horizontal unit field along a polygon at acute angles to its edges, at a vertex to all the
velocities of the turn there. -/
structure IsLevelDirection (m : ℕ) (p : ℕ → Space) (v : ℝ → Space) : Prop where
  continuous : Continuous v
  periodic : Periodic v 1
  norm_eq : ∀ t, ‖v t‖ = 1
  level : ∀ t, v t 2 = 0
  acute : ∀ j < m, ∀ x a : ℝ, |x| ≤ 1 / m → a ∈ Icc (0 : ℝ) 1 → (0 < x → a = 1) →
    (x < 0 → a = 0) → 0 < ⟪v (uniformTime m j + x), cornerVelocity m p j a⟫

namespace IsLevelDirection

variable {m : ℕ} {p : ℕ → Space} {v : ℝ → Space} (h : IsLevelDirection m p v) (hp : IsEmbedded m p)
include h

/-- A level direction is nowhere vertical. -/
lemma shadow_pos (t : ℝ) : 0 < v t 0 ^ 2 + v t 1 ^ 2 := by
  have := inner_self_eq_one (h.norm_eq t)
  rw [h.level t] at this
  nlinarith

include hp

/-- The acute angles have a margin, also a little off the vertices. -/
lemma exists_margin : ∃ c > 0, ∃ ρ > 0, ∀ j < m, ∀ x y a : ℝ, |x| ≤ 1 / m → |y| ≤ ρ →
    a ∈ Icc (0 : ℝ) 1 → (ρ ≤ x → a = 1) → (x ≤ -ρ → a = 0) →
      c ≤ ⟪v (uniformTime m j + x + y), cornerVelocity m p j a⟫ := by
  let G : ℕ → ℝ × ℝ → ℝ := fun j z => ⟪v (uniformTime m j + z.1), cornerVelocity m p j z.2⟫
  have hG : ∀ j, Continuous (G j) := fun j => (h.continuous.comp (by fun_prop)).inner
    (continuous_const.add (continuous_snd.smul continuous_const))
  let S : Set (ℝ × ℝ) := Icc (-(1 / m) : ℝ) 0 ×ˢ {0} ∪ {0} ×ˢ Icc 0 1 ∪ Icc 0 (1 / m : ℝ) ×ˢ {1}
  have hS : IsCompact S := ((isCompact_Icc.prod isCompact_singleton).union
    (isCompact_singleton.prod isCompact_Icc)).union (isCompact_Icc.prod isCompact_singleton)
  have hpos : ∀ j < m, ∀ z ∈ S, 0 < G j z := by
    rintro j hj ⟨x, a⟩ hz
    have hm : (0 : ℝ) ≤ 1 / m := by positivity
    simp only [S, mem_union, mem_prod, mem_singleton_iff, mem_Icc] at hz
    refine h.acute j hj x a ?_ ?_ ?_ ?_
    · rw [abs_le]; rcases hz with (⟨hx, -⟩ | ⟨rfl, -⟩) | ⟨hx, -⟩ <;> constructor <;> linarith
    · rcases hz with (⟨-, rfl⟩ | ⟨-, ha⟩) | ⟨-, rfl⟩
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ha
      · exact ⟨zero_le_one, le_rfl⟩
    · intro hx0
      rcases hz with (⟨hx, -⟩ | ⟨rfl, -⟩) | ⟨-, ha⟩
      · linarith
      · exact absurd hx0 (lt_irrefl _)
      · exact ha
    · intro hx0
      rcases hz with (⟨-, ha⟩ | ⟨rfl, -⟩) | ⟨hx, -⟩
      · exact ha
      · exact absurd hx0 (lt_irrefl _)
      · linarith
  choose! c hc0 hc using fun j (hj : j < m) =>
    hS.exists_forall_le' (a := 0) (f := G j) (hG j).continuousOn (hpos j hj)
  have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.2 hp.pos.ne'
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image _ c hne
  set c₀ := c j₀
  have hc₀ : 0 < c₀ := hc0 _ (Finset.mem_range.1 hj₀)
  have hev : ∀ j < m, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (-(3 / m) : ℝ) (3 / m) ×ˢ Icc (0 : ℝ) 1,
      ∀ z' ∈ Icc (-(3 / m) : ℝ) (3 / m) ×ˢ Icc (0 : ℝ) 1,
        dist z' z ≤ η → |G j z' - G j z| < c₀ / 2 := fun j _ => by
    obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hG j).continuousOn)
      (c₀ / 2) (half_pos hc₀)
    filter_upwards [Ioo_mem_nhdsGT hη] with η' hη' z hz z' hz' hd
    exact hu z' hz' z hz (hd.trans_lt hη'.2)
  have hm' : (0 : ℝ) < 1 / m := by have := hp.pos; positivity
  obtain ⟨η, ⟨hη0, hηm⟩, hη⟩ := (Eventually.and (Ioo_mem_nhdsGT hm')
    ((Finset.eventually_all (Finset.range m)).2 fun j hj => hev j (Finset.mem_range.1 hj))).exists
  refine ⟨c₀ / 2, half_pos hc₀, η / 2, half_pos hη0, fun j hj x y a hx hy ha hhi hlo => ?_⟩
  obtain ⟨z, hz, hd⟩ : ∃ z ∈ S, dist (x + y, a) z ≤ η := by
    rw [abs_le] at hx hy
    rcases lt_or_ge x (η / 2) with h1 | h1
    · rcases lt_or_ge (-(η / 2)) x with h2 | h2
      · refine ⟨(0, a), .inl (.inr ⟨rfl, ha⟩), ?_⟩
        simp only [Prod.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero, max_le_iff, abs_le]
        exact ⟨⟨by linarith, by linarith⟩, hη0.le⟩
      · refine ⟨(x, 0), .inl (.inl ⟨⟨hx.1, by linarith⟩, rfl⟩), ?_⟩
        simp only [hlo h2, Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, sub_self, abs_zero,
          max_le_iff, abs_le]
        exact ⟨⟨by linarith, by linarith⟩, hη0.le⟩
    · refine ⟨(x, 1), .inr ⟨⟨by linarith, hx.2⟩, rfl⟩, ?_⟩
      simp only [hhi h1, Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, sub_self, abs_zero,
        max_le_iff, abs_le]
      exact ⟨⟨by linarith, by linarith⟩, hη0.le⟩
  have h3 : (3 : ℝ) / m = 3 * (1 / m) := by ring
  have hzbox : z ∈ Icc (-(3 / m) : ℝ) (3 / m) ×ˢ Icc (0 : ℝ) 1 := by
    obtain ⟨z₁, z₂⟩ := z
    simp only [S, mem_union, mem_prod, mem_singleton_iff, mem_Icc] at hz ⊢
    rcases hz with (⟨hz, rfl⟩ | ⟨rfl, hz⟩) | ⟨hz, rfl⟩
    · exact ⟨⟨by linarith, by linarith⟩, le_rfl, zero_le_one⟩
    · exact ⟨⟨by linarith, by linarith⟩, hz⟩
    · exact ⟨⟨by linarith, by linarith⟩, zero_le_one, le_rfl⟩
  have h1 := hη j (Finset.mem_range.2 hj) z hzbox (x + y, a) ⟨by
    rw [abs_le] at hx hy; constructor <;> linarith, ha⟩ hd
  have h2 := (hmin j (Finset.mem_range.2 hj)).trans (hc j hj z hz)
  show c₀ / 2 ≤ ⟪v (uniformTime m j + x + y), cornerVelocity m p j a⟫
  rw [add_assoc]
  linarith [(abs_lt.1 h1).1]

/-- The direction separates nearby points of the polygon and of all its small roundings, and
those are within a right angle of their velocities. -/
theorem exists_directed : ∃ c > 0, ∃ r > 0, ∃ δ₀ > 0,
    (∀ s t, |t - s| < r → c * (t - s) ^ 2 ≤ (t - s) * ⟪v s,
      curve m p (uniformTime m) (max · 0) t - curve m p (uniformTime m) (max · 0) s⟫) ∧
    ∀ δ ∈ Ioo 0 δ₀, ∀ s t, |t - s| < r →
      c * (t - s) ^ 2 ≤ (t - s) * ⟪v s, curve m p (uniformTime m) (smoothedMax δ) t -
        curve m p (uniformTime m) (smoothedMax δ) s⟫ ∧
      c ≤ ⟪v s, deriv (curve m p (uniformTime m) (smoothedMax δ)) t⟫ := by
  obtain ⟨c, hc, ρ, hρ, hmar⟩ := h.exists_margin hp
  have hm : (0 : ℝ) < 1 / m := by have := hp.pos; positivity
  have hτ := isTimed_uniformTime hp.pos hp.closed
  refine ⟨c, hc, ρ, hρ, min ρ (1 / m / 2), lt_min hρ (by linarith), ?_⟩
  have hsmall : ∀ δ ∈ Ioo 0 (min ρ (1 / m / 2)), ∀ s t, |t - s| < ρ →
      ∃ d, HasDerivAt (curve m p (uniformTime m) (smoothedMax δ)) d t ∧ c ≤ ⟪v s, d⟫ := by
    intro δ hδ s t hst
    obtain ⟨j, n, x, a, hj, ht, hx, ha, h1, h0, hd⟩ := hτ.exists_hasDerivAt_smoothed hδ.1
      (by linarith [hδ.2.trans_le (min_le_right ρ (1 / m / 2))]) t
    refine ⟨_, hd, ?_⟩
    have hδρ := (hδ.2.trans_le (min_le_left _ _)).le
    have := hmar j hj x (s - t) a hx (by rw [abs_sub_comm]; exact hst.le) ha
      (fun e => h1 (hδρ.trans e)) fun e => h0 (e.trans (neg_le_neg hδρ))
    rw [show uniformTime m j + x + (s - t) = s - (n : ℝ) * 1 by rw [ht]; ring,
      h.periodic.sub_int_mul_eq] at this
    exact this
  have hmain : ∀ δ ∈ Ioo 0 (min ρ (1 / m / 2)), ∀ s t, |t - s| < ρ →
      c * (t - s) ^ 2 ≤ (t - s) * ⟪v s, curve m p (uniformTime m) (smoothedMax δ) t -
        curve m p (uniformTime m) (smoothedMax δ) s⟫ ∧
      c ≤ ⟪v s, deriv (curve m p (uniformTime m) (smoothedMax δ)) t⟫ := by
    intro δ hδ s t hst
    set γ := curve m p (uniformTime m) (smoothedMax δ)
    set f : ℝ → ℝ := fun x => ⟪v s, γ x⟫
    have hf : ∀ x ∈ Ioo (s - ρ) (s + ρ), ∃ e, HasDerivAt f e x ∧ c ≤ e := fun x hx => by
      obtain ⟨d, hd, hle⟩ := hsmall δ hδ s x (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      exact ⟨_, (innerSL ℝ (v s)).hasFDerivAt.comp_hasDerivAt x hd, hle⟩
    have hfc : ContinuousOn f (Ioo (s - ρ) (s + ρ)) := fun x hx => by
      obtain ⟨e, he, -⟩ := hf x hx
      exact he.continuousAt.continuousWithinAt
    have key : ∀ x ∈ Ioo (s - ρ) (s + ρ), ∀ y ∈ Ioo (s - ρ) (s + ρ), x ≤ y →
        c * (y - x) ≤ f y - f x := by
      refine (convex_Ioo (s - ρ) (s + ρ)).mul_sub_le_image_sub_of_le_deriv hfc
        (fun x hx => ?_) fun x hx => ?_
      · rw [interior_Ioo] at hx
        obtain ⟨e, he, -⟩ := hf x hx
        exact he.differentiableAt.differentiableWithinAt
      · rw [interior_Ioo] at hx
        obtain ⟨e, he, hle⟩ := hf x hx
        rwa [he.deriv]
    have hs : s ∈ Ioo (s - ρ) (s + ρ) := ⟨by linarith, by linarith⟩
    have ht' : t ∈ Ioo (s - ρ) (s + ρ) :=
      ⟨by linarith [(abs_lt.1 hst).1], by linarith [(abs_lt.1 hst).2]⟩
    obtain ⟨d, hd, hle⟩ := hsmall δ hδ s t hst
    refine ⟨?_, by rwa [hd.deriv]⟩
    rw [inner_sub_right]
    rcases le_total s t with h1 | h1
    · nlinarith [key s hs t ht' h1]
    · nlinarith [key t ht' s hs h1]
  refine ⟨fun s t hst => ?_, hmain⟩
  -- the polygon is the limit of the roundings
  set B := ∑ l ∈ Finset.range (m + 1), ‖bend m p (uniformTime m) l‖
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set C := 2 * B * |t - s| + 1
  have hC : 0 < C := by positivity
  set δ := min (min ρ (1 / m / 2) / 2) (ε / C)
  have hδ : δ ∈ Ioo (0 : ℝ) (min ρ (1 / m / 2)) :=
    ⟨lt_min (by positivity) (by positivity),
      (min_le_left _ _).trans_lt (half_lt_self (lt_min hρ (by linarith)))⟩
  refine (hmain δ hδ s t hst).1.trans ?_
  set F := curve m p (uniformTime m) (max · 0)
  set γ := curve m p (uniformTime m) (smoothedMax δ)
  have hb : ∀ x, ‖γ x - F x‖ ≤ δ * B := fun x => IsTimed.norm_curve_smoothedMax_sub_le hδ.1 x
  have e : γ t - γ s = (F t - F s) + ((γ t - F t) - (γ s - F s)) := by abel
  rw [e, inner_add_right, mul_add, add_le_add_iff_left]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  have h1 : |⟪v s, (γ t - F t) - (γ s - F s)⟫| ≤ 2 * δ * B := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [h.norm_eq, one_mul]
    exact (norm_sub_le _ _).trans (by linarith [hb s, hb t])
  have h2 : δ * C ≤ ε := (le_div_iff₀ hC).1 (min_le_right _ _)
  nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (t - s)), hδ.1]

/-- The motions from the polygon to its small roundings in a straight line stay injective, with
one direction. -/
theorem exists_motion : ∃ c > 0, ∃ r > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ u ∈ Icc (0 : ℝ) 1,
    (∀ s t, |t - s| < r → c * |t - s| ≤
      |⟪v s, ((1 - u) • curve m p (uniformTime m) (max · 0) t +
          u • curve m p (uniformTime m) (smoothedMax δ) t) -
        ((1 - u) • curve m p (uniformTime m) (max · 0) s +
          u • curve m p (uniformTime m) (smoothedMax δ) s)⟫|) ∧
    ∀ s t, (1 - u) • curve m p (uniformTime m) (max · 0) s +
        u • curve m p (uniformTime m) (smoothedMax δ) s =
      (1 - u) • curve m p (uniformTime m) (max · 0) t +
        u • curve m p (uniformTime m) (smoothedMax δ) t → ∃ k : ℤ, t = s + k := by
  obtain ⟨c, hc, r, hr, δ₁, hδ₁, hP, hγ⟩ := h.exists_directed hp
  have hτ := isTimed_uniformTime hp.pos hp.closed
  set F := curve m p (uniformTime m) (max · 0)
  have hFc : Continuous F := hτ.continuous_curve
  set r' := min r (1 / 2)
  have hr' : 0 < r' := lt_min hr (by norm_num)
  obtain ⟨d₀, hd₀, hsep⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      ((isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)).inter_right
        (isClosed_le continuous_const continuous_abs) :
          IsCompact (Icc (-(1 / 2) : ℝ) (1 / 2) ∩ {d | r' ≤ |d|}))).exists_forall_le' (a := 0)
    (f := fun q => ‖F (q.1 + q.2) - F q.1‖) (by fun_prop)
    fun q ⟨_, hq, hq'⟩ => norm_pos_iff.2 (sub_ne_zero.2 fun e => by
      have hq2 : r' ≤ |q.2| := hq'
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
        (QuotientAddGroup.eq.1 (hp.coe_eq_of_curve_max_eq hτ e.symm))
      simp only [zsmul_eq_mul, mul_one, neg_add_cancel_left] at hk
      have hk1 : |(k : ℝ)| < 1 := by
        rw [hk]; linarith [abs_le.2 (show -(1 / 2 : ℝ) ≤ q.2 ∧ q.2 ≤ 1 / 2 from hq)]
      have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
      simp [hk0] at hk
      simp [← hk] at hq2
      linarith)
  set B := ∑ l ∈ Finset.range (m + 1), ‖bend m p (uniformTime m) l‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨c, hc, r, hr, min δ₁ (d₀ / (2 * B + 1)), lt_min hδ₁ (by positivity),
    fun δ hδ u hu => ?_⟩
  set G := curve m p (uniformTime m) (smoothedMax δ)
  set Γ : ℝ → Space := fun x => (1 - u) • F x + u • G x
  have hdirΓ : ∀ s t, |t - s| < r → c * |t - s| ≤ |⟪v s, Γ t - Γ s⟫| := fun s t hst => by
    refine le_abs_of_mul_sq_le ?_
    have e : ⟪v s, Γ t - Γ s⟫ = (1 - u) * ⟪v s, F t - F s⟫ + u * ⟪v s, G t - G s⟫ := by
      simp only [Γ, inner_sub_right, inner_add_right, real_inner_smul_right]
      ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left (hP s t hst) (sub_nonneg.2 hu.2),
      mul_le_mul_of_nonneg_left (hγ δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ s t hst).1 hu.1]
  refine ⟨hdirΓ, fun s t e => ?_⟩
  have hΓp : Periodic Γ 1 := fun x => by simp [Γ, F, G, curve_periodic _ x]
  set n := round (t - s)
  set d := t - s - n with hd
  have hd2 : |d| ≤ 1 / 2 := abs_sub_round (t - s)
  have hs' : Γ (Int.fract s) = Γ s := by
    rw [show Int.fract s = s - (⌊s⌋ : ℝ) * 1 by rw [mul_one]; rfl]
    exact hΓp.sub_int_mul_eq _
  have ht' : Γ (Int.fract s + d) = Γ t := by
    rw [show Int.fract s + d = t - ((⌊s⌋ + n : ℤ) : ℝ) * 1 by
      push_cast [Int.fract, hd]; ring]
    exact hΓp.sub_int_mul_eq _
  have e' : Γ (Int.fract s + d) - Γ (Int.fract s) = 0 := by
    rw [ht', hs']; exact sub_eq_zero.2 e.symm
  rcases lt_or_ge |d| r' with hlt | hge
  · have h1 := hdirΓ (Int.fract s) (Int.fract s + d) (by simpa using hlt.trans_le (min_le_left _ _))
    rw [e', inner_zero_right, abs_zero, add_sub_cancel_left] at h1
    have : d = 0 := abs_nonpos_iff.1 (nonpos_of_mul_nonpos_right h1 hc)
    exact ⟨n, by linarith⟩
  · exfalso
    have h1 := hsep (Int.fract s, d)
      ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 hd2, hge⟩
    have hb : ∀ x, ‖Γ x - F x‖ ≤ δ * B := fun x => by
      rw [show Γ x - F x = u • (G x - F x) by simp only [Γ]; module, norm_smul,
        Real.norm_of_nonneg hu.1]
      refine (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans ?_
      exact IsTimed.norm_curve_smoothedMax_sub_le (m := m) (p := p) (τ := uniformTime m) hδ.1 x
    have h2' : δ < d₀ / (2 * B + 1) := hδ.2.trans_le (min_le_right δ₁ (d₀ / (2 * B + 1)))
    have h2 := (lt_div_iff₀ (show (0 : ℝ) < 2 * B + 1 by linarith [hB])).1 h2'
    have e2 : F (Int.fract s + d) - F (Int.fract s) = (Γ (Int.fract s + d) - Γ (Int.fract s)) +
        ((Γ (Int.fract s) - F (Int.fract s)) - (Γ (Int.fract s + d) - F (Int.fract s + d))) := by
      abel
    rw [e', zero_add] at e2
    have h3 := (norm_sub_le (Γ (Int.fract s) - F (Int.fract s))
      (Γ (Int.fract s + d) - F (Int.fract s + d))).trans
      (add_le_add (hb (Int.fract s)) (hb (Int.fract s + d)))
    rw [← e2] at h3
    nlinarith [hδ.1]

/-- **Angles against the level normal on a polygon.** When a small rounding of the polygon is a
component of a link with a diagram, the linking number with a short shift along an angle with `k`
turns is the sum of the signs of the crossings of that component with itself plus `k`. -/
theorem exists_loopLinking_angleField : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₁, ∀ (L : Link)
    (D : LinkDiagram) (V : D.Visits L) (i : Fin L.numComponents),
      L.curve i = curve m p (uniformTime m) (smoothedMax δ) → ∀ (θ : ℝ → ℝ) (k : ℤ),
        Continuous θ → (∀ t, θ (t + 1) = θ t + 2 * π * k) →
        ∀ᶠ s in 𝓝[>] (0 : ℝ),
          loopLinking (curve m p (uniformTime m) (max · 0))
              (fun t => curve m p (uniformTime m) (max · 0) t +
                s • angleField (levelNormal (v t)) (v t) (θ t)) =
            (∑ c, if (V.strand (c, true)).1 = i ∧ (V.strand (c, false)).1 = i then D.sign c
              else 0) + k := by
  obtain ⟨c, hc, r, hr, δ₁, hδ₁, hmove⟩ := h.exists_motion hp
  obtain ⟨c', hc', r', hr', δ₂, hδ₂, -, hvel⟩ := h.exists_directed hp
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ L D V i hL θ k hθ hθp => ?_⟩
  have hτ := isTimed_uniformTime hp.pos hp.closed
  set P := curve m p (uniformTime m) (max · 0)
  set γ := L.curve i
  have hγs : IsShadowImmersed γ := Link.isShadowImmersed V.generic.immersed i
  have hγp : Periodic γ 1 := L.periodic i
  have hPc : Continuous P := hτ.continuous_curve
  have hPp : Periodic P 1 := curve_periodic _
  have hγc : Continuous γ := (L.smooth i).continuous
  -- from the polygon to the rounding with the direction fixed
  let w : ℝ → Space := fun t => angleField (levelNormal (v t)) (v t) (θ t)
  have hwc : Continuous w :=
    continuous_angleField (continuous_levelNormal h.continuous h.shadow_pos) h.continuous hθ
  have hwp : Periodic w 1 := fun t => by
    simp [w, h.periodic t, hθp t, angleField, mul_comm (2 * π), Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi]
  have hw0 : ∀ t, w t ≠ 0 := fun t e => by
    have := norm_angleField (h.norm_eq t) (norm_levelNormal (h.shadow_pos t)) (inner_levelNormal _)
      (θ t)
    simp [w] at e
    simp [e] at this
  have hperp : ∀ t, ⟪v t, w t⟫ = 0 := fun t => inner_angleField (inner_levelNormal _) _
  let Γ : ℝ → ℝ → Space := fun u t => (1 - u) • P t + u • γ t
  have hΓc : Continuous (uncurry Γ) := ((continuous_const.sub continuous_fst).smul
    (hPc.comp continuous_snd)).add (continuous_fst.smul (hγc.comp continuous_snd))
  obtain ⟨s₁, hs₁, hA⟩ := exists_forall_loopLinking_eq_of_directed (v := fun _ => v)
    (w := fun _ => w) hΓc (fun u t => by simp [Γ, hPp t, hγp t])
    (fun u hu s t e => by
      have := (hmove δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ u hu).2 s t
      simp only [Γ, γ, hL] at e
      exact this e)
    hc hr (fun u hu s t hst => by
      simpa [Γ, γ, hL] using (hmove δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ u hu).1 s t hst)
    (hwc.comp continuous_snd) (fun _ => hwp) (fun _ _ => hperp) (fun _ _ => hw0)
  -- on the rounding the direction moves to the velocity
  obtain ⟨t₀, ht₀⟩ := V.generic.exists_simple_parameter i
  have hK : HasPushOffLinking γ (blackboardField γ) _ :=
    (L.blackboard V.generic.immersed).hasPushOffLinking_framingNumber i
  rw [V.framingNumber_blackboard i] at hK
  have hvd : ∀ t, 0 < ⟪v t, deriv γ t⟫ := fun t => by
    have := (hvel δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ t t (by simpa using hr')).2
    rw [← hL] at this
    exact hc'.trans_le this
  filter_upwards [hγs.eventually_loopLinking_angleField_of_acute
      (fun s t e => (L.eq_imp i i s t e).2) (t₀ := t₀) (fun s e0 e1 => ht₀ s (Prod.ext e0 e1)) hK
      h.continuous h.periodic h.norm_eq h.level hvd hθ hθp, Ioc_mem_nhdsGT hs₁] with s hs hs1
  have e := hA s hs1
  simp only [Γ, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at e
  rw [e, ← hs]

end IsLevelDirection

end Polygon

end Canon
