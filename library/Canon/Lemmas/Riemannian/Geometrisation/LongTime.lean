/-
Monotone quantities of a Ricci flow over long times.
-/
import Canon.Lemmas.Riemannian.MaximumPrinciple
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Monotone quantities over long times

The consequences of the two inequalities `c u² ≤ ∂u/∂t` at spatial minima and
`V' ≤ -m V` for every lower bound `m` of `u`.  For a Ricci flow on a closed `n`-manifold `u` is
the scalar curvature, `V` the volume, and `c = 2 / n`.

* `LongTime.neg_inv_le`: a lower bound `-1 / (c (t + d))` is kept.
* `LongTime.antitoneOn_mul_rpow`: then `V (t) (t + d) ^ (-1 / c)` does not increase.
* `LongTime.mul_rpow_le`: the scale invariant product `min u · V ^ c` does not decrease while it
  is not positive.
* `LongTime.eq_of_mul_rpow_eq`: if it stays the same, `u` is at each time the constant of the
  comparison solution.
-/

open Set Function

namespace LongTime

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {u u' : ℝ → X → ℝ} {a b c : ℝ}

/-- The bound `u ≥ -1 / (c (t + d))` passes from the initial time to all later ones. -/
theorem neg_inv_le (hc : 0 < c) {d : ℝ} (hd : 0 < a + d)
    (hu : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu' : ∀ t ∈ Ioc a b, ∀ x, HasDerivWithinAt (fun s => u s x) (u' t x) (Icc a t) t)
    (hmin : ∀ t ∈ Ioc a b, ∀ x, (∀ y, u t x ≤ u t y) → c * u t x ^ 2 ≤ u' t x)
    (h0 : ∀ x, -1 / (c * (a + d)) ≤ u a x) {t : ℝ} (ht : t ∈ Icc a b) (x : X) :
    -1 / (c * (t + d)) ≤ u t x := by
  set φ : ℝ → ℝ := fun s => -1 / (c * (s + d)) with hφ
  have hd' : ∀ s ∈ Icc a b, HasDerivAt φ (c * φ s ^ 2) s := by
    intro s hs
    have hne : c * (s + d) ≠ 0 := (mul_pos hc (by linarith [hs.1])).ne'
    refine ((hasDerivAt_const s (-1 : ℝ)).div
      (((hasDerivAt_id' s).add_const d).const_mul c) hne).congr_deriv ?_
    simp only [hφ]
    field_simp
    ring
  exact MaximumPrinciple.le_of_ode (φ := φ) (φ' := fun s => c * φ s ^ 2)
    (F := fun _ r => c * r ^ 2) hu
    (fun s hs => (hd' s hs).continuousAt.continuousWithinAt) hu'
    (fun s hs => (hd' s ⟨hs.1.le, hs.2⟩).hasDerivWithinAt)
    (fun K => (MaximumPrinciple.exists_lipschitzOnWith_mul_sq c K).imp fun L hL _ _ => hL)
    (fun _ _ => le_rfl) hmin h0 ht x

/-- If `u ≥ -1 / (c (t + d))` and `V' ≤ -m V` for every lower bound `m` of `u`, then
`V t · (t + d) ^ (-1 / c)` does not increase. -/
theorem antitoneOn_mul_rpow {X : Type*} {u : ℝ → X → ℝ} (hc : 0 < c) {d : ℝ} (hd : 0 < a + d)
    {V V' : ℝ → ℝ} (hV : ContinuousOn V (Icc a b))
    (hV' : ∀ t ∈ Ioo a b, HasDerivAt V (V' t) t)
    (hvol : ∀ t ∈ Ioo a b, ∀ m : ℝ, (∀ x, m ≤ u t x) → V' t ≤ -m * V t)
    (hlow : ∀ t ∈ Ioo a b, ∀ x, -1 / (c * (t + d)) ≤ u t x) :
    AntitoneOn (fun t => V t * (t + d) ^ (-1 / c)) (Icc a b) := by
  have hpos : ∀ t, a ≤ t → 0 < t + d := fun t ht => by linarith
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (f' := fun t => V' t * (t + d) ^ (-1 / c) + V t * (-1 / c * (t + d) ^ (-1 / c - 1)))
    (hV.mul (ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop))
      fun t ht => Or.inl (hpos t ht.1).ne')) ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    have hp : HasDerivAt (fun s => (s + d) ^ (-1 / c)) (-1 / c * (t + d) ^ (-1 / c - 1)) t := by
      simpa using ((hasDerivAt_id t).add_const d).rpow_const (p := -1 / c)
        (Or.inl (hpos t ht.1.le).ne')
    exact ((hV' t ht).mul hp).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have hp := hpos t ht.1.le
    have h := hvol t ht _ (hlow t ht)
    have hsplit : (t + d) ^ (-1 / c - 1) * (t + d) = (t + d) ^ (-1 / c) := by
      rw [← Real.rpow_add_one hp.ne']
      ring_nf
    have hq : 0 < (t + d) ^ (-1 / c - 1) := Real.rpow_pos_of_pos hp _
    have he : -(-1 / (c * (t + d))) * V t * (t + d) = V t / c := by
      field_simp
    have h2 : V' t * (t + d) ≤ V t / c := he ▸ mul_le_mul_of_nonneg_right h hp.le
    rw [← hsplit]
    have h3 := mul_le_mul_of_nonneg_right h2 hq.le
    have h4 : V t / c * (t + d) ^ (-1 / c - 1) = -(V t * (-1 / c * (t + d) ^ (-1 / c - 1))) := by
      ring
    nlinarith [h3, h4]

/-- The scale invariant product of the minimum of `u` and `V ^ c` does not decrease while it is
not positive: a lower bound `m ≤ 0` of `u` at the initial time gives `m (V a) ^ c ≤ u b x (V b) ^ c`.
In dimension three this is the monotonicity of `R_min V^{2/3}`. -/
theorem mul_rpow_le (hc : 0 < c) (hab : a ≤ b)
    (hu : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu' : ∀ t ∈ Ioc a b, ∀ x, HasDerivWithinAt (fun s => u s x) (u' t x) (Icc a t) t)
    (hmin : ∀ t ∈ Ioc a b, ∀ x, (∀ y, u t x ≤ u t y) → c * u t x ^ 2 ≤ u' t x)
    {V V' : ℝ → ℝ} (hV : ContinuousOn V (Icc a b)) (hV0 : ∀ t ∈ Icc a b, 0 ≤ V t)
    (hV' : ∀ t ∈ Ioo a b, HasDerivAt V (V' t) t)
    (hvol : ∀ t ∈ Ioo a b, ∀ m : ℝ, (∀ x, m ≤ u t x) → V' t ≤ -m * V t)
    {m : ℝ} (hm : m ≤ 0) (h0 : ∀ x, m ≤ u a x) (x : X) :
    m * V a ^ c ≤ u b x * V b ^ c := by
  have hVa := hV0 a (left_mem_Icc.mpr hab)
  have hVb := hV0 b (right_mem_Icc.mpr hab)
  rcases le_or_gt 0 (u b x) with hpos | hneg
  · exact (mul_nonpos_of_nonpos_of_nonneg hm (Real.rpow_nonneg hVa c)).trans
      (mul_nonneg hpos (Real.rpow_nonneg hVb c))
  rcases hm.eq_or_lt with rfl | hm'
  · exact absurd (MaximumPrinciple.le_of_nonneg hu hu'
      (fun t ht y hy => le_trans (by positivity) (hmin t ht y hy)) h0
      (right_mem_Icc.mpr hab) x) hneg.not_ge
  -- the comparison function is `-1 / (c (t + d))` with `d` fixed by its value `m` at `a`
  set d : ℝ := -1 / (c * m) - a with hd
  have had : a + d = -1 / (c * m) := by rw [hd]; ring
  have hdpos : 0 < a + d :=
    had ▸ div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg hc hm')
  have hma : -1 / (c * (a + d)) = m := by
    rw [had]
    field_simp
  have hlow : ∀ t ∈ Icc a b, ∀ y, -1 / (c * (t + d)) ≤ u t y := fun t ht y =>
    neg_inv_le hc hdpos hu hu' hmin (fun z => hma.trans_le (h0 z)) ht y
  have hanti := antitoneOn_mul_rpow hc hdpos hV hV' hvol
    (fun t ht => hlow t (Ioo_subset_Icc_self ht)) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    hab
  have hbd : 0 < b + d := by linarith
  have hAa : 0 ≤ V a * (a + d) ^ (-1 / c) := mul_nonneg hVa (Real.rpow_nonneg hdpos.le _)
  have hAb : 0 ≤ V b * (b + d) ^ (-1 / c) := mul_nonneg hVb (Real.rpow_nonneg hbd.le _)
  have hmono := Real.rpow_le_rpow hAb hanti hc.le
  rw [Real.mul_rpow hVb (Real.rpow_nonneg hbd.le _), Real.mul_rpow hVa (Real.rpow_nonneg hdpos.le _),
    ← Real.rpow_mul hbd.le, ← Real.rpow_mul hdpos.le, div_mul_cancel₀ _ hc.ne',
    Real.rpow_neg_one, Real.rpow_neg_one] at hmono
  calc m * V a ^ c = -1 / c * (V a ^ c * (a + d)⁻¹) := by
        conv_lhs => rw [← hma]
        field_simp
    _ ≤ -1 / c * (V b ^ c * (b + d)⁻¹) :=
        mul_le_mul_of_nonpos_left hmono (div_nonpos_of_nonpos_of_nonneg (by norm_num) hc.le)
    _ = -1 / (c * (b + d)) * V b ^ c := by field_simp
    _ ≤ u b x * V b ^ c :=
        mul_le_mul_of_nonneg_right (hlow b (right_mem_Icc.mpr hab) x) (Real.rpow_nonneg hVb c)

/-- The equality case of `mul_rpow_le`: if `V' = -m V` for a lower bound `m` of `u` forces `u = m`
(as for a volume integral of `u`) and the product is the same at both ends, then at every time in
between `u` is the constant `-1 / (c (t + d))`, where `-1 / (c (a + d)) = m`. -/
theorem eq_of_mul_rpow_eq (hc : 0 < c) (hab : a ≤ b)
    (hu : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu' : ∀ t ∈ Ioc a b, ∀ x, HasDerivWithinAt (fun s => u s x) (u' t x) (Icc a t) t)
    (hmin : ∀ t ∈ Ioc a b, ∀ x, (∀ y, u t x ≤ u t y) → c * u t x ^ 2 ≤ u' t x)
    {V V' : ℝ → ℝ} (hV : ContinuousOn V (Icc a b)) (hV0 : ∀ t ∈ Icc a b, 0 < V t)
    (hV' : ∀ t ∈ Ioo a b, HasDerivAt V (V' t) t)
    (hvol : ∀ t ∈ Ioo a b, ∀ m : ℝ, (∀ x, m ≤ u t x) → V' t ≤ -m * V t)
    (hstrict : ∀ t ∈ Ioo a b, ∀ m : ℝ, (∀ x, m ≤ u t x) → V' t = -m * V t → ∀ x, u t x = m)
    {m d : ℝ} (hm : m < 0) (hd : -1 / (c * (a + d)) = m) (h0 : ∀ x, m ≤ u a x) {x₀ : X}
    (heq : u b x₀ * V b ^ c ≤ m * V a ^ c) {t : ℝ} (ht : t ∈ Ioo a b) (x : X) :
    u t x = -1 / (c * (t + d)) := by
  have hdpos : 0 < a + d := by
    by_contra! h
    have : 0 ≤ -1 / (c * (a + d)) :=
      div_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonneg_of_nonpos hc.le h)
    linarith
  have hlow : ∀ t ∈ Icc a b, ∀ y, -1 / (c * (t + d)) ≤ u t y := fun t ht y =>
    neg_inv_le hc hdpos hu hu' hmin (fun z => hd.trans_le (h0 z)) ht y
  set f : ℝ → ℝ := fun t => V t * (t + d) ^ (-1 / c) with hf
  have hanti : AntitoneOn f (Icc a b) :=
    antitoneOn_mul_rpow hc hdpos hV hV' hvol fun t ht => hlow t (Ioo_subset_Icc_self ht)
  have hpos : ∀ t ∈ Icc a b, 0 < t + d := fun t ht => by linarith [ht.1]
  have hfpos : ∀ t ∈ Icc a b, 0 ≤ f t := fun t ht =>
    mul_nonneg (hV0 t ht).le (Real.rpow_nonneg (hpos t ht).le _)
  have hfc : ∀ t ∈ Icc a b, f t ^ c = V t ^ c * (t + d)⁻¹ := fun t ht => by
    rw [hf, Real.mul_rpow (hV0 t ht).le (Real.rpow_nonneg (hpos t ht).le _),
      ← Real.rpow_mul (hpos t ht).le, div_mul_cancel₀ _ hc.ne', Real.rpow_neg_one]
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hle : f a ≤ f b := by
    rw [← Real.rpow_le_rpow_iff (hfpos a ha) (hfpos b hb) hc, hfc a ha, hfc b hb]
    have h1 : -1 / (c * (b + d)) * V b ^ c ≤ -1 / (c * (a + d)) * V a ^ c := by
      rw [hd]
      exact (mul_le_mul_of_nonneg_right (hlow b hb x₀)
        (Real.rpow_nonneg (hV0 b hb).le c)).trans heq
    have e : ∀ s, -1 / (c * (s + d)) * V s ^ c = -1 / c * (V s ^ c * (s + d)⁻¹) := fun s => by
      field_simp
    rw [e, e] at h1
    exact (mul_le_mul_left_of_neg (div_neg_of_neg_of_pos (by norm_num) hc)).mp h1
  have hev : f =ᶠ[nhds t] fun _ => f a := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hs' := Ioo_subset_Icc_self hs
    exact le_antisymm (hanti ha hs' hs'.1) (hle.trans (hanti hs' hb hs'.2))
  have htp := hpos t (Ioo_subset_Icc_self ht)
  have hp : HasDerivAt (fun s => (s + d) ^ (-1 / c)) (-1 / c * (t + d) ^ (-1 / c - 1)) t := by
    simpa using ((hasDerivAt_id t).add_const d).rpow_const (p := -1 / c) (Or.inl htp.ne')
  have hfd : HasDerivAt f
      (V' t * (t + d) ^ (-1 / c) + V t * (-1 / c * (t + d) ^ (-1 / c - 1))) t := (hV' t ht).mul hp
  have hz := hfd.unique ((hasDerivAt_const t (f a)).congr_of_eventuallyEq hev)
  refine hstrict t ht _ (hlow t (Ioo_subset_Icc_self ht)) ?_ x
  have hsplit : (t + d) ^ (-1 / c) = (t + d) ^ (-1 / c - 1) * (t + d) := by
    rw [← Real.rpow_add_one htp.ne']
    ring_nf
  have hq : (t + d) ^ (-1 / c - 1) ≠ 0 := (Real.rpow_pos_of_pos htp _).ne'
  rw [hsplit] at hz
  have hz' : (t + d) ^ (-1 / c - 1) * (V' t * (t + d) - V t / c) = 0 := by
    rw [← hz]
    ring
  have hz'' : V' t * (t + d) = V t / c := by
    linarith [(mul_eq_zero.mp hz').resolve_left hq]
  field_simp at hz'' ⊢
  linarith

end LongTime
