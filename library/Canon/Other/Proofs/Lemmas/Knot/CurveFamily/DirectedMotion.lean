import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.DirectedPushOff
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.PushOff

/-!
# Motions of closed curves with a direction

A directed motion is a continuous motion of disjoint injective closed curves with a continuous
unit field in which nearby points of a curve are separated forwards, and no further than in
proportion to their parameters. Motions that end and start alike join; changes of direction,
changes of parameter, straight motions with one direction and smooth isotopies are examples.

## Main definitions

* `Canon.IsDirectedMotion`

## Main results

* `Canon.IsDirectedMotion.trans`, `Canon.IsDirectedMotion.changeDirection`,
  `Canon.IsDirectedMotion.changeParameter`, `Canon.IsDirectedMotion.straight`,
  `Canon.isDirectedMotion_smooth`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The nearest point of `[0, 1]`. -/
def unitClamp (u : ℝ) : ℝ := min 1 (max 0 u)

lemma unitClamp_mem (u : ℝ) : unitClamp u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma continuous_unitClamp : Continuous unitClamp :=
  continuous_const.min (continuous_const.max continuous_id)

lemma unitClamp_of_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : unitClamp u = u := by
  rw [unitClamp, max_eq_right hu.1, min_eq_right hu.2]

@[simp] lemma unitClamp_zero : unitClamp 0 = 0 := unitClamp_of_mem (left_mem_Icc.2 zero_le_one)

@[simp] lemma unitClamp_one : unitClamp 1 = 1 := unitClamp_of_mem (right_mem_Icc.2 zero_le_one)

/-- A signed separation bounds the absolute one. -/
lemma le_abs_of_mul_sq_le {c d X : ℝ} (h : c * d ^ 2 ≤ d * X) : c * |d| ≤ |X| := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  refine le_of_mul_le_mul_right ?_ (abs_pos.2 hd)
  rw [mul_assoc, ← sq, sq_abs, mul_comm |X|, ← abs_mul]
  exact h.trans (le_abs_self _)

variable {ι : Type*} {H H' v v' : ℝ → ι → ℝ → E}

/-- A motion of disjoint injective closed curves with a unit direction that separates nearby
points forwards, at speeds bounded above. -/
structure IsDirectedMotion (H v : ℝ → ι → ℝ → E) : Prop where
  continuous : ∀ i, Continuous (uncurry fun u => H u i)
  periodic : ∀ u i, Periodic (H u i) 1
  injective : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, H u i s = H u j t → i = j ∧ ∃ k : ℤ, t = s + k
  continuous_dir : ∀ i, Continuous (uncurry fun u => v u i)
  periodic_dir : ∀ u i, Periodic (v u i) 1
  norm_dir : ∀ u i t, ‖v u i t‖ = 1
  separates : ∃ c > 0, ∃ r > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t - s| < r →
    c * (t - s) ^ 2 ≤ (t - s) * ⟪v u i s, H u i t - H u i s⟫
  lipschitz : ∃ C, ∃ r > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t - s| < r →
    ‖H u i t - H u i s‖ ≤ C * |t - s|

/-- A continuous closed curve with a speed bound on `[0, 1]` has it between all nearby times. -/
theorem norm_sub_le_of_periodic {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    (hp : Periodic f 1) {C : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖f t - f s‖ ≤ C * |t - s|) {s t : ℝ}
    (hst : |t - s| < 1) : ‖f t - f s‖ ≤ C * |t - s| := by
  wlog hle : s ≤ t generalizing s t
  · rw [norm_sub_rev, abs_sub_comm]
    exact this (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  set n : ℤ := ⌊s⌋
  have e : ∀ x, f x = f (x - n) := fun x => by
    rw [← mul_one (n : ℝ)]; exact (hp.sub_int_mul_eq n).symm
  have h0 := Int.floor_le s
  have h1 := Int.lt_floor_add_one s
  have h2 := (abs_lt.1 hst).2
  rw [e t, e s, show t - s = t - n - (s - n) by ring]
  rcases le_or_gt (t - n) 1 with ht | ht
  · exact h _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, ht⟩
  · have ha := h (s - n) ⟨by linarith, by linarith⟩ 1 (right_mem_Icc.2 zero_le_one)
    have hb := h 0 (left_mem_Icc.2 zero_le_one) (t - n - 1) ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg (by linarith)] at ha hb
    have h01 : f 1 = f 0 := by simpa using hp 0
    have hsplit : f (t - n) - f (s - n) =
        (f (t - n - 1) - f 0) + (f 1 - f (s - n)) := by
      rw [h01, show t - n = t - n - 1 + 1 by ring, hp, add_sub_cancel_right]
      abel
    rw [hsplit, abs_of_nonneg (by linarith)]
    refine (norm_add_le _ _).trans ?_
    linarith

/-- Fields at acute angles to the velocities of a smooth family of closed curves separate nearby
points forwards, uniformly. -/
theorem exists_separates_of_acute [Finite ι] {Γ : ℝ → ι → ℝ → E} {w : ℝ → ι → ℝ → E}
    (hd : ∀ i, Continuous (uncurry fun u => deriv (Γ u i)))
    (hΓ : ∀ u i, Differentiable ℝ (Γ u i)) (hΓp : ∀ u i, Periodic (Γ u i) 1)
    (hw : ∀ i, Continuous (uncurry fun u => w u i)) (hwp : ∀ u i, Periodic (w u i) 1)
    (hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, 0 < ⟪w u i t, deriv (Γ u i) t⟫) :
    ∃ c > 0, ∃ r > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t - s| < r →
      c * (t - s) ^ 2 ≤ (t - s) * ⟪w u i s, Γ u i t - Γ u i s⟫ := by
  have hone : ∀ i, ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t - s| < c →
      c * (t - s) ^ 2 ≤ (t - s) * ⟪w u i s, Γ u i t - Γ u i s⟫ := by
    intro i
    have hdp : ∀ u, Periodic (deriv (Γ u i)) 1 := fun u t => by
      rw [← deriv_comp_add_const]
      exact congrArg (fun f => deriv f t) (funext (hΓp u i))
    have hg2 : Continuous fun z : (ℝ × ℝ) × ℝ => ⟪w z.1.1 i z.1.2, deriv (Γ z.1.1 i) z.2⟫ :=
      ((hw i).comp continuous_fst).inner
        ((hd i).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    obtain ⟨c, hc, hcq⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_forall_le' (a := 0)
      ((hw i).inner (hd i)).continuousOn fun z hz => hpos z.1 hz.1 i z.2
    have hK : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (-1 : ℝ) 2) :=
      (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
    obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous hg2.continuousOn) (c / 2) (half_pos hc)
    filter_upwards [Ioo_mem_nhdsGT (half_pos hc), Ioo_mem_nhdsGT hη,
      Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with b hb hbη hb1 u hu s t hst
    have hsn : Int.fract s = s - ⌊s⌋ := rfl
    have hf1 := Int.fract_nonneg s
    have hf2 := Int.fract_lt_one s
    let g : ℝ → ℝ := fun x => ⟪w u i s, Γ u i x⟫
    have hg : ∀ x, HasDerivAt g ⟪w u i s, deriv (Γ u i) x⟫ x := fun x =>
      (innerSL ℝ (w u i s)).hasFDerivAt.comp_hasDerivAt x (hΓ u i x).hasDerivAt
    have hlow : ∀ x, |x - s| < b → c / 2 ≤ deriv g x := fun x hx => by
      have e1 : w u i s = w u i (Int.fract s) := by
        rw [hsn, ← mul_one (⌊s⌋ : ℝ)]; exact ((hwp u i).sub_int_mul_eq _).symm
      have e2 : deriv (Γ u i) x = deriv (Γ u i) (x - ⌊s⌋) := by
        rw [← mul_one (⌊s⌋ : ℝ)]; exact ((hdp u).sub_int_mul_eq _).symm
      have hx1 := abs_lt.1 (hx.trans hb1.2)
      have h1 := huc ((u, Int.fract s), x - ⌊s⌋) ⟨⟨hu, hf1, hf2.le⟩, by constructor <;> linarith⟩
        ((u, Int.fract s), Int.fract s) ⟨⟨hu, hf1, hf2.le⟩, by linarith, by linarith⟩ (by
          rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_right (abs_nonneg _), hsn,
            sub_sub_sub_cancel_right]
          exact hx.trans hbη.2)
      have h2 := hcq (u, Int.fract s) ⟨hu, hf1, hf2.le⟩
      rw [(hg x).deriv, e1, e2]
      rw [Real.dist_eq] at h1
      simp only [uncurry] at h1 h2
      linarith [(abs_lt.1 h1).1]
    have key := (convex_Ioo (s - b) (s + b)).mul_sub_le_image_sub_of_le_deriv
      (f := g) (C := c / 2) (fun x _ => (hg x).continuousAt.continuousWithinAt)
      (fun x _ => (hg x).differentiableAt.differentiableWithinAt) fun x hx => by
        rw [interior_Ioo] at hx
        exact hlow x (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hs : s ∈ Ioo (s - b) (s + b) := ⟨by linarith [hb.1], by linarith [hb.1]⟩
    have ht : t ∈ Ioo (s - b) (s + b) :=
      ⟨by linarith [(abs_lt.1 hst).1], by linarith [(abs_lt.1 hst).2]⟩
    rw [inner_sub_right]
    rcases le_total s t with h1 | h1
    · nlinarith [key s hs t ht h1, hb.2]
    · nlinarith [key t ht s hs h1, hb.2]
  obtain ⟨c, hc, h⟩ := ((eventually_mem_nhdsWithin).and (eventually_all.2 hone)).exists
  exact ⟨c, hc, c, hc, fun u hu i s t hst => h i u hu s t hst⟩

namespace IsDirectedMotion

/-- The absolute form of the separation, for each curve. -/
theorem exists_abs (h : IsDirectedMotion H v) : ∃ c > 0, ∃ r > 0, ∀ u ∈ Icc (0 : ℝ) 1,
    ∀ i s t, |t - s| < r → c * |t - s| ≤ |⟪v u i s, H u i t - H u i s⟫| := by
  obtain ⟨c, hc, r, hr, h⟩ := h.separates
  exact ⟨c, hc, r, hr, fun u hu i s t hst => le_abs_of_mul_sq_le (h u hu i s t hst)⟩

/-- Separation and speed bound with one radius. -/
theorem bounds (h : IsDirectedMotion H v) : ∃ c C r : ℝ, 0 < c ∧ 0 < r ∧ ∀ u ∈ Icc (0 : ℝ) 1,
    ∀ i s t, |t - s| < r → c * (t - s) ^ 2 ≤ (t - s) * ⟪v u i s, H u i t - H u i s⟫ ∧
      ‖H u i t - H u i s‖ ≤ C * |t - s| := by
  obtain ⟨c, hc, r, hr, hs⟩ := h.separates
  obtain ⟨C, r', hr', hl⟩ := h.lipschitz
  exact ⟨c, C, min r r', hc, lt_min hr hr', fun u hu i s t hst =>
    ⟨hs u hu i s t (hst.trans_le (min_le_left _ _)),
      hl u hu i s t (hst.trans_le (min_le_right _ _))⟩⟩

/-- Along a directed motion the linking number of a curve with a short shift at right angles to
the direction does not change. -/
theorem exists_forall_loopLinking_eq (h : IsDirectedMotion H v) (i : ι) {w : ℝ → ℝ → E}
    (hw : Continuous (uncurry w)) (hwp : ∀ u, Periodic (w u) 1)
    (hperp : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ⟪v u i t, w u t⟫ = 0)
    (hw0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, w u t ≠ 0) :
    ∃ s₁ > (0 : ℝ), ∀ s ∈ Ioc 0 s₁,
      loopLinking (H 0 i) (fun t => H 0 i t + s • w 0 t) =
        loopLinking (H 1 i) (fun t => H 1 i t + s • w 1 t) := by
  obtain ⟨c, hc, r, hr, hd⟩ := h.exists_abs
  exact exists_forall_loopLinking_eq_of_directed (H := fun u => H u i) (v := fun u => v u i)
    (h.continuous i) (fun u => h.periodic u i) (fun u hu s t e => (h.injective u hu i i s t e).2)
    hc hr (fun u hu => hd u hu i) hw hwp hperp hw0

/-- A motion may be read from other starting points of the curves. -/
theorem shift (h : IsDirectedMotion H v) (a : ι → ℝ) :
    IsDirectedMotion (fun u i t => H u i (t + a i)) fun u i t => v u i (t + a i) where
  continuous i := (h.continuous i).comp (f := fun z : ℝ × ℝ => (z.1, z.2 + a i)) (by fun_prop)
  periodic u i t := by simp only [add_right_comm t 1 (a i), h.periodic u i _]
  injective u hu i j s t e := by
    obtain ⟨rfl, k, hk⟩ := h.injective u hu i j _ _ e
    exact ⟨rfl, k, by linarith⟩
  continuous_dir i := (h.continuous_dir i).comp (f := fun z : ℝ × ℝ => (z.1, z.2 + a i))
    (by fun_prop)
  periodic_dir u i t := by simp only [add_right_comm t 1 (a i), h.periodic_dir u i _]
  norm_dir u i _ := h.norm_dir u i _
  separates := by
    obtain ⟨c, hc, r, hr, h⟩ := h.separates
    refine ⟨c, hc, r, hr, fun u hu i s t hst => ?_⟩
    have := h u hu i (s + a i) (t + a i) (by rwa [add_sub_add_right_eq_sub])
    rwa [add_sub_add_right_eq_sub] at this
  lipschitz := by
    obtain ⟨C, r, hr, h⟩ := h.lipschitz
    refine ⟨C, r, hr, fun u hu i s t hst => ?_⟩
    have := h u hu i (s + a i) (t + a i) (by rwa [add_sub_add_right_eq_sub])
    rwa [add_sub_add_right_eq_sub] at this

/-- A motion may be read through a map of the time. -/
theorem comp_time (h : IsDirectedMotion H v) {a : ℝ → ℝ} (ha : Continuous a)
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, a u ∈ Icc (0 : ℝ) 1) :
    IsDirectedMotion (fun u => H (a u)) fun u => v (a u) where
  continuous i := (h.continuous i).comp ((ha.comp continuous_fst).prodMk continuous_snd)
  periodic _ := h.periodic _
  injective u hu := h.injective _ (hmem u hu)
  continuous_dir i := (h.continuous_dir i).comp ((ha.comp continuous_fst).prodMk continuous_snd)
  periodic_dir _ := h.periodic_dir _
  norm_dir _ := h.norm_dir _
  separates := by
    obtain ⟨c, hc, r, hr, h⟩ := h.separates
    exact ⟨c, hc, r, hr, fun u hu => h _ (hmem u hu)⟩
  lipschitz := by
    obtain ⟨C, r, hr, h⟩ := h.lipschitz
    exact ⟨C, r, hr, fun u hu => h _ (hmem u hu)⟩

/-- Two motions, the second starting as the first ends, make one. -/
theorem trans (h : IsDirectedMotion H v) (h' : IsDirectedMotion H' v') (hH : H 1 = H' 0)
    (hv : v 1 = v' 0) :
    IsDirectedMotion (fun u => if u ≤ 1 / 2 then H (2 * u) else H' (2 * u - 1))
      fun u => if u ≤ 1 / 2 then v (2 * u) else v' (2 * u - 1) := by
  have glue : ∀ {F G : ℝ → ι → ℝ → E}, (∀ i, Continuous (uncurry fun u => F u i)) →
      (∀ i, Continuous (uncurry fun u => G u i)) → F 1 = G 0 → ∀ i,
      Continuous (uncurry fun u => (if u ≤ 1 / 2 then F (2 * u) else G (2 * u - 1)) i) := by
    intro F G hF hG e i
    have : (uncurry fun u => (if u ≤ 1 / 2 then F (2 * u) else G (2 * u - 1)) i) =
        fun z : ℝ × ℝ => if z.1 ≤ 1 / 2 then F (2 * z.1) i z.2 else G (2 * z.1 - 1) i z.2 :=
      funext fun z => by simp only [uncurry]; split_ifs <;> rfl
    rw [this]
    refine Continuous.if_le ((hF i).comp (f := fun z : ℝ × ℝ => (2 * z.1, z.2)) (by fun_prop))
      ((hG i).comp (f := fun z : ℝ × ℝ => (2 * z.1 - 1, z.2)) (by fun_prop)) continuous_fst
      continuous_const fun z hz => ?_
    rw [show 2 * z.1 = 1 by linarith, sub_self, e]
  obtain ⟨c, hc, r, hr, hs⟩ := h.separates
  obtain ⟨c', hc', r', hr', hs'⟩ := h'.separates
  obtain ⟨C, q, hq, hl⟩ := h.lipschitz
  obtain ⟨C', q', hq', hl'⟩ := h'.lipschitz
  refine ⟨glue h.continuous h'.continuous hH, fun u i => ?_, fun u hu => ?_,
    glue h.continuous_dir h'.continuous_dir hv, fun u i => ?_, fun u i => ?_,
    ⟨min c c', lt_min hc hc', min r r', lt_min hr hr', fun u hu i s t hst => ?_⟩,
    ⟨max C C', min q q', lt_min hq hq', fun u hu i s t hst => ?_⟩⟩
  · split_ifs
    exacts [h.periodic _ i, h'.periodic _ i]
  · split_ifs with hle
    exacts [h.injective _ ⟨by linarith [hu.1], by linarith⟩,
      h'.injective _ ⟨by linarith [not_le.1 hle], by linarith [hu.2]⟩]
  · split_ifs
    exacts [h.periodic_dir _ i, h'.periodic_dir _ i]
  · split_ifs
    exacts [h.norm_dir _ i, h'.norm_dir _ i]
  · show min c c' * (t - s) ^ 2 ≤ (t - s) *
      ⟪(if u ≤ 1 / 2 then v (2 * u) else v' (2 * u - 1)) i s,
        (if u ≤ 1 / 2 then H (2 * u) else H' (2 * u - 1)) i t -
          (if u ≤ 1 / 2 then H (2 * u) else H' (2 * u - 1)) i s⟫
    split_ifs with hle
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (hs _ ⟨by linarith [hu.1], by linarith⟩ i s t (hst.trans_le (min_le_left _ _)))
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
        (hs' _ ⟨by linarith [not_le.1 hle], by linarith [hu.2]⟩ i s t
          (hst.trans_le (min_le_right _ _)))
  · show ‖(if u ≤ 1 / 2 then H (2 * u) else H' (2 * u - 1)) i t -
      (if u ≤ 1 / 2 then H (2 * u) else H' (2 * u - 1)) i s‖ ≤ max C C' * |t - s|
    split_ifs with hle
    · exact (hl _ ⟨by linarith [hu.1], by linarith⟩ i s t (hst.trans_le (min_le_left _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · exact (hl' _ ⟨by linarith [not_le.1 hle], by linarith [hu.2]⟩ i s t
        (hst.trans_le (min_le_right _ _))).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

end IsDirectedMotion

section Examples

variable {γ γ' : ι → ℝ → E} {d d' : ι → ℝ → E}

/-- The normalised straight path between two fields. -/
def mixDirection (d d' : ι → ℝ → E) (u : ℝ) (i : ι) (t : ℝ) : E :=
  ‖(1 - unitClamp u) • d i t + unitClamp u • d' i t‖⁻¹ •
    ((1 - unitClamp u) • d i t + unitClamp u • d' i t)

/-- **A change of direction** of resting curves. -/
theorem IsDirectedMotion.changeDirection (h : IsDirectedMotion (fun _ => γ) fun _ => d)
    (h' : IsDirectedMotion (fun _ => γ) fun _ => d') :
    IsDirectedMotion (fun _ => γ) (mixDirection d d') := by
  obtain ⟨c, hc, r, hr, hs⟩ := h.separates
  obtain ⟨c', hc', r', hr', hs'⟩ := h'.separates
  set V : ℝ → ι → ℝ → E := fun u i t => (1 - unitClamp u) • d i t + unitClamp u • d' i t
  have hsum : ∀ u i s t, |t - s| < min r r' →
      min c c' * (t - s) ^ 2 ≤ (t - s) * ⟪V u i s, γ i t - γ i s⟫ := fun u i s t hst => by
    have a := hs 0 (left_mem_Icc.2 zero_le_one) i s t (hst.trans_le (min_le_left _ _))
    have b := hs' 0 (left_mem_Icc.2 zero_le_one) i s t (hst.trans_le (min_le_right _ _))
    have ha := unitClamp_mem u
    simp only [V, inner_add_left, real_inner_smul_left]
    nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 ha.2), mul_le_mul_of_nonneg_left b ha.1,
      mul_le_mul_of_nonneg_right (min_le_left c c') (sq_nonneg (t - s)),
      mul_le_mul_of_nonneg_right (min_le_right c c') (sq_nonneg (t - s)), ha.1, ha.2]
  have hV0 : ∀ u i t, 0 < ‖V u i t‖ := fun u i t => norm_pos_iff.2 fun e => by
    have hr2 : 0 < min r r' / 2 := by have := lt_min hr hr'; linarith
    have := hsum u i t (t + min r r' / 2) (by
      rw [add_sub_cancel_left, abs_of_pos hr2]; linarith)
    rw [e, inner_zero_left, mul_zero, add_sub_cancel_left] at this
    nlinarith [mul_pos (lt_min hc hc') (pow_pos hr2 2)]
  have hV1 : ∀ u i t, ‖V u i t‖ ≤ 1 := fun u i t => by
    refine (norm_add_le _ _).trans_eq ?_
    have ha := unitClamp_mem u
    rw [norm_smul, norm_smul, h.norm_dir 0, h'.norm_dir 0,
      Real.norm_of_nonneg (sub_nonneg.2 ha.2), Real.norm_of_nonneg ha.1]
    ring
  refine ⟨h.continuous, h.periodic, h.injective, fun i => ?_, fun u i t => ?_, fun u i t => ?_,
    ⟨min c c', lt_min hc hc', min r r', lt_min hr hr', fun u _ i s t hst => ?_⟩, h.lipschitz⟩
  · have hc0 : ∀ {e : ι → ℝ → E}, Continuous (uncurry fun _ : ℝ => e i) → Continuous (e i) :=
      fun he => he.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
    have hV : Continuous (uncurry fun u => V u i) :=
      ((continuous_const.sub (continuous_unitClamp.comp continuous_fst)).smul
        ((hc0 (h.continuous_dir i)).comp continuous_snd)).add
      ((continuous_unitClamp.comp continuous_fst).smul
        ((hc0 (h'.continuous_dir i)).comp continuous_snd))
    exact (hV.norm.inv₀ fun z => (hV0 z.1 i z.2).ne').smul hV
  · simp [mixDirection, h.periodic_dir 0 i t, h'.periodic_dir 0 i t]
  · show ‖‖V u i t‖⁻¹ • V u i t‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hV0 u i t).ne']
  · show min c c' * (t - s) ^ 2 ≤ (t - s) * ⟪‖V u i s‖⁻¹ • V u i s, γ i t - γ i s⟫
    rw [real_inner_smul_left]
    have h1 := hsum u i s t hst
    have h2 : 1 ≤ ‖V u i s‖⁻¹ := (one_le_inv₀ (hV0 u i s)).2 (hV1 u i s)
    have h3 : 0 ≤ min c c' * (t - s) ^ 2 := mul_nonneg (lt_min hc hc').le (sq_nonneg _)
    nlinarith

@[simp] lemma mixDirection_zero (h : ∀ i t, ‖d i t‖ = 1) : mixDirection d d' 0 = d := by
  funext i t; simp [mixDirection, h i t]

@[simp] lemma mixDirection_one (h : ∀ i t, ‖d' i t‖ = 1) : mixDirection d d' 1 = d' := by
  funext i t; simp [mixDirection, h i t]

/-- **A change of parameter** of resting curves by maps that stretch by a positive factor at
least. -/
theorem IsDirectedMotion.changeParameter [Finite ι] (h : IsDirectedMotion (fun _ => γ) fun _ => d)
    {σ : ℝ → ι → ℝ → ℝ} (hσ : ∀ i, Continuous (uncurry fun u => σ u i))
    (hσp : ∀ u i x, σ u i (x + 1) = σ u i x + 1) {ε : ℝ} (hε : 0 < ε)
    (hslope : ∀ u i s t, s ≤ t → ε * (t - s) ≤ σ u i t - σ u i s) {K : ℝ}
    (hbound : ∀ u i s t, s ≤ t → σ u i t - σ u i s ≤ K * (t - s)) :
    IsDirectedMotion (fun u i t => γ i (σ u i t)) fun u i t => d i (σ u i t) := by
  have hc0 : ∀ {e : ι → ℝ → E} {i : ι}, Continuous (uncurry fun _ : ℝ => e i) →
      Continuous (e i) := fun he => he.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
  have hshift : ∀ u i x (k : ℤ), σ u i (x + k) = σ u i x + k := fun u i x k => by
    have hp : Periodic (fun x => σ u i x - x) 1 := fun x => by simp only [hσp]; ring
    have := hp.int_mul k x
    simp only [mul_one] at this
    linarith
  refine ⟨fun i => (hc0 (h.continuous i)).comp (hσ i),
    fun u i t => by simp only [hσp, h.periodic 0 i _], ?_,
    fun i => (hc0 (h.continuous_dir i)).comp (hσ i),
    fun u i t => by simp only [hσp, h.periodic_dir 0 i _], fun u i t => h.norm_dir 0 i _, ?_, ?_⟩
  · intro u _ i j s t e
    obtain ⟨rfl, k, hk⟩ := h.injective 0 (left_mem_Icc.2 zero_le_one) i j _ _ e
    refine ⟨rfl, k, ?_⟩
    rw [← hshift] at hk
    rcases lt_trichotomy t (s + k) with c | c | c
    · nlinarith [hslope u i t (s + k) c.le]
    · exact c
    · nlinarith [hslope u i (s + k) t c.le]
  · obtain ⟨c, hc, r, hr, hs⟩ := h.separates
    have hnear : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t - s| < η →
        |σ u i t - σ u i s| < r := fun i => by
      obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1
        (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
          (isCompact_Icc (a := (-1 : ℝ)) (b := 2))).uniformContinuousOn_of_continuous
            (hσ i).continuousOn) r hr
      filter_upwards [Ioo_mem_nhdsGT hη, Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)]
        with b hb hb1 u hu' s t hst
      have h1 := Int.fract_nonneg s
      have h2 := Int.fract_lt_one s
      have h3 := abs_lt.1 (hst.trans hb1.2)
      have hsn : Int.fract s = s - ⌊s⌋ := rfl
      have := hu (u, t - ⌊s⌋) ⟨hu', by constructor <;> linarith⟩
        (u, Int.fract s) ⟨hu', by linarith, by linarith⟩ (by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, hsn,
            sub_sub_sub_cancel_right]
          exact hst.trans hb.2)
      simp only [uncurry, Real.dist_eq] at this
      have e1 := hshift u i (t - ⌊s⌋) ⌊s⌋
      have e2 := hshift u i (Int.fract s) ⌊s⌋
      rw [sub_add_cancel] at e1
      rw [Int.fract_add_floor] at e2
      rwa [e1, e2, add_sub_add_right_eq_sub]
    obtain ⟨η, hη, hn⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 hnear)).exists
    refine ⟨c * ε, mul_pos hc hε, η, hη, fun u hu i s t hst => ?_⟩
    have h1 := hs 0 (left_mem_Icc.2 zero_le_one) i (σ u i s) (σ u i t) (hn i u hu s t hst)
    set X := ⟪d i (σ u i s), γ i (σ u i t) - γ i (σ u i s)⟫
    rcases lt_trichotomy s t with e | rfl | e
    · have h2 := hslope u i s t e.le
      have hpos : 0 < σ u i t - σ u i s := by nlinarith
      have h4 : c * (σ u i t - σ u i s) ≤ X :=
        le_of_mul_le_mul_left (a := σ u i t - σ u i s) (by nlinarith) hpos
      nlinarith [mul_le_mul_of_nonneg_left h2 hc.le,
        mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 e.le)]
    · simp
    · have h2 := hslope u i t s e.le
      have hpos : 0 < σ u i s - σ u i t := by nlinarith
      have h4 : c * (σ u i s - σ u i t) ≤ -X :=
        le_of_mul_le_mul_left (a := σ u i s - σ u i t) (by nlinarith) hpos
      nlinarith [mul_le_mul_of_nonneg_left h2 hc.le,
        mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 e.le)]

  · obtain ⟨C, r, hr, hl⟩ := h.lipschitz
    refine ⟨max C 0 * max K 1, r / max K 1, div_pos hr (lt_max_of_lt_right one_pos),
      fun u hu i s t hst => ?_⟩
    have hK : |σ u i t - σ u i s| ≤ max K 1 * |t - s| := by
      rcases le_total s t with e | e
      · rw [abs_of_nonneg (sub_nonneg.2 e), abs_of_nonneg (by nlinarith [hslope u i s t e])]
        exact (hbound u i s t e).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 e))
      · rw [abs_sub_comm, abs_sub_comm t s, abs_of_nonneg (sub_nonneg.2 e),
          abs_of_nonneg (by nlinarith [hslope u i t s e])]
        exact (hbound u i t s e).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 e))
    have hlt : |σ u i t - σ u i s| < r := hK.trans_lt
      ((lt_div_iff₀' (lt_max_of_lt_right one_pos)).1 hst)
    refine (hl 0 (left_mem_Icc.2 zero_le_one) i _ _ hlt).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_max_left _ _) hK (abs_nonneg _) (le_max_right _ _)

/-- **A straight motion** between two families with one direction, if it stays injective. -/
theorem IsDirectedMotion.straight (h : IsDirectedMotion (fun _ => γ) fun _ => d)
    (h' : IsDirectedMotion (fun _ => γ') fun _ => d)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, (1 - u) • γ i s + u • γ' i s =
      (1 - u) • γ j t + u • γ' j t → i = j ∧ ∃ k : ℤ, t = s + k) :
    IsDirectedMotion (fun u i t => (1 - unitClamp u) • γ i t + unitClamp u • γ' i t)
      fun _ => d := by
  obtain ⟨c, hc, r, hr, hs⟩ := h.separates
  obtain ⟨c', hc', r', hr', hs'⟩ := h'.separates
  obtain ⟨C, q, hq, hl⟩ := h.lipschitz
  obtain ⟨C', q', hq', hl'⟩ := h'.lipschitz
  have hc0 : ∀ {e : ι → ℝ → E} {i : ι}, Continuous (uncurry fun _ : ℝ => e i) →
      Continuous (e i) := fun he => he.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
  refine ⟨fun i => ((continuous_const.sub (continuous_unitClamp.comp continuous_fst)).smul
      ((hc0 (h.continuous i)).comp continuous_snd)).add
      ((continuous_unitClamp.comp continuous_fst).smul
        ((hc0 (h'.continuous i)).comp continuous_snd)),
    fun u i t => by simp only [h.periodic 0 i t, h'.periodic 0 i t],
    fun u hu => ?_, h.continuous_dir, h.periodic_dir, h.norm_dir,
    ⟨min c c', lt_min hc hc', min r r', lt_min hr hr', fun u hu i s t hst => ?_⟩,
    ⟨max C C', min q q', lt_min hq hq', fun u hu i s t hst => ?_⟩⟩
  · rw [unitClamp_of_mem hu]; exact hinj u hu
  · have a := hs u hu i s t (hst.trans_le (min_le_left _ _))
    have b := hs' u hu i s t (hst.trans_le (min_le_right _ _))
    simp only [unitClamp_of_mem hu, inner_sub_right, inner_add_right, real_inner_smul_right]
      at a b ⊢
    nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 hu.2), mul_le_mul_of_nonneg_left b hu.1,
      mul_le_mul_of_nonneg_right (min_le_left c c') (sq_nonneg (t - s)),
      mul_le_mul_of_nonneg_right (min_le_right c c') (sq_nonneg (t - s)), hu.1, hu.2]
  · have a := hl u hu i s t (hst.trans_le (min_le_left _ _))
    have b := hl' u hu i s t (hst.trans_le (min_le_right _ _))
    simp only [unitClamp_of_mem hu] at a b ⊢
    rw [show (1 - u) • γ i t + u • γ' i t - ((1 - u) • γ i s + u • γ' i s) =
      (1 - u) • (γ i t - γ i s) + u • (γ' i t - γ' i s) by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hu.2), Real.norm_of_nonneg hu.1]
    nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 hu.2), mul_le_mul_of_nonneg_left b hu.1,
      mul_le_mul_of_nonneg_right (le_max_left C C') (abs_nonneg (t - s)),
      mul_le_mul_of_nonneg_right (le_max_right C C') (abs_nonneg (t - s)), hu.1, hu.2]

/-- A motion may start from other points of the curves and end in other parameters, if these
stretch by factors between positive bounds. -/
theorem IsDirectedMotion.exists_reparametrised [Fintype ι] (h : IsDirectedMotion H v) (a : ι → ℝ)
    {χ : ι → ℝ → ℝ} (hχ : ∀ i, Continuous (χ i)) (hχp : ∀ i x, χ i (x + 1) = χ i x + 1)
    (hslope : ∀ i, ∃ ε > 0, ∃ C, ∀ s t, s ≤ t →
      ε * (t - s) ≤ χ i t - χ i s ∧ χ i t - χ i s ≤ C * (t - s)) :
    ∃ H' v' : ℝ → ι → ℝ → E, IsDirectedMotion H' v' ∧
      H' 0 = (fun i t => H 0 i (t + a i)) ∧ v' 0 = (fun i t => v 0 i (t + a i)) ∧
      H' 1 = (fun i t => H 1 i (χ i t)) ∧ v' 1 = fun i t => v 1 i (χ i t) := by
  choose ε hε C hC using hslope
  set K := 1 + ∑ j, |C j|
  have hK : ∀ i, C i ≤ K := fun i => by
    linarith [le_abs_self (C i), Finset.single_le_sum (f := fun j => |C j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)]
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hsum : 0 < 1 + ∑ j, 1 / ε j :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => (one_div_pos.2 (hε j)).le)
  set ε₀ := 1 / (1 + ∑ j, 1 / ε j)
  have hε₀ : ε₀ ≤ 1 ∧ ∀ i, ε₀ ≤ ε i := by
    refine ⟨(div_le_one hsum).2 ?_, fun i => ?_⟩
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (one_div_pos.2 (hε j)).le)
    · rw [one_div_le hsum (hε i)]
      linarith [Finset.single_le_sum (f := fun j => 1 / ε j)
        (fun j _ => (one_div_pos.2 (hε j)).le) (Finset.mem_univ i)]
  let τ : ℝ → ι → ℝ → ℝ := fun u i x => (1 - unitClamp u) * (x + a i) + unitClamp u * χ i x
  have hsl : ∀ u i s t, s ≤ t →
      ε₀ * (t - s) ≤ τ u i t - τ u i s ∧ τ u i t - τ u i s ≤ K * (t - s) := fun u i s t hst => by
    have hu := unitClamp_mem u
    obtain ⟨h1, h2⟩ := hC i s t hst
    have hts := sub_nonneg.2 hst
    have e : τ u i t - τ u i s =
        (1 - unitClamp u) * (t - s) + unitClamp u * (χ i t - χ i s) := by simp only [τ]; ring
    have q1 : ε₀ * (t - s) ≤ χ i t - χ i s :=
      (mul_le_mul_of_nonneg_right (hε₀.2 i) hts).trans h1
    have q2 : χ i t - χ i s ≤ K * (t - s) :=
      h2.trans (mul_le_mul_of_nonneg_right (hK i) hts)
    have q3 := mul_le_mul_of_nonneg_right hε₀.1 hts
    have q4 := mul_le_mul_of_nonneg_right hK1 hts
    rw [e]
    constructor <;> nlinarith [hu.1, hu.2]
  have hend := (h.comp_time (a := fun _ => 1) continuous_const
    fun _ _ => right_mem_Icc.2 zero_le_one).changeParameter (σ := τ)
    (fun i => ((continuous_const.sub (continuous_unitClamp.comp continuous_fst)).mul
      (continuous_snd.add continuous_const)).add ((continuous_unitClamp.comp continuous_fst).mul
        ((hχ i).comp continuous_snd)))
    (fun u i x => by simp only [τ, hχp]; ring) (one_div_pos.2 hsum)
    (fun u i s t e => (hsl u i s t e).1) (fun u i s t e => (hsl u i s t e).2)
  refine ⟨_, _, (h.shift a).trans hend (by funext i t; simp [τ]) (by funext i t; simp [τ]),
    ?_, ?_, ?_, ?_⟩ <;> funext i t <;> norm_num [τ]

/-- **A smooth motion** of regular closed curves is directed by its velocities. -/
theorem isDirectedMotion_smooth [Finite ι] {Γ : ℝ → ι → ℝ → E}
    (hΓ : ∀ i, ContDiff ℝ ∞ (uncurry fun u => Γ u i)) (hper : ∀ u i, Periodic (Γ u i) 1)
    (hreg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, deriv (Γ u i) t ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, Γ u i s = Γ u j t → i = j ∧ ∃ k : ℤ, t = s + k) :
    IsDirectedMotion (fun u => Γ (unitClamp u)) fun u i t =>
      ‖deriv (Γ (unitClamp u) i) t‖⁻¹ • deriv (Γ (unitClamp u) i) t := by
  have hd : ∀ i, Continuous (uncurry fun u => deriv (Γ (unitClamp u) i)) := fun i =>
    (contDiff_deriv_snd (hΓ i)).continuous.comp
      ((continuous_unitClamp.comp continuous_fst).prodMk continuous_snd)
  have hd0 : ∀ u i t, 0 < ‖deriv (Γ (unitClamp u) i) t‖ := fun u i t =>
    norm_pos_iff.2 (hreg _ (unitClamp_mem u) i t)
  have hdp : ∀ u i, Periodic (deriv (Γ u i)) 1 := fun u i t => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f t) (funext (hper u i))
  refine ⟨fun i => (hΓ i).continuous.comp
      ((continuous_unitClamp.comp continuous_fst).prodMk continuous_snd),
    fun u => hper _, fun u hu => by rw [unitClamp_of_mem hu]; exact hinj u hu,
    fun i => ((hd i).norm.inv₀ fun z => (hd0 z.1 i z.2).ne').smul (hd i),
    fun u i t => by simp [hdp (unitClamp u) i t],
    fun u i t => by simp [norm_smul, inv_mul_cancel₀ (hd0 u i t).ne'], ?_, ?_⟩
  rotate_left
  · have hone : ∀ i, ∀ᶠ C in atTop, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
        ‖deriv (Γ (unitClamp u) i) t‖ ≤ C := fun i => by
      obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn (hd i).continuousOn
      filter_upwards [eventually_ge_atTop C] with C' hC' u hu t
      have := hC (u, Int.fract t) ⟨hu, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      have e := (hdp (unitClamp u) i).sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one] at e
      simp only [uncurry] at this
      rw [show Int.fract t = t - ⌊t⌋ from rfl, e] at this
      exact this.trans hC'
    obtain ⟨C, hC⟩ := (eventually_all.2 hone).exists
    refine ⟨C, 1, one_pos, fun u hu i s t _ => ?_⟩
    have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := Γ (unitClamp u) i)
      (fun x _ => ((hΓ i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x)
      (fun x _ => hC i u hu x) (mem_univ s) (mem_univ t)
    rwa [Real.norm_eq_abs] at this
  refine exists_separates_of_acute hd
    (fun u i => ((hΓ i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
    (fun u => hper _) (fun i => ((hd i).norm.inv₀ fun z => (hd0 z.1 i z.2).ne').smul (hd i))
    (fun u i t => by simp [hdp (unitClamp u) i t]) fun u _ i t => ?_
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have := hd0 u i t
  positivity

end Examples

end Canon
