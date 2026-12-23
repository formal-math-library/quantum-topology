import Canon.Other.Proofs.Lemmas.Knot.Linking.GaussPhase
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.CrossingPosition
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeFrame

/-!
# The crossing circle links no component

A component in crossing position passes the unit disc once upwards and once downwards. Half the
solid angle of the circle, seen along the vertical poles, lifts continuously to a periodic function
along the component, so the circle has linking number zero with it.

## Main results

* `Canon.CassonHeegaard.IsCrossingPosition.linkingNumber_circle`
-/

noncomputable section

open Set Filter Function Topology
open scoped RealInnerProductSpace

namespace Canon.CassonHeegaard

open CrossingModel GaussIntegral

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Off the vertical half line under the circle the vertical direction is a pole. -/
private lemma isPoleAt_vertical {e : ℝ} (he : e = 1 ∨ e = -1) {x : E}
    (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 1 ∨ 0 < e * x 2) :
    IsPoleAt HopfPair.horizontalCircle x (e • EuclideanSpace.single (2 : Fin 3) 1) := by
  refine ⟨?_, fun t h => ?_⟩
  · rw [norm_smul]
    rcases he with rfl | rfl <;> simp
  · set v := x - HopfPair.horizontalCircle t
    have h2 : v 2 = x 2 := by simp [v, HopfPair.horizontalCircle]
    have hi : ⟪e • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), v⟫ = e * x 2 := by
      rw [real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul, h2]
    change ‖v‖ + ⟪e • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), v⟫ = 0 at h
    rw [hi] at h
    rcases hx with hx | hx
    · refine hx ?_
      have hsq := EuclideanSpace.real_norm_sq_eq v
      rw [Fin.sum_univ_three, h2, show ‖v‖ = -(e * x 2) by linarith] at hsq
      have h0 : v 0 ^ 2 + v 1 ^ 2 = 0 := by rcases he with rfl | rfl <;> linear_combination -hsq
      obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
      simp [v, HopfPair.horizontalCircle, sub_eq_zero] at a b
      rw [a, b]
      exact Real.cos_sq_add_sin_sq _
    · linarith [norm_nonneg v]

/-- The vertical primitives differ by a constant multiple of `4π` on a connected set on which both
poles are good. -/
private lemma exists_primitive_eq_add {S : Set E} (hS : IsPreconnected S)
    (hr : ∀ x ∈ S, x 0 ^ 2 + x 1 ^ 2 ≠ 1) :
    ∃ k : ℤ, ∀ x ∈ S,
      primitive HopfPair.horizontalCircle (fun _ => x) ((1 : ℝ) • EuclideanSpace.single 2 1) 0 =
        primitive HopfPair.horizontalCircle (fun _ => x) ((-1 : ℝ) • EuclideanSpace.single 2 1) 0 +
          4 * Real.pi * k := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  set P : ℝ → E → ℝ :=
    fun e x => primitive HopfPair.horizontalCircle (fun _ => x) (e • EuclideanSpace.single 2 1) 0
  have hp : ∀ {e : ℝ}, e = 1 ∨ e = -1 → ∀ x ∈ S,
      IsPoleAt HopfPair.horizontalCircle x (e • EuclideanSpace.single (2 : Fin 3) 1) := fun he x hx =>
    isPoleAt_vertical he (.inl (hr x hx))
  have hne : ∀ x ∈ S, ∀ t, HopfPair.horizontalCircle t ≠ x := fun x hx t e => hr x hx <| by
    rw [← e]; simp [HopfPair.horizontalCircle, Real.cos_sq_add_sin_sq]
  have hk : ∀ x ∈ S, ∃ k : ℤ, P 1 x - P (-1) x = 4 * Real.pi * k := fun x hx =>
    primitive_sub (δ := fun _ => x) HopfPair.contDiff_horizontalCircle HopfPair.periodic_horizontalCircle
      (fun s _ => hne x hx s) (hp (.inl rfl) x hx).1 (hp (.inr rfl) x hx).1
      (hp (.inl rfl) x hx).2 (hp (.inr rfl) x hx).2
  have hc : ContinuousOn (fun x => (P 1 x - P (-1) x) / (4 * Real.pi)) S :=
    (((continuousOn_primitive HopfPair.contDiff_horizontalCircle _).mono fun x hx =>
      (hp (.inl rfl) x hx).2).sub ((continuousOn_primitive HopfPair.contDiff_horizontalCircle _).mono
        fun x hx => (hp (.inr rfl) x hx).2)).div_const _
  obtain ⟨k, hk₀⟩ := hk x₀ hx₀
  refine ⟨k, fun x hx => ?_⟩
  have := hS.constant_of_mapsTo Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range hc
    (fun y hy => by
      obtain ⟨j, hj⟩ := hk y hy
      exact ⟨j, by simp only; rw [hj]; field_simp⟩) hx hx₀
  change (P 1 x - P (-1) x) / (4 * Real.pi) = (P 1 x₀ - P (-1) x₀) / (4 * Real.pi) at this
  rw [hk₀, div_left_inj' (by positivity)] at this
  linarith

/-- The region beyond the unit cylinder is connected. -/
private lemma isPreconnected_outside : IsPreconnected {x : E | 1 < x 0 ^ 2 + x 1 ^ 2} := by
  have : {x : E | 1 < x 0 ^ 2 + x 1 ^ 2} = (fun p : ℝ × ℝ × ℝ =>
      (!₂[p.1 * Real.cos p.2.1, p.1 * Real.sin p.2.1, p.2.2] : E)) ''
        (Ioi 1 ×ˢ (univ ×ˢ univ)) := by
    ext x
    simp only [mem_ofPred_eq, mem_image, mem_prod, mem_Ioi, mem_univ, and_true, Prod.exists]
    constructor
    · intro hx
      set w : ℂ := ⟨x 0, x 1⟩
      have hw : 1 < ‖w‖ := by
        rw [← one_lt_sq_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
        simp only [w]; linarith
      refine ⟨‖w‖, w.arg, x 2, hw, ?_⟩
      ext j
      fin_cases j
      exacts [Complex.norm_mul_cos_arg w, Complex.norm_mul_sin_arg w, rfl]
    · rintro ⟨r, a, z, hr, rfl⟩
      simp
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq]
      nlinarith
  rw [this]
  refine ((convex_Ioi _).prod (convex_univ.prod convex_univ)).isPreconnected.image _ ?_
  exact ((contDiff_euclidean (n := 1)).2 fun j => by
    fin_cases j <;> simp <;> fun_prop).continuous.continuousOn

variable {m : ℤ} {L : Link} {i : Fin L.numComponents} {t₀ u₀ c : ℝ}

namespace IsCrossingPosition

variable (h : IsCrossingPosition m L i t₀ u₀ c)
include h

/-- The other components stay off the disc. -/
lemma sq_radius_gt_of_ne {k : Fin L.numComponents} (hk : k ≠ i) {t : ℝ}
    (hz : L.curve k t 2 = 0) : 1 < L.curve k t 0 ^ 2 + L.curve k t 1 ^ 2 :=
  not_le.1 fun hr => hk (h.meets k t hr (by rw [hz]; norm_num)).1

/-- The windows of the two strands are apart. -/
lemma second_ne {z z' : ℝ} (hz : |z| ≤ 2) (hz' : |z'| ≤ 2) (j : ℤ) :
    t₀ + c * z / 16 + j ≠ u₀ - c * z' / 16 := fun e => by
  have e1 := congrArg (L.curve i) e
  rw [L.curve_add_int, h.first z hz, h.second z' hz'] at e1
  have := congrArg (fun p : E => p 0) e1
  simp [point, straight] at this
  norm_num at this

/-- The crossing circle has linking number zero with every component. -/
theorem linkingNumber_circle (k : Fin L.numComponents)
    (hd : AreDisjointLoops HopfPair.horizontalCircle (L.curve k)) : Canon.linkingNumber hd = 0 := by
  rcases ne_or_eq k i with hk | rfl
  · have hd' : AreDisjointLoops (fun t => (0 : E) + HopfPair.horizontalCircle t) (L.curve k) := by
      simpa using hd
    have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) HopfPair.horizontalCircle := by
      unfold HopfPair.horizontalCircle
      exact contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop
    refine Eq.trans (?_ : _ = Canon.linkingNumber hd') (linkingNumber_eq_zero_of_shrinking hsm
      HopfPair.periodic_horizontalCircle (fun u s t e => ?_) hd')
    · simp [Canon.linkingNumber]
    have h0 := congrArg (fun p : E => p 0) e
    have h1 := congrArg (fun p : E => p 1) e
    have h2 := congrArg (fun p : E => p 2) e
    simp [HopfPair.horizontalCircle] at h0 h1 h2
    have := h.sq_radius_gt_of_ne hk h2.symm
    rw [← h0, ← h1] at this
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * s),
      pow_le_one₀ u.2.1 u.2.2 (n := 2), sq_nonneg (u : ℝ)]
  set C := L.curve k
  have hC : Continuous C := (L.smooth k).continuous
  set P : ℝ → E → ℝ :=
    fun e x => primitive HopfPair.horizontalCircle (fun _ => x) (e • EuclideanSpace.single 2 1) 0
  obtain ⟨p, hp⟩ := exists_primitive_eq_add (S := {x : E | x 0 ^ 2 + x 1 ^ 2 < 1}) (by
    have hconv : Convex ℝ {x : E | x 0 ^ 2 + x 1 ^ 2 < 1} := by
      intro x hx y hy a b ha hb hab
      simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      have hle : (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 ≤
          a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2) := by
        obtain rfl : b = 1 - a := by linarith
        nlinarith [mul_nonneg (mul_nonneg ha hb)
          (add_nonneg (sq_nonneg (x 0 - y 0)) (sq_nonneg (x 1 - y 1)))]
      rcases ha.eq_or_lt with rfl | ha'
      · nlinarith
      · nlinarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]
    exact hconv.isPreconnected) fun x hx => hx.ne
  obtain ⟨q, hq⟩ := exists_primitive_eq_add isPreconnected_outside fun x hx => hx.ne'
  -- the primitive continued over the outside: from above, and from below after a shift
  set Ψ : E → ℝ := fun x =>
    if 0 < x 2 ∨ 1 < x 0 ^ 2 + x 1 ^ 2 then P 1 x else P (-1) x + 4 * Real.pi * q
  set δ : ℝ := Int.fract (u₀ - t₀)
  set step : ℝ → ℤ := fun t => if Int.fract (t - t₀) < δ then 1 else 0
  set θ : ℝ → ℝ := fun t => if C t 0 ^ 2 + C t 1 ^ 2 < 1 ∧ |C t 2| < 3 / 2
    then P 1 (C t) + 4 * Real.pi * (q - p : ℤ) else Ψ (C t) + 4 * Real.pi * (q - p : ℤ) * step t
  set D : ℝ := 4 * Real.pi * (q - p : ℤ)
  have hfar : ∀ z, |z| ≤ 2 → ∀ j : ℤ, δ + j ≠ c * z / 16 := fun z hz j e =>
    h.second_ne hz (z' := 0) (by norm_num) (⌊u₀ - t₀⌋ - j) (by
      push_cast
      simp only [δ, Int.fract] at e
      linarith)
  have hc := h.pos
  have hδ : 3 * c / 32 < δ ∧ δ < 1 - 3 * c / 32 := by
    constructor <;> by_contra hh
    · refine hfar (16 * δ / c) ?_ 0 (by push_cast; field_simp; ring)
      rw [abs_div, abs_of_pos hc, abs_of_nonneg (by linarith [Int.fract_nonneg (u₀ - t₀)]),
        div_le_iff₀ hc]
      linarith
    · refine hfar (16 * (δ - 1) / c) ?_ (-1) (by push_cast; field_simp; ring)
      rw [abs_div, abs_of_pos hc, abs_of_nonpos (by linarith [Int.fract_lt_one (u₀ - t₀)]),
        div_le_iff₀ hc]
      linarith
  have hhalf : ‖straight 0 / 2‖ = 1 / 2 := by
    rw [show straight 0 = 1 from Complex.ext rfl (zero_div 2)]
    simp
  -- inside the cylinder the upper ends of both windows are the first stretch
  have hwin : ∀ t, C t 0 ^ 2 + C t 1 ^ 2 ≤ 1 → |C t 2| ≤ 3 / 2 → C t 2 ≠ 0 →
      (0 < C t 2 → step t = 1) ∧ (C t 2 < 0 → step t = 0) := by
    intro t hr hz hz0
    obtain ⟨-, j, hj⟩ := h.meets k t hr hz
    obtain ⟨hz1, hz2⟩ := abs_le.1 hz
    change t = t₀ + c * C t 2 / 16 + j ∨ t = u₀ - c * C t 2 / 16 + j at hj
    set z := C t 2
    have hb : -(3 * c / 32) ≤ c * z / 16 ∧ c * z / 16 ≤ 3 * c / 32 := by
      constructor <;> nlinarith
    have hpos : 0 < z → 0 < c * z / 16 := fun h0 => by positivity
    have hneg : z < 0 → c * z / 16 < 0 := fun h0 => by nlinarith
    have hf : ∀ (v : ℝ) (n : ℤ), t - t₀ = v + n → 0 ≤ v → v < 1 → Int.fract (t - t₀) = v :=
      fun v n e h0 h1 => by rw [e, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨h0, h1⟩]
    simp only [step]
    constructor <;> intro hsign <;> rcases hj with hj | hj
    · rw [hf (c * z / 16) j (by linarith) (hpos hsign).le (by linarith), if_pos (by linarith)]
    · rw [hf (δ - c * z / 16) (⌊u₀ - t₀⌋ + j) (by
        simp only [δ, Int.fract]; push_cast; linarith) (by linarith) (by linarith [hpos hsign]),
        if_pos (by linarith [hpos hsign])]
    · rw [hf (1 + c * z / 16) (j - 1) (by push_cast; linarith) (by linarith)
        (by linarith [hneg hsign]), if_neg (by linarith)]
    · rw [hf (δ - c * z / 16) (⌊u₀ - t₀⌋ + j) (by
        simp only [δ, Int.fract]; push_cast; linarith) (by linarith [hneg hsign]) (by linarith),
        if_neg (by linarith [hneg hsign])]
  -- a point of the disc is in a window
  have hdisc : ∀ t, ¬(0 < C t 2 ∨ C t 2 < 0 ∨ 1 < C t 0 ^ 2 + C t 1 ^ 2) →
      C t 0 ^ 2 + C t 1 ^ 2 < 1 ∧ |C t 2| < 3 / 2 := by
    intro t ht
    simp only [not_or, not_lt] at ht
    have hz : C t 2 = 0 := le_antisymm ht.1 ht.2.1
    refine ⟨?_, by rw [hz]; norm_num⟩
    obtain ⟨-, j, hj⟩ := h.meets k t ht.2.2 (by rw [hz]; norm_num)
    change t = t₀ + c * C t 2 / 16 + j ∨ t = u₀ - c * C t 2 / 16 + j at hj
    rw [hz] at hj
    rcases hj with hj | hj
    · rw [show C t = point m (-(straight 0 / 2)) 0 by
        rw [hj]; exact (L.curve_add_int k _ j).trans (h.first 0 (by norm_num)),
        radius_point h.sign]
      rw [norm_neg, hhalf]
      norm_num
    · rw [show C t = point m (straight 0 / 2) 0 by
        rw [hj]; exact (L.curve_add_int k _ j).trans (h.second 0 (by norm_num)),
        radius_point h.sign]
      rw [hhalf]
      norm_num
  have hθΨ : ∀ t, (0 < C t 2 ∨ C t 2 < 0 ∨ 1 < C t 0 ^ 2 + C t 1 ^ 2) →
      θ t = Ψ (C t) + D * step t := by
    intro t ht
    by_cases hA : C t 0 ^ 2 + C t 1 ^ 2 < 1 ∧ |C t 2| < 3 / 2
    · simp only [θ, if_pos hA, Ψ]
      rcases ht with hz | hz | hz
      · rw [(hwin t hA.1.le hA.2.le hz.ne').1 hz, if_pos (.inl hz)]
        simp [D]
      · rw [(hwin t hA.1.le hA.2.le hz.ne).2 hz,
          if_neg (by rintro (h' | h') <;> linarith [hA.1]),
          show P 1 (C t) = P (-1) (C t) + 4 * Real.pi * p from hp _ hA.1]
        push_cast
        ring
      · linarith [hA.1]
    · simp only [θ, if_neg hA, D]
  have hPc : ∀ {e : ℝ}, e = 1 ∨ e = -1 → ∀ x : E, x 0 ^ 2 + x 1 ^ 2 ≠ 1 ∨ 0 < e * x 2 →
      ContinuousAt (P e) x := fun {e} he x hx => by
    refine ((continuousOn_primitive HopfPair.contDiff_horizontalCircle
      (e • EuclideanSpace.single (2 : Fin 3) 1)).mono (fun y (hy : y ∈ {y : E |
        y 0 ^ 2 + y 1 ^ 2 ≠ 1} ∪ {y : E | 0 < e * y 2}) =>
          (isPoleAt_vertical (x := y) he hy).2)).continuousAt ?_
    exact ((isOpen_ne_fun (by fun_prop) continuous_const).union
      (isOpen_lt continuous_const (by fun_prop))).mem_nhds hx
  have hΨ : ∀ x : E, (0 < x 2 ∨ x 2 < 0 ∨ 1 < x 0 ^ 2 + x 1 ^ 2) → ContinuousAt Ψ x := by
    intro x hx
    by_cases hU : 0 < x 2 ∨ 1 < x 0 ^ 2 + x 1 ^ 2
    · refine (hPc (.inl rfl) x (hU.elim (fun h0 => .inr (by linarith))
        fun h0 => .inl h0.ne')).congr ?_
      filter_upwards [((isOpen_lt continuous_const (by fun_prop : Continuous fun y : E => y 2)).union
        (isOpen_lt continuous_const
          (by fun_prop : Continuous fun y : E => y 0 ^ 2 + y 1 ^ 2))).mem_nhds hU] with y hy
      exact (if_pos hy).symm
    · have hz : x 2 < 0 := by
        rcases hx with h0 | h0 | h0
        exacts [absurd (.inl h0) hU, h0, absurd (.inr h0) hU]
      refine ((hPc (.inr rfl) x (.inr (by linarith))).add continuousAt_const).congr
        (f := fun y => P (-1) y + 4 * Real.pi * q) ?_
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun y : E => y 2)
        continuous_const).mem_nhds hz] with y hy
      by_cases hy' : 0 < y 2 ∨ 1 < y 0 ^ 2 + y 1 ^ 2
      · simp only [Ψ, if_pos hy']
        exact (hq y (hy'.resolve_left hy.not_gt)).symm
      · simp only [Ψ, if_neg hy']
  have hθ : Continuous θ := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    by_cases hA : C t 0 ^ 2 + C t 1 ^ 2 < 1 ∧ |C t 2| < 3 / 2
    · refine (((hPc (.inl rfl) (C t) (.inl hA.1.ne)).comp hC.continuousAt).add
        continuousAt_const).congr (f := fun u => P 1 (C u) + D) ?_
      filter_upwards [((isOpen_lt (by fun_prop : Continuous fun u => C u 0 ^ 2 + C u 1 ^ 2)
        continuous_const).inter (isOpen_lt (by fun_prop : Continuous fun u => |C u 2|)
          continuous_const)).mem_nhds hA] with u hu
      exact (if_pos hu).symm
    have hoff : 0 < C t 2 ∨ C t 2 < 0 ∨ 1 < C t 0 ^ 2 + C t 1 ^ 2 :=
      by_contra fun h' => hA (hdisc t h')
    have hst : ∀ z : ℝ, z = 0 → (∀ j : ℤ, t ≠ t₀ + c * z / 16 + j) ∧
        ∀ j : ℤ, t ≠ u₀ - c * z / 16 + j := by
      rintro z rfl
      constructor <;> intro j e <;> apply hA
      · rw [show C t = point m (-(straight 0 / 2)) 0 by
          rw [e]; exact (L.curve_add_int k _ j).trans (h.first 0 (by norm_num)),
          radius_point h.sign, point_apply_two]
        rw [norm_neg, hhalf]
        norm_num
      · rw [show C t = point m (straight 0 / 2) 0 by
          rw [e]; exact (L.curve_add_int k _ j).trans (h.second 0 (by norm_num)),
          radius_point h.sign, point_apply_two]
        rw [hhalf]
        norm_num
    obtain ⟨hs₀, hs₁⟩ := hst 0 rfl
    have hfr : Int.fract (t - t₀) ≠ δ := fun e => hs₁ (⌊t - t₀⌋ - ⌊u₀ - t₀⌋) (by
      simp only [δ, Int.fract] at e; push_cast; linarith)
    have hfr0 : t - t₀ ≠ ⌊t - t₀⌋ := fun e => hs₀ ⌊t - t₀⌋ (by linarith)
    have hcst : ∀ᶠ u in 𝓝 t, step u = step t := by
      have hcf : ContinuousAt (fun u => Int.fract (u - t₀)) t :=
        (continuousAt_fract hfr0).comp (f := fun u => u - t₀)
          (continuousAt_id.sub continuousAt_const)
      rcases hfr.lt_or_gt with hlt | hgt
      · filter_upwards [hcf.eventually_lt continuousAt_const hlt] with u hu
        simp only [step, if_pos hu, if_pos hlt]
      · filter_upwards [continuousAt_const.eventually_lt hcf hgt] with u hu
        simp only [step, if_neg hu.not_gt, if_neg hgt.not_gt]
    refine (((hΨ (C t) hoff).comp hC.continuousAt).add continuousAt_const).congr
      (f := fun u => Ψ (C u) + D * step t) ?_
    have h2c : Continuous fun u => C u 2 := by fun_prop
    have h01c : Continuous fun u => C u 0 ^ 2 + C u 1 ^ 2 := by fun_prop
    have hopen : IsOpen {u | 0 < C u 2 ∨ C u 2 < 0 ∨ 1 < C u 0 ^ 2 + C u 1 ^ 2} :=
      (isOpen_lt continuous_const h2c).union
        ((isOpen_lt h2c continuous_const).union (isOpen_lt continuous_const h01c))
    filter_upwards [hopen.mem_nhds hoff, hcst] with u hu hu'
    rw [hθΨ u hu, hu']
  have hθp : Periodic θ 1 := fun t => by
    simp only [θ, step, show C (t + 1) = C t from L.periodic k t,
      show t + 1 - t₀ = t - t₀ + 1 by ring, Int.fract_add_one]
  refine linkingNumber_eq_of_hasLogShift hd ⟨fun t => (θ t / 2 : ℝ) * Complex.I,
    (Complex.continuous_ofReal.comp (hθ.div_const 2)).mul continuous_const, fun t => ?_,
    fun t => by simp [hθp t]⟩
  have hne : ∀ s, HopfPair.horizontalCircle s ≠ C t := fun s => hd.apply_ne s t
  -- either pole gives the phase
  obtain ⟨e, n, he, hx, heq⟩ : ∃ (e : ℝ) (n : ℤ), (e = 1 ∨ e = -1) ∧
      (C t 0 ^ 2 + C t 1 ^ 2 ≠ 1 ∨ 0 < e * C t 2) ∧ θ t = P e (C t) + 4 * Real.pi * n := by
    by_cases hA : C t 0 ^ 2 + C t 1 ^ 2 < 1 ∧ |C t 2| < 3 / 2
    · exact ⟨1, q - p, .inl rfl, .inl hA.1.ne, by simp only [θ, if_pos hA]⟩
    have hoff := by_contra fun h' => hA (hdisc t h')
    rw [hθΨ t hoff]
    by_cases hU : 0 < C t 2 ∨ 1 < C t 0 ^ 2 + C t 1 ^ 2
    · refine ⟨1, (q - p) * step t, .inl rfl,
        hU.elim (fun h0 => .inr (by linarith)) fun h0 => .inl h0.ne', ?_⟩
      simp only [Ψ, if_pos hU, D]
      push_cast
      ring
    · refine ⟨-1, q + (q - p) * step t, .inr rfl, .inr ?_, ?_⟩
      · rcases hoff with h0 | h0 | h0
        exacts [absurd (.inl h0) hU, by linarith, absurd (.inr h0) hU]
      · simp only [Ψ, if_neg hU, D]
        push_cast
        ring
  show _ = gaussPhase HopfPair.horizontalCircle (C t)
  rw [gaussPhase_eq HopfPair.contDiff_horizontalCircle HopfPair.periodic_horizontalCircle hne
    (isPoleAt_vertical he hx)]
  simp only
  rw [heq]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
  push_cast
  ring

end IsCrossingPosition

end Canon.CassonHeegaard

end
