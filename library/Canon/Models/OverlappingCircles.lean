/-
Plane diagrams of round circles about two centres: the model of crossings in parallel copies.
-/
import Canon.Models.RoundUnknot
import Canon.Topology.Knot.Khovanov.BlackboardCable

/-!
# Circles about two centres

Circles about `(0, 0)` at height `0` and about `(1, 0)` at height `1`, of distinct radii in
`(3/4, 1]` for each centre, form a plane diagram: any two circles about different centres cross
in two points, mirror images in the horizontal axis, and the circle about `(1, 0)` is over.

## Main definitions

* `OverlappingCirclesModel.diagram`: the diagram of such a family of circles.
* `OverlappingCirclesModel.twoCircles`: the unit circles about the two centres.
* `OverlappingCirclesModel.parallels m`: `m` parallel copies of each of them.

## Main results

* `OverlappingCirclesModel.parallels_isBlackboardCable`: `parallels m` is a blackboard `m`-cable
  of `twoCircles`.
* `OverlappingCirclesModel.hasSign_iff`: a crossing is positive exactly below the axis.
* `OverlappingCirclesModel.ncard_crossings`: the number of crossings is twice the number of pairs
  of circles about different centres.
-/

noncomputable section

open Set Real Khovanov RoundUnknotModel

namespace OverlappingCirclesModel

/-- The first coordinate of the centre with number `z`; it is also the height of its circles. -/
def center (z : Fin 2) : ℝ := (z : ℕ)

theorem center_injective : Function.Injective center := fun _ _ h =>
  Fin.ext (Nat.cast_injective h)

theorem eq_of_ne_of_ne {a b c : Fin 2} (h₁ : a ≠ b) (h₂ : a ≠ c) : b = c := by omega

/-- The circle of radius `r` about `(center z, 0)`, at height `center z`, run counterclockwise. -/
def circleAt (z : Fin 2) (r t : ℝ) : (ℝ × ℝ) × ℝ :=
  ((center z + r * cos (2 * π * t), r * sin (2 * π * t)), center z)

/-- The velocity of a circle in the plane. -/
theorem hasDerivAt_circleAt (z : Fin 2) (r t : ℝ) : HasDerivAt (fun t => (circleAt z r t).1)
    (r * (-sin (2 * π * t) * (2 * π)), r * (cos (2 * π * t) * (2 * π))) t := by
  have ha : HasDerivAt (fun t => 2 * π * t) (2 * π) t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (2 * π)
  exact ((ha.cos.const_mul r).const_add (center z)).prodMk (ha.sin.const_mul r)

/-- A point of the circle has distance `r` from the centre. -/
theorem sq_radius (z : Fin 2) (r t : ℝ) :
    ((circleAt z r t).1.1 - center z) ^ 2 + (circleAt z r t).1.2 ^ 2 = r ^ 2 := by
  simp only [circleAt, add_sub_cancel_left]
  linear_combination r ^ 2 * cos_sq_add_sin_sq (2 * π * t)

/-- A point at distance `r > 0` from the centre lies on the circle. -/
theorem exists_circleAt_eq (z : Fin 2) {r : ℝ} (hr : 0 < r) {x : ℝ × ℝ}
    (h : (x.1 - center z) ^ 2 + x.2 ^ 2 = r ^ 2) : ∃ t, (circleAt z r t).1 = x := by
  let w : ℂ := ⟨x.1 - center z, x.2⟩
  have hn : ‖w‖ = r := by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h, Real.sqrt_sq hr.le]
  have hw : w ≠ 0 := by
    rw [← norm_ne_zero_iff, hn]
    exact hr.ne'
  refine ⟨Complex.arg w / (2 * π), ?_⟩
  have e : 2 * π * (Complex.arg w / (2 * π)) = Complex.arg w := by field_simp
  simp only [circleAt, e, Complex.cos_arg hw, Complex.sin_arg, hn]
  refine Prod.ext ?_ ?_
  · show center z + r * (w.re / r) = x.1
    rw [mul_div_cancel₀ _ hr.ne']
    simp [w]
  · show r * (w.im / r) = x.2
    rw [mul_div_cancel₀ _ hr.ne']

/-- Two circles of radii in `(3/4, 1]` about different centres do not meet on the axis. -/
theorem snd_ne_zero {z w : Fin 2} (hzw : z ≠ w) {r s : ℝ} (hr : 3 / 4 < r ∧ r ≤ 1)
    (hs : 3 / 4 < s ∧ s ≤ 1) {x : ℝ × ℝ} (h₁ : (x.1 - center z) ^ 2 + x.2 ^ 2 = r ^ 2)
    (h₂ : (x.1 - center w) ^ 2 + x.2 ^ 2 = s ^ 2) : x.2 ≠ 0 := by
  intro h0
  rw [h0] at h₁ h₂
  have e₁ := (sq_eq_sq_iff_eq_or_eq_neg).1 (show (x.1 - center z) ^ 2 = r ^ 2 by linarith)
  have e₂ := (sq_eq_sq_iff_eq_or_eq_neg).1 (show (x.1 - center w) ^ 2 = s ^ 2 by linarith)
  have hc : center w - center z = 1 ∨ center w - center z = -1 := by
    fin_cases z <;> fin_cases w <;> simp_all [center]
  rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂ <;> rcases hc with hc | hc <;> linarith

/-- Circles about two centres, with distinct radii in `(3/4, 1]` about each. -/
def diagram (n : ℕ) (z : Fin n → Fin 2) (r : Fin n → ℝ) (hr : ∀ i, 3 / 4 < r i ∧ r i ≤ 1)
    (hinj : Function.Injective fun i => (z i, r i)) : PlaneDiagram where
  n := n
  toFun i := circleAt (z i) (r i)
  smooth i := by unfold circleAt; fun_prop
  periodic i t := by simp only [circleAt, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  eq i j s t h := by
    have hz : z i = z j := center_injective (congrArg Prod.snd h)
    have a := sq_radius (z i) (r i) s
    rw [h, hz, sq_radius (z j) (r j) t] at a
    have hi := (hr i).1
    have hj := (hr j).1
    have hre : r i = r j := ((sq_eq_sq₀ (by linarith) (by linarith)).1 a).symm
    obtain rfl : i = j := hinj (Prod.ext hz hre)
    have h1 := congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.1) h
    have h2 := congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.2) h
    simp only [circleAt, add_right_inj] at h1 h2
    have h0 : r i ≠ 0 := ne_of_gt (by linarith)
    exact ⟨rfl, exists_int_of_sin_cos (mul_left_cancel₀ h0 h2) (mul_left_cancel₀ h0 h1)⟩
  deriv_ne_zero i t := by
    rw [(hasDerivAt_circleAt (z i) (r i) t).deriv]
    intro h
    have hi := (hr i).1
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hk : r i * (2 * π) ≠ 0 := mul_ne_zero (ne_of_gt (by linarith)) (by positivity)
    have hs : sin (2 * π * t) = 0 :=
      (mul_eq_zero.1 (show r i * (2 * π) * sin (2 * π * t) = 0 by
        linear_combination -h1)).resolve_left hk
    have hc : cos (2 * π * t) = 0 :=
      (mul_eq_zero.1 (show r i * (2 * π) * cos (2 * π * t) = 0 by
        linear_combination h2)).resolve_left hk
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [hs, hc] at this
    norm_num at this
  no_triple i j k s t u hij hik := by
    by_cases a : z i = z j
    · exact Or.inl (Prod.ext hij (congrArg center a))
    by_cases b : z i = z k
    · exact Or.inr (Or.inl (Prod.ext hik (congrArg center b)))
    exact Or.inr (Or.inr (Prod.ext (hij.symm.trans hik) (congrArg center (eq_of_ne_of_ne a b))))
  transverse i j s t h hne := by
    have hz : z i ≠ z j := fun e => hne (Prod.ext h (congrArg center e))
    have hy := snd_ne_zero hz (hr i) (hr j) (sq_radius (z i) (r i) s)
      (by rw [h]; exact sq_radius (z j) (r j) t)
    rw [(hasDerivAt_circleAt (z i) (r i) s).deriv, (hasDerivAt_circleAt (z j) (r j) t).deriv]
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [circleAt] at h1 h2 hy
    intro h0
    have hd : (center (z j) - center (z i)) * (r i * sin (2 * π * s)) = 0 := by
      refine (mul_eq_zero.1 (show (2 * π) ^ 2 *
        ((center (z j) - center (z i)) * (r i * sin (2 * π * s))) = 0 from ?_)).resolve_left
          (by positivity)
      linear_combination h0 + (2 * π) ^ 2 * r i * cos (2 * π * s) * h2 -
        (2 * π) ^ 2 * r i * sin (2 * π * s) * h1
    rcases mul_eq_zero.1 hd with e | e
    · exact hz (center_injective (sub_eq_zero.1 e)).symm
    · exact hy e
  finite := by
    refine (Set.toFinite (range fun p : Fin n × Fin n × Bool =>
      (((1 + r p.1 ^ 2 - r p.2.1 ^ 2) / 2,
        (if p.2.2 then (1 : ℝ) else -1) *
          Real.sqrt (r p.1 ^ 2 - ((1 + r p.1 ^ 2 - r p.2.1 ^ 2) / 2) ^ 2)) : ℝ × ℝ))).subset ?_
    rintro x ⟨i, j, s, t, hs, ht, hne⟩
    have hz : z i ≠ z j := fun e => hne (Prod.ext (hs.trans ht.symm) (congrArg center e))
    wlog h0 : z i = 0 generalizing i j s t
    · exact this j i t s ht hs (Ne.symm hne) hz.symm (by omega)
    have a := sq_radius (z i) (r i) s
    have b := sq_radius (z j) (r j) t
    rw [hs] at a
    rw [ht] at b
    rw [h0, show center 0 = 0 by simp [center], sub_zero] at a
    rw [show z j = 1 by omega, show center 1 = 1 by simp [center]] at b
    have hx : x.1 = (1 + r i ^ 2 - r j ^ 2) / 2 := by linarith
    have hsq : Real.sqrt (r i ^ 2 - ((1 + r i ^ 2 - r j ^ 2) / 2) ^ 2) = |x.2| := by
      rw [← hx, ← Real.sqrt_sq_eq_abs]
      congr 1
      linarith
    refine ⟨(i, j, decide (0 ≤ x.2)), Prod.ext hx.symm ?_⟩
    show (if decide (0 ≤ x.2) then (1 : ℝ) else -1) *
      Real.sqrt (r i ^ 2 - ((1 + r i ^ 2 - r j ^ 2) / 2) ^ 2) = x.2
    rw [hsq]
    by_cases hp : 0 ≤ x.2
    · simp [hp, abs_of_nonneg hp]
    · simp [hp, abs_of_neg (not_le.1 hp)]

variable {n : ℕ} {z : Fin n → Fin 2} {r : Fin n → ℝ} {hr : ∀ i, 3 / 4 < r i ∧ r i ≤ 1}
  {hinj : Function.Injective fun i => (z i, r i)}

/-- A crossing has a positive sign below the axis and a negative sign above it. -/
theorem hasSign_eq {x : ℝ × ℝ} {ε : SignType}
    (h : (diagram n z r hr hinj).HasSign x ε) : ε = SignType.sign (-x.2) := by
  obtain ⟨i, p, j, q, ⟨h1, h2, h3⟩, hε⟩ := h
  change center (z j) < center (z i) at h3
  have hz : z i = 1 ∧ z j = 0 := by
    have : (z j : ℕ) < (z i : ℕ) := Nat.cast_lt.1 h3
    omega
  change (circleAt (z i) (r i) p).1 = x at h1
  change (circleAt (z j) (r j) q).1 = x at h2
  rw [← hε]
  change SignType.sign
    ((deriv (fun t => (circleAt (z i) (r i) t).1) p).1 *
        (deriv (fun t => (circleAt (z j) (r j) t).1) q).2 -
      (deriv (fun t => (circleAt (z i) (r i) t).1) p).2 *
        (deriv (fun t => (circleAt (z j) (r j) t).1) q).1) = _
  rw [(hasDerivAt_circleAt (z i) (r i) p).deriv, (hasDerivAt_circleAt (z j) (r j) q).deriv]
  have a1 := congrArg Prod.fst h1
  have a2 := congrArg Prod.snd h1
  have b1 := congrArg Prod.fst h2
  have b2 := congrArg Prod.snd h2
  simp only [circleAt, hz.1, hz.2, center] at a1 a2 b1 b2
  norm_num at a1 b1
  set S := sin (2 * π * p)
  set C := cos (2 * π * p)
  set S' := sin (2 * π * q)
  set C' := cos (2 * π * q)
  rw [show r i * (-S * (2 * π)) * (r j * (C' * (2 * π))) -
      r i * (C * (2 * π)) * (r j * (-S' * (2 * π))) = (2 * π) ^ 2 * -x.2 by
    linear_combination -((2 * π) ^ 2 * x.1) * a2 + ((2 * π) ^ 2 * x.2) * a1 +
      ((2 * π) ^ 2 * (r i * C)) * b2 - ((2 * π) ^ 2 * (r i * S)) * b1]
  rw [sign_mul, sign_pos (by positivity : (0 : ℝ) < (2 * π) ^ 2), one_mul]

/-- The crossings are the points at distance `r i` from `(0, 0)` and `r j` from `(1, 0)`, for a
circle `i` about the first centre and a circle `j` about the second. -/
theorem mem_crossings_iff {x : ℝ × ℝ} :
    x ∈ (diagram n z r hr hinj).crossings ↔ ∃ i j, z i = 0 ∧ z j = 1 ∧
      x.1 ^ 2 + x.2 ^ 2 = r i ^ 2 ∧ (x.1 - 1) ^ 2 + x.2 ^ 2 = r j ^ 2 := by
  constructor
  · rintro ⟨i, j, s, t, hs, ht, hne⟩
    have hz : z i ≠ z j := fun e => hne (Prod.ext (hs.trans ht.symm) (congrArg center e))
    change (circleAt (z i) (r i) s).1 = x at hs
    change (circleAt (z j) (r j) t).1 = x at ht
    wlog h0 : z i = 0 generalizing i j s t
    · exact this j i t s (Ne.symm hne) hz.symm ht hs (by omega)
    have hj : z j = 1 := by omega
    have a := sq_radius (z i) (r i) s
    have b := sq_radius (z j) (r j) t
    rw [hs, h0] at a
    rw [ht, hj] at b
    simp only [center, Fin.val_zero, Nat.cast_zero, sub_zero] at a
    simp only [center, Fin.val_one, Nat.cast_one] at b
    exact ⟨i, j, h0, hj, a, b⟩
  · rintro ⟨i, j, hi, hj, a, b⟩
    have := (hr i).1
    have := (hr j).1
    obtain ⟨s, hs⟩ := exists_circleAt_eq (z i) (show 0 < r i by linarith) (x := x)
      (by simpa [hi, center] using a)
    obtain ⟨t, ht⟩ := exists_circleAt_eq (z j) (show 0 < r j by linarith) (x := x)
      (by simpa [hj, center] using b)
    refine ⟨i, j, s, t, hs, ht, fun h => ?_⟩
    have hc := center_injective (show center (z i) = center (z j) from congrArg Prod.snd h)
    rw [hi, hj] at hc
    exact absurd hc (by decide)

/-- A crossing has a sign: positive below the axis, negative above it. -/
theorem hasSign_iff {x : ℝ × ℝ} {ε : SignType} :
    (diagram n z r hr hinj).HasSign x ε ↔
      x ∈ (diagram n z r hr hinj).crossings ∧ ε = SignType.sign (-x.2) := by
  constructor
  · intro h
    refine ⟨?_, hasSign_eq h⟩
    obtain ⟨i, p, j, q, ⟨h1, h2, h3⟩, -⟩ := h
    exact ⟨i, j, p, q, h1, h2, fun e => by rw [e] at h3; exact lt_irrefl _ h3⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨i, j, hi, hj, a, b⟩ := mem_crossings_iff.1 h
    have := (hr i).1
    have := (hr j).1
    obtain ⟨s, hs⟩ := exists_circleAt_eq (z i) (show 0 < r i by linarith) (x := x)
      (by simpa [hi, center] using a)
    obtain ⟨t, ht⟩ := exists_circleAt_eq (z j) (show 0 < r j by linarith) (x := x)
      (by simpa [hj, center] using b)
    have hx : (diagram n z r hr hinj).IsCrossing x j t i s :=
      ⟨ht, hs, show center (z i) < center (z j) by simp [hi, hj, center]⟩
    have hs' : (diagram n z r hr hinj).HasSign x
        ((diagram n z r hr hinj).crossingSign j t i s) := ⟨j, t, i, s, hx, rfl⟩
    rwa [← hasSign_eq hs']

/-- The height of the meeting point of the circles `i` and `j` above the axis. -/
def meetHeight (r : Fin n → ℝ) (i j : Fin n) : ℝ :=
  Real.sqrt (r i ^ 2 - ((1 + r i ^ 2 - r j ^ 2) / 2) ^ 2)

/-- The crossings are two points for every pair of circles about different centres. -/
theorem ncard_crossings : (diagram n z r hr hinj).crossings.ncard =
    2 * (Finset.univ.filter fun p : Fin n × Fin n => z p.1 = 0 ∧ z p.2 = 1).card := by
  classical
  have hpos : ∀ i j, 0 < r i ^ 2 - ((1 + r i ^ 2 - r j ^ 2) / 2) ^ 2 := by
    intro i j
    obtain ⟨a, b⟩ := hr i
    obtain ⟨c, d⟩ := hr j
    have h1 : 0 < r i - (1 + r i ^ 2 - r j ^ 2) / 2 := by nlinarith
    have h2 : 0 < r i + (1 + r i ^ 2 - r j ^ 2) / 2 := by nlinarith
    nlinarith [mul_pos h1 h2]
  let f : (Fin n × Fin n) × Bool → ℝ × ℝ := fun p =>
    ((1 + r p.1.1 ^ 2 - r p.1.2 ^ 2) / 2,
      (if p.2 then 1 else -1) * meetHeight r p.1.1 p.1.2)
  let T := (Finset.univ.filter fun p : Fin n × Fin n => z p.1 = 0 ∧ z p.2 = 1) ×ˢ
    (Finset.univ : Finset Bool)
  have hf : ∀ p : (Fin n × Fin n) × Bool, (f p).1 ^ 2 + (f p).2 ^ 2 = r p.1.1 ^ 2 ∧
      ((f p).1 - 1) ^ 2 + (f p).2 ^ 2 = r p.1.2 ^ 2 := by
    intro p
    have e : (f p).2 ^ 2 =
        r p.1.1 ^ 2 - ((1 + r p.1.1 ^ 2 - r p.1.2 ^ 2) / 2) ^ 2 := by
      simp only [f, meetHeight, mul_pow, Real.sq_sqrt (hpos p.1.1 p.1.2).le]
      split_ifs <;> ring
    rw [e]
    constructor <;> simp only [f] <;> ring
  have hset : (diagram n z r hr hinj).crossings = f '' (T : Set _) := by
    ext x
    simp only [mem_crossings_iff, mem_image, Finset.mem_coe, T, Finset.mem_product,
      Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    constructor
    · rintro ⟨i, j, hi, hj, a, b⟩
      refine ⟨((i, j), decide (0 ≤ x.2)), ⟨hi, hj⟩, ?_⟩
      have hx : x.1 = (1 + r i ^ 2 - r j ^ 2) / 2 := by linarith
      have hsq : meetHeight r i j = |x.2| := by
        rw [meetHeight, ← hx, ← Real.sqrt_sq_eq_abs]
        congr 1
        linarith
      refine Prod.ext hx.symm ?_
      simp only [f, hsq]
      by_cases hp : 0 ≤ x.2
      · simp [hp, abs_of_nonneg hp]
      · simp [hp, abs_of_neg (not_le.1 hp)]
    · rintro ⟨⟨⟨i, j⟩, b⟩, ⟨hi, hj⟩, rfl⟩
      exact ⟨i, j, hi, hj, hf _⟩
  have hinjOn : InjOn f (T : Set _) := by
    rintro ⟨⟨i, j⟩, b⟩ hp ⟨⟨i', j'⟩, b'⟩ hp' h
    simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and, and_true] at hp hp'
    obtain ⟨a₁, a₂⟩ := hf ((i, j), b)
    obtain ⟨c₁, c₂⟩ := hf ((i', j'), b')
    rw [h, c₁] at a₁
    rw [h, c₂] at a₂
    dsimp only at a₁ a₂
    have hi : i' = i := hinj (Prod.ext (hp'.1.trans hp.1.symm)
      ((sq_eq_sq₀ (by linarith [(hr i').1]) (by linarith [(hr i).1])).1 a₁))
    have hj : j' = j := hinj (Prod.ext (hp'.2.trans hp.2.symm)
      ((sq_eq_sq₀ (by linarith [(hr j').1]) (by linarith [(hr j).1])).1 a₂))
    subst hi hj
    have h2 := mul_right_cancel₀ (Real.sqrt_pos.2 (hpos i' j')).ne'
      (congrArg Prod.snd h : (if b then (1 : ℝ) else -1) * meetHeight r i' j' =
        (if b' then 1 else -1) * meetHeight r i' j')
    cases b <;> cases b' <;> first | rfl | norm_num at h2
  rw [hset, hinjOn.ncard_image, Set.ncard_coe_finset, Finset.card_product]
  simp [mul_comm]

/-! ### The unit circles and their parallel copies -/

/-- The unit circles about `(0, 0)` and `(1, 0)`, the second one over. -/
def twoCircles : PlaneDiagram :=
  diagram 2 id (fun _ => 1) (fun _ => by norm_num) fun _ _ h => congrArg Prod.fst h

/-- The radius of the copy number `j` when neighbouring copies have radii that differ by `a`. -/
theorem radius_mem {m : ℕ} {a : ℝ} (ha : 0 < a) (ham : a * m ≤ 1 / 4) (j : Fin m) :
    3 / 4 < 1 - a * ((j : ℕ) : ℝ) ∧ 1 - a * ((j : ℕ) : ℝ) ≤ 1 := by
  have h1 : ((j : ℕ) : ℝ) < m := Nat.cast_lt.2 j.isLt
  have h2 : a * ((j : ℕ) : ℝ) < a * m := mul_lt_mul_of_pos_left h1 ha
  have h3 : 0 ≤ a * ((j : ℕ) : ℝ) := by positivity
  constructor <;> linarith

/-- Different copies differ in centre or radius. -/
theorem copies_injective {m : ℕ} {a : ℝ} (ha : 0 < a) :
    Function.Injective fun k : Fin (2 * m) =>
      ((finProdFinEquiv.symm k).1, 1 - a * (((finProdFinEquiv.symm k).2 : ℕ) : ℝ)) := by
  intro k l h
  simp only [Prod.mk.injEq, sub_right_inj, mul_eq_mul_left_iff, ha.ne', or_false,
    Nat.cast_inj, Fin.val_inj] at h
  exact finProdFinEquiv.symm.injective (Prod.ext h.1 h.2)

/-- The copies of the two unit circles with radii `1, 1 - a, …, 1 - (m - 1) a`. -/
def copies (m : ℕ) (a : ℝ) (ha : 0 < a) (ham : a * m ≤ 1 / 4) : PlaneDiagram :=
  diagram (2 * m) (fun k => (finProdFinEquiv.symm k).1)
    (fun k => 1 - a * (((finProdFinEquiv.symm k).2 : ℕ) : ℝ))
    (fun _ => radius_mem ha ham _) (copies_injective ha)

theorem parallelGap_pos (m : ℕ) : 0 < 1 / (8 * π * (m + 1)) := by positivity

theorem parallelGap_le (m : ℕ) {δ : ℝ} (hδ : δ ≤ 1 / (8 * π * (m + 1))) :
    2 * π * δ * m ≤ 1 / 4 := by
  have h1 : 2 * π * δ * m ≤ 2 * π * (1 / (8 * π * (m + 1))) * m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ (by positivity)) (Nat.cast_nonneg m)
  have h2 : 2 * π * (1 / (8 * π * (m + 1))) * m ≤ 1 / 4 := by
    rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [pi_pos]
  linarith

/-- `m` parallel copies of each of the two unit circles, to their left. -/
def parallels (m : ℕ) : PlaneDiagram :=
  copies m (2 * π * (1 / (8 * π * (m + 1)))) (by positivity) (parallelGap_le m le_rfl)

/-- There are `2 m²` crossings among the `m` parallel copies of the two circles. -/
theorem ncard_crossings_parallels (m : ℕ) : (parallels m).crossings.ncard = 2 * (m * m) := by
  unfold parallels copies
  rw [ncard_crossings]
  congr 1
  rw [show m * m = (Finset.univ : Finset (Fin m × Fin m)).card by simp]
  refine (Finset.card_bij (fun p _ => (finProdFinEquiv ((0 : Fin 2), p.1),
    finProdFinEquiv ((1 : Fin 2), p.2))) (fun p _ => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply ((0 : Fin 2), p.1)),
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply ((1 : Fin 2), p.2))⟩)
    (fun p _ q _ h => by simpa [Prod.ext_iff] using h) ?_).symm
  rintro ⟨k, l⟩ h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  refine ⟨((finProdFinEquiv.symm k).2, (finProdFinEquiv.symm l).2), Finset.mem_univ _, ?_⟩
  refine Prod.ext ?_ ?_ <;> apply finProdFinEquiv.symm.injective <;>
    simp only [Equiv.symm_apply_apply]
  · exact Prod.ext h.1.symm rfl
  · exact Prod.ext h.2.symm rfl

/-- No crossing lies on the axis, and the reflection in the axis carries crossings to crossings. -/
theorem crossings_mem_neg {n : ℕ} {z : Fin n → Fin 2} {r : Fin n → ℝ}
    {hr : ∀ i, 3 / 4 < r i ∧ r i ≤ 1} {hinj : Function.Injective fun i => (z i, r i)}
    {x : ℝ × ℝ} (h : x ∈ (diagram n z r hr hinj).crossings) :
    x.2 ≠ 0 ∧ (x.1, -x.2) ∈ (diagram n z r hr hinj).crossings := by
  obtain ⟨i, j, hi, hj, a, b⟩ := mem_crossings_iff.1 h
  exact ⟨snd_ne_zero (z := 0) (w := 1) (by decide) (hr i) (hr j) (by simpa [center] using a)
      (by simpa [center] using b),
    mem_crossings_iff.2 ⟨i, j, hi, hj, by simpa using a, by simpa using b⟩⟩

/-- Half of the crossings are positive and half negative. -/
theorem two_mul_numPos {n : ℕ} {z : Fin n → Fin 2} {r : Fin n → ℝ}
    {hr : ∀ i, 3 / 4 < r i ∧ r i ≤ 1} {hinj : Function.Injective fun i => (z i, r i)} :
    2 * (diagram n z r hr hinj).numPos = (diagram n z r hr hinj).crossings.ncard ∧
      (diagram n z r hr hinj).numNeg = (diagram n z r hr hinj).numPos := by
  classical
  let D := diagram n z r hr hinj
  have hmem : ∀ x, x ∈ D.crossingFinset ↔ x ∈ D.crossings := fun x =>
    Set.Finite.mem_toFinset (s := D.crossings) _
  have hc : D.crossings.ncard = D.crossingFinset.card :=
    Set.ncard_eq_toFinset_card D.crossings D.finite
  have hp : D.crossingFinset.filter (fun x => D.HasSign x 1) =
      D.crossingFinset.filter (fun x => x.2 < 0) := Finset.filter_congr fun x hx => by
    rw [hasSign_iff, eq_comm, sign_eq_one_iff, neg_pos]
    exact and_iff_right ((hmem x).1 hx)
  have hn : D.crossingFinset.filter (fun x => D.HasSign x (-1)) =
      D.crossingFinset.filter (fun x => ¬ x.2 < 0) := Finset.filter_congr fun x hx => by
    rw [hasSign_iff, eq_comm, sign_eq_neg_one_iff, neg_lt_zero]
    have h0 := (crossings_mem_neg ((hmem x).1 hx)).1
    exact ⟨fun h => not_lt.2 h.2.le,
      fun h => ⟨(hmem x).1 hx, lt_of_le_of_ne (not_lt.1 h) (Ne.symm h0)⟩⟩
  have he : (D.crossingFinset.filter fun x => ¬ x.2 < 0).card =
      (D.crossingFinset.filter fun x => x.2 < 0).card := by
    refine Finset.card_bij (fun x _ => (x.1, -x.2)) ?_
      (fun x _ y _ h => by simpa [Prod.ext_iff] using h) ?_
    · intro x hx
      simp only [Finset.mem_filter, hmem, not_lt] at hx ⊢
      exact ⟨(crossings_mem_neg hx.1).2,
        neg_lt_zero.2 (lt_of_le_of_ne hx.2 (Ne.symm (crossings_mem_neg hx.1).1))⟩
    · intro x hx
      simp only [Finset.mem_filter, hmem] at hx
      exact ⟨(x.1, -x.2), by
        simp only [Finset.mem_filter, hmem, not_lt, Left.nonneg_neg_iff]
        exact ⟨(crossings_mem_neg hx.1).2, hx.2.le⟩, by simp⟩
  refine ⟨?_, ?_⟩
  · show 2 * D.numPos = D.crossings.ncard
    rw [hc, ← Finset.card_filter_add_card_filter_not (fun x : ℝ × ℝ => x.2 < 0)
      (s := D.crossingFinset), he, two_mul]
    simp only [PlaneDiagram.numPos, hp]
  · show D.numNeg = D.numPos
    simp only [PlaneDiagram.numPos, PlaneDiagram.numNeg, hp, hn, he]

/-- The crossings of the copies are positive below the axis and negative above it. -/
theorem hasSign_parallels_iff (m : ℕ) {x : ℝ × ℝ} {ε : SignType} :
    (parallels m).HasSign x ε ↔
      x ∈ (parallels m).crossings ∧ ε = SignType.sign (-x.2) := by
  unfold parallels copies
  exact hasSign_iff

/-- The crossings of the two circles are positive below the axis and negative above it. -/
theorem hasSign_twoCircles_iff {x : ℝ × ℝ} {ε : SignType} :
    twoCircles.HasSign x ε ↔ x ∈ twoCircles.crossings ∧ ε = SignType.sign (-x.2) := by
  unfold twoCircles
  exact hasSign_iff

/-- There are `m²` positive and `m²` negative crossings among the copies. -/
theorem numPos_numNeg_parallels (m : ℕ) :
    (parallels m).numPos = m * m ∧ (parallels m).numNeg = m * m := by
  obtain ⟨h1, h2⟩ : 2 * (parallels m).numPos = (parallels m).crossings.ncard ∧
      (parallels m).numNeg = (parallels m).numPos := by
    unfold parallels copies
    exact two_mul_numPos
  rw [ncard_crossings_parallels] at h1
  omega

/-- The `m` parallel copies form a blackboard `m`-cable of the two unit circles. -/
theorem parallels_isBlackboardCable (m : ℕ) : twoCircles.IsBlackboardCable m (parallels m) := by
  have key : ∀ (w : Fin 2) (δ : ℝ) (j : ℕ) (t : ℝ), circleAt w (1 - 2 * π * δ * j) t =
      ((twoCircles.toFun w t).1 +
          (δ * j) • (-(twoCircles.velocity w t).2, (twoCircles.velocity w t).1),
        (twoCircles.toFun w t).2) := by
    intro w δ j t
    have hv : twoCircles.velocity w t =
        (1 * (-sin (2 * π * t) * (2 * π)), 1 * (cos (2 * π * t) * (2 * π))) :=
      (hasDerivAt_circleAt w 1 t).deriv
    rw [hv]
    show circleAt w _ t = ((circleAt w 1 t).1 + _, (circleAt w 1 t).2)
    simp only [circleAt, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> ring
  refine ⟨1 / (8 * π * (m + 1)), parallelGap_pos m, finProdFinEquiv.symm, fun k t => key _ _ _ t,
    fun δ hδ hδε => ?_⟩
  exact ⟨copies m (2 * π * δ) (by positivity) (parallelGap_le m hδε), rfl,
    fun k t => key _ _ _ t⟩

end OverlappingCirclesModel
