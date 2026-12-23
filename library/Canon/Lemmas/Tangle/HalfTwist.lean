/-
The half twist of a tangle that is collared at the bottom.
-/
import Canon.Lemmas.Tangle.TwistMap
import Canon.Tangle.Isotopy

/-!
# The half twist of a tangle collared at the bottom

A tangle with all end points on the bottom face, at the places `1, …, 2 N`, and collared there
below the height `ζ`, is carried by the half twist `TangleB.twistMap` about the vertical axis
through `(k + 3 / 2, 0)` to a tangle of the same kind, collared below the height `ζ / 2`, in
which the end points at the places `k + 1` and `k + 2` are exchanged.

## Main results

* `TangleB.twistMap_place`: below the height `ζ / 2` the half twist exchanges the vertical lines
  over the places `k + 1` and `k + 2` and fixes the vertical lines over the other places.
* `TangleB.exists_isTwistOf`: the half twist of a tangle collared at the bottom is a tangle.
* `TangleB.IsTwistOf.isBottomCollared`: it is collared at the bottom, below half the height.
* `TangleB.IsTwistOf.arc_end`, `TangleB.IsTwistOf.endPoint_left`, `TangleB.IsTwistOf.endPoint_right`,
  `TangleB.IsTwistOf.endPoint_of_ne`: its end points.
* `TangleB.IsTwistOf.isSmoothFamily`, `TangleB.IsTwistOf.hasFixedEnds`: the half twists of the
  members of a smooth family of tangles, or of a family with fixed ends, form such a family.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {N l : ℕ}

/-- Below the height `ζ / 2` the half twist about the vertical axis through `(k + 3 / 2, 0)`
exchanges the vertical lines over the places `k + 1` and `k + 2` of the line `y = 0` and fixes
the vertical lines over all other places. -/
theorem twistMap_place {ζ s : ℝ} (hζ : 0 < ζ) (hs : s = 1 ∨ s = -1) (k p : ℕ) {z : ℝ}
    (hz : z ≤ ζ / 2) :
    twistMap ((k : ℝ) + 3 / 2) ζ s ((p : ℝ) + 1, 0, z) =
      ((if (p : ℝ) + 1 = (k : ℝ) + 1 then (k : ℝ) + 2
        else if (p : ℝ) + 1 = (k : ℝ) + 2 then (k : ℝ) + 1 else (p : ℝ) + 1), 0, z) := by
  have hcos : Real.cos (s * Real.pi * twistProfile ζ z) = -1 := by
    rw [twistProfile_of_le hζ hz]
    rcases hs with rfl | rfl
    · simp
    · simp
  have hsin : Real.sin (s * Real.pi * twistProfile ζ z) = 0 := by
    rw [twistProfile_of_le hζ hz]
    rcases hs with rfl | rfl
    · simp
    · simp
  by_cases h1 : p = k
  · subst h1
    have e : ((p : ℝ) + 1, (0 : ℝ), z) = ((p : ℝ) + 3 / 2 - 1 / 2, 0, z) := by
      congr 1
      ring
    rw [e, twistMap_left, hcos, hsin, if_pos rfl]
    congr 1
    · ring
    · simp
  by_cases h2 : p = k + 1
  · subst h2
    have e : (((k + 1 : ℕ) : ℝ) + 1, (0 : ℝ), z) = ((k : ℝ) + 3 / 2 + 1 / 2, 0, z) := by
      congr 1
      push_cast
      ring
    have n1 : ¬ (((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 1) := by
      push_cast
      intro h
      linarith
    have n2 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by
      push_cast
      ring
    rw [if_neg n1, if_pos n2, e, twistMap_right, hcos, hsin]
    congr 1
    · ring
    · simp
  · have n1 : ¬ ((p : ℝ) + 1 = (k : ℝ) + 1) := by
      intro h
      exact h1 (by exact_mod_cast add_right_cancel h)
    have n2 : ¬ ((p : ℝ) + 1 = (k : ℝ) + 2) := by
      intro h
      apply h2
      have : (p : ℝ) = ((k + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    rw [if_neg n1, if_neg n2]
    apply twistMap_of_far
    change 16 / 25 ≤ ((p : ℝ) + 1 - ((k : ℝ) + 3 / 2)) ^ 2 + (0 : ℝ) ^ 2
    rcases Nat.lt_or_gt_of_ne h1 with h | h
    · have h' : (p : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
      nlinarith
    · have h3 : k + 2 ≤ p := by omega
      have h' : (k : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast h3
      nlinarith

/-- The sign of a half twist is `1` or `-1`. -/
theorem twistSign_eq_or (front : Bool) :
    (if front then (1 : ℝ) else -1) = 1 ∨ (if front then (1 : ℝ) else -1) = -1 := by
  cases front <;> simp

/-- Below the height `ζ / 2` the half twist that exchanges the places `k + 1` and `k + 2` maps
the vertical line over each of the places `1, …, M` onto the vertical line over one of these
places, if `k + 2 ≤ M`. -/
theorem exists_twistMap_place {ζ s : ℝ} (hζ : 0 < ζ) (hs : s = 1 ∨ s = -1) {k M p : ℕ}
    (hk : k + 1 < M) (hp : p < M) :
    ∃ q : ℕ, q < M ∧ ∀ z ≤ ζ / 2,
      twistMap ((k : ℝ) + 3 / 2) ζ s ((p : ℝ) + 1, 0, z) = ((q : ℝ) + 1, 0, z) := by
  by_cases h1 : p = k
  · refine ⟨k + 1, hk, fun z hz => ?_⟩
    rw [twistMap_place hζ hs k p hz, h1, if_pos rfl]
    congr 1
    push_cast
    ring
  by_cases h2 : p = k + 1
  · refine ⟨k, by omega, fun z hz => ?_⟩
    have n1 : ¬ ((p : ℝ) + 1 = (k : ℝ) + 1) := by
      intro h
      exact h1 (by exact_mod_cast add_right_cancel h)
    have n2 : (p : ℝ) + 1 = (k : ℝ) + 2 := by
      rw [h2]
      push_cast
      ring
    rw [twistMap_place hζ hs k p hz, if_neg n1, if_pos n2]
  · refine ⟨p, hp, fun z hz => ?_⟩
    have n1 : ¬ ((p : ℝ) + 1 = (k : ℝ) + 1) := by
      intro h
      exact h1 (by exact_mod_cast add_right_cancel h)
    have n2 : ¬ ((p : ℝ) + 1 = (k : ℝ) + 2) := by
      intro h
      apply h2
      have : (p : ℝ) = ((k + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    rw [twistMap_place hζ hs k p hz, if_neg n1, if_neg n2]

/-- A tangle that is collared at the bottom has an image under the half twist that exchanges
the end points at the places `k + 1` and `k + 2`, for `k + 2 ≤ 2 N`: the half twist is an
injective smooth map with injective derivative that maps the open box into itself and the bottom
line of end points into itself. -/
theorem exists_isTwistOf {T : TangleB N l} {η ζ : ℝ} (hT : T.IsBottomCollared η ζ) {k : ℕ}
    (hk : k + 1 < 2 * N) (front : Bool) : ∃ T' : TangleB N l, T'.IsTwistOf T ζ k front := by
  obtain ⟨-, -, hζ, hw, hends, -, -, -, -⟩ := hT
  have hs := twistSign_eq_or front
  have hΦ : ContDiff ℝ ∞ (twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1)) :=
    contDiff_twistMap _ _ _
  have hinj : Function.Injective (twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1)) :=
    twistMap_injective _ _ _
  have hc : (4 : ℝ) / 5 ≤ (k : ℝ) + 3 / 2 := by
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  have hkN : (k : ℝ) + 2 ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ 2 * N)
  have hw' : (k : ℝ) + 3 / 2 + 4 / 5 ≤ T.width := by linarith
  have hline : ∀ p : ℕ, p < 2 * N →
      twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1) ((p : ℝ) + 1, 0, 0) ∈
        endLines T.width T.height := by
    intro p hp
    obtain ⟨q, hq, hq'⟩ := exists_twistMap_place hζ hs hk hp
    rw [hq' 0 (by linarith)]
    have hqN : (q : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : q + 1 ≤ 2 * N)
    have hq0 := Nat.cast_nonneg (α := ℝ) q
    have h1 : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    have h2 : (q : ℝ) + 1 < T.width := by linarith
    exact ⟨h1, h2, rfl, Or.inl rfl⟩
  refine ⟨{
    width := T.width
    height := T.height
    width_pos := T.width_pos
    height_pos := T.height_pos
    arc := fun i t => twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1) (T.arc i t)
    circle := fun j t => twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1) (T.circle j t)
    arc_contDiff := fun i => hΦ.comp (T.arc_contDiff i)
    circle_contDiff := fun j => hΦ.comp (T.circle_contDiff j)
    circle_periodic := fun j t => by
      change twistMap _ _ _ (T.circle j (t + 1)) = twistMap _ _ _ (T.circle j t)
      rw [T.circle_periodic j t]
    arc_deriv_ne_zero := fun i t ht => by
      have h1 : HasDerivAt (T.arc i) (deriv (T.arc i) t) t :=
        (((T.arc_contDiff i).differentiable (by simp)) t).hasDerivAt
      have h2 := ((hΦ.differentiable (by simp)) (T.arc i t)).hasFDerivAt
      have h3 : deriv (fun t => twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1)
          (T.arc i t)) t = fderiv ℝ (twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1))
            (T.arc i t) (deriv (T.arc i) t) := (h2.comp_hasDerivAt t h1).deriv
      rw [h3]
      intro hzero
      exact T.arc_deriv_ne_zero i t ht (fderiv_twistMap_injective _ _ _ _ _ hzero)
    circle_deriv_ne_zero := fun j t => by
      have h1 : HasDerivAt (T.circle j) (deriv (T.circle j) t) t :=
        (((T.circle_contDiff j).differentiable (by simp)) t).hasDerivAt
      have h2 := ((hΦ.differentiable (by simp)) (T.circle j t)).hasFDerivAt
      have h3 : deriv (fun t => twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1)
          (T.circle j t)) t = fderiv ℝ (twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1))
            (T.circle j t) (deriv (T.circle j) t) := (h2.comp_hasDerivAt t h1).deriv
      rw [h3]
      intro hzero
      exact T.circle_deriv_ne_zero j t (fderiv_twistMap_injective _ _ _ _ _ hzero)
    arc_injective := fun i i' t ht t' ht' heq => T.arc_injective i i' t ht t' ht' (hinj heq)
    circle_injective := fun j j' t ht t' ht' heq =>
      T.circle_injective j j' t ht t' ht' (hinj heq)
    arc_ne_circle := fun i j t ht t' heq => T.arc_ne_circle i j t ht t' (hinj heq)
    arc_mem_openBox := fun i t ht => twistMap_mem_openBox hc hw' (T.arc_mem_openBox i t ht)
    circle_mem_openBox := fun j t => twistMap_mem_openBox hc hw' (T.circle_mem_openBox j t)
    arc_zero_mem := fun i => by
      obtain ⟨p, q, hp, hq, h0, h1⟩ := hends i
      rw [h0]
      exact hline p hp
    arc_one_mem := fun i => by
      obtain ⟨p, q, hp, hq, h0, h1⟩ := hends i
      rw [h1]
      exact hline q hq }, rfl, rfl, fun i t => rfl, fun j t => rfl⟩

/-- The half twist of a tangle that is collared below the height `ζ` is collared below the
height `ζ / 2`, with the same parameter margin `η`: the half twist keeps all heights, and below
the height `ζ / 2` it maps the vertical lines over the places `1, …, 2 N` onto one another. -/
theorem IsTwistOf.isBottomCollared {T T' : TangleB N l} {η ζ : ℝ} (hT : T.IsBottomCollared η ζ)
    {k : ℕ} (hk : k + 1 < 2 * N) {front : Bool} (h : T'.IsTwistOf T ζ k front) :
    T'.IsBottomCollared η (ζ / 2) := by
  obtain ⟨hη, hη', hζ, hw, hends, hmid, hcirc, hstart, hend⟩ := hT
  obtain ⟨hwd, -, harc, hcir⟩ := h
  have hs := twistSign_eq_or front
  have hz : ∀ i t, (T'.arc i t).2.2 = (T.arc i t).2.2 := fun i t => by
    rw [harc i t]
    rfl
  have hzc : ∀ j t, (T'.circle j t).2.2 = (T.circle j t).2.2 := fun j t => by
    rw [hcir j t]
    rfl
  have hder : ∀ i t, (deriv (T'.arc i) t).2.2 = (deriv (T.arc i) t).2.2 := by
    intro i t
    rw [Curve.deriv_snd_snd (((T'.arc_contDiff i).differentiable (by simp)) t),
      Curve.deriv_snd_snd (((T.arc_contDiff i).differentiable (by simp)) t)]
    congr 1
    funext u
    exact hz i u
  have hcol : ∀ (i : Fin N) (t : ℝ) (p : ℕ), p < 2 * N → (T.arc i t).1 = (p : ℝ) + 1 →
      (T.arc i t).2.1 = 0 → (T.arc i t).2.2 ≤ ζ / 2 → ∃ p' : ℕ, p' < 2 * N ∧
        T'.arc i t = ((p' : ℝ) + 1, 0, (T.arc i t).2.2) ∧
        twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1) ((p : ℝ) + 1, 0, 0) =
          ((p' : ℝ) + 1, 0, 0) := by
    intro i t p hp hx hy hle
    obtain ⟨p', hp', hp''⟩ := exists_twistMap_place hζ hs hk hp
    refine ⟨p', hp', ?_, hp'' 0 (by linarith)⟩
    have ht : T.arc i t = ((p : ℝ) + 1, 0, (T.arc i t).2.2) := Prod.ext hx (Prod.ext hy rfl)
    rw [harc i t]
    conv_lhs => rw [ht]
    exact hp'' _ hle
  refine ⟨hη, hη', by linarith, by rw [hwd]; exact hw, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨p, q, hp, hq, h0, h1⟩ := hends i
    obtain ⟨p', hp', hp''⟩ := exists_twistMap_place hζ hs hk hp
    obtain ⟨q', hq', hq''⟩ := exists_twistMap_place hζ hs hk hq
    refine ⟨p', q', hp', hq', ?_, ?_⟩
    · rw [harc i 0, h0]
      exact hp'' 0 (by linarith)
    · rw [harc i 1, h1]
      exact hq'' 0 (by linarith)
  · intro i t ht
    rw [hz i t]
    linarith [hmid i t ht]
  · intro j t
    rw [hzc j t]
    linarith [hcirc j t]
  · intro i t ht hle
    rw [hz i t] at hle
    obtain ⟨hx, hy, hd⟩ := hstart i t ht (by linarith)
    obtain ⟨p, q, hp, hq, h0, h1⟩ := hends i
    rw [h0] at hx
    obtain ⟨p', hp', e1, e0⟩ := hcol i t p hp hx hy hle
    rw [← h0, ← harc i 0] at e0
    rw [hder i t, e1, e0]
    exact ⟨rfl, rfl, hd⟩
  · intro i t ht hle
    rw [hz i t] at hle
    obtain ⟨hx, hy, hd⟩ := hend i t ht (by linarith)
    obtain ⟨p, q, hp, hq, h0, h1⟩ := hends i
    rw [h1] at hx
    obtain ⟨q', hq', e1, e0⟩ := hcol i t q hq hx hy hle
    rw [← h1, ← harc i 1] at e0
    rw [hder i t, e1, e0]
    exact ⟨rfl, rfl, hd⟩

/-- The end points of the half twist of a collared tangle: the end points at the places `k + 1`
and `k + 2` are exchanged and all other end points are kept. -/
theorem IsTwistOf.arc_end {T T' : TangleB N l} {η ζ : ℝ} (hT : T.IsBottomCollared η ζ)
    {k : ℕ} (_hk : k + 1 < 2 * N) {front : Bool} (h : T'.IsTwistOf T ζ k front) (i : Fin N)
    (e : ℝ) (he : e = 0 ∨ e = 1) :
    T'.arc i e = ((if (T.arc i e).1 = (k : ℝ) + 1 then (k : ℝ) + 2
      else if (T.arc i e).1 = (k : ℝ) + 2 then (k : ℝ) + 1 else (T.arc i e).1), 0, 0) := by
  obtain ⟨-, -, hζ, -, hends, -, -, -, -⟩ := hT
  obtain ⟨-, -, harc, -⟩ := h
  have hs := twistSign_eq_or front
  obtain ⟨p, q, hp, hq, h0, h1⟩ := hends i
  rcases he with rfl | rfl
  · rw [harc i 0, h0]
    exact twistMap_place hζ hs k p (by linarith)
  · rw [harc i 1, h1]
    exact twistMap_place hζ hs k q (by linarith)

section Families

variable {T T' : TangleB N l} {η ζ : ℝ} {k : ℕ} {front : Bool}

/-- The end points of a half twist of a tangle are the images of its end points. -/
theorem IsTwistOf.endPoint_eq (h : T'.IsTwistOf T ζ k front) (e : Fin N × Bool) :
    T'.endPoint e = twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1) (T.endPoint e) :=
  h.2.2.1 e.1 _

/-- The cosine and the sine of the full angle of a half twist, in either direction. -/
theorem cos_sin_twistSign_mul_pi (front : Bool) :
    Real.cos ((if front then (1 : ℝ) else -1) * Real.pi * 1) = -1 ∧
      Real.sin ((if front then (1 : ℝ) else -1) * Real.pi * 1) = 0 := by
  cases front <;> simp

/-- The half twist carries the end point at the place `k + 1` to the place `k + 2`. -/
theorem IsTwistOf.endPoint_left (h : T'.IsTwistOf T ζ k front) (hζ : 0 < ζ) {e : Fin N × Bool}
    (he : T.endPoint e = ((k : ℝ) + 1, 0, 0)) : T'.endPoint e = ((k : ℝ) + 2, 0, 0) := by
  have e1 : ((k : ℝ) + 1, (0 : ℝ), (0 : ℝ)) = ((k : ℝ) + 3 / 2 - 1 / 2, 0, 0) := by
    congr 1
    ring
  rw [h.endPoint_eq, he, e1, twistMap_left, twistProfile_of_le hζ (by linarith),
    (cos_sin_twistSign_mul_pi front).1, (cos_sin_twistSign_mul_pi front).2]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show (k : ℝ) + 3 / 2 - -1 / 2 = k + 2
    ring
  · show -(0 : ℝ) / 2 = 0
    ring

/-- The half twist carries the end point at the place `k + 2` to the place `k + 1`. -/
theorem IsTwistOf.endPoint_right (h : T'.IsTwistOf T ζ k front) (hζ : 0 < ζ) {e : Fin N × Bool}
    (he : T.endPoint e = ((k : ℝ) + 2, 0, 0)) : T'.endPoint e = ((k : ℝ) + 1, 0, 0) := by
  have e1 : ((k : ℝ) + 2, (0 : ℝ), (0 : ℝ)) = ((k : ℝ) + 3 / 2 + 1 / 2, 0, 0) := by
    congr 1
    ring
  rw [h.endPoint_eq, he, e1, twistMap_right, twistProfile_of_le hζ (by linarith),
    (cos_sin_twistSign_mul_pi front).1, (cos_sin_twistSign_mul_pi front).2]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show (k : ℝ) + 3 / 2 + -1 / 2 = k + 1
    ring
  · show (0 : ℝ) / 2 = 0
    ring

/-- The half twist does not move the end points at the other places. -/
theorem IsTwistOf.endPoint_of_ne (h : T'.IsTwistOf T ζ k front) {e : Fin N × Bool} {p : ℕ}
    (he : T.endPoint e = ((p : ℝ) + 1, 0, 0)) (h0 : p ≠ k) (h1 : p ≠ k + 1) :
    T'.endPoint e = T.endPoint e := by
  rw [h.endPoint_eq]
  refine twistMap_of_far _ _ _ ?_
  rw [he]
  show 16 / 25 ≤ ((p : ℝ) + 1 - ((k : ℝ) + 3 / 2)) ^ 2 + (0 : ℝ) ^ 2
  rcases lt_or_gt_of_ne h0 with hlt | hgt
  · have h2 : (p : ℝ) + 1 ≤ k := by exact_mod_cast hlt
    nlinarith
  · have h2 : (k : ℝ) + 2 ≤ p := by
      have : k + 2 ≤ p := by omega
      exact_mod_cast this
    nlinarith

/-- The half twists of the members of a smooth family form a smooth family. -/
theorem IsTwistOf.isSmoothFamily {F G : ℝ → TangleB N l} (hF : IsSmoothFamily F)
    (h : ∀ u, (G u).IsTwistOf (F u) ζ k front) : IsSmoothFamily G := by
  refine ⟨fun u => ?_, fun u => ?_, fun i => ?_, fun j => ?_⟩
  · rw [(h u).1, (h 0).1, hF.1 u]
  · rw [(h u).2.1, (h 0).2.1, hF.2.1 u]
  · have e : (fun p : ℝ × ℝ => (G p.1).arc i p.2) = fun p : ℝ × ℝ =>
        twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1) ((F p.1).arc i p.2) :=
      funext fun p => (h p.1).2.2.1 i p.2
    rw [e]
    exact (contDiff_twistMap _ _ _).comp (hF.2.2.1 i)
  · have e : (fun p : ℝ × ℝ => (G p.1).circle j p.2) = fun p : ℝ × ℝ =>
        twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1) ((F p.1).circle j p.2) :=
      funext fun p => (h p.1).2.2.2 j p.2
    rw [e]
    exact (contDiff_twistMap _ _ _).comp (hF.2.2.2 j)

/-- The half twists of the members of a family with fixed ends have fixed ends. -/
theorem IsTwistOf.hasFixedEnds {F G : ℝ → TangleB N l} (hE : HasFixedEnds F)
    (h : ∀ u, (G u).IsTwistOf (F u) ζ k front) : HasFixedEnds G := by
  intro u i
  rw [(h u).2.2.1 i 0, (h u).2.2.1 i 1, (h 0).2.2.1 i 0, (h 0).2.2.1 i 1, (hE u i).1, (hE u i).2]
  exact ⟨rfl, rfl⟩

end Families

end TangleB
