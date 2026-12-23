/-
Polar coordinates on the polygon of a closed non-orientable surface.
-/
import Canon.Lemmas.Surface.CrosscapPolygon

/-!
# Polar coordinates on the polygon with sides `a₁ a₁ ⋯ a_g a_g`

In the coordinates `(r, t)`, the point `r exp (π t / g)` of the disc, the vertices of the polygon
are the points `(1, m)` with `m` an integer.  Off them, the rim identifies `(1, 2 j + τ)` with
`(1, 2 j + 1 + τ)` and nothing else.

## Main definitions

* `NormalSurfaces.SeifertClass.Crosscap.point`: the point with given coordinates.
* `NormalSurfaces.SeifertClass.Crosscap.IsVertex`: the vertices.

## Main statements

* `NormalSurfaces.SeifertClass.Crosscap.eqvGen_crosscapRel_iff`: the identifications.
* `NormalSurfaces.SeifertClass.Crosscap.apply_point_side_eq_iff`: points off the vertices with
  one image.
* `NormalSurfaces.SeifertClass.Crosscap.exists_int_of_apply_point_eq`: points over a vertex.

This file contains lemmas and auxiliary definitions only.
-/

open Real Set Metric
open Surface (CrosscapRel)
open Surface.CrosscapPolygon (edgePoint)

noncomputable section

namespace NormalSurfaces.SeifertClass.Crosscap

/-- The point of the disc at the distance `r` from the centre and the parameter `t` of the
`2 g`-gon, the distance being clamped to `[0, 1]`. -/
def point (g : ℕ) (r t : ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨((projIcc (0 : ℝ) 1 zero_le_one r : ℝ) : ℂ) * Circle.exp (π * t / g), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (projIcc (0 : ℝ) 1 zero_le_one r).2.1]
    exact (projIcc (0 : ℝ) 1 zero_le_one r).2.2⟩

/-- The point depends continuously on its coordinates. -/
theorem continuous_point (g : ℕ) : Continuous fun p : ℝ × ℝ => point g p.1 p.2 := by
  unfold point
  fun_prop

/-- The point with coordinates in range. -/
theorem coe_point {g : ℕ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    (point g r t : ℂ) = (r : ℂ) * Circle.exp (π * t / g) := by
  simp [point, projIcc_of_mem _ hr]

/-- The distance from the centre. -/
theorem norm_point {g : ℕ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    ‖(point g r t : ℂ)‖ = r := by
  rw [coe_point hr, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr.1]

/-- The points at distance one are the points of the rim. -/
theorem point_one (g : ℕ) (t : ℝ) : point g 1 t = edgePoint g t := by
  refine Subtype.ext ?_
  rw [coe_point ⟨zero_le_one, le_rfl⟩]
  simp [edgePoint]

/-- Two parameters give one direction exactly when they differ by a multiple of `2 g`. -/
theorem exp_param_eq_iff {g : ℕ} (hg : 0 < g) {t t' : ℝ} :
    Circle.exp (π * t / g) = Circle.exp (π * t' / g) ↔ ∃ k : ℤ, t = t' + 2 * g * k := by
  have hg' : (g : ℝ) ≠ 0 := by positivity
  have hpi := pi_ne_zero
  rw [Circle.exp_eq_exp]
  refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
  · field_simp at h
    linarith
  · subst h
    field_simp

/-- Equal points have equal coordinates, up to the period. -/
theorem point_eq_point {g : ℕ} (hg : 0 < g) {r r' t t' : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (hr' : r' ∈ Ioc (0 : ℝ) 1) (h : point g r t = point g r' t') :
    r = r' ∧ ∃ k : ℤ, t = t' + 2 * g * k := by
  have hn := congrArg (fun z : closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖) h
  simp only [norm_point (Ioc_subset_Icc_self hr), norm_point (Ioc_subset_Icc_self hr')] at hn
  subst hn
  refine ⟨rfl, (exp_param_eq_iff hg).1 (Subtype.ext ?_)⟩
  have h2 := congrArg Subtype.val h
  rw [coe_point (Ioc_subset_Icc_self hr), coe_point (Ioc_subset_Icc_self hr)] at h2
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.1.ne') h2

/-- Parameters less than a period apart are equal. -/
theorem eq_of_eq_add_mul {g : ℕ} {t t' : ℝ} {k : ℤ} (h : t = t' + 2 * g * k)
    (hlt : |t - t'| < 2 * g) : t = t' := by
  have h1 : |2 * (g : ℝ) * k| < 2 * g := by rwa [h, add_sub_cancel_left] at hlt
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * g)] at h1
  have hg : (0 : ℝ) < 2 * g := lt_of_le_of_lt (abs_nonneg _) hlt
  have h2 : |(k : ℝ)| < 1 := by
    by_contra hc
    nlinarith [not_lt.1 hc]
  obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  simpa using h

/-- Two parameters give one point of the rim exactly when they differ by a multiple of `2 g`. -/
theorem edgePoint_eq_iff {g : ℕ} (hg : 0 < g) {t t' : ℝ} :
    edgePoint g t = edgePoint g t' ↔ ∃ k : ℤ, t = t' + 2 * g * k := by
  rw [← exp_param_eq_iff hg]
  exact ⟨fun h => Circle.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) h),
    fun h => Subtype.ext (congrArg (fun z : Circle => (z : ℂ)) h)⟩

/-- An integral parameter of the rim is one in `0, …, 2 g`. -/
theorem exists_nat_edgePoint_eq {g : ℕ} (hg : 0 < g) (m : ℤ) :
    ∃ n : ℕ, n ≤ 2 * g ∧ edgePoint g (m : ℝ) = edgePoint g (n : ℝ) := by
  have hne : (2 * g : ℤ) ≠ 0 := by omega
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg m hne)
  refine ⟨n, by have := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < 2 * g); omega,
    (edgePoint_eq_iff hg).2 ⟨m / (2 * g), ?_⟩⟩
  have h : (m : ℝ) = ((m % (2 * g) + 2 * g * (m / (2 * g)) : ℤ) : ℝ) := by
    rw [Int.emod_def, sub_add_cancel]
  rw [h, hn]
  push_cast
  rfl

/-- A vertex of the polygon. -/
def IsVertex (g : ℕ) (z : closedBall (0 : ℂ) 1) : Prop := ∃ m : ℤ, z = edgePoint g m

/-- Related points are one side apart. -/
theorem exists_of_crosscapRel {g : ℕ} {z w : closedBall (0 : ℂ) 1} (h : CrosscapRel g z w) :
    ∃ (j : Fin g) (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧ z = edgePoint g (2 * (j : ℕ) + s) ∧
      w = edgePoint g (2 * (j : ℕ) + 1 + s) := by
  obtain ⟨j, s, hs, hz, hw⟩ := h
  exact ⟨j, s, hs, Subtype.ext hz, Subtype.ext hw⟩

/-- Of two related points the second is the first turned by one side. -/
theorem crosscapRel_turn {g : ℕ} {z w : closedBall (0 : ℂ) 1} (h : CrosscapRel g z w) :
    (w : ℂ) = (z : ℂ) * Circle.exp (π * 1 / g) := by
  obtain ⟨j, s, -, hz, hw⟩ := h
  rw [hz, hw, show π * (2 * (j : ℕ) + 1 + s) / g =
    π * (2 * (j : ℕ) + s) / g + π * 1 / g by ring, Circle.exp_add, Circle.coe_mul]

/-- Of two related points one is a vertex if and only if the other is. -/
theorem isVertex_iff_of_crosscapRel {g : ℕ} (hg : 0 < g) {z w : closedBall (0 : ℂ) 1}
    (h : CrosscapRel g z w) : IsVertex g z ↔ IsVertex g w := by
  obtain ⟨j, s, hs, rfl, rfl⟩ := exists_of_crosscapRel h
  have key : ∀ t m : ℝ, edgePoint g t = edgePoint g m → ∃ k : ℤ, t = m + 2 * g * k := fun t m e =>
    (edgePoint_eq_iff hg).1 e
  have back : ∀ (t : ℝ) (m : ℤ), t = m → IsVertex g (edgePoint g t) := fun t m e => ⟨m, by rw [e]⟩
  constructor <;> rintro ⟨m, hm⟩ <;> obtain ⟨k, hk⟩ := key _ _ hm
  · exact back _ (m + 2 * g * k + 1) (by push_cast; linarith)
  · exact back _ (m + 2 * g * k - 1) (by push_cast; linarith)

/-- A point that is second in one pair and first in another is a vertex. -/
theorem isVertex_of_crosscapRel_crosscapRel {g : ℕ} (hg : 0 < g) {a b c : closedBall (0 : ℂ) 1}
    (hab : CrosscapRel g a b) (hbc : CrosscapRel g b c) : IsVertex g b := by
  obtain ⟨j, s, hs, -, hb⟩ := exists_of_crosscapRel hab
  obtain ⟨i, u, hu, hb', -⟩ := exists_of_crosscapRel hbc
  obtain ⟨k, hk⟩ := (edgePoint_eq_iff hg).1 (hb.symm.trans hb')
  set N : ℤ := 2 * ((i : ℕ) - (j : ℕ) + g * k) - 1 with hN
  have hd : s - u = (N : ℝ) := by
    rw [hN]
    push_cast
    linarith
  have h1 : N ≤ 1 := by
    have : (N : ℝ) ≤ 1 := by linarith [hs.2, hu.1]
    exact_mod_cast this
  have h2 : -1 ≤ N := by
    have : (-1 : ℝ) ≤ N := by linarith [hs.1, hu.2]
    exact_mod_cast this
  rcases (by omega : N = 1 ∨ N = -1) with h | h
  · have hs1 : s = 1 := by
      rw [h] at hd
      push_cast at hd
      linarith [hs.2, hu.1]
    exact ⟨2 * (j : ℕ) + 2, by rw [hb, hs1]; congr 1; push_cast; ring⟩
  · have hs0 : s = 0 := by
      rw [h] at hd
      push_cast at hd
      linarith [hs.1, hu.2]
    exact ⟨2 * (j : ℕ) + 1, by rw [hb, hs0]; congr 1; push_cast; ring⟩

/-- **The identifications of the polygon.**  All vertices form one class, and the other classes
are single points and related pairs. -/
theorem eqvGen_crosscapRel_iff {g : ℕ} (hg : 0 < g) (z w : closedBall (0 : ℂ) 1) :
    Relation.EqvGen (CrosscapRel g) z w ↔
      z = w ∨ (IsVertex g z ∧ IsVertex g w) ∨ CrosscapRel g z w ∨ CrosscapRel g w z := by
  constructor
  · intro h
    induction h with
    | rel a b h => exact Or.inr (Or.inr (Or.inl h))
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | ⟨ha, hb⟩ | h | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨hb, ha⟩)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
    | trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨ha, hb⟩ | h | h
      · exact ih₂
      all_goals rcases ih₂ with rfl | ⟨hb', hc⟩ | h' | h'
      · exact Or.inr (Or.inl ⟨ha, hb⟩)
      · exact Or.inr (Or.inl ⟨ha, hc⟩)
      · exact Or.inr (Or.inl ⟨ha, (isVertex_iff_of_crosscapRel hg h').1 hb⟩)
      · exact Or.inr (Or.inl ⟨ha, (isVertex_iff_of_crosscapRel hg h').2 hb⟩)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl ⟨(isVertex_iff_of_crosscapRel hg h).2 hb', hc⟩)
      · have hv := isVertex_of_crosscapRel_crosscapRel hg h h'
        exact Or.inr (Or.inl ⟨(isVertex_iff_of_crosscapRel hg h).2 hv,
          (isVertex_iff_of_crosscapRel hg h').1 hv⟩)
      · refine Or.inl (Subtype.ext (mul_right_cancel₀
          (Circle.coe_ne_zero (Circle.exp (π * 1 / g))) ?_))
        rw [← crosscapRel_turn h, ← crosscapRel_turn h']
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl ⟨(isVertex_iff_of_crosscapRel hg h).1 hb', hc⟩)
      · refine Or.inl (Subtype.ext ?_)
        rw [crosscapRel_turn h, crosscapRel_turn h']
      · have hv := isVertex_of_crosscapRel_crosscapRel hg h' h
        exact Or.inr (Or.inl ⟨(isVertex_iff_of_crosscapRel hg h).1 hv,
          (isVertex_iff_of_crosscapRel hg h').2 hv⟩)
  · rintro (rfl | ⟨⟨m, rfl⟩, ⟨m', rfl⟩⟩ | h | h)
    · exact Relation.EqvGen.refl _
    · obtain ⟨n, hn, e⟩ := exists_nat_edgePoint_eq hg m
      obtain ⟨n', hn', e'⟩ := exists_nat_edgePoint_eq hg m'
      rw [e, e']
      refine Quotient.exact (s := Relation.EqvGen.setoid (CrosscapRel g)) ?_
      rw [Surface.CrosscapPolygon.rim_natCast
          (f := Quotient.mk (Relation.EqvGen.setoid (CrosscapRel g))) (fun _ _ => Quotient.eq) hn,
        Surface.CrosscapPolygon.rim_natCast
          (f := Quotient.mk (Relation.EqvGen.setoid (CrosscapRel g))) (fun _ _ => Quotient.eq) hn']
    · exact Relation.EqvGen.rel _ _ h
    · exact (Relation.EqvGen.rel _ _ h).symm

section Image

variable {g : ℕ} (hg : 0 < g) {B : Type*} {f : closedBall (0 : ℂ) 1 → B}
  (hfib : ∀ z w, f z = f w ↔ Relation.EqvGen (CrosscapRel g) z w)

include hg hfib

/-- Points with one image have one distance from the centre. -/
theorem radius_eq_of_apply_point_eq {r r' t t' : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (hr' : r' ∈ Ioc (0 : ℝ) 1) (h : f (point g r t) = f (point g r' t')) : r = r' := by
  have hn := norm_point (g := g) (Ioc_subset_Icc_self hr) t
  have hn' := norm_point (g := g) (Ioc_subset_Icc_self hr') t'
  have h1 : ∀ {z w}, CrosscapRel g z w → ‖(z : ℂ)‖ = 1 ∧ ‖(w : ℂ)‖ = 1 :=
    fun ⟨_, _, _, hz, hw⟩ => ⟨by rw [hz, Circle.norm_coe], by rw [hw, Circle.norm_coe]⟩
  have h2 : ∀ {z}, IsVertex g z → ‖(z : ℂ)‖ = 1 := fun ⟨_, hz⟩ => by
    rw [hz]
    exact Circle.norm_coe _
  rcases (eqvGen_crosscapRel_iff hg _ _).1 ((hfib _ _).1 h) with e | ⟨e, e'⟩ | e | e
  · exact (point_eq_point hg hr hr' e).1
  · rw [← hn, ← hn', h2 e, h2 e']
  · rw [← hn, ← hn', (h1 e).1, (h1 e).2]
  · rw [← hn, ← hn', (h1 e).2, (h1 e).1]

omit hfib in
/-- A vertex in coordinates. -/
theorem isVertex_point {r t : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    IsVertex g (point g r t) ↔ r = 1 ∧ ∃ m : ℤ, t = m := by
  constructor
  · rintro ⟨m, hm⟩
    rw [← point_one] at hm
    obtain ⟨h1, k, hk⟩ := point_eq_point hg hr ⟨one_pos, le_rfl⟩ hm
    exact ⟨h1, m + 2 * g * k, by push_cast; exact hk⟩
  · rintro ⟨rfl, m, rfl⟩
    exact ⟨m, point_one g m⟩

/-- A point with the image of a vertex has an integral parameter. -/
theorem exists_int_of_apply_point_eq {r r' t t' : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (hr' : r' ∈ Ioc (0 : ℝ) 1) {m : ℤ} (ht' : t' = m)
    (h : f (point g r t) = f (point g r' t')) : ∃ n : ℤ, t = n := by
  subst ht'
  rcases (eqvGen_crosscapRel_iff hg _ _).1 ((hfib _ _).1 h) with e | ⟨e, -⟩ | e | e
  · obtain ⟨-, k, hk⟩ := point_eq_point hg hr hr' e
    exact ⟨m + 2 * g * k, by push_cast; exact hk⟩
  · exact ((isVertex_point hg hr).1 e).2
  all_goals
    have hrad := radius_eq_of_apply_point_eq hg hfib hr hr' h
    obtain rfl : r' = 1 := by
      obtain ⟨_, _, _, hz, hw⟩ := e
      have := norm_point (g := g) (Ioc_subset_Icc_self hr') (m : ℝ)
      first
        | rw [hw, Circle.norm_coe] at this
        | rw [hz, Circle.norm_coe] at this
      exact this.symm
    have hv : IsVertex g (point g 1 (m : ℝ)) := ⟨m, point_one g m⟩
    first
      | exact ((isVertex_point hg hr).1 ((isVertex_iff_of_crosscapRel hg e).2 hv)).2
      | exact ((isVertex_point hg hr).1 ((isVertex_iff_of_crosscapRel hg e).1 hv)).2

omit hg hfib in
/-- A parameter on a side determines the side and its proportion. -/
theorem side_eq_side {i j : Fin g} {a b : Fin 2} {s u : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) {k : ℤ}
    (h : 2 * ((j : ℕ) : ℝ) + (a : ℕ) + s = 2 * ((i : ℕ) : ℝ) + (b : ℕ) + u + 2 * g * k) :
    i = j ∧ a = b ∧ s = u := by
  have hk : (((2 * (j : ℕ) + (a : ℕ) : ℤ) - (2 * (i : ℕ) + (b : ℕ) + 2 * g * k) : ℤ) : ℝ) =
      u - s := by
    push_cast
    linarith
  have h0 : (2 * (j : ℕ) + (a : ℕ) : ℤ) - (2 * (i : ℕ) + (b : ℕ) + 2 * g * k) = 0 := by
    have h1 : |(((2 * (j : ℕ) + (a : ℕ) : ℤ) -
        (2 * (i : ℕ) + (b : ℕ) + 2 * g * k) : ℤ) : ℝ)| < 1 := by
      rw [hk, abs_lt]
      constructor <;> linarith [hs.1, hs.2, hu.1, hu.2]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [h0, Int.cast_zero] at hk
  obtain ⟨hj1, hi1, ha1, hb1⟩ := And.intro j.isLt (And.intro i.isLt (And.intro a.isLt b.isLt))
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have : 2 * (g : ℤ) * k ≤ -(2 * g) := by nlinarith
      omega
    · exact h
    · have : 2 * (g : ℤ) ≤ 2 * g * k := by nlinarith
      omega
  subst hk0
  exact ⟨Fin.ext (by omega), Fin.ext (by omega), by linarith⟩

/-- **Points off the vertices with one image**: the coordinates are equal, or the two points lie
on the rim on the two sides of one letter, at one proportion. -/
theorem apply_point_side_eq_iff {r r' : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hr' : r' ∈ Ioc (0 : ℝ) 1)
    {i j : Fin g} {a b : Fin 2} {s u : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    f (point g r (2 * (j : ℕ) + (a : ℕ) + s)) = f (point g r' (2 * (i : ℕ) + (b : ℕ) + u)) ↔
      i = j ∧ s = u ∧ r = r' ∧ (a = b ∨ r = 1) := by
  constructor
  · intro h
    obtain rfl := radius_eq_of_apply_point_eq hg hfib hr hr' h
    have hvert : ∀ {i : Fin g} {a : Fin 2} {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
        ¬ IsVertex g (point g r (2 * (i : ℕ) + (a : ℕ) + s)) := by
      intro i a s hs hv
      obtain ⟨-, m, hm⟩ := (isVertex_point hg hr).1 hv
      have h1 : ((m - 2 * (i : ℕ) - (a : ℕ) : ℤ) : ℝ) = s := by
        push_cast
        linarith
      have h2 : (0 : ℤ) < m - 2 * (i : ℕ) - (a : ℕ) ∧ m - 2 * (i : ℕ) - (a : ℕ) < 1 :=
        ⟨Int.cast_lt.1 (show ((0 : ℤ) : ℝ) < _ by rw [h1]; simpa using hs.1),
          Int.cast_lt.1 (show _ < ((1 : ℤ) : ℝ) by rw [h1]; simpa using hs.2)⟩
      omega
    have hrel : ∀ {i j : Fin g} {a b : Fin 2} {s u : ℝ}, s ∈ Ioo (0 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1 →
        CrosscapRel g (point g r (2 * (j : ℕ) + (a : ℕ) + s))
          (point g r (2 * (i : ℕ) + (b : ℕ) + u)) → i = j ∧ s = u ∧ r = 1 := by
      intro i j a b s u hs hu e
      have hv := hvert (i := j) (a := a) hs
      obtain ⟨l, v, hv', hz, hw⟩ := exists_of_crosscapRel e
      have hv'' : v ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne hv'.1 fun h0 => hv ?_, lt_of_le_of_ne hv'.2 fun h1 => hv ?_⟩
        · exact ⟨2 * (l : ℕ), by rw [hz, ← h0]; congr 1; push_cast; ring⟩
        · exact ⟨2 * (l : ℕ) + 1, by rw [hz, h1]; congr 1; push_cast; ring⟩
      rw [← point_one] at hz hw
      obtain ⟨h1, k, hk⟩ := point_eq_point hg hr ⟨one_pos, le_rfl⟩ hz
      obtain ⟨-, k', hk'⟩ := point_eq_point hg hr ⟨one_pos, le_rfl⟩ hw
      obtain ⟨rfl, -, rfl⟩ := side_eq_side (i := l) (b := 0) hs hv'' (k := k)
        (by simpa using hk)
      obtain ⟨rfl, -, rfl⟩ := side_eq_side (i := l) (b := 1) hu hv'' (k := k')
        (by simpa using hk')
      exact ⟨rfl, rfl, h1⟩
    rcases (eqvGen_crosscapRel_iff hg _ _).1 ((hfib _ _).1 h) with e | ⟨e, -⟩ | e | e
    · obtain ⟨-, k, hk⟩ := point_eq_point hg hr hr e
      obtain ⟨h1, h2, h3⟩ := side_eq_side hs hu hk
      exact ⟨h1, h3, rfl, Or.inl h2⟩
    · exact absurd e (hvert hs)
    · obtain ⟨h1, h2, h3⟩ := hrel hs hu e
      exact ⟨h1, h2, rfl, Or.inr h3⟩
    · obtain ⟨h1, h2, h3⟩ := hrel hu hs e
      exact ⟨h1.symm, h2.symm, rfl, Or.inr h3⟩
  · rintro ⟨rfl, rfl, rfl, rfl | rfl⟩
    · rfl
    · have key := Surface.CrosscapPolygon.rim_side hfib i (Ioo_subset_Icc_self hs)
      fin_cases a <;> fin_cases b <;> simp only [point_one, Nat.cast_zero, Nat.cast_one, add_zero]
      exacts [key, key.symm]

end Image

/-- A parameter of the polygon is integral or lies inside a side. -/
theorem exists_int_or_side {g : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (2 * g)) :
    (∃ m : ℤ, t = m) ∨ ∃ (j : Fin g) (a : Fin 2) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧
      t = 2 * (j : ℕ) + (a : ℕ) + s := by
  by_cases h : Int.fract t = 0
  · exact Or.inl ⟨⌊t⌋, by have := Int.fract_add_floor t; linarith⟩
  right
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.2 ht.1)
  have hnt : (n : ℝ) + Int.fract t = t := by
    have := Int.floor_add_fract t
    rw [hn] at this
    exact_mod_cast this
  have hpos : 0 < Int.fract t := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm h)
  have hlt : n < 2 * g := by
    have : (n : ℝ) < 2 * g := by linarith [ht.2]
    exact_mod_cast this
  refine ⟨⟨n / 2, by omega⟩, ⟨n % 2, by omega⟩, Int.fract t, ⟨hpos, Int.fract_lt_one t⟩, ?_⟩
  have e : ((2 * (n / 2) + n % 2 : ℕ) : ℝ) = n := by rw [Nat.div_add_mod]
  push_cast at e
  linarith

end NormalSurfaces.SeifertClass.Crosscap
