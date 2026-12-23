/-
A Hopf link in generic position: two round circles in the box `(0, 3) × (-1, 1) × (0, 2)` whose
plane projections cross twice, and the crossings of its diagram.  The closed components of this
tangle run through crossings, so its codes test how a relation between codes and tangles treats
the parameter of a closed curve, which is only defined modulo `1`.
-/
import Canon.Tangle.Diagram
import Canon.Lemmas.Tangle.CircleExamples
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# A Hopf link in generic position

* `TangleB.tiltedHopf`: the tangle without arcs made of a tilted round circle and a round circle in
  the plane `y = 0` through its centre.
* `TangleB.crossings_tiltedHopf`, `TangleB.hasGenericProjection_tiltedHopf`: its diagram has the two
  crossings `(5/4, 1 ± √3/4)` and is generic.
* `TangleB.proj_tiltedCircle_notMem`, `TangleB.proj_circle_notMem`: between its two passages through
  the crossings a circle meets no crossing.
-/

open Set
open scoped ContDiff

namespace TangleB

/-! ### A tilted round circle -/

/-- The round circle of radius `1/2` around `(1, 0, 1)` in the plane `2 y = 1 - z`: its projection
to the `(x, z)`-plane is the round circle `Curve.circle 1 1 (1 / 2)`, and it lies in front of the
plane `y = 0` above the height `1` and behind it below that height. -/
noncomputable def tiltedCircle (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 + 1 / 2 * Real.cos (2 * Real.pi * t), -(1 / 4 * Real.sin (2 * Real.pi * t)),
    1 + 1 / 2 * Real.sin (2 * Real.pi * t))

/-- The tilted circle is a smooth curve. -/
theorem contDiff_tiltedCircle : ContDiff ℝ ∞ tiltedCircle := by
  unfold tiltedCircle
  fun_prop

/-- The tilted circle has period `1`. -/
theorem tiltedCircle_periodic : Function.Periodic tiltedCircle 1 := by
  intro t
  have h : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
  simp [tiltedCircle, h]

/-- The velocity of the tilted circle. -/
theorem hasDerivAt_tiltedCircle (t : ℝ) :
    HasDerivAt tiltedCircle
      (-(Real.pi * Real.sin (2 * Real.pi * t)), -(Real.pi / 2 * Real.cos (2 * Real.pi * t)),
        Real.pi * Real.cos (2 * Real.pi * t)) t := by
  have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h1 : HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * t))
      (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t :=
    (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hlin
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t))
      (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t :=
    (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hlin
  have hx : HasDerivAt (fun t : ℝ => 1 + 1 / 2 * Real.cos (2 * Real.pi * t))
      (-(Real.pi * Real.sin (2 * Real.pi * t))) t :=
    ((h1.const_mul (1 / 2)).const_add 1).congr_deriv (by ring)
  have hy : HasDerivAt (fun t : ℝ => -(1 / 4 * Real.sin (2 * Real.pi * t)))
      (-(Real.pi / 2 * Real.cos (2 * Real.pi * t))) t :=
    ((h2.const_mul (1 / 4)).neg).congr_deriv (by ring)
  have hz : HasDerivAt (fun t : ℝ => 1 + 1 / 2 * Real.sin (2 * Real.pi * t))
      (Real.pi * Real.cos (2 * Real.pi * t)) t :=
    ((h2.const_mul (1 / 2)).const_add 1).congr_deriv (by ring)
  exact hx.prodMk (hy.prodMk hz)

/-- The velocity of the tilted circle. -/
theorem deriv_tiltedCircle (t : ℝ) :
    deriv tiltedCircle t =
      (-(Real.pi * Real.sin (2 * Real.pi * t)), -(Real.pi / 2 * Real.cos (2 * Real.pi * t)),
        Real.pi * Real.cos (2 * Real.pi * t)) :=
  (hasDerivAt_tiltedCircle t).deriv

/-- Two parameters give the same point of the tilted circle exactly when they differ by an
integer. -/
theorem tiltedCircle_eq_iff {t t' : ℝ} :
    tiltedCircle t = tiltedCircle t' ↔ ∃ k : ℤ, t - t' = k := by
  rw [← Curve.circle_eq_iff 1 1 (r := 1 / 2) (by norm_num)]
  constructor
  · intro e
    have e1 : (tiltedCircle t).1 = (tiltedCircle t').1 := congrArg Prod.fst e
    have e3 : (tiltedCircle t).2.2 = (tiltedCircle t').2.2 := congrArg (fun p => p.2.2) e
    exact Prod.ext e1 (Prod.ext rfl e3)
  · intro e
    have e1 : 1 + 1 / 2 * Real.cos (2 * Real.pi * t) = 1 + 1 / 2 * Real.cos (2 * Real.pi * t') :=
      congrArg Prod.fst e
    have e3 : 1 + 1 / 2 * Real.sin (2 * Real.pi * t) = 1 + 1 / 2 * Real.sin (2 * Real.pi * t') :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    have hs : Real.sin (2 * Real.pi * t) = Real.sin (2 * Real.pi * t') := by linarith
    unfold tiltedCircle
    rw [hs]
    exact Prod.ext e1 rfl

/-! ### Where the cosine is `1/2` or `-1/2` -/

/-- The cosine and the sine of `2π (k + 1/6)` for an integer `k`. -/
theorem cos_sin_int_add_sixth (k : ℤ) :
    Real.cos (2 * Real.pi * (k + 1 / 6)) = 1 / 2 ∧
      Real.sin (2 * Real.pi * (k + 1 / 6)) = √3 / 2 := by
  have h : 2 * Real.pi * ((k : ℝ) + 1 / 6) = Real.pi / 3 + k * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  exact ⟨rfl, rfl⟩

/-- The cosine and the sine of `2π (k - 1/6)` for an integer `k`. -/
theorem cos_sin_int_sub_sixth (k : ℤ) :
    Real.cos (2 * Real.pi * (k - 1 / 6)) = 1 / 2 ∧
      Real.sin (2 * Real.pi * (k - 1 / 6)) = -(√3 / 2) := by
  have h : 2 * Real.pi * ((k : ℝ) - 1 / 6) = -(Real.pi / 3) + k * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  exact ⟨rfl, rfl⟩

/-- The cosine and the sine of `2π (k + 1/3)` for an integer `k`. -/
theorem cos_sin_int_add_third (k : ℤ) :
    Real.cos (2 * Real.pi * (k + 1 / 3)) = -(1 / 2) ∧
      Real.sin (2 * Real.pi * (k + 1 / 3)) = √3 / 2 := by
  have h : 2 * Real.pi * ((k : ℝ) + 1 / 3) = Real.pi - Real.pi / 3 + k * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  exact ⟨rfl, rfl⟩

/-- The cosine and the sine of `2π (k - 1/3)` for an integer `k`. -/
theorem cos_sin_int_sub_third (k : ℤ) :
    Real.cos (2 * Real.pi * (k - 1 / 3)) = -(1 / 2) ∧
      Real.sin (2 * Real.pi * (k - 1 / 3)) = -(√3 / 2) := by
  have h : 2 * Real.pi * ((k : ℝ) - 1 / 3) = -(Real.pi - Real.pi / 3) + k * (2 * Real.pi) := by
    ring
  rw [h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  exact ⟨rfl, rfl⟩

/-- The cosine of `2π t` is `1/2` only for `t` in `ℤ + 1/6` or `ℤ - 1/6`. -/
theorem exists_int_of_cos_eq_half {t : ℝ} (h : Real.cos (2 * Real.pi * t) = 1 / 2) :
    ∃ k : ℤ, t = k + 1 / 6 ∨ t = k - 1 / 6 := by
  rw [← Real.cos_pi_div_three] at h
  obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.1 h.symm
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨k, hk.imp (fun e => ?_) fun e => ?_⟩
  · have : Real.pi * (2 * t) = Real.pi * (2 * (k + 1 / 6)) := by linarith
    linarith [mul_left_cancel₀ hpi this]
  · have : Real.pi * (2 * t) = Real.pi * (2 * (k - 1 / 6)) := by linarith
    linarith [mul_left_cancel₀ hpi this]

/-- The cosine of `2π t` is `-1/2` only for `t` in `ℤ + 1/3` or `ℤ - 1/3`. -/
theorem exists_int_of_cos_eq_neg_half {t : ℝ} (h : Real.cos (2 * Real.pi * t) = -(1 / 2)) :
    ∃ k : ℤ, t = k + 1 / 3 ∨ t = k - 1 / 3 := by
  have h' : Real.cos (2 * Real.pi * (t - 1 / 2)) = 1 / 2 := by
    have e : 2 * Real.pi * (t - 1 / 2) = 2 * Real.pi * t - Real.pi := by ring
    rw [e, Real.cos_sub_pi, h]
    norm_num
  obtain ⟨k, hk | hk⟩ := exists_int_of_cos_eq_half h'
  · refine ⟨k + 1, Or.inr ?_⟩
    push_cast
    linarith
  · exact ⟨k, Or.inl (by linarith)⟩

/-! ### A Hopf link in generic position -/

/-- The two circles of a Hopf link in generic position, in the box of width `3` and height `2`:
the tilted circle `TangleB.tiltedCircle` around `(1, 0, 1)`, and the circle of radius `1/2` around
`(3/2, 0, 1)` in the plane `y = 0`, which passes through the centre of the first. -/
noncomputable def tiltedHopfCircle : Fin 2 → ℝ → ℝ × ℝ × ℝ :=
  ![tiltedCircle, Curve.circle (3 / 2) 1 (1 / 2)]

/-- The projections of a point of the tilted circle and of a point of the flat circle agree
exactly at the two crossings of the diagram. -/
theorem proj_tiltedCircle_eq_proj_circle_iff {t t' : ℝ} :
    proj (tiltedCircle t) = proj (Curve.circle (3 / 2) 1 (1 / 2) t') ↔
      Real.cos (2 * Real.pi * t) = 1 / 2 ∧ Real.cos (2 * Real.pi * t') = -(1 / 2) ∧
        Real.sin (2 * Real.pi * t) = Real.sin (2 * Real.pi * t') := by
  have ht := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have ht' := Real.sin_sq_add_cos_sq (2 * Real.pi * t')
  constructor
  · intro e
    have e1 : 1 + 1 / 2 * Real.cos (2 * Real.pi * t) =
        3 / 2 + 1 / 2 * Real.cos (2 * Real.pi * t') :=
      congrArg Prod.fst e
    have e2 : 1 + 1 / 2 * Real.sin (2 * Real.pi * t) = 1 + 1 / 2 * Real.sin (2 * Real.pi * t') :=
      congrArg Prod.snd e
    have hs : Real.sin (2 * Real.pi * t) = Real.sin (2 * Real.pi * t') := by linarith
    have hc : Real.cos (2 * Real.pi * t) = 1 + Real.cos (2 * Real.pi * t') := by linarith
    rw [hs, hc] at ht
    have hc' : Real.cos (2 * Real.pi * t') = -(1 / 2) := by nlinarith
    exact ⟨by rw [hc, hc']; norm_num, hc', hs⟩
  · rintro ⟨h1, h2, h3⟩
    refine Prod.ext ?_ ?_
    · show 1 + 1 / 2 * Real.cos (2 * Real.pi * t) = 3 / 2 + 1 / 2 * Real.cos (2 * Real.pi * t')
      rw [h1, h2]
      norm_num
    · show 1 + 1 / 2 * Real.sin (2 * Real.pi * t) = 1 + 1 / 2 * Real.sin (2 * Real.pi * t')
      rw [h3]

/-- The tilted circle and the flat circle do not meet. -/
theorem tiltedCircle_ne_circle (s t : ℝ) : tiltedCircle s ≠ Curve.circle (3 / 2) 1 (1 / 2) t := by
  intro e
  obtain ⟨h1, -, -⟩ := proj_tiltedCircle_eq_proj_circle_iff.1 (congrArg proj e)
  have e2 : -(1 / 4 * Real.sin (2 * Real.pi * s)) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
  have hs := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have hs0 : Real.sin (2 * Real.pi * s) = 0 := by linarith
  rw [hs0, h1] at hs
  norm_num at hs

/-- The circles of the Hopf link in generic position are smooth. -/
theorem contDiff_tiltedHopfCircle (j : Fin 2) : ContDiff ℝ ∞ (tiltedHopfCircle j) := by
  revert j
  exact Fin.forall_fin_two.2 ⟨contDiff_tiltedCircle, Curve.contDiff_circle _ _ _⟩

/-- The circles of the Hopf link in generic position have period `1`. -/
theorem tiltedHopfCircle_periodic (j : Fin 2) : Function.Periodic (tiltedHopfCircle j) 1 := by
  revert j
  exact Fin.forall_fin_two.2 ⟨tiltedCircle_periodic, Curve.circle_periodic _ _ _⟩

/-- The velocity of the tilted circle never vanishes. -/
theorem deriv_tiltedCircle_ne_zero (t : ℝ) : deriv tiltedCircle t ≠ 0 := by
  rw [deriv_tiltedCircle]
  intro h0
  have h1 : -(Real.pi * Real.sin (2 * Real.pi * t)) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h0
  have h2 : Real.pi * Real.cos (2 * Real.pi * t) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
  have hs : Real.sin (2 * Real.pi * t) = 0 := by
    rcases mul_eq_zero.1 (neg_eq_zero.1 h1) with h | h
    · exact absurd h Real.pi_ne_zero
    · exact h
  have hc : Real.cos (2 * Real.pi * t) = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h Real.pi_ne_zero
    · exact h
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [hs, hc] at this
  norm_num at this

/-- The circles of the Hopf link in generic position are nowhere stationary. -/
theorem deriv_tiltedHopfCircle_ne_zero (j : Fin 2) (t : ℝ) : deriv (tiltedHopfCircle j) t ≠ 0 := by
  revert j
  exact Fin.forall_fin_two.2 ⟨deriv_tiltedCircle_ne_zero t,
    Curve.deriv_circle_ne_zero _ _ (by norm_num) t⟩

/-- The tilted circle is injective on the half-open interval `[0, 1)`. -/
theorem tiltedCircle_injOn : InjOn tiltedCircle (Ico (0 : ℝ) 1) := by
  intro t ht t' ht' e
  obtain ⟨k, hk⟩ := tiltedCircle_eq_iff.1 e
  have h1 : ((k : ℤ) : ℝ) < 1 := by rw [← hk]; linarith [ht.2, ht'.1]
  have h2 : (-1 : ℝ) < ((k : ℤ) : ℝ) := by rw [← hk]; linarith [ht.1, ht'.2]
  have h3 : k < 1 := by exact_mod_cast h1
  have h4 : -1 < k := by exact_mod_cast h2
  have h5 : k = 0 := by omega
  rw [h5] at hk
  simp at hk
  linarith

/-- Together the two circles of the Hopf link in generic position are injective on a period. -/
theorem tiltedHopfCircle_injective : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
    tiltedHopfCircle j t = tiltedHopfCircle j' t' → j = j' ∧ t = t' :=
  Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2
      ⟨fun _ ht _ ht' e => ⟨rfl, tiltedCircle_injOn ht ht' e⟩,
        fun t _ t' _ e => absurd e (tiltedCircle_ne_circle t t')⟩,
    Fin.forall_fin_two.2
      ⟨fun t _ t' _ e => absurd e.symm (tiltedCircle_ne_circle t' t),
        fun _ ht _ ht' e => ⟨rfl, Curve.circle_injOn _ _ (by norm_num) ht ht' e⟩⟩⟩

/-- The circles of the Hopf link in generic position lie in the open box
`(0, 3) × (-1, 1) × (0, 2)`. -/
theorem tiltedHopfCircle_mem_box (j : Fin 2) (t : ℝ) :
    tiltedHopfCircle j t ∈ TangleB.openBox 3 2 := by
  have hc := Real.neg_one_le_cos (2 * Real.pi * t)
  have hc' := Real.cos_le_one (2 * Real.pi * t)
  have hs := Real.neg_one_le_sin (2 * Real.pi * t)
  have hs' := Real.sin_le_one (2 * Real.pi * t)
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · show 0 < 1 + 1 / 2 * Real.cos (2 * Real.pi * t) ∧ 1 + 1 / 2 * Real.cos (2 * Real.pi * t) < 3 ∧
      -1 < -(1 / 4 * Real.sin (2 * Real.pi * t)) ∧ -(1 / 4 * Real.sin (2 * Real.pi * t)) < 1 ∧
      0 < 1 + 1 / 2 * Real.sin (2 * Real.pi * t) ∧ 1 + 1 / 2 * Real.sin (2 * Real.pi * t) < 2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · show 0 < 3 / 2 + 1 / 2 * Real.cos (2 * Real.pi * t) ∧
      3 / 2 + 1 / 2 * Real.cos (2 * Real.pi * t) < 3 ∧ -1 < (0 : ℝ) ∧ (0 : ℝ) < 1 ∧
      0 < 1 + 1 / 2 * Real.sin (2 * Real.pi * t) ∧ 1 + 1 / 2 * Real.sin (2 * Real.pi * t) < 2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- A Hopf link in generic position, as a tangle without arcs in the box of width `3` and height
`2`: its closed components are the two circles `TangleB.tiltedHopfCircle`. -/
noncomputable def tiltedHopf : TangleB 0 2 :=
  ofCircles 3 2 (by norm_num) (by norm_num) tiltedHopfCircle contDiff_tiltedHopfCircle
    tiltedHopfCircle_periodic deriv_tiltedHopfCircle_ne_zero tiltedHopfCircle_injective
    tiltedHopfCircle_mem_box

/-- The points of `TangleB.tiltedHopf` are the points of its two circles. -/
theorem mem_carrier_tiltedHopf {p : ℝ × ℝ × ℝ} :
    p ∈ tiltedHopf.carrier ↔
      (∃ t, tiltedCircle t = p) ∨ ∃ t, Curve.circle (3 / 2) 1 (1 / 2) t = p := by
  constructor
  · rintro (hp | hp)
    · obtain ⟨i, -⟩ := mem_iUnion.1 hp
      exact i.elim0
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      fin_cases j
      · exact Or.inl ⟨t, rfl⟩
      · exact Or.inr ⟨t, rfl⟩
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact Or.inr (mem_iUnion.2 ⟨0, t, rfl⟩)
    · exact Or.inr (mem_iUnion.2 ⟨1, t, rfl⟩)

/-- The projection to the `(x, z)`-plane is injective on the tilted circle. -/
theorem tiltedCircle_eq_of_proj_eq {t t' : ℝ} (h : proj (tiltedCircle t) = proj (tiltedCircle t')) :
    tiltedCircle t = tiltedCircle t' := by
  have e1 : 1 + 1 / 2 * Real.cos (2 * Real.pi * t) = 1 + 1 / 2 * Real.cos (2 * Real.pi * t') :=
    congrArg Prod.fst h
  have e3 : 1 + 1 / 2 * Real.sin (2 * Real.pi * t) = 1 + 1 / 2 * Real.sin (2 * Real.pi * t') :=
    congrArg Prod.snd h
  have hs : Real.sin (2 * Real.pi * t) = Real.sin (2 * Real.pi * t') := by linarith
  unfold tiltedCircle
  rw [hs]
  exact Prod.ext e1 rfl

/-- The projection to the `(x, z)`-plane is injective on a round circle in the plane `y = 0`. -/
theorem circle_eq_of_proj_eq {cx cz r t t' : ℝ}
    (h : proj (Curve.circle cx cz r t) = proj (Curve.circle cx cz r t')) :
    Curve.circle cx cz r t = Curve.circle cx cz r t' := by
  have e1 : (proj (Curve.circle cx cz r t)).1 = (proj (Curve.circle cx cz r t')).1 :=
    congrArg Prod.fst h
  have e3 : (proj (Curve.circle cx cz r t)).2 = (proj (Curve.circle cx cz r t')).2 :=
    congrArg Prod.snd h
  exact Prod.ext e1 (Prod.ext rfl e3)

/-- Where the square of the cosine is `1/4`, the sine is `√3/2` or `-√3/2`. -/
private theorem sin_eq_of_cos_sq {x : ℝ} (h : Real.cos x ^ 2 = 1 / 4) :
    Real.sin x = √3 / 2 ∨ Real.sin x = -(√3 / 2) := by
  have h1 := Real.sin_sq_add_cos_sq x
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sin x ^ 2 = (√3 / 2) ^ 2 := by rw [div_pow, h3]; linarith
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h2

/-- A point of the tilted circle at which the cosine of the angle is `1/2` lies over one of the
points `(5/4, 1 ± √3/4)`. -/
theorem proj_tiltedCircle_of_cos {t : ℝ} (h : Real.cos (2 * Real.pi * t) = 1 / 2) :
    proj (tiltedCircle t) = (5 / 4, 1 + √3 / 4) ∨ proj (tiltedCircle t) = (5 / 4, 1 - √3 / 4) := by
  have hx : (proj (tiltedCircle t)).1 = 5 / 4 := by
    show 1 + 1 / 2 * Real.cos (2 * Real.pi * t) = 5 / 4
    rw [h]; norm_num
  rcases sin_eq_of_cos_sq (x := 2 * Real.pi * t) (by rw [h]; norm_num) with hs | hs
  · refine Or.inl (Prod.ext hx ?_)
    show 1 + 1 / 2 * Real.sin (2 * Real.pi * t) = 1 + √3 / 4
    rw [hs]; ring
  · refine Or.inr (Prod.ext hx ?_)
    show 1 + 1 / 2 * Real.sin (2 * Real.pi * t) = 1 - √3 / 4
    rw [hs]; ring

/-- A point of the plane is a crossing of the diagram exactly when it lies under a point of the
tilted circle and under a point of the flat circle. -/
theorem mem_crossings_tiltedHopf {c : ℝ × ℝ} :
    c ∈ tiltedHopf.crossings ↔
      ∃ t t', proj (tiltedCircle t) = c ∧ proj (Curve.circle (3 / 2) 1 (1 / 2) t') = c := by
  constructor
  · rintro ⟨p, hp, q, hq, hne, rfl, hq'⟩
    rcases mem_carrier_tiltedHopf.1 hp with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
      rcases mem_carrier_tiltedHopf.1 hq with ⟨t', rfl⟩ | ⟨t', rfl⟩
    · exact absurd (tiltedCircle_eq_of_proj_eq hq'.symm) hne
    · exact ⟨t, t', rfl, hq'⟩
    · exact ⟨t', t, hq', rfl⟩
    · exact absurd (circle_eq_of_proj_eq hq'.symm) hne
  · rintro ⟨t, t', rfl, h⟩
    exact ⟨tiltedCircle t, mem_carrier_tiltedHopf.2 (Or.inl ⟨t, rfl⟩), _,
      mem_carrier_tiltedHopf.2 (Or.inr ⟨t', rfl⟩), tiltedCircle_ne_circle t t', rfl, h⟩

/-- A point of the tilted circle over a crossing has angle of cosine `1/2`. -/
theorem cos_of_proj_tiltedCircle_mem {t : ℝ} (h : proj (tiltedCircle t) ∈ tiltedHopf.crossings) :
    Real.cos (2 * Real.pi * t) = 1 / 2 := by
  obtain ⟨s, s', h1, h2⟩ := mem_crossings_tiltedHopf.1 h
  have h3 : proj (tiltedCircle t) = proj (Curve.circle (3 / 2) 1 (1 / 2) s') := h2.symm
  exact (proj_tiltedCircle_eq_proj_circle_iff.1 h3).1

/-- A point of the flat circle over a crossing has angle of cosine `-1/2`. -/
theorem cos_of_proj_circle_mem {t : ℝ}
    (h : proj (Curve.circle (3 / 2) 1 (1 / 2) t) ∈ tiltedHopf.crossings) :
    Real.cos (2 * Real.pi * t) = -(1 / 2) := by
  obtain ⟨s, s', h1, h2⟩ := mem_crossings_tiltedHopf.1 h
  exact (proj_tiltedCircle_eq_proj_circle_iff.1 h1).2.1

/-- A point of the tilted circle with angle of cosine `1/2` lies over a crossing. -/
theorem proj_tiltedCircle_mem_of_cos {t : ℝ} (h : Real.cos (2 * Real.pi * t) = 1 / 2) :
    proj (tiltedCircle t) ∈ tiltedHopf.crossings := by
  obtain ⟨k, hk | hk⟩ := exists_int_of_cos_eq_half h
  · refine mem_crossings_tiltedHopf.2 ⟨t, 1 / 3, rfl, ?_⟩
    refine (proj_tiltedCircle_eq_proj_circle_iff.2 ⟨h, ?_, ?_⟩).symm
    · have := (cos_sin_int_add_third 0).1
      rwa [Int.cast_zero, zero_add] at this
    · have h1 := (cos_sin_int_add_third 0).2
      rw [Int.cast_zero, zero_add] at h1
      rw [h1, hk, (cos_sin_int_add_sixth k).2]
  · refine mem_crossings_tiltedHopf.2 ⟨t, -(1 / 3), rfl, ?_⟩
    refine (proj_tiltedCircle_eq_proj_circle_iff.2 ⟨h, ?_, ?_⟩).symm
    · have := (cos_sin_int_sub_third 0).1
      rwa [Int.cast_zero, zero_sub] at this
    · have h1 := (cos_sin_int_sub_third 0).2
      rw [Int.cast_zero, zero_sub] at h1
      rw [h1, hk, (cos_sin_int_sub_sixth k).2]

/-- A point of the flat circle with angle of cosine `-1/2` lies over a crossing. -/
theorem proj_circle_mem_of_cos {t : ℝ} (h : Real.cos (2 * Real.pi * t) = -(1 / 2)) :
    proj (Curve.circle (3 / 2) 1 (1 / 2) t) ∈ tiltedHopf.crossings := by
  obtain ⟨k, hk | hk⟩ := exists_int_of_cos_eq_neg_half h
  · refine mem_crossings_tiltedHopf.2 ⟨1 / 6, t, ?_, rfl⟩
    refine proj_tiltedCircle_eq_proj_circle_iff.2 ⟨?_, h, ?_⟩
    · have := (cos_sin_int_add_sixth 0).1
      rwa [Int.cast_zero, zero_add] at this
    · have h1 := (cos_sin_int_add_sixth 0).2
      rw [Int.cast_zero, zero_add] at h1
      rw [h1, hk, (cos_sin_int_add_third k).2]
  · refine mem_crossings_tiltedHopf.2 ⟨-(1 / 6), t, ?_, rfl⟩
    refine proj_tiltedCircle_eq_proj_circle_iff.2 ⟨?_, h, ?_⟩
    · have := (cos_sin_int_sub_sixth 0).1
      rwa [Int.cast_zero, zero_sub] at this
    · have h1 := (cos_sin_int_sub_sixth 0).2
      rw [Int.cast_zero, zero_sub] at h1
      rw [h1, hk, (cos_sin_int_sub_third k).2]

/-- The diagram of the Hopf link `TangleB.tiltedHopf` has two crossings. -/
theorem crossings_tiltedHopf :
    tiltedHopf.crossings = {(5 / 4, 1 + √3 / 4), (5 / 4, 1 - √3 / 4)} := by
  ext c
  constructor
  · intro hc
    obtain ⟨t, t', rfl, -⟩ := mem_crossings_tiltedHopf.1 hc
    exact proj_tiltedCircle_of_cos (cos_of_proj_tiltedCircle_mem hc)
  · have h6 := cos_sin_int_add_sixth 0
    have h6' := cos_sin_int_sub_sixth 0
    rw [Int.cast_zero, zero_add] at h6
    rw [Int.cast_zero, zero_sub] at h6'
    rintro (rfl | rfl)
    · have h := proj_tiltedCircle_mem_of_cos h6.1
      have e : proj (tiltedCircle (1 / 6)) = (5 / 4, 1 + √3 / 4) := by
        refine Prod.ext ?_ ?_
        · show 1 + 1 / 2 * Real.cos (2 * Real.pi * (1 / 6)) = 5 / 4
          rw [h6.1]; norm_num
        · show 1 + 1 / 2 * Real.sin (2 * Real.pi * (1 / 6)) = 1 + √3 / 4
          rw [h6.2]; ring
      rwa [e] at h
    · have h := proj_tiltedCircle_mem_of_cos h6'.1
      have e : proj (tiltedCircle (-(1 / 6))) = (5 / 4, 1 - √3 / 4) := by
        refine Prod.ext ?_ ?_
        · show 1 + 1 / 2 * Real.cos (2 * Real.pi * (-(1 / 6))) = 5 / 4
          rw [h6'.1]; norm_num
        · show 1 + 1 / 2 * Real.sin (2 * Real.pi * (-(1 / 6))) = 1 - √3 / 4
          rw [h6'.2]; ring
      rwa [e] at h

/-! ### Generic position -/

/-- The points of `TangleB.tiltedHopf` with their velocities are those of its two circles. -/
theorem mem_jets_tiltedHopf {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ tiltedHopf.jets ↔ (∃ t, j = (tiltedCircle t, deriv tiltedCircle t)) ∨
      ∃ t, j = (Curve.circle (3 / 2) 1 (1 / 2) t, deriv (Curve.circle (3 / 2) 1 (1 / 2)) t) := by
  constructor
  · rintro (⟨i, -⟩ | ⟨k, t, rfl⟩)
    · exact i.elim0
    · fin_cases k
      · exact Or.inl ⟨t, rfl⟩
      · exact Or.inr ⟨t, rfl⟩
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact Or.inr ⟨0, t, rfl⟩
    · exact Or.inr ⟨1, t, rfl⟩

/-- The projected velocity of the tilted circle. -/
theorem proj_deriv_tiltedCircle (t : ℝ) :
    proj (deriv tiltedCircle t) =
      (-(Real.pi * Real.sin (2 * Real.pi * t)), Real.pi * Real.cos (2 * Real.pi * t)) := by
  rw [deriv_tiltedCircle]
  rfl

/-- The projected velocity of a round circle of radius `1/2` in the plane `y = 0`. -/
theorem proj_deriv_circle (cx cz t : ℝ) :
    proj (deriv (Curve.circle cx cz (1 / 2)) t) =
      (-(Real.pi * Real.sin (2 * Real.pi * t)), Real.pi * Real.cos (2 * Real.pi * t)) := by
  rw [Curve.deriv_circle]
  refine Prod.ext ?_ ?_
  · show -(2 * Real.pi * (1 / 2) * Real.sin (2 * Real.pi * t)) = _
    ring
  · show 2 * Real.pi * (1 / 2) * Real.cos (2 * Real.pi * t) = _
    ring

/-- The projected velocity of either circle never vanishes. -/
private theorem proj_velocity_ne_zero (t : ℝ) :
    ((-(Real.pi * Real.sin (2 * Real.pi * t)), Real.pi * Real.cos (2 * Real.pi * t)) : ℝ × ℝ) ≠
      0 := by
  intro h0
  have h1 : -(Real.pi * Real.sin (2 * Real.pi * t)) = 0 := congrArg Prod.fst h0
  have h2 : Real.pi * Real.cos (2 * Real.pi * t) = 0 := congrArg Prod.snd h0
  have hs : Real.sin (2 * Real.pi * t) = 0 := by
    rcases mul_eq_zero.1 (neg_eq_zero.1 h1) with h | h
    · exact absurd h Real.pi_ne_zero
    · exact h
  have hc : Real.cos (2 * Real.pi * t) = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h Real.pi_ne_zero
    · exact h
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [hs, hc] at this
  norm_num at this

/-- At a crossing the projected velocities of the two circles are linearly independent. -/
theorem det2_ne_zero_of_proj_eq {t t' : ℝ}
    (h : proj (tiltedCircle t) = proj (Curve.circle (3 / 2) 1 (1 / 2) t')) :
    det2 (proj (deriv tiltedCircle t)) (proj (deriv (Curve.circle (3 / 2) 1 (1 / 2)) t')) ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := proj_tiltedCircle_eq_proj_circle_iff.1 h
  rw [proj_deriv_tiltedCircle, proj_deriv_circle, h1, h2, h3]
  have hs : Real.sin (2 * Real.pi * t') ≠ 0 := by
    intro h0
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * t')
    rw [h0, h2] at this
    norm_num at this
  show -(Real.pi * Real.sin (2 * Real.pi * t')) * (Real.pi * -(1 / 2)) -
    Real.pi * (1 / 2) * -(Real.pi * Real.sin (2 * Real.pi * t')) ≠ 0
  have e : -(Real.pi * Real.sin (2 * Real.pi * t')) * (Real.pi * -(1 / 2)) -
      Real.pi * (1 / 2) * -(Real.pi * Real.sin (2 * Real.pi * t')) =
        Real.pi * Real.pi * Real.sin (2 * Real.pi * t') := by ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero Real.pi_ne_zero Real.pi_ne_zero) hs

/-- Exchanging two vectors of the plane changes the sign of their determinant. -/
private theorem det2_swap (u v : ℝ × ℝ) : det2 u v = -det2 v u := by
  unfold det2
  ring

/-- The Hopf link `TangleB.tiltedHopf` is in generic position. -/
theorem hasGenericProjection_tiltedHopf : tiltedHopf.HasGenericProjection := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rcases mem_jets_tiltedHopf.1 hj with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [proj_deriv_tiltedCircle]
      exact proj_velocity_ne_zero t
    · rw [proj_deriv_circle]
      exact proj_velocity_ne_zero t
  · intro j hj j' hj' hne hp
    rcases mem_jets_tiltedHopf.1 hj with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
      rcases mem_jets_tiltedHopf.1 hj' with ⟨t', rfl⟩ | ⟨t', rfl⟩
    · exact absurd (tiltedCircle_eq_of_proj_eq hp) hne
    · exact det2_ne_zero_of_proj_eq hp
    · rw [det2_swap]
      exact neg_ne_zero.2 (det2_ne_zero_of_proj_eq hp.symm)
    · exact absurd (circle_eq_of_proj_eq hp) hne
  · intro p hp q hq r hr hpq hqr
    rcases mem_carrier_tiltedHopf.1 hp with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
      rcases mem_carrier_tiltedHopf.1 hq with ⟨t', rfl⟩ | ⟨t', rfl⟩ <;>
      rcases mem_carrier_tiltedHopf.1 hr with ⟨t'', rfl⟩ | ⟨t'', rfl⟩
    · exact Or.inl (tiltedCircle_eq_of_proj_eq hpq)
    · exact Or.inl (tiltedCircle_eq_of_proj_eq hpq)
    · exact Or.inr (Or.inr (tiltedCircle_eq_of_proj_eq (hpq.trans hqr)))
    · exact Or.inr (Or.inl (circle_eq_of_proj_eq hqr))
    · exact Or.inr (Or.inl (tiltedCircle_eq_of_proj_eq hqr))
    · exact Or.inr (Or.inr (circle_eq_of_proj_eq (hpq.trans hqr)))
    · exact Or.inl (circle_eq_of_proj_eq hpq)
    · exact Or.inl (circle_eq_of_proj_eq hpq)

/-! ### Between the crossings -/

/-- No integer lies strictly between two consecutive integers. -/
private theorem not_int_between {k a : ℤ} (h1 : (a : ℝ) < k) (h2 : (k : ℝ) < a + 1) : False := by
  have h3 : a < k := by exact_mod_cast h1
  have h4 : k < a + 1 := by exact_mod_cast h2
  omega

/-- Between its two crossings the tilted circle meets no crossing. -/
theorem proj_tiltedCircle_notMem {t : ℝ}
    (h : 1 / 6 < t ∧ t < 5 / 6 ∨ 5 / 6 < t ∧ t < 7 / 6) :
    proj (tiltedCircle t) ∉ tiltedHopf.crossings := by
  intro hc
  obtain ⟨k, hk | hk⟩ := exists_int_of_cos_eq_half (cos_of_proj_tiltedCircle_mem hc)
  · rcases h with h | h
    · exact not_int_between (k := k) (a := 0) (by push_cast; linarith) (by push_cast; linarith)
    · exact not_int_between (k := k) (a := 0) (by push_cast; linarith) (by push_cast; linarith)
  · rcases h with h | h
    · exact not_int_between (k := k) (a := 0) (by push_cast; linarith) (by push_cast; linarith)
    · exact not_int_between (k := k) (a := 1) (by push_cast; linarith) (by push_cast; linarith)

/-- Between its two crossings the flat circle meets no crossing. -/
theorem proj_circle_notMem {t : ℝ}
    (h : 1 / 3 < t ∧ t < 2 / 3 ∨ 2 / 3 < t ∧ t < 4 / 3) :
    proj (Curve.circle (3 / 2) 1 (1 / 2) t) ∉ tiltedHopf.crossings := by
  intro hc
  obtain ⟨k, hk | hk⟩ := exists_int_of_cos_eq_neg_half (cos_of_proj_circle_mem hc)
  · rcases h with h | h
    · exact not_int_between (k := k) (a := 0) (by push_cast; linarith) (by push_cast; linarith)
    · exact not_int_between (k := k) (a := 0) (by push_cast; linarith) (by push_cast; linarith)
  · rcases h with h | h
    · exact not_int_between (k := k) (a := 0) (by push_cast; linarith) (by push_cast; linarith)
    · exact not_int_between (k := k) (a := 1) (by push_cast; linarith) (by push_cast; linarith)


end TangleB
