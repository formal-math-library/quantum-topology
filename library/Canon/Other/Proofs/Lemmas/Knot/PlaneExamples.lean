import Canon.Other.Proofs.Lemmas.Knot.PlaneDiagram

/-!
# Examples of plane diagrams

Rows of round circles, and the figure of eight curve with either branch over: the two diagrams of
the unknot with one crossing.
-/

noncomputable section

open Real

namespace Canon

namespace PlaneDiagram

lemma unlink_sameParam {n : ℕ} (p q : Fin n × ℝ)
    (h : (Link.unlink n).shadow p.1 p.2 = (Link.unlink n).shadow q.1 q.2) : SameParam p q :=
  (Link.unlink n).eq_imp p.1 q.1 p.2 q.2 (by
    ext j
    fin_cases j
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
    · simp [Link.unlink, Link.unitCircleAt])

/-- The diagram of `n` unit circles in a row, run anticlockwise. -/
def circleRow (n : ℕ) : PlaneDiagram where
  numComponents := n
  curve := (Link.unlink n).shadow
  IsOver _ _ := False
  smooth i := by
    have h := (contDiff_euclidean.1 ((Link.unlink n).smooth i))
    exact (h 0).prodMk (h 1)
  periodic i t := by simp [Link.shadow, (Link.unlink n).periodic i t]
  deriv_ne_zero i t h0 := by
    have hd := ((Link.unlink n).smooth i).differentiable (by simp) t
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      hd.hasDerivAt).prodMk ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt
      t hd.hasDerivAt)
    rw [show deriv ((Link.unlink n).shadow i) t = _ from h1.deriv] at h0
    have e0 := congrArg Prod.fst h0
    have e1 := congrArg Prod.snd h0
    refine (Link.unlink n).deriv_ne_zero i t ?_
    ext j
    fin_cases j
    · simpa using e0
    · simpa using e1
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
        hd.hasDerivAt).unique (by
          rw [show (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ∘ (Link.unlink n).curve i =
            fun _ => (0 : ℝ) from funext fun u => by simp [Link.unlink, Link.unitCircleAt]]
          exact hasDerivAt_const t 0))
  no_triple p q r h _ := Or.inl (unlink_sameParam p q h)
  transverse p q h hne := (hne (unlink_sameParam p q h)).elim
  over_iff p q h hne := (hne (unlink_sameParam p q h)).elim
  over_double p hp := hp.elim

/-- The figure of eight curve `(sin 2πt, sin 4πt)`. -/
def eightCurve (t : ℝ) : ℝ × ℝ := (Real.sin (2 * π * t), Real.sin (4 * π * t))

lemma hasDerivAt_eightCurve (t : ℝ) :
    HasDerivAt eightCurve (2 * π * Real.cos (2 * π * t), 4 * π * Real.cos (4 * π * t)) t := by
  have h : ∀ c : ℝ, HasDerivAt (fun u => Real.sin (c * u)) (c * Real.cos (c * t)) t := fun c => by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).sin
  exact (h (2 * π)).prodMk (h (4 * π))

lemma deriv_eightCurve_int (k : ℤ) :
    deriv eightCurve (k : ℝ) = (2 * π, 4 * π) := by
  rw [(hasDerivAt_eightCurve _).deriv, show 2 * π * (k : ℝ) = k * (2 * π) by ring,
    show 4 * π * (k : ℝ) = ((2 * k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
    Real.cos_int_mul_two_pi, Real.cos_int_mul_two_pi]
  simp

lemma deriv_eightCurve_half (k : ℤ) :
    deriv eightCurve ((k : ℝ) + 1 / 2) = (-(2 * π), 4 * π) := by
  rw [(hasDerivAt_eightCurve _).deriv, show 2 * π * ((k : ℝ) + 1 / 2) = π + k * (2 * π) by ring,
    show 4 * π * ((k : ℝ) + 1 / 2) = ((2 * k + 1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_pi, Real.cos_int_mul_two_pi]
  simp

lemma eightCurve_int (k : ℤ) : eightCurve (k : ℝ) = (0, 0) := by
  rw [eightCurve, show 2 * π * (k : ℝ) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring,
    show 4 * π * (k : ℝ) = ((4 * k : ℤ) : ℝ) * π by push_cast; ring, Real.sin_int_mul_pi,
    Real.sin_int_mul_pi]

lemma eightCurve_half (k : ℤ) : eightCurve ((k : ℝ) + 1 / 2) = (0, 0) := by
  rw [eightCurve, show 2 * π * ((k : ℝ) + 1 / 2) = ((2 * k + 1 : ℤ) : ℝ) * π by push_cast; ring,
    show 4 * π * ((k : ℝ) + 1 / 2) = ((4 * k + 2 : ℤ) : ℝ) * π by push_cast; ring,
    Real.sin_int_mul_pi, Real.sin_int_mul_pi]

/-- The only double point of the figure of eight is at the integers and the half-integers. -/
lemma eightCurve_eq {s t : ℝ} (h : eightCurve s = eightCurve t) :
    (∃ k : ℤ, t = s + k) ∨ (∃ k l : ℤ, s = k ∧ t = l + 1 / 2) ∨
      ∃ k l : ℤ, s = k + 1 / 2 ∧ t = l := by
  have h1 : Real.sin (2 * π * s) = Real.sin (2 * π * t) := congrArg Prod.fst h
  have h2 : Real.sin (4 * π * s) = Real.sin (4 * π * t) := congrArg Prod.snd h
  rw [show 4 * π * s = 2 * (2 * π * s) by ring, show 4 * π * t = 2 * (2 * π * t) by ring,
    Real.sin_two_mul, Real.sin_two_mul, h1] at h2
  rcases eq_or_ne (Real.sin (2 * π * t)) 0 with h0 | h0
  · obtain ⟨a, ha⟩ := Real.sin_eq_zero_iff.1 (h1.trans h0)
    obtain ⟨b, hb⟩ := Real.sin_eq_zero_iff.1 h0
    have hs : (a : ℝ) = 2 * s := mul_right_cancel₀ Real.pi_ne_zero (by rw [ha]; ring)
    have ht : (b : ℝ) = 2 * t := mul_right_cancel₀ Real.pi_ne_zero (by rw [hb]; ring)
    rcases Int.even_or_odd' a with ⟨k, rfl | rfl⟩ <;>
      rcases Int.even_or_odd' b with ⟨l, rfl | rfl⟩ <;> push_cast at hs ht
    · exact Or.inl ⟨l - k, by push_cast; linarith⟩
    · exact Or.inr (Or.inl ⟨k, l, by linarith, by linarith⟩)
    · exact Or.inr (Or.inr ⟨k, l, by linarith, by linarith⟩)
    · exact Or.inl ⟨l - k, by push_cast; linarith⟩
  · have hc : Real.cos (2 * π * s) = Real.cos (2 * π * t) :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero h0) h2
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
      (Real.Angle.cos_sin_inj hc h1 :
        ((2 * π * s : ℝ) : Real.Angle) = ((2 * π * t : ℝ) : Real.Angle))
    refine Or.inl ⟨-k, ?_⟩
    push_cast
    apply mul_left_cancel₀ (show 2 * π ≠ 0 by positivity)
    linear_combination -hk

lemma int_ne_half (k l : ℤ) : (k : ℝ) ≠ (l : ℝ) + 1 / 2 := by
  intro h
  have : ((2 * k : ℤ) : ℝ) = ((2 * l + 1 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_injective this
  omega

/-- In `[0, 1)` the figure of eight meets itself only at the parameters `0` and `1 / 2`. -/
lemma eightCurve_pairs :
    {st : ℝ × ℝ | 0 ≤ st.1 ∧ st.1 < st.2 ∧ st.2 < 1 ∧ eightCurve st.1 = eightCurve st.2} =
      {((0 : ℝ), 1 / 2)} := by
  ext ⟨s, t⟩
  constructor
  · rintro ⟨h0, hst, h1, he⟩
    dsimp only at h0 hst h1
    have key : ∀ {u : ℝ} {k : ℤ}, 0 ≤ u → u < 1 → u = k → k = 0 := by
      rintro u k a c rfl
      have a' : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
      have c' : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      rw [Int.cast_lt] at a' c'
      omega
    have half : ∀ {u : ℝ} {k : ℤ}, 0 ≤ u → u < 1 → u = k + 1 / 2 → k = 0 := by
      rintro u k a c rfl
      have a' : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
      have c' : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      rw [Int.cast_lt] at a' c'
      omega
    rcases eightCurve_eq he with ⟨k, hk⟩ | ⟨k, l, hk, hl⟩ | ⟨k, l, hk, hl⟩
    · obtain rfl := key (u := t - s) (k := k) (by linarith) (by linarith) (by linarith)
      simp only [Int.cast_zero, add_zero] at hk
      linarith
    · dsimp only at hk hl
      rw [hk, hl, key h0 (by linarith) hk, half (by linarith) h1 hl]
      simp
    · dsimp only at hk hl
      rw [half h0 (by linarith) hk] at hk
      rw [key (by linarith) h1 hl] at hl
      push_cast at hk hl
      linarith
  · intro h
    rw [h]
    refine ⟨le_rfl, by norm_num, by norm_num, ?_⟩
    show eightCurve 0 = eightCurve (1 / 2)
    have h₁ := eightCurve_int 0
    have h₂ := eightCurve_half 0
    simp only [Int.cast_zero, zero_add] at h₁ h₂
    rw [h₁, h₂]

/-- The figure of eight with a crossing: over at the integral parameters, so positive, or, for
`b = true`, over at the half-integral ones, so negative. -/
def eight (b : Bool) : PlaneDiagram where
  numComponents := 1
  curve _ := eightCurve
  IsOver _ t := ∃ k : ℤ, t = k + if b then 1 / 2 else 0
  smooth _ := by
    unfold eightCurve
    fun_prop
  periodic _ t := by
    simp only [eightCurve, show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring,
      show 4 * π * (t + 1) = 4 * π * t + 2 * π + 2 * π by ring, Real.sin_add_two_pi]
  deriv_ne_zero _ t h0 := by
    rw [(hasDerivAt_eightCurve t).deriv, Prod.mk_eq_zero] at h0
    obtain ⟨e1, e2⟩ := h0
    have c1 : Real.cos (2 * π * t) = 0 := by
      rcases mul_eq_zero.1 e1 with h | h
      · exact absurd h (by positivity)
      · exact h
    rw [show 4 * π * t = 2 * (2 * π * t) by ring, Real.cos_two_mul, c1] at e2
    simp [Real.pi_ne_zero] at e2
  no_triple p q r h₁ h₂ := by
    have hi : ∀ i j : Fin 1, i = j := fun i j => Subsingleton.elim i j
    rcases eightCurve_eq h₁ with ⟨k, hk⟩ | ⟨a, c, ha, hc⟩ | ⟨a, c, ha, hc⟩
    · exact Or.inl ⟨hi _ _, k, hk⟩
    all_goals rcases eightCurve_eq h₂ with ⟨l, hl⟩ | ⟨x, y, hx, hy⟩ | ⟨x, y, hx, hy⟩
    · exact Or.inr (Or.inl ⟨hi _ _, l, hl⟩)
    · exact Or.inr (Or.inr ⟨hi _ _, y - c, by push_cast; linarith⟩)
    · exact (int_ne_half a x (ha ▸ hx)).elim
    · exact Or.inr (Or.inl ⟨hi _ _, l, hl⟩)
    · exact (int_ne_half x a (hx ▸ ha)).elim
    · exact Or.inr (Or.inr ⟨hi _ _, y - c, by push_cast; linarith⟩)
  transverse p q h hne := by
    have hi : p.1 = q.1 := Subsingleton.elim (α := Fin 1) _ _
    rcases eightCurve_eq h with ⟨k, hk⟩ | ⟨a, c, ha, hc⟩ | ⟨a, c, ha, hc⟩
    · exact (hne ⟨hi, k, hk⟩).elim
    all_goals
      simp only [ha, hc, deriv_eightCurve_int, deriv_eightCurve_half, Link.planeCross]
      intro h0
      nlinarith [Real.pi_pos]
  over_iff p q h hne := by
    have hi : p.1 = q.1 := Subsingleton.elim (α := Fin 1) _ _
    rcases eightCurve_eq h with ⟨k, hk⟩ | ⟨a, c, ha, hc⟩ | ⟨a, c, ha, hc⟩
    · exact (hne ⟨hi, k, hk⟩).elim
    all_goals
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true, add_zero, ha, hc]
    · exact iff_of_true ⟨a, rfl⟩ fun ⟨x, hx⟩ => int_ne_half x c hx.symm
    · exact iff_of_false (fun ⟨x, hx⟩ => int_ne_half a x hx) (not_not_intro ⟨c, rfl⟩)
    · exact iff_of_false (fun ⟨x, hx⟩ => int_ne_half x a hx.symm) (not_not_intro ⟨c, rfl⟩)
    · exact iff_of_true ⟨a, rfl⟩ fun ⟨x, hx⟩ => int_ne_half c x hx
  over_double p hp := by
    obtain ⟨k, hk⟩ := hp
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true, add_zero] at hk
    · refine ⟨(p.1, (k : ℝ) + 1 / 2), by rw [hk, eightCurve_int, eightCurve_half], ?_⟩
      rintro ⟨-, l, hl⟩
      exact int_ne_half (k + l) k (by push_cast; dsimp only at hl; linarith)
    · refine ⟨(p.1, (k : ℝ)), by rw [hk, eightCurve_int, eightCurve_half], ?_⟩
      rintro ⟨-, l, hl⟩
      exact int_ne_half (k - l) k (by push_cast; dsimp only at hl; linarith)

/-- The parameters over and under at the crossing of `eight b`. -/
def eightOver (b : Bool) : Fin 1 × ℝ := (0, if b then 1 / 2 else 0)

/-- The under parameter at the crossing of `eight b`. -/
def eightUnder (b : Bool) : Fin 1 × ℝ := (0, if b then 0 else 1 / 2)

lemma crossings_eight (b : Bool) : (eight b).crossings = {(0, 0)} := by
  ext x
  constructor
  · rintro ⟨p, q, rfl, hq, hne⟩
    have hi : p.1 = q.1 := Subsingleton.elim (α := Fin 1) _ _
    show eightCurve p.2 = (0, 0)
    rcases eightCurve_eq hq.symm with ⟨k, hk⟩ | ⟨a, c, ha, -⟩ | ⟨a, c, ha, -⟩
    · exact (hne ⟨hi, k, hk⟩).elim
    · rw [ha]; exact eightCurve_int a
    · rw [ha]; exact eightCurve_half a
  · rintro rfl
    refine ⟨((0 : Fin 1), (0 : ℝ)), ((0 : Fin 1), 1 / 2), ?_, ?_, ?_⟩
    · simpa [eight] using eightCurve_int 0
    · simpa [eight] using eightCurve_half 0
    · rintro ⟨-, k, hk⟩
      exact int_ne_half k 0 (by dsimp only at hk; push_cast; linarith)

lemma isPositiveCrossing_eight (b : Bool) :
    (eight b).IsPositiveCrossing (eightOver b) (eightUnder b) ↔ b = false := by
  have h0 : deriv eightCurve 0 = (2 * π, 4 * π) := by simpa using deriv_eightCurve_int 0
  have h1 : deriv eightCurve (1 / 2) = (-(2 * π), 4 * π) := by
    simpa using deriv_eightCurve_half 0
  cases b <;>
    simp only [IsPositiveCrossing, eight, eightOver, eightUnder, Bool.false_eq_true, if_false,
      if_true, h0, h1, Link.planeCross, iff_true, reduceCtorEq, iff_false, not_lt] <;>
    nlinarith [Real.pi_pos]

end PlaneDiagram

end Canon
