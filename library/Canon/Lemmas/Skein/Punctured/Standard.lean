/-
Standard systems of curves of the once-punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.Circle

/-!
# Standard systems of curves of the once-punctured torus

For a number `m` and a direction `u`, the standard system consists of `m` small concentric
circles round the origin followed by parallel lines of direction `u`.  Its curves are lifts of
simple closed curves, and any number of them form a system of lifted curves.

## Main definitions and results

* `Skein.Punctured.stdCurve`, `Skein.Punctured.stdPeriod`: the curves of the standard systems
  and the vectors by which they advance.
* `Skein.Punctured.isPLoop_stdCurve`, `Skein.Punctured.isPMulti_stdCurve`: the curves are lifts
  of simple closed curves, and the first `n` of them form a system of lifted curves.
* `Skein.Punctured.stdCard`, `Skein.Punctured.stdDir`: the number of curves and the direction of
  the lines of the standard system of a monomial.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

/-- The `i`-th curve of the standard system with `m` circles and lines of direction `u`: for
`i < m` the circle of radius `1 / (4 (|u₁| + |u₂| + 1) (i + 2))` about the origin, and for
`i ≥ m` the line of direction `u` on which `det (u, ·)` is `1 / 2 + 1 / (2 (i - m + 2))`. -/
def stdCurve (m : ℕ) (u : ℤ × ℤ) (i : ℕ) : ℝ → ℝ × ℝ :=
  if i < m then circleLoop (1 / (4 * (|(u.1 : ℝ)| + |(u.2 : ℝ)| + 1) * (i + 2)))
  else fun s : ℝ =>
    ((1 / 2 + 1 / (2 * ((i - m : ℕ) + 2))) / ((u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2)) •
      (-(u.2 : ℝ), (u.1 : ℝ)) + s • ((u.1 : ℝ), (u.2 : ℝ))

/-- The vector by which the `i`-th curve of the standard system advances in one turn: zero for
the circles, `u` for the lines. -/
def stdPeriod (m : ℕ) (u : ℤ × ℤ) (i : ℕ) : ℤ × ℤ :=
  if i < m then 0 else u

/-- The curves of a standard system before the `m`-th are circles about the origin. -/
theorem stdCurve_of_lt {m : ℕ} (u : ℤ × ℤ) {i : ℕ} (hi : i < m) :
    stdCurve m u i = circleLoop (1 / (4 * (|(u.1 : ℝ)| + |(u.2 : ℝ)| + 1) * (i + 2))) :=
  if_pos hi

/-- The curves of a standard system from the `m`-th on are lines of direction `u`. -/
theorem stdCurve_of_le {m : ℕ} (u : ℤ × ℤ) {i : ℕ} (hi : m ≤ i) :
    stdCurve m u i = fun s : ℝ =>
      ((1 / 2 + 1 / (2 * ((i - m : ℕ) + 2))) / ((u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2)) •
        (-(u.2 : ℝ), (u.1 : ℝ)) + s • ((u.1 : ℝ), (u.2 : ℝ)) :=
  if_neg (not_lt.2 hi)

/-! ### The radii of the circles and the heights of the lines -/

/-- The radii of the circles of the standard systems are positive. -/
theorem stdCurve_radius_pos (a b : ℝ) (i : ℕ) :
    0 < 1 / (4 * (|a| + |b| + 1) * ((i : ℝ) + 2)) := by
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  positivity

/-- The radius of a circle of a standard system, multiplied by `|a| + |b| + 1`, is at most
`1 / 8`. -/
theorem stdCurve_radius_mul_le (a b : ℝ) (i : ℕ) :
    (|a| + |b| + 1) * (1 / (4 * (|a| + |b| + 1) * ((i : ℝ) + 2))) ≤ 1 / 8 := by
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hS : 0 < |a| + |b| + 1 := by positivity
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have e : (|a| + |b| + 1) * (1 / (4 * (|a| + |b| + 1) * ((i : ℝ) + 2))) =
      1 / (4 * ((i : ℝ) + 2)) := by
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The radii of the circles of the standard systems are at most `1 / 8`. -/
theorem stdCurve_radius_le (a b : ℝ) (i : ℕ) :
    1 / (4 * (|a| + |b| + 1) * ((i : ℝ) + 2)) ≤ 1 / 8 := by
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have h0 := (stdCurve_radius_pos a b i).le
  have h1 := stdCurve_radius_mul_le a b i
  nlinarith

/-- The radii of the circles of a standard system are different for different circles. -/
theorem stdCurve_radius_injective (a b : ℝ) {i j : ℕ}
    (h : 1 / (4 * (|a| + |b| + 1) * ((i : ℝ) + 2)) = 1 / (4 * (|a| + |b| + 1) * ((j : ℝ) + 2))) :
    i = j := by
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hS : 0 < |a| + |b| + 1 := by positivity
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [div_eq_div_iff (by positivity) (by positivity), one_mul, one_mul] at h
  have h' : (i : ℝ) = j := by
    have h2 : (4 * (|a| + |b| + 1)) * ((j : ℝ) - i) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · linarith
  exact_mod_cast h'

/-- The heights of the lines of the standard systems are greater than `1 / 2`. -/
theorem stdCurve_height_gt (j : ℕ) : (1 : ℝ) / 2 < 1 / 2 + 1 / (2 * ((j : ℝ) + 2)) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have : (0 : ℝ) < 1 / (2 * ((j : ℝ) + 2)) := by positivity
  linarith

/-- The heights of the lines of the standard systems are at most `3 / 4`. -/
theorem stdCurve_height_le (j : ℕ) : (1 : ℝ) / 2 + 1 / (2 * ((j : ℝ) + 2)) ≤ 3 / 4 := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have : (1 : ℝ) / (2 * ((j : ℝ) + 2)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- The heights of the lines of a standard system are different for different lines. -/
theorem stdCurve_height_injective {i j : ℕ}
    (h : (1 : ℝ) / 2 + 1 / (2 * ((i : ℝ) + 2)) = 1 / 2 + 1 / (2 * ((j : ℝ) + 2))) : i = j := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : (1 : ℝ) / (2 * ((i : ℝ) + 2)) = 1 / (2 * ((j : ℝ) + 2)) := by linarith
  rw [div_eq_div_iff (by positivity) (by positivity), one_mul, one_mul] at h1
  have h' : (i : ℝ) = j := by linarith
  exact_mod_cast h'

/-! ### The function `det (u, ·)` on the curves of a standard system -/

/-- On the vectors of the lattice the function `det (u, ·)` has integer values. -/
theorem exists_det_eq_intCast (u : ℤ × ℤ) {p : ℝ × ℝ} (hp : p ∈ lattice) :
    ∃ k : ℤ, (u.1 : ℝ) * p.2 - u.2 * p.1 = k := by
  obtain ⟨m, n, rfl⟩ := mem_lattice_iff_exists_eq_mk.1 hp
  exact ⟨u.1 * n - u.2 * m, by push_cast; ring⟩

/-- On the circle of radius `ρ` about the origin the function `det ((a, b), ·)` is at most
`(|a| + |b|) ρ` in absolute value. -/
theorem abs_det_circleLoop_le (a b : ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ) (s : ℝ) :
    |a * (circleLoop ρ s).2 - b * (circleLoop ρ s).1| ≤ (|a| + |b|) * ρ := by
  simp only [circleLoop, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hs := Real.abs_sin_le_one (2 * Real.pi * s)
  have hc := Real.abs_cos_le_one (2 * Real.pi * s)
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  calc |a * (ρ * Real.sin (2 * Real.pi * s)) - b * (ρ * Real.cos (2 * Real.pi * s))|
      ≤ |a * (ρ * Real.sin (2 * Real.pi * s))| + |b * (ρ * Real.cos (2 * Real.pi * s))| :=
        abs_sub _ _
    _ = |a| * (ρ * |Real.sin (2 * Real.pi * s)|) + |b| * (ρ * |Real.cos (2 * Real.pi * s)|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg h0]
    _ ≤ |a| * (ρ * 1) + |b| * (ρ * 1) := by gcongr
    _ = (|a| + |b|) * ρ := by ring

/-- On the circles of a standard system the function `det (u, ·)` is at most `1 / 8` in absolute
value. -/
theorem abs_det_stdCurve_le {m : ℕ} (u : ℤ × ℤ) {i : ℕ} (hi : i < m) (s : ℝ) :
    |(u.1 : ℝ) * (stdCurve m u i s).2 - u.2 * (stdCurve m u i s).1| ≤ 1 / 8 := by
  rw [stdCurve_of_lt u hi]
  have h0 := stdCurve_radius_pos (u.1 : ℝ) u.2 i
  have h1 := stdCurve_radius_mul_le (u.1 : ℝ) u.2 i
  have h2 := abs_det_circleLoop_le (u.1 : ℝ) u.2 h0.le s
  nlinarith

/-- On the point `(θ / |u|²) (-u₂, u₁)` the function `det (u, ·)` has the value `θ`. -/
theorem det_stdBase {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) (θ : ℝ) :
    (u.1 : ℝ) * ((θ / ((u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2)) • (-(u.2 : ℝ), (u.1 : ℝ))).2 -
      u.2 * ((θ / ((u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2)) • (-(u.2 : ℝ), (u.1 : ℝ))).1 = θ := by
  have hN := (sq_add_sq_pos_of_isCoprime hu).ne'
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp
  ring

/-- On the lines of a standard system the function `det (u, ·)` is constant, with a value
greater than `1 / 2` and at most `3 / 4`. -/
theorem det_stdCurve {m : ℕ} {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) {i : ℕ} (hi : m ≤ i) (s : ℝ) :
    (u.1 : ℝ) * (stdCurve m u i s).2 - u.2 * (stdCurve m u i s).1 =
      1 / 2 + 1 / (2 * (((i - m : ℕ) : ℝ) + 2)) := by
  rw [stdCurve_of_le u hi]
  have h := det_stdBase hu (1 / 2 + 1 / (2 * (((i - m : ℕ) : ℝ) + 2)))
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
  linear_combination h

/-- Two circles about the origin whose radii add up to less than `1`, and two points of which
differ by a vector of the lattice, have the same radius. -/
theorem circleLoop_radius_eq_of_sub_mem_lattice {ρ ρ' : ℝ} (h0 : 0 < ρ) (h0' : 0 < ρ')
    (h1 : ρ + ρ' < 1) {s s' : ℝ} (h : circleLoop ρ s - circleLoop ρ' s' ∈ lattice) : ρ = ρ' := by
  obtain ⟨a, b, hab⟩ := mem_lattice_iff_exists_eq_mk.1 h
  have e1 : ρ * Real.cos (2 * Real.pi * s) - ρ' * Real.cos (2 * Real.pi * s') = a := by
    simpa [circleLoop] using congrArg Prod.fst hab
  have e2 : ρ * Real.sin (2 * Real.pi * s) - ρ' * Real.sin (2 * Real.pi * s') = b := by
    simpa [circleLoop] using congrArg Prod.snd hab
  have hc := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * s))
  have hc' := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * s'))
  have hs := abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * s))
  have hs' := abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * s'))
  have ha : |(a : ℝ)| < 1 := by
    rw [← e1, abs_lt]
    constructor <;> nlinarith [hc.1, hc.2, hc'.1, hc'.2]
  have hb : |(b : ℝ)| < 1 := by
    rw [← e2, abs_lt]
    constructor <;> nlinarith [hs.1, hs.2, hs'.1, hs'.2]
  have ha0 : a = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast ha)
  have hb0 : b = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hb)
  rw [ha0, Int.cast_zero] at e1
  rw [hb0, Int.cast_zero] at e2
  have hsq : ρ ^ 2 = ρ' ^ 2 := by
    have t := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    have t' := Real.sin_sq_add_cos_sq (2 * Real.pi * s')
    linear_combination (ρ * Real.cos (2 * Real.pi * s) + ρ' * Real.cos (2 * Real.pi * s')) * e1 +
      (ρ * Real.sin (2 * Real.pi * s) + ρ' * Real.sin (2 * Real.pi * s')) * e2 - ρ ^ 2 * t +
      ρ' ^ 2 * t'
  exact (sq_eq_sq₀ h0.le h0'.le).1 hsq

/-- Points of two curves of a standard system which differ by a vector of the lattice lie on
the same curve. -/
theorem eq_of_stdCurve_sub_mem_lattice {m : ℕ} {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) {i j : ℕ}
    {s s' : ℝ} (h : stdCurve m u i s - stdCurve m u j s' ∈ lattice) : i = j := by
  obtain ⟨k, hk⟩ := exists_det_eq_intCast u h
  have hk' : ((u.1 : ℝ) * (stdCurve m u i s).2 - u.2 * (stdCurve m u i s).1) -
      ((u.1 : ℝ) * (stdCurve m u j s').2 - u.2 * (stdCurve m u j s').1) = k := by
    rw [← hk, Prod.fst_sub, Prod.snd_sub]
    ring
  rcases lt_or_ge i m with hi | hi <;> rcases lt_or_ge j m with hj | hj
  · rw [stdCurve_of_lt u hi, stdCurve_of_lt u hj] at h
    have hi' := stdCurve_radius_le (u.1 : ℝ) u.2 i
    have hj' := stdCurve_radius_le (u.1 : ℝ) u.2 j
    exact stdCurve_radius_injective (u.1 : ℝ) u.2 (circleLoop_radius_eq_of_sub_mem_lattice
      (stdCurve_radius_pos _ _ i) (stdCurve_radius_pos _ _ j) (by linarith) h)
  · exfalso
    have h1 := abs_le.1 (abs_det_stdCurve_le u hi s)
    rw [det_stdCurve hu hj s'] at hk'
    have h2 := stdCurve_height_gt (j - m)
    have h3 := stdCurve_height_le (j - m)
    have hk0 : (k : ℝ) < 0 := by linarith [h1.2]
    have hk1 : (-1 : ℝ) < k := by linarith [h1.1]
    have hk0' : k < 0 := by exact_mod_cast hk0
    have hk1' : -1 < k := by exact_mod_cast hk1
    omega
  · exfalso
    have h1 := abs_le.1 (abs_det_stdCurve_le u hj s')
    rw [det_stdCurve hu hi s] at hk'
    have h2 := stdCurve_height_gt (i - m)
    have h3 := stdCurve_height_le (i - m)
    have hk0 : (0 : ℝ) < k := by linarith [h1.2]
    have hk1 : (k : ℝ) < 1 := by linarith [h1.1]
    exact ne_intCast_of_pos_of_lt_one hk0 hk1 k rfl
  · rw [det_stdCurve hu hi s, det_stdCurve hu hj s'] at hk'
    have h2 := stdCurve_height_gt (i - m)
    have h3 := stdCurve_height_le (i - m)
    have h2' := stdCurve_height_gt (j - m)
    have h3' := stdCurve_height_le (j - m)
    have hk0 : |(k : ℝ)| < 1 := by
      rw [← hk', abs_lt]
      constructor <;> linarith
    have hk0' : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk0)
    rw [hk0', Int.cast_zero] at hk'
    have hij : i - m = j - m := stdCurve_height_injective (by linarith)
    omega

/-! ### The three results -/

/-- The curves of the standard systems are lifts of simple closed curves. -/
theorem isPLoop_stdCurve (m : ℕ) {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) (i : ℕ) :
    IsPLoop (stdCurve m u i) (stdPeriod m u i) := by
  rcases lt_or_ge i m with hi | hi
  · rw [stdCurve_of_lt u hi, stdPeriod, if_pos hi]
    have h1 := stdCurve_radius_le (u.1 : ℝ) u.2 i
    exact isPLoop_circleLoop (stdCurve_radius_pos _ _ i) (by linarith)
  · rw [stdCurve_of_le u hi, stdPeriod, if_neg (not_lt.2 hi)]
    refine isPLoop_line hu (line_notMem_lattice u fun k => ?_)
    rw [det_stdBase hu]
    have h2 := stdCurve_height_gt (i - m)
    have h3 := stdCurve_height_le (i - m)
    exact ne_intCast_of_pos_of_lt_one (by linarith) (by linarith) k

/-- The circles of the standard systems are circles of radius less than `1 / 2`. -/
theorem exists_stdCurve_eq_circleLoop {m : ℕ} (u : ℤ × ℤ) {i : ℕ} (hi : i < m) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ stdCurve m u i = circleLoop ρ := by
  have h1 := stdCurve_radius_le (u.1 : ℝ) u.2 i
  exact ⟨_, stdCurve_radius_pos _ _ i, by linarith, stdCurve_of_lt u hi⟩

/-- The first `n` curves of a standard system form a system of lifted curves. -/
theorem isPMulti_stdCurve (m : ℕ) {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) (n : ℕ) :
    IsPMulti fun i : Fin n => stdCurve m u i :=
  ⟨fun i => ⟨_, isPLoop_stdCurve m hu i⟩,
    fun _ _ _ _ h => Fin.ext (eq_of_stdCurve_sub_mem_lattice hu h)⟩

/-! ### The standard system of a monomial -/

/-- The number of curves of the standard system of a monomial. -/
def stdCard : ℕ × Option (ℕ × Slope) → ℕ
  | (m, none) => m
  | (m, some (k, _)) => m + (k + 1)

/-- The direction of the lines of the standard system of a monomial. -/
def stdDir : Option (ℕ × Slope) → ℤ × ℤ
  | none => (1, 0)
  | some (_, u) => u.1

/-- The direction of the lines of a standard system has coprime coordinates. -/
theorem isCoprime_stdDir (σ : Option (ℕ × Slope)) : IsCoprime (stdDir σ).1 (stdDir σ).2 := by
  rcases σ with _ | ⟨k, u⟩
  · exact isCoprime_one_left
  · exact u.2.1

end Skein.Punctured
