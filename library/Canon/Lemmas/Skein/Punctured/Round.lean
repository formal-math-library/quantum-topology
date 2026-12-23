/-
Curves of the plane which run round the origin cover the loop round the puncture.
-/
import Canon.Lemmas.Skein.Punctured.Angle
import Canon.Lemmas.Skein.Punctured.Classify

/-!
# Curves which run round the origin

A lifted simple closed curve of the once-punctured torus which stays in the open square
`|x|, |y| < 1/2` and contains connected pieces in the four open half planes `x > 0`, `y > 0`,
`x < 0`, `y < 0`, consecutive pieces meeting, is not contractible: along a contractible curve
which closes up in the plane the direction seen from the origin has a continuous angle function,
and on each of the four pieces this function differs from the branch of the angle of the half
plane by a constant multiple of `2π`; the four common points give contradictory constants.
Hence the class of the curve is the class of the loop round the puncture.

## Main results

* `Skein.Punctured.halfPlaneAngle`: the branch of the angle on the half plane of direction `a`.
* `Skein.Punctured.IsPLoop.not_isContractibleCurve_of_round`: a curve which runs round the
  origin is not contractible.
* `Skein.Punctured.IsPLoop.pClass_eq_punctureClass_of_round`: its class is the class of the loop
  round the puncture.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Set

/-! ### The branch of the angle on a half plane -/

/-- The angle of the point `p` of the plane, in the branch which is continuous on the open half
plane of the directions within a quarter turn of the direction of angle `a`. -/
def halfPlaneAngle (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  a + Real.arctan ((p.2 * Real.cos a - p.1 * Real.sin a) / (p.1 * Real.cos a + p.2 * Real.sin a))

/-- The branch of the angle of a half plane is continuous on the half plane. -/
theorem continuousOn_halfPlaneAngle (a : ℝ) :
    ContinuousOn (halfPlaneAngle a) {p | 0 < p.1 * Real.cos a + p.2 * Real.sin a} := by
  unfold halfPlaneAngle
  refine continuousOn_const.add (Real.continuous_arctan.comp_continuousOn ?_)
  refine ContinuousOn.div ?_ ?_ fun p hp => (ne_of_gt hp)
  · fun_prop
  · fun_prop

/-- The branch of the angle of the half plane of direction `a` lies within a quarter turn of
`a`. -/
theorem halfPlaneAngle_mem_Ioo (a : ℝ) (p : ℝ × ℝ) :
    halfPlaneAngle a p ∈ Ioo (a - Real.pi / 2) (a + Real.pi / 2) := by
  unfold halfPlaneAngle
  constructor
  · linarith [Real.neg_pi_div_two_lt_arctan
      ((p.2 * Real.cos a - p.1 * Real.sin a) / (p.1 * Real.cos a + p.2 * Real.sin a))]
  · linarith [Real.arctan_lt_pi_div_two
      ((p.2 * Real.cos a - p.1 * Real.sin a) / (p.1 * Real.cos a + p.2 * Real.sin a))]

/-- On its half plane the branch of the angle is an angle of the point: the point lies on the
ray of this direction. -/
theorem halfPlaneAngle_spec {a : ℝ} {p : ℝ × ℝ}
    (hp : 0 < p.1 * Real.cos a + p.2 * Real.sin a) :
    p.1 * Real.sin (halfPlaneAngle a p) = p.2 * Real.cos (halfPlaneAngle a p) ∧
      0 < p.1 * Real.cos (halfPlaneAngle a p) + p.2 * Real.sin (halfPlaneAngle a p) := by
  unfold halfPlaneAngle
  set u : ℝ := p.1 * Real.cos a + p.2 * Real.sin a with hu
  set v : ℝ := p.2 * Real.cos a - p.1 * Real.sin a with hv
  have hs : 0 < Real.sqrt (1 + (v / u) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hcs := Real.cos_sq_add_sin_sq a
  rw [Real.sin_add, Real.cos_add, Real.cos_arctan, Real.sin_arctan]
  have e1 : p.1 * (Real.sin a * (1 / Real.sqrt (1 + (v / u) ^ 2)) +
        Real.cos a * (v / u / Real.sqrt (1 + (v / u) ^ 2))) -
      p.2 * (Real.cos a * (1 / Real.sqrt (1 + (v / u) ^ 2)) -
        Real.sin a * (v / u / Real.sqrt (1 + (v / u) ^ 2))) =
      (u * (v / u) - v) / Real.sqrt (1 + (v / u) ^ 2) := by
    field_simp
    rw [hu, hv]
    ring
  have e2 : p.1 * (Real.cos a * (1 / Real.sqrt (1 + (v / u) ^ 2)) -
        Real.sin a * (v / u / Real.sqrt (1 + (v / u) ^ 2))) +
      p.2 * (Real.sin a * (1 / Real.sqrt (1 + (v / u) ^ 2)) +
        Real.cos a * (v / u / Real.sqrt (1 + (v / u) ^ 2))) =
      (u + v * (v / u)) / Real.sqrt (1 + (v / u) ^ 2) := by
    field_simp
    rw [hu, hv]
    ring
  constructor
  · have h0 : u * (v / u) - v = 0 := by field_simp; ring
    rw [h0, zero_div] at e1
    linarith
  · rw [e2]
    have h1 : 0 < u + v * (v / u) := by
      have : v * (v / u) = v ^ 2 / u := by ring
      rw [this]
      positivity
    positivity

/-- Two angles of the same point of the plane differ by a multiple of `2π`. -/
theorem exists_int_eq_add_of_angle {p : ℝ × ℝ} {θ β : ℝ}
    (hθ : p.1 * Real.sin θ = p.2 * Real.cos θ)
    (hθ' : 0 < p.1 * Real.cos θ + p.2 * Real.sin θ)
    (hβ : p.1 * Real.sin β = p.2 * Real.cos β)
    (hβ' : 0 < p.1 * Real.cos β + p.2 * Real.sin β) :
    ∃ k : ℤ, θ = β + k * (2 * Real.pi) := by
  -- the point is `r (cos, sin)` for both angles, with the same `r > 0`
  have h1 : p.1 = (p.1 * Real.cos θ + p.2 * Real.sin θ) * Real.cos θ := by
    linear_combination (-p.1) * Real.cos_sq_add_sin_sq θ + Real.sin θ * hθ
  have h2 : p.2 = (p.1 * Real.cos θ + p.2 * Real.sin θ) * Real.sin θ := by
    linear_combination (-p.2) * Real.cos_sq_add_sin_sq θ - Real.cos θ * hθ
  have h3 : p.1 = (p.1 * Real.cos β + p.2 * Real.sin β) * Real.cos β := by
    linear_combination (-p.1) * Real.cos_sq_add_sin_sq β + Real.sin β * hβ
  have h4 : p.2 = (p.1 * Real.cos β + p.2 * Real.sin β) * Real.sin β := by
    linear_combination (-p.2) * Real.cos_sq_add_sin_sq β - Real.cos β * hβ
  set r : ℝ := p.1 * Real.cos θ + p.2 * Real.sin θ with hr
  set r' : ℝ := p.1 * Real.cos β + p.2 * Real.sin β with hr'
  have hsq : r ^ 2 = r' ^ 2 := by
    have e1 : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ
      nlinarith [h1, h2]
    have e2 : r' ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      have := Real.cos_sq_add_sin_sq β
      nlinarith [h3, h4]
    rw [e1, e2]
  have hrr : r = r' := by
    have := abs_eq_abs.2 (Or.inl rfl : r = r ∨ r = -r)
    nlinarith [sq_nonneg (r - r'), sq_nonneg (r + r')]
  have hcos : Real.cos θ = Real.cos β := by
    have : r * Real.cos θ = r * Real.cos β := by rw [← h1, hrr, ← h3]
    exact mul_left_cancel₀ (ne_of_gt hθ') this
  have hsin : Real.sin θ = Real.sin β := by
    have : r * Real.sin θ = r * Real.sin β := by rw [← h2, hrr, ← h4]
    exact mul_left_cancel₀ (ne_of_gt hθ') this
  have hang : (θ : Real.Angle) = β := Real.Angle.cos_sin_inj hcos hsin
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  exact ⟨k, by linarith⟩

/-- A continuous angle function on a preconnected set of a half plane differs from the branch
of the angle of the half plane by a constant multiple of `2π`. -/
theorem exists_int_forall_eq_halfPlaneAngle_add {Θ : ℝ × ℝ → ℝ} {S X : Set (ℝ × ℝ)}
    (hΘ : ContinuousOn Θ S)
    (hS : ∀ p ∈ S, p.1 * Real.sin (Θ p) = p.2 * Real.cos (Θ p) ∧
      0 < p.1 * Real.cos (Θ p) + p.2 * Real.sin (Θ p))
    (a : ℝ) (hX : IsPreconnected X)
    (hXS : X ⊆ S ∩ {p | 0 < p.1 * Real.cos a + p.2 * Real.sin a}) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ X) :
    ∃ k : ℤ, ∀ p ∈ X, Θ p = halfPlaneAngle a p + k * (2 * Real.pi) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hint : ∀ p ∈ X, ∃ k : ℤ, Θ p = halfPlaneAngle a p + k * (2 * Real.pi) := fun p hp =>
    exists_int_eq_add_of_angle (hS p (hXS hp).1).1 (hS p (hXS hp).1).2
      (halfPlaneAngle_spec (hXS hp).2).1 (halfPlaneAngle_spec (hXS hp).2).2
  obtain ⟨k, hk⟩ := hint p₀ hp₀
  refine ⟨k, fun p hp => ?_⟩
  obtain ⟨m, hm⟩ := hint p hp
  -- the quotient by `2π` of the difference is a continuous function with integer values
  have hg : ContinuousOn (fun q => (Θ q - halfPlaneAngle a q) / (2 * Real.pi)) X :=
    ((hΘ.mono fun q hq => (hXS hq).1).sub
      ((continuousOn_halfPlaneAngle a).mono fun q hq => (hXS hq).2)).div_const _
  have hgk : (Θ p₀ - halfPlaneAngle a p₀) / (2 * Real.pi) = k := by
    rw [hk]
    field_simp
    ring
  have hgm : (Θ p - halfPlaneAngle a p) / (2 * Real.pi) = m := by
    rw [hm]
    field_simp
    ring
  have hkm : m = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- a value strictly between two consecutive integers would be taken
      have hmem : ((m : ℝ) + 1 / 2) ∈ Icc ((Θ p - halfPlaneAngle a p) / (2 * Real.pi))
          ((Θ p₀ - halfPlaneAngle a p₀) / (2 * Real.pi)) := by
        rw [hgk, hgm]
        have : (m : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt hlt
        constructor <;> linarith
      obtain ⟨q, hq, hqv⟩ := hX.intermediate_value hp hp₀ hg hmem
      beta_reduce at hqv
      obtain ⟨j, hj⟩ := hint q hq
      have hqj : (Θ q - halfPlaneAngle a q) / (2 * Real.pi) = j := by
        rw [hj]
        field_simp
        ring
      rw [hqj] at hqv
      have h1 : (m : ℝ) < j := by linarith
      have h2 : (j : ℝ) < m + 1 := by linarith
      have h1' : m < j := by exact_mod_cast h1
      have h2' : j < m + 1 := by exact_mod_cast h2
      omega
    · have hmem : ((k : ℝ) + 1 / 2) ∈ Icc ((Θ p₀ - halfPlaneAngle a p₀) / (2 * Real.pi))
          ((Θ p - halfPlaneAngle a p) / (2 * Real.pi)) := by
        rw [hgk, hgm]
        have : (k : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_of_lt hgt
        constructor <;> linarith
      obtain ⟨q, hq, hqv⟩ := hX.intermediate_value hp₀ hp hg hmem
      beta_reduce at hqv
      obtain ⟨j, hj⟩ := hint q hq
      have hqj : (Θ q - halfPlaneAngle a q) / (2 * Real.pi) = j := by
        rw [hj]
        field_simp
        ring
      rw [hqj] at hqv
      have h1 : (k : ℝ) < j := by linarith
      have h2 : (j : ℝ) < k + 1 := by linarith
      have h1' : k < j := by exact_mod_cast h1
      have h2' : j < k + 1 := by exact_mod_cast h2
      omega
  rw [hm, hkm]

/-- If an angle is written in two ways as a value of a branch plus a multiple of `2π`, and the
values of the two branches differ from a shift by `j` turns by less than a full turn, then the
two multiples differ by `j`. -/
theorem int_eq_add_of_angle_eq {θ β β' : ℝ} {k k' j : ℤ} (h : θ = β + k * (2 * Real.pi))
    (h' : θ = β' + k' * (2 * Real.pi)) (hlo : ((j : ℝ) - 1) * (2 * Real.pi) < β' - β)
    (hhi : β' - β < ((j : ℝ) + 1) * (2 * Real.pi)) : k = k' + j := by
  have hpi := Real.pi_pos
  have e : ((k - k' - j : ℤ) : ℝ) * (2 * Real.pi) = β' - β - j * (2 * Real.pi) := by
    push_cast
    linarith
  have h1 : -1 < k - k' - j := by
    by_contra hcon
    have h2 : ((k - k' - j : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : k - k' - j ≤ -1)
    nlinarith
  have h2 : k - k' - j < 1 := by
    by_contra hcon
    have h3 : (1 : ℝ) ≤ ((k - k' - j : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - k' - j)
    nlinarith
  omega

/-! ### Curves which run round the origin -/

/-- **A curve which runs round the origin is not contractible.**  Let the lift of a simple closed
curve of the punctured torus close up in the plane and contain preconnected pieces in the open
half planes `x > 0`, `y > 0`, `x < 0`, `y < 0`, each meeting the next and the last meeting the
first.  Then the curve is not contractible in the punctured torus. -/
theorem IsPLoop.not_isContractibleCurve_of_round {c : ℝ → ℝ × ℝ} (hc : IsPLoop c 0)
    {X₁ X₂ X₃ X₄ : Set (ℝ × ℝ)} (h₁ : IsPreconnected X₁) (h₂ : IsPreconnected X₂)
    (h₃ : IsPreconnected X₃) (h₄ : IsPreconnected X₄)
    (hX₁ : X₁ ⊆ Set.range c ∩ {p | 0 < p.1}) (hX₂ : X₂ ⊆ Set.range c ∩ {p | 0 < p.2})
    (hX₃ : X₃ ⊆ Set.range c ∩ {p | p.1 < 0}) (hX₄ : X₄ ⊆ Set.range c ∩ {p | p.2 < 0})
    (h₁₂ : (X₁ ∩ X₂).Nonempty) (h₂₃ : (X₂ ∩ X₃).Nonempty) (h₃₄ : (X₃ ∩ X₄).Nonempty)
    (h₄₁ : (X₄ ∩ X₁).Nonempty) :
    ¬ Surface.IsContractibleCurve (Set.range fun s => proj (c s)) := by
  intro hcon
  obtain ⟨Θ, hΘ, hS⟩ := hc.exists_angle_of_isContractibleCurve hcon
  have hpi := Real.pi_pos
  obtain ⟨p₁₂, hp1, hp2⟩ := h₁₂
  obtain ⟨p₂₃, hq2, hq3⟩ := h₂₃
  obtain ⟨p₃₄, hr3, hr4⟩ := h₃₄
  obtain ⟨p₄₁, hs4, hs1⟩ := h₄₁
  -- the four half planes, of directions `0`, `π / 2`, `π`, `-π / 2`
  have hY₁ : X₁ ⊆ Set.range c ∩ {p | 0 < p.1 * Real.cos 0 + p.2 * Real.sin 0} := fun p hp =>
    ⟨(hX₁ hp).1, by
      have := (hX₁ hp).2
      simpa using this⟩
  have hY₂ : X₂ ⊆ Set.range c ∩
      {p | 0 < p.1 * Real.cos (Real.pi / 2) + p.2 * Real.sin (Real.pi / 2)} := fun p hp =>
    ⟨(hX₂ hp).1, by
      have := (hX₂ hp).2
      simpa using this⟩
  have hY₃ : X₃ ⊆ Set.range c ∩ {p | 0 < p.1 * Real.cos Real.pi + p.2 * Real.sin Real.pi} :=
    fun p hp => ⟨(hX₃ hp).1, by
      have := (hX₃ hp).2
      simpa using this⟩
  have hY₄ : X₄ ⊆ Set.range c ∩
      {p | 0 < p.1 * Real.cos (-(Real.pi / 2)) + p.2 * Real.sin (-(Real.pi / 2))} :=
    fun p hp => ⟨(hX₄ hp).1, by
      have := (hX₄ hp).2
      simpa using this⟩
  obtain ⟨k₁, hk₁⟩ := exists_int_forall_eq_halfPlaneAngle_add hΘ hS 0 h₁ hY₁ hp1
  obtain ⟨k₂, hk₂⟩ := exists_int_forall_eq_halfPlaneAngle_add hΘ hS (Real.pi / 2) h₂ hY₂ hp2
  obtain ⟨k₃, hk₃⟩ := exists_int_forall_eq_halfPlaneAngle_add hΘ hS Real.pi h₃ hY₃ hq3
  obtain ⟨k₄, hk₄⟩ := exists_int_forall_eq_halfPlaneAngle_add hΘ hS (-(Real.pi / 2)) h₄ hY₄ hr4
  -- the ranges of the four branches
  have b1 := fun p => halfPlaneAngle_mem_Ioo 0 p
  have b2 := fun p => halfPlaneAngle_mem_Ioo (Real.pi / 2) p
  have b3 := fun p => halfPlaneAngle_mem_Ioo Real.pi p
  have b4 := fun p => halfPlaneAngle_mem_Ioo (-(Real.pi / 2)) p
  have e12 : k₁ = k₂ + (0 : ℤ) := int_eq_add_of_angle_eq (hk₁ p₁₂ hp1) (hk₂ p₁₂ hp2)
    (by have := (b1 p₁₂).2; have := (b2 p₁₂).1; push_cast; linarith)
    (by have := (b1 p₁₂).1; have := (b2 p₁₂).2; push_cast; linarith)
  have e23 : k₂ = k₃ + (0 : ℤ) := int_eq_add_of_angle_eq (hk₂ p₂₃ hq2) (hk₃ p₂₃ hq3)
    (by have := (b2 p₂₃).2; have := (b3 p₂₃).1; push_cast; linarith)
    (by have := (b2 p₂₃).1; have := (b3 p₂₃).2; push_cast; linarith)
  have e43 : k₄ = k₃ + (1 : ℤ) := int_eq_add_of_angle_eq (hk₄ p₃₄ hr4) (hk₃ p₃₄ hr3)
    (by have := (b4 p₃₄).2; have := (b3 p₃₄).1; push_cast; linarith)
    (by have := (b4 p₃₄).1; have := (b3 p₃₄).2; push_cast; linarith)
  have e41 : k₄ = k₁ + (0 : ℤ) := int_eq_add_of_angle_eq (hk₄ p₄₁ hs4) (hk₁ p₄₁ hs1)
    (by have := (b4 p₄₁).2; have := (b1 p₄₁).1; push_cast; linarith)
    (by have := (b4 p₄₁).1; have := (b1 p₄₁).2; push_cast; linarith)
  omega

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **The class of a curve which runs round the origin.**  A lifted simple closed curve of the
punctured torus which stays in the open square `|x|, |y| < 1/2` and contains preconnected pieces
in the open half planes `x > 0`, `y > 0`, `x < 0`, `y < 0`, each meeting the next and the last
meeting the first, has the class of the loop round the puncture. -/
theorem IsPLoop.pClass_eq_punctureClass_of_round {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}
    (hc : IsPLoop c w) (hsq : ∀ s, |(c s).1| < 1 / 2 ∧ |(c s).2| < 1 / 2)
    {X₁ X₂ X₃ X₄ : Set (ℝ × ℝ)} (h₁ : IsPreconnected X₁) (h₂ : IsPreconnected X₂)
    (h₃ : IsPreconnected X₃) (h₄ : IsPreconnected X₄)
    (hX₁ : X₁ ⊆ Set.range c ∩ {p | 0 < p.1}) (hX₂ : X₂ ⊆ Set.range c ∩ {p | 0 < p.2})
    (hX₃ : X₃ ⊆ Set.range c ∩ {p | p.1 < 0}) (hX₄ : X₄ ⊆ Set.range c ∩ {p | p.2 < 0})
    (h₁₂ : (X₁ ∩ X₂).Nonempty) (h₂₃ : (X₂ ∩ X₃).Nonempty) (h₃₄ : (X₃ ∩ X₄).Nonempty)
    (h₄₁ : (X₄ ∩ X₁).Nonempty) :
    pClass o' R A ![c] = punctureClass o' R A := by
  -- the curve is bounded, so it does not advance
  have hw : w = 0 := by
    have h := hc.2.1 0
    have h0 := hsq 0
    have h1 := hsq (0 + 1)
    rw [h] at h1
    have e1 : |(w.1 : ℝ)| < 1 := by
      have ha := abs_lt.1 h0.1
      have hb := abs_lt.1 h1.1
      simp only [Prod.fst_add] at hb
      rw [abs_lt]
      constructor <;> linarith
    have e2 : |(w.2 : ℝ)| < 1 := by
      have ha := abs_lt.1 h0.2
      have hb := abs_lt.1 h1.2
      simp only [Prod.snd_add] at hb
      rw [abs_lt]
      constructor <;> linarith
    have f1 : w.1 = 0 := by
      have : |w.1| < 1 := by exact_mod_cast e1
      exact Int.abs_lt_one_iff.1 this
    have f2 : w.2 = 0 := by
      have : |w.2| < 1 := by exact_mod_cast e2
      exact Int.abs_lt_one_iff.1 this
    exact Prod.ext f1 f2
  subst hw
  exact hc.pClass_eq_punctureClass o' R A
    (hc.not_isContractibleCurve_of_round h₁ h₂ h₃ h₄ hX₁ hX₂ hX₃ hX₄ h₁₂ h₂₃ h₃₄ h₄₁)

end Skein.Punctured
