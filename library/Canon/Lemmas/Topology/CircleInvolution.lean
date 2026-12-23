/-
Fixed-point-free involutions of the circle.
-/
import Canon.Lemmas.Topology.CircleOrderIso

/-!
# Fixed-point-free involutions of the circle

A self-map of the circle without fixed points has degree one.  A fixed-point-free involution `s`
of the circle is therefore covered by an increasing bijection `θ` of the line with
`θ (t + 2π) = θ t + 2π`, and `θ` can be chosen with `θ (θ t) = t + 2π`.  The function
`G t = t + θ t` is then an increasing bijection of the line with `G (t + 2π) = G t + 4π` and
`G (θ t) = G t + 2π`, and the homeomorphism `γ` of the circle covered by `u ↦ G⁻¹ (2 u)`
conjugates the antipodal map to `s`.

## Main results

* `Circle.degree_eq_one_of_forall_apply_ne`, `Circle.degree_eq_one_of_forall_ne`: a self-map of
  the circle without fixed points has degree one.
* `Circle.exists_orderIso_of_involutive`: the lift `θ` of a fixed-point-free involution with
  `θ (θ t) = t + 2π`.
* `Circle.exists_homeomorph_apply_neg_and_mul`: a homeomorphism `γ` of the circle with
  `s (γ z) = γ (-z)` and `γ z * γ (-z) = z ^ 2`.
* `Circle.exists_homeomorph_apply_neg`: a fixed-point-free involution of the circle is conjugate
  to the antipodal map.
* `Circle.mul_apply_eq_mul_apply_iff`: the fibres of `z ↦ z * s z` are the orbits of `s`.
-/

namespace Circle

/-- The point of the circle at angle `π` is `-1`. -/
theorem exp_pi : Circle.exp Real.pi = -1 := by
  apply Circle.ext
  rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]

/-- Adding `π` to the angle is the antipodal map. -/
theorem exp_add_pi (t : ℝ) : Circle.exp (t + Real.pi) = -Circle.exp t := by
  rw [Circle.exp_add, exp_pi, mul_neg, mul_one]

/-- A self-map of the circle without fixed points has degree one: for a lift `F`, the function
`F t - t` moves by `(degree f - 1) * 2π` over a period, so if the degree is not one it takes a
value in `2πℤ`, which gives a fixed point. -/
theorem degree_eq_one_of_forall_apply_ne {f : C(Circle, Circle)} (h : ∀ z, f z ≠ z) :
    degree f = 1 := by
  obtain ⟨F, hF⟩ := exists_lift f
  by_contra hd
  have hper := lift_add_two_pi F.continuous hF 0
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hg : Continuous fun t : ℝ => F t - t := by fun_prop
  have hfl := Int.floor_le ((F 0 - 0) / (2 * Real.pi))
  have hfl' := Int.lt_floor_add_one ((F 0 - 0) / (2 * Real.pi))
  rw [le_div_iff₀ hpos] at hfl
  rw [div_lt_iff₀ hpos] at hfl'
  obtain ⟨n, t, ht⟩ : ∃ (n : ℤ) (t : ℝ), F t - t = n * (2 * Real.pi) := by
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · have h0 : (degree f : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.mp (by simpa using hlt)
      have hmem : (⌊(F 0 - 0) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ∈
          Set.range fun t : ℝ => F t - t := by
        refine mem_range_of_exists_le_of_exists_ge hg ⟨0 + 2 * Real.pi, ?_⟩ ⟨0, hfl⟩
        have := mul_le_mul_of_nonneg_right h0 hpos.le
        rw [hper]
        linarith
      obtain ⟨t, ht⟩ := hmem
      exact ⟨_, t, ht⟩
    · have h2 : (2 : ℝ) ≤ degree f := by exact_mod_cast hgt
      have hmem : ((⌊(F 0 - 0) / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) * (2 * Real.pi) ∈
          Set.range fun t : ℝ => F t - t := by
        refine mem_range_of_exists_le_of_exists_ge hg ⟨0, ?_⟩ ⟨0 + 2 * Real.pi, ?_⟩
        · push_cast
          linarith
        · have := mul_le_mul_of_nonneg_right h2 hpos.le
          push_cast
          rw [hper]
          linarith
      obtain ⟨t, ht⟩ := hmem
      exact ⟨_, t, ht⟩
  apply h (Circle.exp t)
  rw [← hF, show F t = t + n * (2 * Real.pi) by linarith, Circle.exp_add,
    Circle.exp_int_mul_two_pi, mul_one]

/-- A homeomorphism of the circle without fixed points has degree one. -/
theorem degree_eq_one_of_forall_ne (s : Circle ≃ₜ Circle) (h : ∀ z, s z ≠ z) :
    Circle.degree (s : C(Circle, Circle)) = 1 :=
  degree_eq_one_of_forall_apply_ne h

/-- A fixed-point-free involution of the circle is covered by an increasing bijection `θ` of the
line that commutes with the translation by `2π` and whose square is the translation by `2π`. -/
theorem exists_orderIso_of_involutive (s : Circle ≃ₜ Circle) (hinv : ∀ z, s (s z) = z)
    (hfree : ∀ z, s z ≠ z) :
    ∃ θ : ℝ ≃o ℝ, (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧
      (∀ t, s (Circle.exp t) = Circle.exp (θ t)) ∧ ∀ t, θ (θ t) = t + 2 * Real.pi := by
  obtain ⟨θ₁, hper₁, hθ₁⟩ := exists_orderIso_of_homotopic_id s
    (homotopic_id_of_degree_eq_one (degree_eq_one_of_forall_ne s hfree))
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- the displacement `θ₁ t - t` avoids `2πℤ`
  have hφ : Continuous fun t : ℝ => θ₁ t - t := by
    have := θ₁.continuous
    fun_prop
  have hne : ∀ (n : ℤ) (t : ℝ), θ₁ t - t ≠ n * (2 * Real.pi) := by
    intro n t hnt
    apply hfree (Circle.exp t)
    rw [hθ₁, show θ₁ t = t + n * (2 * Real.pi) by linarith, Circle.exp_add,
      Circle.exp_int_mul_two_pi, mul_one]
  -- hence it stays between two consecutive multiples of `2π`
  have hfl := Int.floor_le ((θ₁ 0 - 0) / (2 * Real.pi))
  have hfl' := Int.lt_floor_add_one ((θ₁ 0 - 0) / (2 * Real.pi))
  rw [le_div_iff₀ hpos] at hfl
  rw [div_lt_iff₀ hpos] at hfl'
  set j : ℤ := ⌊(θ₁ 0 - 0) / (2 * Real.pi)⌋ with hj
  have hlow : ∀ t, (j : ℝ) * (2 * Real.pi) < θ₁ t - t := by
    intro t
    by_contra hcon
    have hmem : (j : ℝ) * (2 * Real.pi) ∈ Set.range fun t : ℝ => θ₁ t - t :=
      mem_range_of_exists_le_of_exists_ge hφ ⟨t, not_lt.1 hcon⟩ ⟨0, hfl⟩
    obtain ⟨t', ht'⟩ := hmem
    exact hne j t' ht'
  have hupp : ∀ t, θ₁ t - t < (j : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
    intro t
    by_contra hcon
    have hmem : ((j + 1 : ℤ) : ℝ) * (2 * Real.pi) ∈ Set.range fun t : ℝ => θ₁ t - t := by
      refine mem_range_of_exists_le_of_exists_ge hφ ⟨0, ?_⟩ ⟨t, ?_⟩
      · push_cast
        linarith
      · push_cast
        have := not_lt.1 hcon
        linarith
    obtain ⟨t', ht'⟩ := hmem
    exact hne (j + 1) t' ht'
  -- normalise the lift
  let θ : ℝ ≃o ℝ := θ₁.trans (OrderIso.addRight (-((j : ℝ) * (2 * Real.pi))))
  have hθ : ∀ t, θ t = θ₁ t + -((j : ℝ) * (2 * Real.pi)) := fun t => rfl
  have hper : ∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi := by
    intro t
    rw [hθ, hθ, hper₁]
    ring
  have hs : ∀ t, s (Circle.exp t) = Circle.exp (θ t) := by
    intro t
    rw [hθ₁, show θ₁ t = θ t + j * (2 * Real.pi) by rw [hθ]; ring, Circle.exp_add,
      Circle.exp_int_mul_two_pi, mul_one]
  have hlt : ∀ t, t < θ t := fun t => by
    have := hlow t
    rw [hθ]
    linarith
  have hlt' : ∀ t, θ t < t + 2 * Real.pi := fun t => by
    have := hupp t
    rw [hθ]
    linarith
  refine ⟨θ, hper, hs, fun t => ?_⟩
  have h1 : Circle.exp (θ (θ t)) = Circle.exp t := by
    rw [← hs, ← hs, hinv]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  have ha := hlt t
  have hb := hlt (θ t)
  have hc := hlt' (θ t)
  have hd := hlt' t
  have hm0 : (0 : ℝ) < m := by
    by_contra hcon
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hpos.le
    linarith
  have hm2 : (m : ℝ) < 2 := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hpos.le
    linarith
  have hm1 : m = 1 := by
    have h0 : 0 < m := by exact_mod_cast hm0
    have h2 : m < 2 := by exact_mod_cast hm2
    omega
  rw [hm, hm1]
  simp

/-- A fixed-point-free involution `s` of the circle is conjugate to the antipodal map by a
homeomorphism `γ` with `γ z * γ (-z) = z ^ 2`. -/
theorem exists_homeomorph_apply_neg_and_mul (s : Circle ≃ₜ Circle) (hinv : ∀ z, s (s z) = z)
    (hfree : ∀ z, s z ≠ z) :
    ∃ γ : Circle ≃ₜ Circle, (∀ z, s (γ z) = γ (-z)) ∧ ∀ z, γ z * γ (-z) = z ^ 2 := by
  obtain ⟨θ, hper, hs, hsq⟩ := exists_orderIso_of_involutive s hinv hfree
  -- the increasing bijection `G t = t + θ t`
  have hmono : StrictMono fun t : ℝ => t + θ t := fun a b hab =>
    add_lt_add hab (θ.strictMono hab)
  have hcont : Continuous fun t : ℝ => t + θ t := by
    have := θ.continuous
    fun_prop
  have hlt : ∀ t, t < θ t := by
    intro t
    by_contra hcon
    have h1 : θ (θ t) ≤ θ t := θ.monotone (not_lt.1 hcon)
    have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [hsq] at h1
    linarith [not_lt.1 hcon]
  have hlt' : ∀ t, θ t < t + 2 * Real.pi := by
    intro t
    have := hlt (θ t)
    rw [hsq] at this
    exact this
  have hsurj : Function.Surjective fun t : ℝ => t + θ t := by
    refine hcont.surjective ?_ ?_
    · refine hmono.monotone.tendsto_atTop_atTop fun b => ⟨b / 2, ?_⟩
      have := hlt (b / 2)
      linarith
    · refine hmono.monotone.tendsto_atBot_atBot fun b => ⟨b / 2 - Real.pi, ?_⟩
      have := hlt' (b / 2 - Real.pi)
      linarith
  let G : ℝ ≃o ℝ := hmono.orderIsoOfSurjective _ hsurj
  have hG : ∀ t, G t = t + θ t := fun t => rfl
  let Γ : ℝ ≃o ℝ := (OrderIso.mulLeft₀ (2 : ℝ) two_pos).trans G.symm
  have hΓ : ∀ u, G (Γ u) = 2 * u := fun u => G.apply_symm_apply _
  have hΓper : ∀ u, Γ (u + 2 * Real.pi) = Γ u + 2 * Real.pi := by
    intro u
    apply G.injective
    have h1 := hΓ u
    rw [hG] at h1
    rw [hΓ, hG, hper]
    linarith
  have hΓpi : ∀ u, Γ (u + Real.pi) = θ (Γ u) := by
    intro u
    apply G.injective
    have h1 := hΓ u
    rw [hG] at h1
    rw [hΓ, hG, hsq]
    linarith
  refine ⟨homeomorphOfOrderIso Γ hΓper, fun z => ?_, fun z => ?_⟩
  · obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    rw [homeomorphOfOrderIso_exp, hs, ← hΓpi, ← exp_add_pi, homeomorphOfOrderIso_exp]
  · obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    rw [← exp_add_pi, homeomorphOfOrderIso_exp, homeomorphOfOrderIso_exp, hΓpi, ← Circle.exp_add,
      ← hG, hΓ, two_mul, Circle.exp_add, sq]

/-- A fixed-point-free involution of the circle is conjugate to the antipodal map. -/
theorem exists_homeomorph_apply_neg (s : Circle ≃ₜ Circle) (hinv : ∀ z, s (s z) = z)
    (hfree : ∀ z, s z ≠ z) : ∃ γ : Circle ≃ₜ Circle, ∀ z, s (γ z) = γ (-z) := by
  obtain ⟨γ, hγ, -⟩ := exists_homeomorph_apply_neg_and_mul s hinv hfree
  exact ⟨γ, hγ⟩

/-- For a fixed-point-free involution `s` of the circle, the fibres of `z ↦ z * s z` are the
orbits `{z, s z}` of `s`. -/
theorem mul_apply_eq_mul_apply_iff (s : Circle ≃ₜ Circle) (hinv : ∀ z, s (s z) = z)
    (hfree : ∀ z, s z ≠ z) {z w : Circle} : z * s z = w * s w ↔ w = z ∨ w = s z := by
  constructor
  · intro h
    obtain ⟨γ, hγ, hγsq⟩ := exists_homeomorph_apply_neg_and_mul s hinv hfree
    obtain ⟨x, rfl⟩ := γ.surjective z
    obtain ⟨y, rfl⟩ := γ.surjective w
    rw [hγ, hγ, hγsq, hγsq] at h
    have h' : (x : ℂ) ^ 2 = (y : ℂ) ^ 2 := by
      rw [← Circle.coe_pow, ← Circle.coe_pow, h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with h1 | h1
    · left
      rw [Circle.ext h1]
    · right
      rw [hγ]
      congr 1
      apply Circle.ext
      rw [Circle.coe_neg, h1, neg_neg]
  · rintro (rfl | rfl)
    · rfl
    · rw [hinv, mul_comm]

end Circle
