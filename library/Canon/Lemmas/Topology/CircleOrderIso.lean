/-
Homeomorphisms of the circle covered by increasing bijections of the line.
-/
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Manifold.ClosedCurveVelocity

/-!
# Circle homeomorphisms and increasing bijections of the line

An increasing bijection `θ` of the real line that commutes with the translation by `2π` covers,
through `Circle.exp`, a homeomorphism of the circle, and this homeomorphism is homotopic to the
identity.  Conversely every homeomorphism of the circle that is homotopic to the identity is
covered by such a bijection.  These are the changes of parameter of a closed curve that keep its
direction, in their two usual forms.

## Main results

* `Circle.homeomorphOfOrderIso θ hθ`: the homeomorphism of the circle covered by `θ`.
* `Circle.homeomorphOfOrderIso_exp`: its value at `Circle.exp t` is `Circle.exp (θ t)`.
* `Circle.homotopic_id_of_degree_eq_one`: a self-map of the circle of degree one is homotopic to
  the identity.
* `Circle.homotopic_homeomorphOfOrderIso`: the homeomorphism covered by `θ` is homotopic to the
  identity.
* `Circle.exists_orderIso_of_homotopic_id`: a homeomorphism of the circle homotopic to the
  identity is covered by an increasing bijection of the line that commutes with the translation
  by `2π`.
-/

namespace Circle

/-- A self-map of the line that commutes with the translation by `P` commutes with the
translations by the integer multiples of `P`. -/
theorem map_add_intCast_mul {f : ℝ → ℝ} {P : ℝ} (h : ∀ t, f (t + P) = f t + P) (t : ℝ) (k : ℤ) :
    f (t + k * P) = f t + k * P := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show t + ((n : ℝ) + 1) * P = t + n * P + P by ring, h, ih]
    ring
  | pred n ih =>
    have h1 := h (t + (-(n : ℝ) - 1) * P)
    rw [show t + (-(n : ℝ) - 1) * P + P = t + (-(n : ℝ)) * P by ring] at h1
    push_cast at ih ⊢
    rw [ih] at h1
    linarith

/-- The exponential of a self-map of the line that commutes with the translation by `2π` is
constant on the fibres of the exponential map of the circle. -/
theorem factorsThrough_exp_comp {f : ℝ → ℝ}
    (h : ∀ t, f (t + 2 * Real.pi) = f t + 2 * Real.pi) :
    Function.FactorsThrough (fun t => Circle.exp (f t)) Circle.exp := by
  intro a b hab
  obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 hab
  change Circle.exp (f (b + m * (2 * Real.pi))) = Circle.exp (f b)
  rw [map_add_intCast_mul h, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

/-- The inverse of an increasing bijection of the line that commutes with the translation by
`2π` commutes with it too. -/
theorem orderIso_symm_add_two_pi {θ : ℝ ≃o ℝ}
    (hθ : ∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) (s : ℝ) :
    θ.symm (s + 2 * Real.pi) = θ.symm s + 2 * Real.pi :=
  θ.injective (by rw [θ.apply_symm_apply, hθ, θ.apply_symm_apply])

/-- The self-map of the circle covered by an increasing bijection `θ` of the line that commutes
with the translation by `2π`: it sends `Circle.exp t` to `Circle.exp (θ t)`. -/
noncomputable def mapOfOrderIso (θ : ℝ ≃o ℝ)
    (hθ : ∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) : C(Circle, Circle) :=
  Manifold.isQuotientMap_circleExp.lift (Circle.exp.comp ⟨θ, θ.continuous⟩)
    (factorsThrough_exp_comp hθ)

/-- The self-map covered by `θ` sends `Circle.exp t` to `Circle.exp (θ t)`. -/
theorem mapOfOrderIso_exp (θ : ℝ ≃o ℝ) (hθ : ∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi)
    (t : ℝ) : mapOfOrderIso θ hθ (Circle.exp t) = Circle.exp (θ t) :=
  congrArg (fun k : C(ℝ, Circle) => k t)
    (Manifold.isQuotientMap_circleExp.lift_comp (Circle.exp.comp ⟨θ, θ.continuous⟩)
      (factorsThrough_exp_comp hθ))

/-- The homeomorphism of the circle covered by an increasing bijection `θ` of the line that
commutes with the translation by `2π`: the change of parameter `θ`, read on the circle. -/
noncomputable def homeomorphOfOrderIso (θ : ℝ ≃o ℝ)
    (hθ : ∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) : Circle ≃ₜ Circle where
  toFun := mapOfOrderIso θ hθ
  invFun := mapOfOrderIso θ.symm (orderIso_symm_add_two_pi hθ)
  left_inv z := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [mapOfOrderIso_exp, mapOfOrderIso_exp, θ.symm_apply_apply]
  right_inv z := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [mapOfOrderIso_exp, mapOfOrderIso_exp, θ.apply_symm_apply]
  continuous_toFun := (mapOfOrderIso θ hθ).continuous
  continuous_invFun := (mapOfOrderIso θ.symm (orderIso_symm_add_two_pi hθ)).continuous

/-- The homeomorphism covered by `θ` sends `Circle.exp t` to `Circle.exp (θ t)`. -/
theorem homeomorphOfOrderIso_exp (θ : ℝ ≃o ℝ)
    (hθ : ∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) (t : ℝ) :
    homeomorphOfOrderIso θ hθ (Circle.exp t) = Circle.exp (θ t) :=
  mapOfOrderIso_exp θ hθ t

/-- A self-map of the circle of degree one is homotopic to the identity: the quotient
`z ↦ f z / z` has degree zero, hence is the exponential of a real function `φ`, and the maps
`z ↦ exp ((1 - s) φ z) z` join `f` to the identity. -/
theorem homotopic_id_of_degree_eq_one {f : C(Circle, Circle)} (h : degree f = 1) :
    f.Homotopic (ContinuousMap.id Circle) := by
  have hq := degree_zpow_mul_zpow f (ContinuousMap.id Circle) 1 (-1)
  rw [h, degree_id] at hq
  obtain ⟨φ, hφ⟩ := exists_eq_exp_comp_of_degree_eq_zero (hq.trans (by norm_num))
  have hf : ∀ z, f z = Circle.exp (φ z) * z := by
    intro z
    have hz := hφ z
    simp only [ContinuousMap.coe_mk, ContinuousMap.id_apply, zpow_one, zpow_neg] at hz
    rw [← hz, inv_mul_cancel_right]
  refine ⟨⟨⟨fun p => Circle.exp ((1 - (p.1 : ℝ)) * φ p.2) * p.2, by fun_prop⟩, fun z => ?_,
    fun z => ?_⟩⟩
  · simp [hf]
  · simp

/-- The homeomorphism of the circle covered by an increasing bijection of the line that commutes
with the translation by `2π` has degree one. -/
theorem degree_homeomorphOfOrderIso (θ : ℝ ≃o ℝ)
    (hθ : ∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) :
    degree (homeomorphOfOrderIso θ hθ : C(Circle, Circle)) = 1 :=
  degree_eq_of_lift (F := θ) θ.continuous (fun t => (homeomorphOfOrderIso_exp θ hθ t).symm)
    (t := 0) (by rw [hθ]; simp)

/-- The homeomorphism of the circle covered by an increasing bijection of the line that commutes
with the translation by `2π` is homotopic to the identity. -/
theorem homotopic_homeomorphOfOrderIso (θ : ℝ ≃o ℝ)
    (hθ : ∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) :
    (homeomorphOfOrderIso θ hθ : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle) :=
  homotopic_id_of_degree_eq_one (degree_homeomorphOfOrderIso θ hθ)

/-- A homeomorphism of the circle that is homotopic to the identity is covered by an increasing
bijection of the line that commutes with the translation by `2π`: a lift of it to the line is
injective and moves by `2π` over a period, so it is increasing and onto. -/
theorem exists_orderIso_of_homotopic_id (s : Circle ≃ₜ Circle)
    (hs : (s : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle)) :
    ∃ θ : ℝ ≃o ℝ, (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧
      ∀ t, s (Circle.exp t) = Circle.exp (θ t) := by
  obtain ⟨F, hF⟩ := exists_lift (s : C(Circle, Circle))
  have hd : degree (s : C(Circle, Circle)) = 1 := by
    rw [degree_eq_of_homotopic hs, degree_id]
  have hper : ∀ t, F (t + 2 * Real.pi) = F t + 2 * Real.pi := fun t => by
    rw [lift_add_two_pi F.continuous hF, hd]
    simp
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hinj : Function.Injective F := by
    intro a b hab
    have h1 : Circle.exp a = Circle.exp b := by
      apply s.injective
      have ha := hF a
      have hb := hF b
      rw [hab] at ha
      exact ha.symm.trans hb
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h1
    rw [map_add_intCast_mul hper] at hab
    have hm : (m : ℝ) * (2 * Real.pi) = 0 := by linarith
    rw [hm, add_zero]
  have hmono : StrictMono F := by
    rcases F.continuous.strictMono_of_inj hinj with h | h
    · exact h
    · exfalso
      have h2 := h (show (0 : ℝ) < 0 + 2 * Real.pi by linarith)
      rw [hper] at h2
      linarith
  have hsurj : Function.Surjective F := by
    refine F.continuous.surjective ?_ ?_
    · refine hmono.monotone.tendsto_atTop_atTop fun b => ?_
      obtain ⟨k, hk⟩ := exists_int_gt ((b - F 0) / (2 * Real.pi))
      refine ⟨0 + k * (2 * Real.pi), ?_⟩
      rw [map_add_intCast_mul hper]
      have := (div_lt_iff₀ hpos).1 hk
      linarith
    · refine hmono.monotone.tendsto_atBot_atBot fun b => ?_
      obtain ⟨k, hk⟩ := exists_int_lt ((b - F 0) / (2 * Real.pi))
      refine ⟨0 + k * (2 * Real.pi), ?_⟩
      rw [map_add_intCast_mul hper]
      have := (lt_div_iff₀ hpos).1 hk
      linarith
  exact ⟨hmono.orderIsoOfSurjective F hsurj, hper, fun t => (hF t).symm⟩

end Circle
