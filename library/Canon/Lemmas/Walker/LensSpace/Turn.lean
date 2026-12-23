/-
The number of half turns of a line in a hermitian plane.
-/
import Canon.Lemmas.Walker.Turning.Corner
import Mathlib.Topology.UnitInterval

/-!
# The half turns of a moving line

Let a hermitian plane of signature `(1, 1)` have a unitary frame over a square, in which a fixed
isotropic line is the graph of `1` on two opposite sides.  On the other two sides a second isotropic
line moves.  It is the graph of a number of absolute value one, and the turns that this number makes
on one side more than on the other one are the half turns of the line, for every frame.

## Main result

* `ComparisonTheorems.Walker.Turn.sub_eq_of_angles`
-/

open Complex hiding I
open unitInterval
open scoped ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker.Turn

/-- A unitary basis of the plane with the hermitian form `(|ξ|² - |η|²) / 2`: the first vector is
`(ξ, η)`, the second one is `(ξ', η')`. -/
structure IsFrame (ξ η ξ' η' : ℂ) : Prop where
  /-- The first vector is positive, of length `1`. -/
  fst : ξ * conj ξ - η * conj η = 2
  /-- The second vector is negative, of length `-1`. -/
  snd : ξ' * conj ξ' - η' * conj η' = -2
  /-- The two vectors are orthogonal. -/
  orthogonal : ξ * conj ξ' = η * conj η'

variable {ξ η ξ' η' u : ℂ}

/-- The second vector is negative, so its second coordinate does not vanish. -/
theorem IsFrame.ne_zero (h : IsFrame ξ η ξ' η') : η' ≠ 0 := by
  rintro rfl
  have h1 := h.snd
  rw [mul_conj, zero_mul, sub_zero] at h1
  have h2 : normSq ξ' = -2 := by exact_mod_cast h1
  linarith [normSq_nonneg ξ']

/-- The first coordinate of the second vector is smaller than the second one. -/
theorem IsFrame.norm_lt (h : IsFrame ξ η ξ' η') : ‖ξ' / η'‖ < 1 := by
  have h1 := h.snd
  rw [mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq] at h1
  have h2 : ‖ξ'‖ ^ 2 - ‖η'‖ ^ 2 = -2 := by exact_mod_cast h1
  rw [norm_div, div_lt_one (norm_pos_iff.2 h.ne_zero)]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

/-- The first coordinate of the first vector and the second one of the second have the same absolute
value. -/
theorem IsFrame.norm_eq (h : IsFrame ξ η ξ' η') : ‖ξ / η'‖ = 1 := by
  have h1 := h.fst
  have h2 := h.snd
  have h3 := congrArg (fun z : ℂ => z * conj z) h.orthogonal
  simp only [map_mul, conj_conj] at h3
  have h4 : ξ * conj ξ = η' * conj η' := by
    linear_combination (-1 / 2) * h3 + (η' * conj η') / 2 * h1 + (ξ * conj ξ) / 2 * h2
  rw [mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq] at h4
  have h5 : ‖ξ‖ ^ 2 = ‖η'‖ ^ 2 := by exact_mod_cast h4
  rw [norm_div, (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h5,
    div_self (norm_ne_zero_iff.2 h.ne_zero)]

/-- If the line of the vectors with `η = w ξ` is the graph of `u`. -/
theorem IsFrame.mul_eq (h : IsFrame ξ η ξ' η') {w : Circle}
    (hu : η + u * η' = w * (ξ + u * ξ')) :
    u * (1 - w * (ξ' / η')) = w * (ξ / η') * conj (1 - w * (ξ' / η')) := by
  have h0 := h.ne_zero
  have h0' : conj η' ≠ 0 := (map_ne_zero _).2 h0
  have hw : (w : ℂ) * conj (w : ℂ) = 1 := by simp [mul_conj]
  have h1 := h.orthogonal
  rw [map_sub, map_one, map_mul, map_div₀]
  field_simp
  linear_combination conj η' * hu + h1 + ξ * conj ξ' * hw

/-- A number and its conjugate differ by twice the argument. -/
theorem conj_eq_exp_mul (z : ℂ) : conj z = exp (-(2 * arg z) * Complex.I) * z := by
  have h1 := norm_mul_exp_arg_mul_I z
  have h2 := congrArg conj h1
  rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_I, conj_ofReal] at h2
  rw [← h2]
  nth_rewrite 4 [← h1]
  rw [mul_left_comm, ← exp_add]
  congr 2
  ring

/-- The argument of `1 - f x` is continuous, if `f x` has absolute value less than one. -/
theorem continuous_arg {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f)
    (h : ∀ x, ‖f x‖ < 1) : Continuous fun x => arg (1 - f x) := by
  refine continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := arg) ?_
    (continuous_const.sub hf).continuousAt
  refine continuousAt_arg (.inl ?_)
  rw [sub_re, one_re, sub_pos]
  exact (re_le_norm _).trans_lt (h x)

/-- Multiplication by a number of absolute value one keeps the open disc. -/
theorem norm_circle_mul_lt (w : Circle) {z : ℂ} (h : ‖z‖ < 1) : ‖(w : ℂ) * z‖ < 1 := by
  rwa [norm_mul, Circle.norm_coe, one_mul]

/-- The number `u` whose graph is the line `η = exp (i φ) ξ`. -/
theorem IsFrame.eq_exp (h : IsFrame ξ η ξ' η') {φ δ : ℝ}
    (hu : η + u * η' = Circle.exp φ * (ξ + u * ξ')) (hδ : ξ / η' = Circle.exp δ) :
    u = Circle.exp (φ + δ - 2 * arg (1 - Circle.exp φ * (ξ' / η'))) := by
  have h1 := h.mul_eq hu
  have h0 : 1 - Circle.exp φ * (ξ' / η') ≠ 0 := fun h0 => by
    have h2 := norm_circle_mul_lt (Circle.exp φ) h.norm_lt
    rw [← sub_eq_zero.1 h0, norm_one] at h2
    exact lt_irrefl _ h2
  rw [conj_eq_exp_mul, hδ, ← mul_assoc] at h1
  rw [mul_right_cancel₀ h0 h1, ← Circle.coe_mul, ← Circle.exp_add, Circle.coe_exp, ← exp_add,
    Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- At a corner, where the lines `η = ξ` and `η = -ξ` are the graphs of `1` and `-1`. -/
theorem IsFrame.arg_eq_zero (h : IsFrame ξ η ξ' η') (h₁ : η + η' = ξ + ξ')
    (h₂ : η - η' = -(ξ - ξ')) : arg (1 - ξ' / η') = 0 ∧ arg (1 + ξ' / η') = 0 := by
  have h3 : ξ = η' := by linear_combination (h₂ - h₁) / 2
  have h4 : η = ξ' := by linear_combination (h₂ + h₁) / 2
  have h5 := h.orthogonal
  have h0 := h.ne_zero
  have h0' : conj η' ≠ 0 := (map_ne_zero _).2 h0
  subst h3 h4
  have h6 : conj (η / ξ) = η / ξ := by
    rw [map_div₀]
    field_simp
    linear_combination h5
  obtain ⟨r, hr⟩ := conj_eq_iff_real.1 h6
  have h7 := h.norm_lt
  rw [hr, norm_real, Real.norm_eq_abs, abs_lt] at h7
  rw [hr, ← ofReal_one, ← ofReal_sub, ← ofReal_add]
  exact ⟨arg_ofReal_of_nonneg (by linarith), arg_ofReal_of_nonneg (by linarith)⟩

/-- **The turns of a moving line.** A frame over a square in which the line `η = ξ` is the graph of
`1` on two opposite sides. -/
theorem sub_eq {ξ η ξ' η' : I × I → ℂ} (hξ : Continuous ξ) (hξ' : Continuous ξ')
    (hη' : Continuous η') (h : ∀ p, IsFrame (ξ p) (η p) (ξ' p) (η' p))
    (hl : ∀ t, η (0, t) + η' (0, t) = ξ (0, t) + ξ' (0, t))
    (hr : ∀ t, η (1, t) + η' (1, t) = ξ (1, t) + ξ' (1, t))
    {φ₀ φ₁ θ : I → ℝ} (hφ₀ : Continuous φ₀) (hφ₁ : Continuous φ₁) (hθ : Continuous θ)
    {u₀ u₁ : I → ℂ}
    (h₀ : ∀ s, η (s, 0) + u₀ s * η' (s, 0) = Circle.exp (φ₀ s) * (ξ (s, 0) + u₀ s * ξ' (s, 0)))
    (h₁ : ∀ s, η (s, 1) + u₁ s * η' (s, 1) = Circle.exp (φ₁ s) * (ξ (s, 1) + u₁ s * ξ' (s, 1)))
    (hu : ∀ s, u₀ s = Circle.exp (2 * π * θ s) * u₁ s)
    (hu₀ : ∀ s, s = 0 ∨ s = 1 → (u₀ s = -1 ∧ u₁ s = -1) ∧
      (Circle.exp (φ₀ s) : ℂ) = -1 ∧ (Circle.exp (φ₁ s) : ℂ) = -1) :
    2 * π * (θ 1 - θ 0) = φ₀ 1 - φ₀ 0 - (φ₁ 1 - φ₁ 0) := by
  have hκ : Continuous fun p => ξ' p / η' p := hξ'.div hη' fun p => (h p).ne_zero
  let D : C(I × I, Circle) := ⟨fun p => ⟨ξ p / η' p, mem_sphere_zero_iff_norm.2 (h p).norm_eq⟩,
    (hξ.div hη' fun p => (h p).ne_zero).subtype_mk _⟩
  -- the graph of `1` on the two sides
  have hside : ∀ s, (∀ t, η (s, t) + η' (s, t) = ξ (s, t) + ξ' (s, t)) → ∀ t,
      D (s, t) = Circle.exp (2 * arg (1 - ξ' (s, t) / η' (s, t))) := by
    intro s hs t
    obtain ⟨δ, hδ⟩ := Circle.exp_surjective (D (s, t))
    have h2 := (h (s, t)).eq_exp (u := 1) (φ := 0) (δ := δ) (by simpa using hs t)
      (congrArg Subtype.val hδ).symm
    rw [Circle.exp_zero, Circle.coe_one, one_mul, zero_add, Circle.exp_sub, hδ] at h2
    have h3 : D (s, t) / Circle.exp (2 * arg (1 - ξ' (s, t) / η' (s, t))) = 1 :=
      Subtype.ext h2.symm
    exact div_eq_one.1 h3
  have ha : Continuous fun t : I => 2 * arg (1 - ξ' (0, t) / η' (0, t)) :=
    (continuous_arg (hκ.comp (by fun_prop : Continuous fun t : I => ((0 : I), t)))
      fun t => (h _).norm_lt).const_mul 2
  let δ := Circle.isCoveringMap_exp.liftHomotopy D ⟨_, ha⟩ (hside 0 hl)
  have hδ : ∀ p, Circle.exp (δ p) = D p := fun p =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts D ⟨_, ha⟩ (hside 0 hl)) p
  have hδ₀ : ∀ t, δ (0, t) = 2 * arg (1 - ξ' (0, t) / η' (0, t)) :=
    Circle.isCoveringMap_exp.liftHomotopy_zero D ⟨_, ha⟩ (hside 0 hl)
  -- the corners
  have hc₀ : ∀ s, s = 0 ∨ s = 1 → arg (1 - ξ' (s, 0) / η' (s, 0)) = 0 ∧
      arg (1 + ξ' (s, 0) / η' (s, 0)) = 0 := by
    intro s hs
    obtain ⟨⟨h2, -⟩, h3, -⟩ := hu₀ s hs
    have h4 := h₀ s
    rw [h2, h3] at h4
    refine (h (s, 0)).arg_eq_zero ?_ (by linear_combination h4)
    rcases hs with rfl | rfl
    exacts [hl 0, hr 0]
  have hc₁ : ∀ s, s = 0 ∨ s = 1 → arg (1 - ξ' (s, 1) / η' (s, 1)) = 0 ∧
      arg (1 + ξ' (s, 1) / η' (s, 1)) = 0 := by
    intro s hs
    obtain ⟨⟨-, h2⟩, -, h3⟩ := hu₀ s hs
    have h4 := h₁ s
    rw [h2, h3] at h4
    refine (h (s, 1)).arg_eq_zero ?_ (by linear_combination h4)
    rcases hs with rfl | rfl
    exacts [hl 1, hr 1]
  -- the four sides
  have h2 := sub_eq_sub_of_exp (f := fun t => δ (1, t))
    (g := fun t => 2 * arg (1 - ξ' (1, t) / η' (1, t))) (by fun_prop)
    ((continuous_arg (hκ.comp (by fun_prop : Continuous fun t : I => ((1 : I), t)))
      fun t => (h _).norm_lt).const_mul 2) 1 (fun t => by rw [mul_one, hδ, hside 1 hr]) 0 1
  have hb : ∀ t : I, ∀ φ : I → ℝ, Continuous φ → Continuous fun s : I =>
      arg (1 - Circle.exp (φ s) * (ξ' (s, t) / η' (s, t))) := by
    intro t φ hφ
    refine continuous_arg ?_ fun s => norm_circle_mul_lt _ (h _).norm_lt
    have h3 := hκ.comp (by fun_prop : Continuous fun s : I => (s, t))
    exact (continuous_subtype_val.comp (Circle.exp.continuous.comp hφ)).mul h3
  have h3 := sub_eq_sub_of_exp
    (f := fun s => φ₀ s + δ (s, 0) -
      2 * arg (1 - Circle.exp (φ₀ s) * (ξ' (s, 0) / η' (s, 0))))
    (g := fun s => 2 * π * θ s + (φ₁ s + δ (s, 1) -
      2 * arg (1 - Circle.exp (φ₁ s) * (ξ' (s, 1) / η' (s, 1)))))
    (by have := hb 0 φ₀ hφ₀; fun_prop) (by have := hb 1 φ₁ hφ₁; fun_prop) 1 (fun s => by
      rw [mul_one, Circle.exp_add (2 * π * θ s)]
      refine Subtype.ext ?_
      rw [Circle.coe_mul, ← (h (s, 0)).eq_exp (h₀ s) (congrArg Subtype.val (hδ (s, 0))).symm,
        ← (h (s, 1)).eq_exp (h₁ s) (congrArg Subtype.val (hδ (s, 1))).symm, hu]) 0 1
  simp only [hδ₀, (hc₀ _ (.inl rfl)).1, (hc₁ _ (.inl rfl)).1, (hc₀ _ (.inr rfl)).1,
    (hc₁ _ (.inr rfl)).1, (hu₀ _ (.inl rfl)).2.1, (hu₀ _ (.inl rfl)).2.2,
    (hu₀ _ (.inr rfl)).2.1, (hu₀ _ (.inr rfl)).2.2, neg_one_mul, sub_neg_eq_add,
    (hc₀ _ (.inl rfl)).2, (hc₁ _ (.inl rfl)).2, (hc₀ _ (.inr rfl)).2, (hc₁ _ (.inr rfl)).2] at h2 h3
  linarith

/-- The same for the coordinates `x`, `y` in which the lines are the real ones.  The line of the
second set is `y = 0`, that of the first one makes the angles `φ₀` and `φ₁` with it. -/
theorem sub_eq_of_angles {x y x' y' : I × I → ℂ} (hx : Continuous x) (hy : Continuous y)
    (hx' : Continuous x') (hy' : Continuous y')
    (h₁ : ∀ p, Complex.I * (x p * conj (y p) - y p * conj (x p)) = 1)
    (h₂ : ∀ p, Complex.I * (x' p * conj (y' p) - y' p * conj (x' p)) = -1)
    (h₃ : ∀ p, Complex.I * (x p * conj (y' p) - y p * conj (x' p)) = 0)
    (hl : ∀ t, y (0, t) + y' (0, t) = 0) (hr : ∀ t, y (1, t) + y' (1, t) = 0)
    {φ₀ φ₁ θ : I → ℝ} (hφ₀ : Continuous φ₀) (hφ₁ : Continuous φ₁) (hθ : Continuous θ)
    {u₀ u₁ : I → ℂ}
    (g₀ : ∀ s, Real.sin (φ₀ s) * (x (s, 0) + u₀ s * x' (s, 0)) =
      Real.cos (φ₀ s) * (y (s, 0) + u₀ s * y' (s, 0)))
    (g₁ : ∀ s, Real.sin (φ₁ s) * (x (s, 1) + u₁ s * x' (s, 1)) =
      Real.cos (φ₁ s) * (y (s, 1) + u₁ s * y' (s, 1)))
    (hu : ∀ s, u₀ s = Circle.exp (2 * π * θ s) * u₁ s)
    (hu₀ : ∀ s, s = 0 ∨ s = 1 → (u₀ s ^ 2 = 1 ∧ u₁ s ^ 2 = 1) ∧
      Real.cos (φ₀ s) = 0 ∧ Real.cos (φ₁ s) = 0) :
    π * (θ 1 - θ 0) = φ₀ 1 - φ₀ 0 - (φ₁ 1 - φ₁ 0) := by
  have hI := Complex.I_sq
  have hF : ∀ p, IsFrame (x p - Complex.I * y p) (x p + Complex.I * y p)
      (x' p - Complex.I * y' p) (x' p + Complex.I * y' p) := by
    refine fun p => ⟨?_, ?_, ?_⟩ <;> simp only [map_sub, map_add, map_mul, conj_I]
    · linear_combination 2 * h₁ p
    · linear_combination 2 * h₂ p
    · linear_combination 2 * h₃ p
  have hexp : ∀ φ : ℝ, (Circle.exp (2 * φ) : ℂ) = (Real.cos φ + Real.sin φ * Complex.I) ^ 2 := by
    intro φ
    rw [two_mul, Circle.exp_add, Circle.coe_mul, ← pow_two, Circle.coe_exp, exp_mul_I]
    push_cast
    rfl
  have hline : ∀ (φ : ℝ) (a b : ℂ), Real.sin φ * a = Real.cos φ * b →
      a + Complex.I * b = Circle.exp (2 * φ) * (a - Complex.I * b) := by
    intro φ a b h
    have h1 : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq φ
    rw [hexp]
    linear_combination (-(a + Complex.I * b)) * h1 - ((Complex.I * Real.cos φ - Real.sin φ) +
      (Real.cos φ + Real.sin φ * Complex.I) * Complex.I) * h +
      (Real.cos φ + Real.sin φ * Complex.I) * Real.sin φ * b * hI
  -- the first line is not the second one at a corner
  have hcorner : ∀ (p : I × I) (φ : ℝ) (u : ℂ), y p + y' p = 0 → u ^ 2 = 1 → Real.cos φ = 0 →
      Real.sin φ * (x p + u * x' p) = Real.cos φ * (y p + u * y' p) →
      u = -1 ∧ (Circle.exp (2 * φ) : ℂ) = -1 := by
    intro p φ u hp hu hφ h
    have hs : (Real.sin φ : ℂ) ^ 2 = 1 := by
      have h1 := Real.cos_sq_add_sin_sq φ
      rw [hφ] at h1
      exact_mod_cast (by linarith : Real.sin φ ^ 2 = 1)
    refine ⟨(sq_eq_one_iff.1 hu).resolve_left ?_, ?_⟩
    · rintro rfl
      have h0 : (Real.sin φ : ℂ) ≠ 0 := fun h0 => by simp [h0] at hs
      rw [hφ, ofReal_zero, zero_mul, mul_eq_zero, or_iff_right h0, one_mul] at h
      have h4 := h₁ p
      have h5 := h₂ p
      rw [eq_neg_of_add_eq_zero_right h, eq_neg_of_add_eq_zero_right hp, map_neg, map_neg] at h5
      exact two_ne_zero (α := ℂ) (by linear_combination h5 - h4)
    · rw [hexp, hφ, ofReal_zero, zero_add]
      linear_combination Complex.I ^ 2 * hs + hI
  have h := sub_eq (ξ := fun p => x p - Complex.I * y p) (η := fun p => x p + Complex.I * y p)
    (ξ' := fun p => x' p - Complex.I * y' p) (η' := fun p => x' p + Complex.I * y' p)
    (by fun_prop) (by fun_prop) (by fun_prop) hF
    (fun t => by linear_combination 2 * Complex.I * hl t)
    (fun t => by linear_combination 2 * Complex.I * hr t)
    (φ₀ := fun s => 2 * φ₀ s) (φ₁ := fun s => 2 * φ₁ s) (by fun_prop) (by fun_prop) hθ
    (u₀ := u₀) (u₁ := u₁)
    (fun s => by linear_combination hline (φ₀ s) _ _ (g₀ s))
    (fun s => by linear_combination hline (φ₁ s) _ _ (g₁ s)) hu (fun s hs => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hu₀ s hs
      have h5 : ∀ t, y (s, t) + y' (s, t) = 0 := by
        rcases hs with rfl | rfl
        exacts [hl, hr]
      obtain ⟨h6, h7⟩ := hcorner (s, 0) _ _ (h5 0) h1 h3 (g₀ s)
      obtain ⟨h8, h9⟩ := hcorner (s, 1) _ _ (h5 1) h2 h4 (g₁ s)
      exact ⟨⟨h6, h8⟩, h7, h9⟩)
  linarith

end ComparisonTheorems.Walker.Turn
