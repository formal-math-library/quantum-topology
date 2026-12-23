/-
The region of the plane swept out by a smoothing of a crossing, and the reparametrisations of
the cores of the two bands.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.PlaneData
import Canon.Lemmas.Skein.ChebyshevFrobenius.Staircase

/-!
# The region of a smoothing in the plane model of a crossing

The plane model `Skein.KCF.planeModel` of a crossing sends the window of the plane into the plane
`Z = 0` of the ball and the two strips off the window onto the two bands.  A smoothing of the
crossing whose picture `T` in the ball is flat is therefore the image of a region of the plane,
`Skein.KCF.planeBand T`: in the window the points which the model sends into `T`, and off the
window the two strips.

The two bands are read in the plane through reparametrisations of their cores which are affine
on the window (`Skein.KCF.IsWindowParam`); this file proves what the plane model needs of them:
they are bijections of the line, they commute with the integer translations up to a sign, and
on the window they are the affine parameter of the ball, modulo the integers.

## Main definitions and results

* `Skein.KCF.planeBand`: the region of the plane over a flat picture.
* `Skein.KCF.IsWindowParam`: a reparametrisation of the line which is affine on the window.
* `Skein.KCF.IsWindowParam.injective`, `Skein.KCF.IsWindowParam.surjective`,
  `Skein.KCF.IsWindowParam.exists_eq_add_of_apply_eq_add`: a reparametrisation is a bijection of
  the line which induces a bijection of the circle.
* `Skein.KCF.IsWindowParam.exists_apply_eq`, `Skein.KCF.IsWindowParam.offHalf_eq_of_apply_eq`: on
  the windows, and only there, a reparametrisation takes the affine parameters of the window.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein.KCF

/-- The region of the plane which the plane model of a crossing carries onto a smoothing with the
flat picture `T`: in the windows `|x'|, |y'| ≤ 5/16` the points whose image
`(8 x', 8 y', 0)` in the ball lies in `T`, and off the windows the strips `|y'| ≤ 1/32` and
`|x'| ≤ 1/32` along the two lines, for the signed distances `x'`, `y'` of the coordinates from
the nearest half-integers. -/
def planeBand (T : Set (EuclideanSpace ℝ (Fin 3))) : Set (ℝ × ℝ) :=
  {q | (|offHalf q.1| ≤ 5 / 16 ∧ |offHalf q.2| ≤ 5 / 16 ∧
      (!₂[8 * offHalf q.1, 8 * offHalf q.2, 0] : EuclideanSpace ℝ (Fin 3)) ∈ T) ∨
    (5 / 16 < |offHalf q.1| ∧ |offHalf q.2| ≤ 1 / 32) ∨
    (5 / 16 < |offHalf q.2| ∧ |offHalf q.1| ≤ 1 / 32)}

/-- The region of a smoothing lies in the closed region of the plane model. -/
theorem planeBand_subset_planeDomain (T : Set (EuclideanSpace ℝ (Fin 3))) :
    planeBand T ⊆ planeDomain := by
  rintro q (⟨h1, h2, -⟩ | ⟨-, h⟩ | ⟨-, h⟩)
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-! ### Reparametrisations which are affine on the window -/

/-- The function `S` reparametrises the core of a band so that the window `|x - 1/2| ≤ 5/16` is
run through affinely: it is smooth with nowhere zero derivative, it shifts by `1` or by `-1` when
the variable grows by `1`, and `S x = t₀ + c₀ * (8 * (x - 1/2))` on the window. -/
structure IsWindowParam (S : ℝ → ℝ) (t₀ c₀ : ℝ) : Prop where
  /-- The reparametrisation is smooth. -/
  contDiff : ContDiff ℝ ∞ S
  /-- The reparametrisation has nowhere zero derivative. -/
  deriv_ne : ∀ x, deriv S x ≠ 0
  /-- The reparametrisation shifts by `1` or `-1` over a period. -/
  shift : ∃ m : ℤ, |m| = 1 ∧ ∀ x, S (x + 1) = S x + m
  /-- The reparametrisation is affine on the window. -/
  window : ∀ x, |x - 1 / 2| ≤ 5 / 16 → S x = t₀ + c₀ * (8 * (x - 1 / 2))

namespace IsWindowParam

variable {S : ℝ → ℝ} {t₀ c₀ : ℝ}

/-- A reparametrisation is injective. -/
theorem injective (h : IsWindowParam S t₀ c₀) : Function.Injective S := by
  have hd : Differentiable ℝ S := h.contDiff.differentiable (by simp)
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero hlt hd.continuous.continuousOn hab
    exact h.deriv_ne c hc
  · obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero hlt hd.continuous.continuousOn hab.symm
    exact h.deriv_ne c hc

/-- A function which shifts by `m` when its variable grows by `1` shifts by `m k` when its
variable grows by the integer `k`. -/
theorem apply_add_intCast {m : ℤ} (hm : ∀ x, S (x + 1) = S x + m) (x : ℝ) (k : ℤ) :
    S (x + k) = S x + m * k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [← add_assoc, hm, ih]
    ring
  | pred k ih =>
    push_cast at ih ⊢
    have h1 := hm (x + (-(k : ℝ) - 1))
    rw [show x + (-(k : ℝ) - 1) + 1 = x + -(k : ℝ) by ring, ih] at h1
    linarith

/-- A reparametrisation is surjective. -/
theorem surjective (h : IsWindowParam S t₀ c₀) : Function.Surjective S := by
  obtain ⟨m, hm1, hm⟩ := h.shift
  have hc : Continuous S := h.contDiff.continuous
  intro y
  obtain ⟨N, hN⟩ := exists_nat_ge |y - S 0|
  have h1 : S (N : ℝ) = S 0 + m * N := by
    have := apply_add_intCast hm 0 (N : ℤ)
    simpa using this
  have h2 : S (-(N : ℝ)) = S 0 - m * N := by
    have := apply_add_intCast hm 0 (-(N : ℤ))
    simp only [zero_add, Int.cast_neg, Int.cast_natCast, mul_neg] at this
    rw [this]
    ring
  have hy : y ∈ uIcc (S (-(N : ℝ))) (S (N : ℝ)) := by
    have habs := abs_le.1 hN
    rw [h1, h2]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1
      (show |(m : ℝ)| = 1 by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hm1) with hm' | hm'
    · rw [hm', mem_uIcc]
      left
      constructor <;> linarith [habs.1, habs.2]
    · rw [hm', mem_uIcc]
      right
      constructor <;> linarith [habs.1, habs.2]
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hc.continuousOn hy
  exact ⟨x, hx⟩

/-- Two parameters whose images under a reparametrisation differ by an integer differ by an
integer. -/
theorem exists_eq_add_of_apply_eq_add (h : IsWindowParam S t₀ c₀) {x x' : ℝ} {k : ℤ}
    (hk : S x' = S x + k) : ∃ l : ℤ, x' = x + l := by
  obtain ⟨m, hm1, hm⟩ := h.shift
  have hmm : (m : ℝ) * m = 1 := by
    have : m * m = 1 := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.1 hm1 with h | h <;> rw [h] <;> norm_num
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) this
  refine ⟨m * k, h.injective ?_⟩
  rw [apply_add_intCast hm, hk]
  push_cast
  rw [← mul_assoc, hmm, one_mul]

/-- On every translate of the window by an integer a reparametrisation is the affine
parametrisation of the window, up to an integer. -/
theorem exists_apply_eq (h : IsWindowParam S t₀ c₀) {x : ℝ} (hx : |offHalf x| ≤ 5 / 16) :
    ∃ k : ℤ, S x = t₀ + c₀ * (8 * offHalf x) + k := by
  obtain ⟨m, -, hm⟩ := h.shift
  refine ⟨m * round (x - 1 / 2), ?_⟩
  have e : x = 1 / 2 + offHalf x + (round (x - 1 / 2) : ℤ) := by
    rw [offHalf]
    ring
  have h1 := apply_add_intCast hm (1 / 2 + offHalf x) (round (x - 1 / 2))
  rw [← e, h.window (1 / 2 + offHalf x) (by rw [add_sub_cancel_left]; exact hx),
    add_sub_cancel_left] at h1
  rw [h1]
  push_cast
  ring

/-- A parameter which a reparametrisation sends, up to an integer, to the affine parameter of a
point `X` of the window `|X| ≤ 5/2` lies at the signed distance `X / 8` from the nearest
half-integer. -/
theorem offHalf_eq_of_apply_eq (h : IsWindowParam S t₀ c₀) {x X : ℝ} {k : ℤ} (hX : |X| ≤ 5 / 2)
    (hk : S x = t₀ + c₀ * X + k) : offHalf x = X / 8 := by
  have hw := h.window (1 / 2 + X / 8) (by
    rw [add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith)
  rw [add_sub_cancel_left, mul_div_cancel₀ _ (by norm_num : (8 : ℝ) ≠ 0)] at hw
  obtain ⟨l, hl⟩ := h.exists_eq_add_of_apply_eq_add (x := 1 / 2 + X / 8) (x' := x) (k := k)
    (by rw [hk, hw])
  refine offHalf_eq l (by rw [hl]; ring) ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  linarith

end IsWindowParam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}
  {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} {S₁ S₂ : ℝ → ℝ}

/-- The first reparametrisation of the data of a plane model. -/
theorem IsPlaneData.isWindowParam₁ (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) :
    IsWindowParam S₁ t₁ c₁ :=
  ⟨h.contDiff₁, h.deriv_ne₁, h.shift₁, h.window₁⟩

/-- The second reparametrisation of the data of a plane model. -/
theorem IsPlaneData.isWindowParam₂ (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) :
    IsWindowParam S₂ t₂ c₂ :=
  ⟨h.contDiff₂, h.deriv_ne₂, h.shift₂, h.window₂⟩

end Skein.KCF
