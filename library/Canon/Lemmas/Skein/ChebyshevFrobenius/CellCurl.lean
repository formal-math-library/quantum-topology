/-
A strand of the cube which makes one full turn in a triangular cell.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CellPlanSlide
import Canon.Lemmas.Skein.TwistCount

/-!
# A strand which makes one full turn in a triangular cell

The lift-and-slide lemma joins a strip whose plan has double points to the straight strip
twisted by `e ψ`, where `ψ` is the heading of the plan of its core; what is needed of `ψ` is its
value at the exit, the number of full turns of the core.  For a strand given in the coordinates
of the cube no heading can be written down, but the signs of the two determinants
`U₀ = det [v, ∂_y R]` and `U₁ = det [∂_x R, v]` of its plan velocity `v` can be checked; they are
the signs of the two components of the plan velocity in the cell.  Three sectors pin the total
turn to one full turn to the left: up to `τ₁` the heading is never `-π/2`, at `τ₁` it points
backwards, between `τ₁` and `τ₂` it is never `π/2`, at `τ₂` it points forwards, and from `τ₂`
on it is never `π`.

* `Skein.KCF.IsCurlStrand R G σ δ τ₁ τ₂`: the strand `σ` of the cube is an embedded band of the
  cell of `triangularChart R G` with the ends of the flat strip, whose core turns once to the
  left in the plan of the cell and passes lower the second time where its plan meets itself.
* `Skein.KCF.exists_heading_of_left_turn`: the heading of a plane curve which turns once to the
  left is `0` at the entry and `2 π` at the exit.
* `Skein.KCF.IsCurlStrand.exists_strip`: such a strand is, in the coordinates of the cell, a
  strip which is joined to the straight strip with one full negative turn.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.StripSurgery Skein.StripSlide

/-- **A strand of the cube which makes one full turn to the left in a triangular cell.**  `σ` is
a smooth strip in the coordinates of the cube which
* is the flat strip of the cell `triangularChart R G` near its two ends;
* lies in the cell, is injective and an immersion on the rectangle `[-3, 3] × [-1, 1]`;
* has the plan of its transverse derivative on the left of its core;
* has a core whose velocity, read in the plan of the cell, turns once to the left: up to `τ₁`
  it never points along the negative second axis, at `τ₁` it points backwards, between `τ₁`
  and `τ₂` it never points along the positive second axis, at `τ₂` it points forwards, and
  from `τ₂` on it never points along the negative first axis;
* passes lower the second time wherever its plan meets itself. -/
structure IsCurlStrand (R : ℝ × ℝ → ℝ × ℝ) (G : EuclideanSpace ℝ (Fin 3) → ℝ)
    (σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (δ τ₁ τ₂ : ℝ) : Prop where
  pos : 0 < δ
  contDiff : ContDiff ℝ ∞ σ
  flat : ∀ t s, 2 ≤ |t| → |t| ≤ 3 → |s| ≤ 1 + δ →
    σ (t, s) = triangularChart R G !₂[t, s / 4, 0]
  mem : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    σ (t, s) ∈ triangularChart R G '' standardBall
  inj : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ t' ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    ∀ s' ∈ Icc (-1 : ℝ) 1, σ (t, s) = σ (t', s') → t = t' ∧ s = s'
  injective_fderiv : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    Function.Injective (fderiv ℝ σ (t, s))
  left : ∀ t ∈ Icc (-2 : ℝ) 2,
    0 < deriv (fun τ => σ (τ, 0) 0) t * fderiv ℝ σ (t, 0) (0, 1) 1 -
      deriv (fun τ => σ (τ, 0) 1) t * fderiv ℝ σ (t, 0) (0, 1) 0
  lt₁ : -2 < τ₁
  lt : τ₁ < τ₂
  lt₂ : τ₂ < 2
  sector₁ : ∀ t ∈ Icc (-2 : ℝ) τ₁, ∀ q : ℝ × ℝ, R q = (σ (t, 0) 0, σ (t, 0) 1) →
    deriv (fun τ => σ (τ, 0) 0) t * (fderiv ℝ R q (0, 1)).2 -
        deriv (fun τ => σ (τ, 0) 1) t * (fderiv ℝ R q (0, 1)).1 ≠ 0 ∨
      0 < (fderiv ℝ R q (1, 0)).1 * deriv (fun τ => σ (τ, 0) 1) t -
        (fderiv ℝ R q (1, 0)).2 * deriv (fun τ => σ (τ, 0) 0) t
  mid₁ : ∀ q : ℝ × ℝ, R q = (σ (τ₁, 0) 0, σ (τ₁, 0) 1) →
    deriv (fun τ => σ (τ, 0) 0) τ₁ * (fderiv ℝ R q (0, 1)).2 -
      deriv (fun τ => σ (τ, 0) 1) τ₁ * (fderiv ℝ R q (0, 1)).1 < 0
  sector₂ : ∀ t ∈ Icc τ₁ τ₂, ∀ q : ℝ × ℝ, R q = (σ (t, 0) 0, σ (t, 0) 1) →
    deriv (fun τ => σ (τ, 0) 0) t * (fderiv ℝ R q (0, 1)).2 -
        deriv (fun τ => σ (τ, 0) 1) t * (fderiv ℝ R q (0, 1)).1 ≠ 0 ∨
      (fderiv ℝ R q (1, 0)).1 * deriv (fun τ => σ (τ, 0) 1) t -
        (fderiv ℝ R q (1, 0)).2 * deriv (fun τ => σ (τ, 0) 0) t < 0
  mid₂ : ∀ q : ℝ × ℝ, R q = (σ (τ₂, 0) 0, σ (τ₂, 0) 1) →
    0 < deriv (fun τ => σ (τ, 0) 0) τ₂ * (fderiv ℝ R q (0, 1)).2 -
      deriv (fun τ => σ (τ, 0) 1) τ₂ * (fderiv ℝ R q (0, 1)).1
  sector₃ : ∀ t ∈ Icc τ₂ (2 : ℝ), ∀ q : ℝ × ℝ, R q = (σ (t, 0) 0, σ (t, 0) 1) →
    0 < deriv (fun τ => σ (τ, 0) 0) t * (fderiv ℝ R q (0, 1)).2 -
        deriv (fun τ => σ (τ, 0) 1) t * (fderiv ℝ R q (0, 1)).1 ∨
      (fderiv ℝ R q (1, 0)).1 * deriv (fun τ => σ (τ, 0) 1) t -
        (fderiv ℝ R q (1, 0)).2 * deriv (fun τ => σ (τ, 0) 0) t ≠ 0
  cross : ∀ t₁ ∈ Icc (-3 : ℝ) 3, ∀ t₂ ∈ Icc (-3 : ℝ) 3, t₁ < t₂ →
    σ (t₁, 0) 0 = σ (t₂, 0) 0 → σ (t₁, 0) 1 = σ (t₂, 0) 1 → σ (t₂, 0) 2 < σ (t₁, 0) 2

/-! ### The heading of a plane curve which turns once to the left -/

/-- A continuous heading which starts strictly between `β` and `β + 2 π` and never points in
the direction `β` on `[a, b]` stays strictly between `β` and `β + 2 π` on `[a, b]`. -/
theorem heading_mem_Ioo {ψ : ℝ → ℝ} (hψ : Continuous ψ) {β a b : ℝ}
    (ha : ψ a ∈ Ioo β (β + 2 * Real.pi)) (hne : ∀ t ∈ Icc a b, Real.cos (ψ t - β) ≠ 1) {t : ℝ}
    (ht : t ∈ Icc a b) : ψ t ∈ Ioo β (β + 2 * Real.pi) := by
  by_contra hcon
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hcon
  have hg : ContinuousOn ψ (Icc a t) := hψ.continuousOn
  rcases hcon with h | h
  · obtain ⟨c, hc, hcv⟩ := intermediate_value_Icc' ht.1 hg ⟨h, ha.1.le⟩
    exact hne c ⟨hc.1, hc.2.trans ht.2⟩ (by rw [hcv, sub_self, Real.cos_zero])
  · obtain ⟨c, hc, hcv⟩ := intermediate_value_Icc ht.1 hg ⟨ha.2.le, h⟩
    exact hne c ⟨hc.1, hc.2.trans ht.2⟩ (by rw [hcv, add_sub_cancel_left, Real.cos_two_pi])

/-- **The heading of a plane curve which turns once to the left.**  Let a plane curve run along
the first axis at unit speed for `2 ≤ |t|`, and let its velocity never point along the negative
second axis up to `τ₁`, point backwards at `τ₁`, never point along the positive second axis
between `τ₁` and `τ₂`, point forwards at `τ₂`, and never point along the negative first axis
from `τ₂` on.  Then the curve has a smooth heading which is `0` for `t ≤ -2` and `2 π` for
`2 ≤ t`. -/
theorem exists_heading_of_left_turn {x y : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    {τ₁ τ₂ : ℝ} (h1 : -2 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ 2)
    (h0 : ∀ t, 2 ≤ |t| → deriv x t = 1 ∧ deriv y t = 0)
    (hs1 : ∀ t ∈ Icc (-2) τ₁, deriv x t ≠ 0 ∨ 0 < deriv y t) (hm1 : deriv x τ₁ < 0)
    (hs2 : ∀ t ∈ Icc τ₁ τ₂, deriv x t ≠ 0 ∨ deriv y t < 0) (hm2 : 0 < deriv x τ₂)
    (hs3 : ∀ t ∈ Icc τ₂ 2, 0 < deriv x t ∨ deriv y t ≠ 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, t ≤ -2 → ψ t = 0) ∧
      (∀ t, 2 ≤ t → ψ t = 2 * Real.pi) ∧
      ∀ t, ∃ v, 0 < v ∧ deriv x t = v * Real.cos (ψ t) ∧ deriv y t = v * Real.sin (ψ t) := by
  have hv : ∀ t, deriv x t ≠ 0 ∨ deriv y t ≠ 0 := by
    intro t
    rcases le_or_gt t (-2) with c0 | c0
    · exact Or.inl (by rw [(h0 t (le_abs'.2 (Or.inl c0))).1]; exact one_ne_zero)
    rcases le_or_gt t τ₁ with c1 | c1
    · exact (hs1 t ⟨c0.le, c1⟩).imp id ne_of_gt
    rcases le_or_gt t τ₂ with c2 | c2
    · exact (hs2 t ⟨c1.le, c2⟩).imp id ne_of_lt
    rcases le_or_gt t 2 with c3 | c3
    · exact (hs3 t ⟨c2.le, c3⟩).imp ne_of_gt id
    · exact Or.inl (by rw [(h0 t (le_abs'.2 (Or.inr c3.le))).1]; exact one_ne_zero)
  obtain ⟨ψ, hψ, hψ0, hpol⟩ :=
    exists_heading hx hy hv fun t ht => h0 t (le_abs'.2 (Or.inl ht))
  have hc := hψ.continuous
  have hpi := Real.pi_pos
  -- the velocity where the heading is one of the three excluded directions
  have hsouth : ∀ t, Real.cos (ψ t - -(Real.pi / 2)) = 1 → deriv x t = 0 ∧ deriv y t < 0 :=
    fun t ht => by
      obtain ⟨v, hv, e1, e2⟩ := hpol t
      rw [sub_neg_eq_add, Real.cos_add_pi_div_two] at ht
      have hsq := Real.sin_sq_add_cos_sq (ψ t)
      have hs : Real.sin (ψ t) = -1 := by linarith
      have hc0 : Real.cos (ψ t) = 0 := by
        rw [hs] at hsq
        nlinarith
      rw [e1, e2, hc0, hs]
      exact ⟨mul_zero v, by linarith⟩
  have hnorth : ∀ t, Real.cos (ψ t - Real.pi / 2) = 1 → deriv x t = 0 ∧ 0 < deriv y t :=
    fun t ht => by
      obtain ⟨v, hv, e1, e2⟩ := hpol t
      rw [Real.cos_sub_pi_div_two] at ht
      have hsq := Real.sin_sq_add_cos_sq (ψ t)
      have hc0 : Real.cos (ψ t) = 0 := by
        rw [ht] at hsq
        nlinarith
      rw [e1, e2, hc0, ht]
      exact ⟨mul_zero v, by linarith⟩
  have hwest : ∀ t, Real.cos (ψ t - Real.pi) = 1 → deriv x t < 0 ∧ deriv y t = 0 :=
    fun t ht => by
      obtain ⟨v, hv, e1, e2⟩ := hpol t
      rw [Real.cos_sub_pi] at ht
      have hsq := Real.sin_sq_add_cos_sq (ψ t)
      have hc1 : Real.cos (ψ t) = -1 := by linarith
      have hs0 : Real.sin (ψ t) = 0 := by
        rw [hc1] at hsq
        nlinarith
      rw [e1, e2, hc1, hs0]
      exact ⟨by linarith, mul_zero v⟩
  have hcos : ∀ t, 0 < deriv x t → 0 < Real.cos (ψ t) := fun t ht => by
    obtain ⟨v, hv, e1, -⟩ := hpol t
    rw [e1] at ht
    exact (mul_pos_iff_of_pos_left hv).1 ht
  have hcos' : ∀ t, deriv x t < 0 → Real.cos (ψ t) < 0 := fun t ht => by
    obtain ⟨v, hv, e1, -⟩ := hpol t
    rw [e1] at ht
    by_contra hcon
    exact absurd ht (not_lt.2 (mul_nonneg hv.le (not_lt.1 hcon)))
  -- up to `τ₁` the heading is between `-π/2` and `3π/2`
  have l1 : ψ τ₁ ∈ Ioo (-(Real.pi / 2)) (-(Real.pi / 2) + 2 * Real.pi) :=
    heading_mem_Ioo hc (a := -2) (by rw [hψ0 (-2) le_rfl]; constructor <;> linarith)
      (fun t ht h => by
        obtain ⟨e1, e2⟩ := hsouth t h
        rcases hs1 t ht with h' | h'
        · exact h' e1
        · exact absurd h' (not_lt.2 e2.le)) ⟨h1, le_rfl⟩
  -- at `τ₁` it is between `π/2` and `3π/2`
  have j1 : ψ τ₁ ∈ Ioo (Real.pi / 2) (Real.pi / 2 + 2 * Real.pi) := by
    refine ⟨?_, by linarith [l1.2]⟩
    by_contra hcon
    exact absurd (hcos' τ₁ hm1) (not_lt.2
      (Real.cos_nonneg_of_neg_pi_div_two_le_of_le l1.1.le (not_lt.1 hcon)))
  -- up to `τ₂` it is between `π/2` and `5π/2`
  have l2 : ψ τ₂ ∈ Ioo (Real.pi / 2) (Real.pi / 2 + 2 * Real.pi) :=
    heading_mem_Ioo hc j1
      (fun t ht h => by
        obtain ⟨e1, e2⟩ := hnorth t h
        rcases hs2 t ht with h' | h'
        · exact h' e1
        · exact absurd h' (not_lt.2 e2.le)) ⟨h12, le_rfl⟩
  -- at `τ₂` it is between `3π/2` and `5π/2`
  have j2 : ψ τ₂ ∈ Ioo Real.pi (Real.pi + 2 * Real.pi) := by
    refine ⟨?_, by linarith [l2.2]⟩
    by_contra hcon
    exact absurd (hcos τ₂ hm2) (not_lt.2
      (Real.cos_nonpos_of_pi_div_two_le_of_le l2.1.le (by linarith [not_lt.1 hcon])))
  have hs3' : ∀ t, τ₂ ≤ t → 0 < deriv x t ∨ deriv y t ≠ 0 := fun t ht => by
    rcases le_or_gt t 2 with c | c
    · exact hs3 t ⟨ht, c⟩
    · exact Or.inl (by rw [(h0 t (le_abs'.2 (Or.inr c.le))).1]; exact one_pos)
  refine ⟨ψ, hψ, hψ0, fun t ht => ?_, hpol⟩
  -- from `τ₂` on it is between `π` and `3π`
  have l3 : ψ t ∈ Ioo Real.pi (Real.pi + 2 * Real.pi) :=
    heading_mem_Ioo hc (b := t) j2
      (fun τ hτ h => by
        obtain ⟨e1, e2⟩ := hwest τ h
        rcases hs3' τ hτ.1 with h' | h'
        · exact absurd h' (not_lt.2 e1.le)
        · exact h' e2) ⟨h2.trans ht, le_rfl⟩
  -- and it is a multiple of a full turn
  obtain ⟨v, hv, e1, e2⟩ := hpol t
  obtain ⟨d1, d2⟩ := h0 t (le_abs'.2 (Or.inr ht))
  rw [d1] at e1
  rw [d2] at e2
  have hs0 : Real.sin (ψ t) = 0 := (mul_eq_zero.1 e2.symm).resolve_left hv.ne'
  have hc1 : Real.cos (ψ t) = 1 := by
    have hsq := Real.sin_sq_add_cos_sq (ψ t)
    rw [hs0] at hsq
    have hpos : 0 < Real.cos (ψ t) := (mul_pos_iff_of_pos_left hv).1 (by rw [← e1]; exact one_pos)
    nlinarith
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hc1
  rw [← hn] at l3
  have hn1 : n = 1 := by
    have h2 : (0 : ℝ) < n := by nlinarith [l3.1]
    have h3 : (n : ℝ) < 2 := by nlinarith [l3.2]
    have h2' : (0 : ℤ) < n := by exact_mod_cast h2
    have h3' : n < 2 := by exact_mod_cast h3
    omega
  rw [← hn, hn1]
  push_cast
  ring

/-! ### The core of a strip of the cell -/

variable {R : ℝ × ℝ → ℝ × ℝ} {G : EuclideanSpace ℝ (Fin 3) → ℝ}
  {σ S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The derivative at `t` of a function which agrees on the left of `t` with a function
differentiable at `t`. -/
theorem deriv_eq_of_eqOn_Iic {f g : ℝ → ℝ} {g' t : ℝ} (hf : DifferentiableAt ℝ f t)
    (hg : HasDerivAt g g' t) (h : EqOn f g (Iic t)) : deriv f t = g' :=
  (uniqueDiffOn_Iic t t self_mem_Iic).eq_deriv _ hf.hasDerivAt.hasDerivWithinAt
    (hg.hasDerivWithinAt.congr h (h self_mem_Iic))

/-- The derivative at `t` of a function which agrees on the right of `t` with a function
differentiable at `t`. -/
theorem deriv_eq_of_eqOn_Ici {f g : ℝ → ℝ} {g' t : ℝ} (hf : DifferentiableAt ℝ f t)
    (hg : HasDerivAt g g' t) (h : EqOn f g (Ici t)) : deriv f t = g' :=
  (uniqueDiffOn_Ici t t self_mem_Ici).eq_deriv _ hf.hasDerivAt.hasDerivWithinAt
    (hg.hasDerivWithinAt.congr h (h self_mem_Ici))

/-- From `|t| = 2` on the core of a smooth strip runs along the first axis at unit speed. -/
theorem deriv_core_of_flat_of_le (hS : ContDiff ℝ ∞ S)
    (hflat : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) {t : ℝ} (ht : 2 ≤ |t|) :
    deriv (fun τ => S (τ, 0) 0) t = 1 ∧ deriv (fun τ => S (τ, 0) 1) t = 0 := by
  have hd : ∀ k, DifferentiableAt ℝ (fun τ => S (τ, 0) k) t := fun k =>
    (contDiff_core_coord hS k).differentiable (by simp) t
  rcases le_abs'.1 ht with h | h
  · have hf : ∀ τ ∈ Iic t, 2 ≤ |τ| := fun τ hτ => le_abs'.2 (Or.inl (le_trans hτ h))
    exact ⟨deriv_eq_of_eqOn_Iic (hd 0) (hasDerivAt_id t) fun τ hτ => by
        simp [hflat τ 0 (hf τ hτ)],
      deriv_eq_of_eqOn_Iic (hd 1) (hasDerivAt_const t (0 : ℝ)) fun τ hτ => by
        simp [hflat τ 0 (hf τ hτ)]⟩
  · have hf : ∀ τ ∈ Ici t, 2 ≤ |τ| := fun τ hτ => le_abs'.2 (Or.inr (le_trans h hτ))
    exact ⟨deriv_eq_of_eqOn_Ici (hd 0) (hasDerivAt_id t) fun τ hτ => by
        simp [hflat τ 0 (hf τ hτ)],
      deriv_eq_of_eqOn_Ici (hd 1) (hasDerivAt_const t (0 : ℝ)) fun τ hτ => by
        simp [hflat τ 0 (hf τ hτ)]⟩

/-- **Cramer's rule on the core.**  The two determinants of the plan velocity of the core of the
strand `σ = Γ ∘ S` with the images of the vectors of the basis under the differential of the
plan of the chart are the Jacobian determinant of the plan times the two components of the plan
velocity of the core of the strip `S`. -/
theorem triangularChart_plan_cramer (hR : ContDiff ℝ ∞ R) (hS : ContDiff ℝ ∞ S) {t : ℝ}
    (hev : ∀ᶠ q in 𝓝 (t, (0 : ℝ)), triangularChart R G (S q) = σ q) :
    deriv (fun τ => σ (τ, 0) 0) t * (fderiv ℝ R (S (t, 0) 0, S (t, 0) 1) (0, 1)).2 -
        deriv (fun τ => σ (τ, 0) 1) t * (fderiv ℝ R (S (t, 0) 0, S (t, 0) 1) (0, 1)).1 =
      ((fderiv ℝ R (S (t, 0) 0, S (t, 0) 1) (1, 0)).1 *
          (fderiv ℝ R (S (t, 0) 0, S (t, 0) 1) (0, 1)).2 -
        (fderiv ℝ R (S (t, 0) 0, S (t, 0) 1) (1, 0)).2 *
          (fderiv ℝ R (S (t, 0) 0, S (t, 0) 1) (0, 1)).1) * deriv (fun τ => S (τ, 0) 0) t ∧
    (fderiv ℝ R (S (t, 0) 0, S (t, 0) 1) (1, 0)).1 * deriv (fun τ => σ (τ, 0) 1) t -
        (fderiv ℝ R (S (t, 0) 0, S (t, 0) 1) (1, 0)).2 * deriv (fun τ => σ (τ, 0) 0) t =
      ((fderiv ℝ R (S (t, 0) 0, S (t, 0) 1) (1, 0)).1 *
          (fderiv ℝ R (S (t, 0) 0, S (t, 0) 1) (0, 1)).2 -
        (fderiv ℝ R (S (t, 0) 0, S (t, 0) 1) (1, 0)).2 *
          (fderiv ℝ R (S (t, 0) 0, S (t, 0) 1) (0, 1)).1) * deriv (fun τ => S (τ, 0) 1) t := by
  have hv := triangularChart_plan_deriv_core hR hS hev
  rw [fderiv_plane_apply] at hv
  have v0 := congrArg Prod.fst hv
  have v1 := congrArg Prod.snd hv
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at v0 v1
  rw [v0, v1]
  constructor <;> ring

/-! ### The strip of a strand which makes one full turn -/

/-- **CELLPLAN for a curl.**  A strand of the cube which makes one full turn to the left in a
triangular cell, passing lower the second time, is, in the coordinates of the cell, a strip
which is joined to the straight strip with one full negative turn. -/
theorem IsCurlStrand.exists_strip (hR : ContDiff ℝ ∞ R) (hG : ContDiff ℝ ∞ G)
    (hRinj : Function.Injective R)
    (hRdet : ∀ q, 0 < (fderiv ℝ R q (1, 0)).1 * (fderiv ℝ R q (0, 1)).2 -
      (fderiv ℝ R q (1, 0)).2 * (fderiv ℝ R q (0, 1)).1)
    (hGz : ∀ p, 0 < fderiv ℝ G p (EuclideanSpace.single 2 1))
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {δ τ₁ τ₂ : ℝ} (hσ : IsCurlStrand R G σ δ τ₁ τ₂)
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    ∃ S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), IsStripOn 1 S ℓ ∧
      (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, triangularChart R G (S (t, s)) = σ (t, s)) ∧
      StripIsotopic S ℓ (angleStrip (turnAngle (-1))) ℓ := by
  obtain ⟨hball, hinj⟩ := isOrientedBall_triangular hR hG hRinj hRdet hGz
  obtain ⟨S, η, hη, hS, hΓη⟩ := exists_isStripOn_of_picture hball hinj hσ.pos hσ.contDiff
    hσ.flat hσ.mem hσ.inj hσ.injective_fderiv ℓ
  have hΓ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      triangularChart R G (S (t, s)) = σ (t, s) := fun t ht s hs =>
    hΓη t s (abs_le.2 ht) ((abs_le.2 hs).trans (by linarith))
  refine ⟨S, hS, hΓ, ?_⟩
  have hev : ∀ t, |t| ≤ 2 → ∀ᶠ q in 𝓝 (t, (0 : ℝ)), triangularChart R G (S q) = σ q :=
    fun t ht => eventually_triangularChart_eq hΓ (ht.trans_lt (by norm_num))
  have hplan : ∀ t, |t| ≤ 2 → R (S (t, 0) 0, S (t, 0) 1) = (σ (t, 0) 0, σ (t, 0) 1) :=
    fun t ht => by
      rw [← (hev t ht).self_of_nhds]
      rfl
  have hD := fun t : ℝ => hRdet (S (t, 0) 0, S (t, 0) 1)
  have hcr := fun (t : ℝ) (ht : |t| ≤ 2) => triangularChart_plan_cramer hR hS.contDiff (hev t ht)
  -- the signs of the two determinants are the signs of the components of the velocity
  have hpos : ∀ {D a : ℝ}, 0 < D → 0 < D * a → 0 < a := fun hD h =>
    (mul_pos_iff_of_pos_left hD).1 h
  have hneg : ∀ {D a : ℝ}, 0 < D → D * a < 0 → a < 0 := fun hD h => by
    by_contra hcon
    exact absurd h (not_lt.2 (mul_nonneg hD.le (not_lt.1 hcon)))
  have hne : ∀ {D a : ℝ}, D * a ≠ 0 → a ≠ 0 := fun h => (mul_ne_zero_iff.1 h).2
  have h1 : |τ₁| ≤ 2 := abs_le.2 ⟨hσ.lt₁.le, (hσ.lt.trans hσ.lt₂).le⟩
  have h2 : |τ₂| ≤ 2 := abs_le.2 ⟨(hσ.lt₁.trans hσ.lt).le, hσ.lt₂.le⟩
  obtain ⟨ψ, hψ, hψ0, hψ1, hpol⟩ := exists_heading_of_left_turn
    (contDiff_core_coord hS.contDiff 0) (contDiff_core_coord hS.contDiff 1) hσ.lt₁.le hσ.lt.le
    hσ.lt₂.le (fun t ht => deriv_core_of_flat_of_le hS.contDiff hS.flat ht)
    (fun t ht => by
      have ht' : |t| ≤ 2 := abs_le.2 ⟨ht.1, ht.2.trans (hσ.lt.trans hσ.lt₂).le⟩
      have h' := hσ.sector₁ t ht _ (hplan t ht')
      rw [(hcr t ht').1, (hcr t ht').2] at h'
      exact h'.imp hne (hpos (hD t)))
    (by
      have h' := hσ.mid₁ _ (hplan τ₁ h1)
      rw [(hcr τ₁ h1).1] at h'
      exact hneg (hD τ₁) h')
    (fun t ht => by
      have ht' : |t| ≤ 2 := abs_le.2 ⟨hσ.lt₁.le.trans ht.1, ht.2.trans hσ.lt₂.le⟩
      have h' := hσ.sector₂ t ht _ (hplan t ht')
      rw [(hcr t ht').1, (hcr t ht').2] at h'
      exact h'.imp hne (hneg (hD t)))
    (by
      have h' := hσ.mid₂ _ (hplan τ₂ h2)
      rw [(hcr τ₂ h2).1] at h'
      exact hpos (hD τ₂) h')
    (fun t ht => by
      have ht' : |t| ≤ 2 := abs_le.2 ⟨(hσ.lt₁.trans hσ.lt).le.trans ht.1, ht.2⟩
      have h' := hσ.sector₃ t ht _ (hplan t ht')
      rw [(hcr t ht').1, (hcr t ht').2] at h'
      exact h'.imp (hpos (hD t)) hne)
  refine stripIsotopic_slide_of_plan hR hG hRdet hGz hσ.contDiff hS hΓ hψ (contDiff_turnAngle (-1))
    (Or.inr rfl) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) hσ.left
    fun t₁ ht₁ t₂ ht₂ h12 e0 e1 => by linarith [hσ.cross t₁ ht₁ t₂ ht₂ h12 e0 e1]
  · rcases le_abs'.1 ht with h | h
    · rw [turnAngle_of_le (-1) h, hψ0 t h, mul_zero]
    · rw [turnAngle_of_nonneg (-1) (by linarith), hψ1 t h]
      push_cast
      ring
  · rcases lt_abs.1 ht with h | h
    · rw [hψ1 t h.le, Real.cos_two_pi]
    · rw [hψ0 t (by linarith), Real.cos_zero]
  · obtain ⟨v, hv, e1, e2⟩ := hpol t
    refine ⟨v, hv, fun q hq => ?_⟩
    have hq' : q = (S (t, 0) 0, S (t, 0) 1) := hRinj (hq.trans (hplan t (abs_le.2 ht)).symm)
    rw [hq', ← e1, ← e2]
    exact triangularChart_plan_deriv_core hR hS.contDiff (hev t (abs_le.2 ht))

end Skein.KCF
