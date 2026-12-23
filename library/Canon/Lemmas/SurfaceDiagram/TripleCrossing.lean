/-
Link diagrams on a surface: three graphs which cross pairwise once in a window of a chart.
-/
import Canon.Lemmas.Analysis.SmoothReparam

/-!
# Three graphs which cross pairwise once

Three functions over a range of the first coordinate whose graphs cross pairwise once and
transversally: `Skein.SurfaceDiagram.IsTripleCrossing`.  The crossing of the first and the third
graph lies between the other two crossings (`IsTripleCrossing.lt_of_lt`,
`IsTripleCrossing.lt_of_gt`); two such systems with the same crossing abscissae have the same
signs of differences (`IsTripleCrossing.sign_sub_eq`), the graphs are transversal where they
meet (`IsTripleCrossing.deriv_ne`), at most one pair meets over one abscissa
(`IsTripleCrossing.pair_eq`), and the property is kept when the graphs are moved along the first
coordinate (`IsTripleCrossing.comp`).
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace SurfaceDiagram

/-- Three functions whose graphs **cross pairwise once** over the range `|x - c| ≤ r₁`: the
graphs of `f 0` and `f 1` cross over `a₀₁`, those of `f 0` and `f 2` over `a₀₂`, those of `f 1`
and `f 2` over `a₁₂`, all three within `|x - c| < r`; the later graph is below the earlier one
before the crossing and above it after, and at the crossing its slope is larger. -/
structure IsTripleCrossing (c r r₁ : ℝ) (f : Fin 3 → ℝ → ℝ) (a₀₁ a₀₂ a₁₂ : ℝ) : Prop where
  /-- The crossing of the first two graphs lies over the middle range. -/
  abs_lt₀₁ : |a₀₁ - c| < r
  /-- The crossing of the first and the third graph lies over the middle range. -/
  abs_lt₀₂ : |a₀₂ - c| < r
  /-- The crossing of the last two graphs lies over the middle range. -/
  abs_lt₁₂ : |a₁₂ - c| < r
  /-- The second graph is below the first before `a₀₁` and above it after. -/
  pos₀₁ : ∀ x, |x - c| ≤ r₁ → x ≠ a₀₁ → 0 < (x - a₀₁) * (f 1 x - f 0 x)
  /-- The third graph is below the first before `a₀₂` and above it after. -/
  pos₀₂ : ∀ x, |x - c| ≤ r₁ → x ≠ a₀₂ → 0 < (x - a₀₂) * (f 2 x - f 0 x)
  /-- The third graph is below the second before `a₁₂` and above it after. -/
  pos₁₂ : ∀ x, |x - c| ≤ r₁ → x ≠ a₁₂ → 0 < (x - a₁₂) * (f 2 x - f 1 x)
  /-- The first two graphs cross transversally. -/
  deriv_lt₀₁ : deriv (f 0) a₀₁ < deriv (f 1) a₀₁
  /-- The first and the third graph cross transversally. -/
  deriv_lt₀₂ : deriv (f 0) a₀₂ < deriv (f 2) a₀₂
  /-- The last two graphs cross transversally. -/
  deriv_lt₁₂ : deriv (f 1) a₁₂ < deriv (f 2) a₁₂

/-- A function which is negative before `a`, zero at `a` and positive after `a` has the sign of
`x - a`. -/
theorem sign_eq_sign_sub_of_pos {u : ℝ → ℝ} {a x : ℝ} (h0 : u a = 0)
    (hpos : x ≠ a → 0 < (x - a) * u x) : SignType.sign (u x) = SignType.sign (x - a) := by
  rcases lt_trichotomy x a with h | h | h
  · have h1 := hpos h.ne
    have h2 : u x < 0 := by
      by_contra hcon
      have := mul_nonpos_of_nonpos_of_nonneg (sub_neg.2 h).le (not_lt.1 hcon)
      linarith
    rw [sign_neg h2, sign_neg (sub_neg.2 h)]
  · rw [h, h0, sub_self]
  · have h1 := hpos h.ne'
    have h2 : 0 < u x := by
      by_contra hcon
      have := mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 h).le (not_lt.1 hcon)
      linarith
    rw [sign_pos h2, sign_pos (sub_pos.2 h)]

/-- A continuous function which is negative before `a` and positive after `a`, on an interval
about `a`, vanishes at `a`. -/
theorem eq_zero_of_forall_mul_pos {u : ℝ → ℝ} (hu : Continuous u) {a lo hi : ℝ} (hlo : lo < a)
    (hhi : a < hi) (hpos : ∀ x, lo ≤ x → x ≤ hi → x ≠ a → 0 < (x - a) * u x) : u a = 0 := by
  rcases lt_trichotomy (u a) 0 with h | h | h
  · have h1 : ∀ᶠ x in 𝓝[>] a, u x < 0 :=
      (hu.continuousAt.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hx1, hx2⟩ := (h1.and (Ioc_mem_nhdsGT hhi)).exists
    have h3 := hpos x (by linarith [hx2.1]) hx2.2 hx2.1.ne'
    have := mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 hx2.1).le hx1.le
    linarith
  · exact h
  · have h1 : ∀ᶠ x in 𝓝[<] a, 0 < u x :=
      (hu.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hx1, hx2⟩ := (h1.and (Ico_mem_nhdsLT hlo)).exists
    have h3 := hpos x hx2.1 (by linarith [hx2.2]) hx2.2.ne
    have := mul_nonpos_of_nonpos_of_nonneg (sub_neg.2 hx2.2).le hx1.le
    linarith

namespace IsTripleCrossing

variable {c r r₁ : ℝ} {f g : Fin 3 → ℝ → ℝ} {a₀₁ a₀₂ a₁₂ : ℝ}

/-- The first two graphs meet over `a₀₁`. -/
theorem eq₀₁ (h : IsTripleCrossing c r r₁ f a₀₁ a₀₂ a₁₂) (hf : ∀ i, Continuous (f i))
    (hr : r ≤ r₁) : f 0 a₀₁ = f 1 a₀₁ := by
  have h1 := abs_lt.1 h.abs_lt₀₁
  have h2 := eq_zero_of_forall_mul_pos (u := fun x => f 1 x - f 0 x) ((hf 1).sub (hf 0))
    (lo := c - r₁) (hi := c + r₁) (by linarith) (by linarith)
    fun x hx hx' => h.pos₀₁ x (abs_le.2 ⟨by linarith, by linarith⟩)
  exact (sub_eq_zero.1 h2).symm

/-- The first and the third graph meet over `a₀₂`. -/
theorem eq₀₂ (h : IsTripleCrossing c r r₁ f a₀₁ a₀₂ a₁₂) (hf : ∀ i, Continuous (f i))
    (hr : r ≤ r₁) : f 0 a₀₂ = f 2 a₀₂ := by
  have h1 := abs_lt.1 h.abs_lt₀₂
  have h2 := eq_zero_of_forall_mul_pos (u := fun x => f 2 x - f 0 x) ((hf 2).sub (hf 0))
    (lo := c - r₁) (hi := c + r₁) (by linarith) (by linarith)
    fun x hx hx' => h.pos₀₂ x (abs_le.2 ⟨by linarith, by linarith⟩)
  exact (sub_eq_zero.1 h2).symm

/-- The last two graphs meet over `a₁₂`. -/
theorem eq₁₂ (h : IsTripleCrossing c r r₁ f a₀₁ a₀₂ a₁₂) (hf : ∀ i, Continuous (f i))
    (hr : r ≤ r₁) : f 1 a₁₂ = f 2 a₁₂ := by
  have h1 := abs_lt.1 h.abs_lt₁₂
  have h2 := eq_zero_of_forall_mul_pos (u := fun x => f 2 x - f 1 x) ((hf 2).sub (hf 1))
    (lo := c - r₁) (hi := c + r₁) (by linarith) (by linarith)
    fun x hx hx' => h.pos₁₂ x (abs_le.2 ⟨by linarith, by linarith⟩)
  exact (sub_eq_zero.1 h2).symm

/-- Over the range, the difference of the first two graphs has the sign of `x - a₀₁`. -/
theorem sign₀₁ (h : IsTripleCrossing c r r₁ f a₀₁ a₀₂ a₁₂) (hf : ∀ i, Continuous (f i))
    (hr : r ≤ r₁) {x : ℝ} (hx : |x - c| ≤ r₁) :
    SignType.sign (f 1 x - f 0 x) = SignType.sign (x - a₀₁) :=
  sign_eq_sign_sub_of_pos (u := fun x => f 1 x - f 0 x) (by simp [h.eq₀₁ hf hr]) (h.pos₀₁ x hx)

/-- Over the range, the difference of the first and the third graph has the sign of
`x - a₀₂`. -/
theorem sign₀₂ (h : IsTripleCrossing c r r₁ f a₀₁ a₀₂ a₁₂) (hf : ∀ i, Continuous (f i))
    (hr : r ≤ r₁) {x : ℝ} (hx : |x - c| ≤ r₁) :
    SignType.sign (f 2 x - f 0 x) = SignType.sign (x - a₀₂) :=
  sign_eq_sign_sub_of_pos (u := fun x => f 2 x - f 0 x) (by simp [h.eq₀₂ hf hr]) (h.pos₀₂ x hx)

/-- Over the range, the difference of the last two graphs has the sign of `x - a₁₂`. -/
theorem sign₁₂ (h : IsTripleCrossing c r r₁ f a₀₁ a₀₂ a₁₂) (hf : ∀ i, Continuous (f i))
    (hr : r ≤ r₁) {x : ℝ} (hx : |x - c| ≤ r₁) :
    SignType.sign (f 2 x - f 1 x) = SignType.sign (x - a₁₂) :=
  sign_eq_sign_sub_of_pos (u := fun x => f 2 x - f 1 x) (by simp [h.eq₁₂ hf hr]) (h.pos₁₂ x hx)

/-- A point of the range over which the first two graphs meet is `a₀₁`. -/
theorem eq_of_eq₀₁ (h : IsTripleCrossing c r r₁ f a₀₁ a₀₂ a₁₂) {x : ℝ} (hx : |x - c| ≤ r₁)
    (hxe : f 0 x = f 1 x) : x = a₀₁ := by
  by_contra hne
  have := h.pos₀₁ x hx hne
  rw [hxe, sub_self, mul_zero] at this
  exact lt_irrefl _ this

/-- A point of the range over which the first and the third graph meet is `a₀₂`. -/
theorem eq_of_eq₀₂ (h : IsTripleCrossing c r r₁ f a₀₁ a₀₂ a₁₂) {x : ℝ} (hx : |x - c| ≤ r₁)
    (hxe : f 0 x = f 2 x) : x = a₀₂ := by
  by_contra hne
  have := h.pos₀₂ x hx hne
  rw [hxe, sub_self, mul_zero] at this
  exact lt_irrefl _ this

/-- A point of the range over which the last two graphs meet is `a₁₂`. -/
theorem eq_of_eq₁₂ (h : IsTripleCrossing c r r₁ f a₀₁ a₀₂ a₁₂) {x : ℝ} (hx : |x - c| ≤ r₁)
    (hxe : f 1 x = f 2 x) : x = a₁₂ := by
  by_contra hne
  have := h.pos₁₂ x hx hne
  rw [hxe, sub_self, mul_zero] at this
  exact lt_irrefl _ this

/-- If the first graph meets the second before the third, the last two graphs cross last. -/
theorem lt_of_lt (h : IsTripleCrossing c r r₁ f a₀₁ a₀₂ a₁₂) (hf : ∀ i, Continuous (f i))
    (hr : r ≤ r₁) (ha : a₀₁ < a₀₂) :
    a₀₂ < a₁₂ := by
  have hx : |a₀₂ - c| ≤ r₁ := h.abs_lt₀₂.le.trans hr
  have h1 := h.pos₀₁ a₀₂ hx ha.ne'
  have h2 : 0 < f 1 a₀₂ - f 0 a₀₂ := by
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 ha).le (not_lt.1 hcon)
    linarith
  by_contra hcon
  rcases (not_lt.1 hcon).eq_or_lt with h3 | h3
  · have h4 := h.eq₁₂ hf hr
    rw [h3] at h4
    have h5 := h.eq₀₂ hf hr
    linarith
  · have h4 := h.pos₁₂ a₀₂ hx h3.ne'
    have h5 := h.eq₀₂ hf hr
    have h6 : 0 < f 2 a₀₂ - f 1 a₀₂ := by
      by_contra hcon'
      have := mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 h3).le (not_lt.1 hcon')
      linarith
    linarith

/-- If the first graph meets the third before the second, the last two graphs cross first. -/
theorem lt_of_gt (h : IsTripleCrossing c r r₁ f a₀₁ a₀₂ a₁₂) (hf : ∀ i, Continuous (f i))
    (hr : r ≤ r₁) (ha : a₀₂ < a₀₁) :
    a₁₂ < a₀₂ := by
  have hx : |a₀₂ - c| ≤ r₁ := h.abs_lt₀₂.le.trans hr
  have h1 := h.pos₀₁ a₀₂ hx ha.ne
  have h2 : f 1 a₀₂ - f 0 a₀₂ < 0 := by
    by_contra hcon
    have := mul_nonpos_of_nonpos_of_nonneg (sub_neg.2 ha).le (not_lt.1 hcon)
    linarith
  by_contra hcon
  rcases (not_lt.1 hcon).eq_or_lt with h3 | h3
  · have h4 := h.eq₁₂ hf hr
    rw [← h3] at h4
    have h5 := h.eq₀₂ hf hr
    linarith
  · have h4 := h.pos₁₂ a₀₂ hx h3.ne
    have h5 := h.eq₀₂ hf hr
    have h6 : f 2 a₀₂ - f 1 a₀₂ < 0 := by
      by_contra hcon'
      have := mul_nonpos_of_nonpos_of_nonneg (sub_neg.2 h3).le (not_lt.1 hcon')
      linarith
    linarith

/-- Two systems of three graphs crossing pairwise once over the same abscissae have the same
signs of differences. -/
theorem sign_sub_eq (h : IsTripleCrossing c r r₁ f a₀₁ a₀₂ a₁₂)
    (h' : IsTripleCrossing c r r₁ g a₀₁ a₀₂ a₁₂) (hf : ∀ i, Continuous (f i))
    (hg : ∀ i, Continuous (g i)) (hr : r ≤ r₁) (i j : Fin 3) {x : ℝ} (hx : |x - c| ≤ r₁) :
    SignType.sign (f i x - f j x) = SignType.sign (g i x - g j x) := by
  have key : ∀ u v : ℝ, SignType.sign u = SignType.sign v →
      SignType.sign (-u) = SignType.sign (-v) := fun u v huv => by
    rw [Left.sign_neg, Left.sign_neg, huv]
  have s01 := (h.sign₀₁ hf hr hx).trans (h'.sign₀₁ hg hr hx).symm
  have s02 := (h.sign₀₂ hf hr hx).trans (h'.sign₀₂ hg hr hx).symm
  have s12 := (h.sign₁₂ hf hr hx).trans (h'.sign₁₂ hg hr hx).symm
  have t01 := key _ _ s01
  have t02 := key _ _ s02
  have t12 := key _ _ s12
  rw [neg_sub, neg_sub] at t01 t02 t12
  fin_cases i <;> fin_cases j <;>
    first | exact s01 | exact s02 | exact s12 | exact t01 | exact t02 | exact t12 | simp

/-- Two of three graphs crossing pairwise once have different slopes where they meet. -/
theorem deriv_ne (h : IsTripleCrossing c r r₁ f a₀₁ a₀₂ a₁₂) {i j : Fin 3} (hij : i ≠ j) {x : ℝ}
    (hx : |x - c| ≤ r₁) (hxe : f i x = f j x) : deriv (f i) x ≠ deriv (f j) x := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
  · rw [h.eq_of_eq₀₁ hx hxe]
    exact h.deriv_lt₀₁.ne
  · rw [h.eq_of_eq₀₂ hx hxe]
    exact h.deriv_lt₀₂.ne
  · rw [h.eq_of_eq₀₁ hx hxe.symm]
    exact h.deriv_lt₀₁.ne'
  · rw [h.eq_of_eq₁₂ hx hxe]
    exact h.deriv_lt₁₂.ne
  · rw [h.eq_of_eq₀₂ hx hxe.symm]
    exact h.deriv_lt₀₂.ne'
  · rw [h.eq_of_eq₁₂ hx hxe.symm]
    exact h.deriv_lt₁₂.ne'

/-- Over one abscissa at most one pair of three graphs crossing pairwise once over three
different abscissae meets. -/
theorem pair_eq (h : IsTripleCrossing c r r₁ f a₀₁ a₀₂ a₁₂) (h₁ : a₀₁ ≠ a₀₂) (h₂ : a₀₂ ≠ a₁₂)
    (h₃ : a₀₁ ≠ a₁₂) {i j i' j' : Fin 3} (hij : i ≠ j) (hij' : i' ≠ j') {x : ℝ}
    (hx : |x - c| ≤ r₁) (hxe : f i x = f j x) (hxe' : f i' x = f j' x) :
    (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) := by
  have e01 : f 0 x = f 1 x → x = a₀₁ := h.eq_of_eq₀₁ hx
  have e02 : f 0 x = f 2 x → x = a₀₂ := h.eq_of_eq₀₂ hx
  have e12 : f 1 x = f 2 x → x = a₁₂ := h.eq_of_eq₁₂ hx
  have e10 : f 1 x = f 0 x → x = a₀₁ := fun h' => e01 h'.symm
  have e20 : f 2 x = f 0 x → x = a₀₂ := fun h' => e02 h'.symm
  have e21 : f 2 x = f 1 x → x = a₁₂ := fun h' => e12 h'.symm
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
  all_goals fin_cases i' <;> fin_cases j' <;> first | exact absurd rfl hij' | skip
  all_goals first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨rfl, rfl⟩
    | (exfalso
       first
        | exact h₁ ((e01 hxe).symm.trans (e02 hxe'))
        | exact h₁ ((e01 hxe).symm.trans (e20 hxe'))
        | exact h₁ ((e10 hxe).symm.trans (e02 hxe'))
        | exact h₁ ((e10 hxe).symm.trans (e20 hxe'))
        | exact h₁ ((e01 hxe').symm.trans (e02 hxe))
        | exact h₁ ((e01 hxe').symm.trans (e20 hxe))
        | exact h₁ ((e10 hxe').symm.trans (e02 hxe))
        | exact h₁ ((e10 hxe').symm.trans (e20 hxe))
        | exact h₂ ((e02 hxe).symm.trans (e12 hxe'))
        | exact h₂ ((e02 hxe).symm.trans (e21 hxe'))
        | exact h₂ ((e20 hxe).symm.trans (e12 hxe'))
        | exact h₂ ((e20 hxe).symm.trans (e21 hxe'))
        | exact h₂ ((e02 hxe').symm.trans (e12 hxe))
        | exact h₂ ((e02 hxe').symm.trans (e21 hxe))
        | exact h₂ ((e20 hxe').symm.trans (e12 hxe))
        | exact h₂ ((e20 hxe').symm.trans (e21 hxe))
        | exact h₃ ((e01 hxe).symm.trans (e12 hxe'))
        | exact h₃ ((e01 hxe).symm.trans (e21 hxe'))
        | exact h₃ ((e10 hxe).symm.trans (e12 hxe'))
        | exact h₃ ((e10 hxe).symm.trans (e21 hxe'))
        | exact h₃ ((e01 hxe').symm.trans (e12 hxe))
        | exact h₃ ((e01 hxe').symm.trans (e21 hxe))
        | exact h₃ ((e10 hxe').symm.trans (e12 hxe))
        | exact h₃ ((e10 hxe').symm.trans (e21 hxe)))

/-- **Three graphs crossing pairwise once, moved along the first coordinate.**  If `θ` is an
increasing bijection of the line with differentiable inverse `ψ` of positive derivative which
preserves the range, the graphs of the functions `f i ∘ ψ` cross pairwise once, over the images
under `θ` of the crossing abscissae of the `f i`. -/
theorem comp (h : IsTripleCrossing c r r₁ f a₀₁ a₀₂ a₁₂) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    {θ ψ : ℝ → ℝ} (hθ : StrictMono θ) (hθψ : ∀ x, θ (ψ x) = x) (hψθ : ∀ x, ψ (θ x) = x)
    (hψ : Differentiable ℝ ψ) (hψd : ∀ x, 0 < deriv ψ x)
    (hψW : ∀ x, |x - c| ≤ r₁ → |ψ x - c| ≤ r₁)
    (h₀₁ : |θ a₀₁ - c| < r) (h₀₂ : |θ a₀₂ - c| < r) (h₁₂ : |θ a₁₂ - c| < r) :
    IsTripleCrossing c r r₁ (fun i x => f i (ψ x)) (θ a₀₁) (θ a₀₂) (θ a₁₂) := by
  have hpos : ∀ (u : ℝ → ℝ) (a : ℝ), (∀ y, |y - c| ≤ r₁ → y ≠ a → 0 < (y - a) * u y) →
      ∀ x, |x - c| ≤ r₁ → x ≠ θ a → 0 < (x - θ a) * u (ψ x) := by
    intro u a hu x hx hne
    have hy : ψ x ≠ a := fun h' => hne (by rw [← hθψ x, h'])
    have h1 := hu (ψ x) (hψW x hx) hy
    rcases lt_or_gt_of_ne hy with h2 | h2
    · have h3 : x < θ a := by
        rw [← hθψ x]
        exact hθ h2
      have h4 : u (ψ x) < 0 := by
        by_contra hcon
        have := mul_nonpos_of_nonpos_of_nonneg (sub_neg.2 h2).le (not_lt.1 hcon)
        linarith
      exact mul_pos_of_neg_of_neg (sub_neg.2 h3) h4
    · have h3 : θ a < x := by
        rw [← hθψ x]
        exact hθ h2
      have h4 : 0 < u (ψ x) := by
        by_contra hcon
        have := mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 h2).le (not_lt.1 hcon)
        linarith
      exact mul_pos (sub_pos.2 h3) h4
  have hd : ∀ (i : Fin 3) (a : ℝ),
      deriv (fun x => f i (ψ x)) (θ a) = deriv (f i) a * deriv ψ (θ a) := by
    intro i a
    have h1 : HasDerivAt (f i) (deriv (f i) (ψ (θ a))) (ψ (θ a)) :=
      ((hf i).differentiable (by simp) _).hasDerivAt
    have h2 := (h1.comp (θ a) (hψ (θ a)).hasDerivAt).deriv
    rw [hψθ] at h2
    exact h2
  refine ⟨h₀₁, h₀₂, h₁₂, hpos (fun y => f 1 y - f 0 y) a₀₁ h.pos₀₁,
    hpos (fun y => f 2 y - f 0 y) a₀₂ h.pos₀₂, hpos (fun y => f 2 y - f 1 y) a₁₂ h.pos₁₂,
    ?_, ?_, ?_⟩
  · rw [hd, hd]
    exact mul_lt_mul_of_pos_right h.deriv_lt₀₁ (hψd _)
  · rw [hd, hd]
    exact mul_lt_mul_of_pos_right h.deriv_lt₀₂ (hψd _)
  · rw [hd, hd]
    exact mul_lt_mul_of_pos_right h.deriv_lt₁₂ (hψd _)

end IsTripleCrossing

end SurfaceDiagram

end Skein
