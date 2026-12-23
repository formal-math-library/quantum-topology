import Canon.Other.Proofs.Lemmas.Manifold.Torsion.WeightedFaces

/-!
# The degree at a core of a twice weighted cycle

A cycle of degree three is weighted by two cocycles given off a subcomplex. At the vertices of a
closed circle of the subcomplex the boundary of the twice weighted cycle adds up to a number,
alternating in the two cocycles. When a combination of the two extends over the circle, that
number is the winding of the combination along the circle times the coefficient of the circle in
the boundary of the once weighted cycle.

## Main definitions

* `Canon.BasedChainComplex.weightedChain`
* `Canon.BasedChainComplex.coreSum`

## Main results

* `Canon.BasedChainComplex.coreSum_weightedChain_swap`
* `Canon.BasedChainComplex.mul_coreSum_weightedChain`
-/

noncomputable section

open Finset

namespace Canon.BasedChainComplex

variable {σ : Type*} [Fintype σ]

/-- The image of a chain under the incidence numbers times a weight. -/
def weightedChain (d : σ → σ → ℤ) (g : σ → σ → ℝ) (S : σ → ℝ) (r : σ) : ℝ :=
  ∑ s, weighted d g r s * S s

/-- The boundary of a chain of edges added up over some vertices. -/
def coreSum (deg : σ → ℕ) (d : σ → σ → ℤ) (V : Finset σ) (T : σ → ℝ) : ℝ :=
  ∑ x ∈ V, ∑ t with deg t = 1, (d x t : ℝ) * T t

variable {deg : σ → ℕ} {d : σ → σ → ℤ}

theorem weightedChain_one (S : σ → ℝ) (r : σ) :
    weightedChain d 1 S r = ∑ s, (d r s : ℝ) * S s := by
  simp [weightedChain, weighted]

theorem weightedChain_linear (a b : ℝ) (g h : σ → σ → ℝ) (S : σ → ℝ) (r : σ) :
    weightedChain d (a • g + b • h) S r =
      a * weightedChain d g S r + b * weightedChain d h S r := by
  simp only [weightedChain, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp only [weighted, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem weightedChain_weightedChain (g h : σ → σ → ℝ) (S : σ → ℝ) (r : σ) :
    weightedChain d g (weightedChain d h S) r =
      ∑ s, (∑ t, weighted d g r t * weighted d h t s) * S s := by
  simp only [weightedChain, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

/-- A weighted boundary raises degrees by one. -/
theorem deg_eq_of_weightedChain_ne (hdeg : ∀ r s, d r s ≠ 0 → deg s = deg r + 1)
    {g : σ → σ → ℝ} {S : σ → ℝ} {k : ℕ} (hS : ∀ s, S s ≠ 0 → deg s = k + 1) {r : σ}
    (hr : weightedChain d g S r ≠ 0) : deg r = k := by
  obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero hr
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hs
  have := hdeg r s fun h => h₁ (by simp [weighted, h])
  have := hS s h₂
  omega

theorem coreSum_add (V : Finset σ) (T T' : σ → ℝ) :
    coreSum deg d V (fun t => T t + T' t) = coreSum deg d V T + coreSum deg d V T' := by
  simp [coreSum, mul_add, sum_add_distrib]

theorem coreSum_smul (V : Finset σ) (a : ℝ) (T : σ → ℝ) :
    coreSum deg d V (fun t => a * T t) = a * coreSum deg d V T := by
  simp only [coreSum, mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun t _ => by ring

/-- The sum does not see the edges with both ends among the vertices. -/
theorem coreSum_congr {V : Finset σ} {T T' : σ → ℝ}
    (h : ∀ t, deg t = 1 → (∑ x ∈ V, d x t = 0) ∨ T t = T' t) :
    coreSum deg d V T = coreSum deg d V T' := by
  rw [coreSum, coreSum, sum_comm, sum_comm (s := V)]
  refine sum_congr rfl fun t ht => ?_
  rw [← sum_mul, ← sum_mul, ← Int.cast_sum]
  rcases h t (mem_filter.1 ht).2 with h | h
  · simp [h]
  · rw [h]

/-- The sum over vertices of a boundary vanishes. -/
theorem IsSquareZero.coreSum_boundary (hd : IsSquareZero deg d)
    (hdeg : ∀ r s, d r s ≠ 0 → deg s = deg r + 1) {V : Finset σ} (hV : ∀ x ∈ V, deg x = 0)
    (w : σ → ℝ) : coreSum deg d V (weightedChain d 1 w) = 0 := by
  refine sum_eq_zero fun x hx => ?_
  simp only [weightedChain_one, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun s _ => ?_
  by_cases hs : deg s = 2
  · have h : ∑ t with deg t = 1, d x t * d t s = 0 := by
      simpa [hV x hx] using hd x s (by rw [hs, hV x hx])
    calc ∑ t with deg t = 1, (d x t : ℝ) * ((d t s : ℝ) * w s)
        = ((∑ t with deg t = 1, d x t * d t s : ℤ) : ℝ) * w s := by
          push_cast
          rw [sum_mul]
          exact sum_congr rfl fun t _ => by ring
      _ = 0 := by rw [h, Int.cast_zero, zero_mul]
  · refine sum_eq_zero fun t ht => ?_
    have h : d t s = 0 := by_contra fun h => hs (by rw [hdeg t s h, (mem_filter.1 ht).2])
    simp [h]

variable {off : σ → Prop} {V : Finset σ}

/-- The sum is alternating in the two cocycles. -/
theorem coreSum_weightedChain_swap (hd : IsSquareZero deg d)
    (hdeg : ∀ r s, d r s ≠ 0 → deg s = deg r + 1) (hV : ∀ x ∈ V, deg x = 0)
    (hA : ∀ t, deg t = 1 → ¬off t → ∑ x ∈ V, d x t = 0) {g h : σ → σ → ℝ}
    (hg : ∀ r t t' s, off r → d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 →
      g r t + g t s = g r t' + g t' s)
    (hh : ∀ r t t' s, off r → d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 →
      h r t + h t s = h r t' + h t' s)
    (μ : σ → ℝ) (hμ : ∀ s, μ s ≠ 0 → deg s = 3) (hcyc : ∀ r, ∑ s, (d r s : ℝ) * μ s = 0) :
    coreSum deg d V (weightedChain d g (weightedChain d h μ)) +
      coreSum deg d V (weightedChain d h (weightedChain d g μ)) = 0 := by
  rw [← coreSum_add]
  have key : ∀ r, deg r = 1 → off r →
      weightedChain d g (weightedChain d h μ) r + weightedChain d h (weightedChain d g μ) r +
        weightedChain d 1 (weightedChain d (g * h) μ) r = 0 := by
    intro r hr hro
    have h0 : weightedChain d (g * h) (weightedChain d 1 μ) r = 0 := by
      simp [weightedChain, weighted, hcyc]
    suffices H : weightedChain d g (weightedChain d h μ) r +
        weightedChain d h (weightedChain d g μ) r +
          weightedChain d 1 (weightedChain d (g * h) μ) r +
            weightedChain d (g * h) (weightedChain d 1 μ) r = 0 by rwa [h0, add_zero] at H
    simp only [weightedChain_weightedChain, ← sum_add_distrib, ← add_mul]
    refine sum_eq_zero fun s _ => ?_
    rcases eq_or_ne (μ s) 0 with e | e
    · simp [e]
    · refine mul_eq_zero_of_left ?_ _
      have hs : deg s = deg r + 2 := by rw [hμ s e, hr]
      refine Eq.trans ?_ (hd.sum_mul_eq_zero hs (fun t => (g r t + g t s) * (h r t + h t s))
        fun t t' a b c e => by rw [hg r t t' s hro a b c e, hh r t t' s hro a b c e])
      rw [Finset.sum_filter]
      refine sum_congr rfl fun t _ => ?_
      split_ifs with ht
      · simp only [weighted, Pi.one_apply, Pi.mul_apply]
        ring
      · have hz : d r t = 0 := by_contra fun hz => ht (hdeg r t hz)
        simp [weighted, hz]
  rw [coreSum_congr (T' := fun r => -1 * weightedChain d 1 (weightedChain d (g * h) μ) r)
    fun r hr => ?_, coreSum_smul, hd.coreSum_boundary hdeg hV, mul_zero]
  by_cases hro : off r
  · exact .inr (by linarith [key r hr hro])
  · exact .inl (hA r hr hro)

/-- When `a g + b h` differs by a potential from a weight `u` extended over the circle, which runs
along the edges with the signs `e`, with winding `W`, and `κ` is the coefficient of the circle in
the boundary of the cycle weighted by `h`, then `a` times the sum of the cycle weighted by `g`,
then by `h`, is `κ W`. -/
theorem mul_coreSum_weightedChain (hd : IsSquareZero deg d)
    (hdeg : ∀ r s, d r s ≠ 0 → deg s = deg r + 1) (hV : ∀ x ∈ V, deg x = 0)
    (hA : ∀ t, deg t = 1 → ¬off t → ∑ x ∈ V, d x t = 0) {g h u : σ → σ → ℝ}
    (hg : ∀ r t t' s, off r → d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 →
      g r t + g t s = g r t' + g t' s)
    (hh : ∀ r t t' s, off r → d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 →
      h r t + h t s = h r t' + h t' s)
    (hu : ∀ x t t' s, x ∈ V → d x t ≠ 0 → d t s ≠ 0 → d x t' ≠ 0 → d t' s ≠ 0 →
      u x t + u t s = u x t' + u t' s)
    (μ : σ → ℝ) (hμ : ∀ s, μ s ≠ 0 → deg s = 3) (hcyc : ∀ r, ∑ s, (d r s : ℝ) * μ s = 0)
    (e : σ → ℝ) (he : ∀ t, off t → e t = 0) (a b κ W : ℝ) (φ : σ → ℝ)
    (hext : ∀ x t s, x ∈ V → d x t ≠ 0 → off t → d t s ≠ 0 →
      a * g t s + b * h t s = u t s + (φ s - φ t))
    (hcore : ∀ t, deg t = 1 → (∃ x ∈ V, d x t ≠ 0) →
      weightedChain d 1 (weightedChain d h μ) t = κ * e t)
    (hW : ∑ x ∈ V, ∑ t with deg t = 1, weighted d u x t * e t = W) :
    a * coreSum deg d V (weightedChain d h (weightedChain d g μ)) = κ * W := by
  set S := weightedChain d h μ with hSdef
  have hS : ∀ s, S s ≠ 0 → deg s = 2 := fun s hs => deg_eq_of_weightedChain_ne hdeg hμ hs
  have hu' : coreSum deg d V (weightedChain d u S) = -(κ * W) := by
    have first : ∀ x ∈ V, ∑ t with deg t = 1, (d x t : ℝ) * weightedChain d u S t =
        -∑ t with deg t = 1, weighted d u x t * weightedChain d 1 S t := fun x hx => by
      rw [eq_neg_iff_add_eq_zero, ← sum_add_distrib]
      simp only [weightedChain_one]
      simp only [weightedChain, mul_sum, ← sum_add_distrib]
      rw [sum_comm]
      refine sum_eq_zero fun s _ => ?_
      rcases eq_or_ne (S s) 0 with e | e
      · simp [e]
      · have hs : deg s = deg x + 2 := by rw [hS s e, hV x hx]
        have key := hd.sum_mul_eq_zero hs (fun t => u x t + u t s) fun t t' => hu x t t' s hx
        rw [hV x hx] at key
        calc ∑ t with deg t = 1, ((d x t : ℝ) * (weighted d u t s * S s) +
                weighted d u x t * ((d t s : ℝ) * S s))
            = (∑ t with deg t = 1, (d x t : ℝ) * (d t s : ℝ) * (u x t + u t s)) * S s := by
              rw [sum_mul]; exact sum_congr rfl fun t _ => by simp only [weighted]; ring
          _ = 0 := by rw [key, zero_mul]
    rw [coreSum, sum_congr rfl first, sum_neg_distrib, ← hW, mul_sum]
    refine congrArg Neg.neg (sum_congr rfl fun x hx => ?_)
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    by_cases h0 : d x t = 0
    · simp [weighted, h0]
    · rw [hcore t (mem_filter.1 ht).2 ⟨x, hx, h0⟩]
      ring
  have hswap := coreSum_weightedChain_swap hd hdeg hV hA hg hh μ hμ hcyc
  have hself := coreSum_weightedChain_swap hd hdeg hV hA hh hh μ hμ hcyc
  have hv : coreSum deg d V (weightedChain d (a • g + b • h) S) = -(κ * W) := by
    rw [← hu', coreSum_congr (T' := fun t => weightedChain d u S t +
      weightedChain d 1 (fun s => φ s * S s) t) fun t ht => ?_, coreSum_add,
      hd.coreSum_boundary hdeg hV, add_zero]
    by_cases h0 : ∀ x ∈ V, d x t = 0
    · exact .inl (sum_eq_zero h0)
    simp only [not_forall] at h0
    obtain ⟨x, hx, h0⟩ := h0
    by_cases hto : off t
    · refine .inr ?_
      have hbd : weightedChain d 1 S t = 0 := by
        rw [hcore t ht ⟨x, hx, h0⟩, he t hto, mul_zero]
      rw [← sub_eq_zero, ← mul_zero (-φ t), ← hbd]
      simp only [weightedChain, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun s _ => ?_
      by_cases hts : d t s = 0
      · simp [weighted, hts]
      · have := hext x t s hx h0 hto hts
        simp only [weighted, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
        rw [this]
        ring
    · exact .inl (hA t ht hto)
  have elin : weightedChain d (a • g + b • h) S = fun r =>
      a * weightedChain d g S r + b * weightedChain d h S r :=
    funext fun r => weightedChain_linear a b g h S r
  rw [elin, coreSum_add, coreSum_smul, coreSum_smul] at hv
  have h0 : coreSum deg d V (weightedChain d h S) = 0 := by rw [hSdef]; linarith
  rw [h0, mul_zero, add_zero] at hv
  have := congrArg (a * ·) hswap
  simp only [mul_add, mul_zero] at this
  linarith

end Canon.BasedChainComplex

end
