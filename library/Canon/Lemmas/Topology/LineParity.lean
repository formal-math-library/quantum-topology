/-
The parity of the zeros of a map of the annulus to the projective line does not change in a
homotopy.
-/
import Canon.Lemmas.Topology.LineSection
import Canon.Lemmas.Topology.RectangleWinding

/-!
# Zeros of maps of an annulus to the projective line

A map to the projective line is given by a real function `a` and a complex function `b` with
`|b|² = a (1 - a)`: the point `w` of the plane has `a = |w|² / (1 + |w|²)` and `b = w / (1 + |w|²)`,
and the point at infinity has `a = 1` and `b = 0`.  The zeros are those of `a`.  In a homotopy of
maps of an annulus through maps without zeros on the boundary circles the number of zeros of the two
ends has the same parity, if the zeros of the ends are nondegenerate.

The map is lifted to two complex functions without common zeros; the zeros are those of the first of
them, and its logarithm grows along the boundary of the annulus, cut open along a segment, by an
amount that is continuous in the homotopy.

## Main results

* `Complex.card_zeros_eq_of_homotopy`: the parity is invariant.
-/

open Set Filter Topology
open scoped ComplexConjugate Real

namespace Complex

/-- The product of a function vanishing at a point, with a derivative there, and a function that is
only continuous has a derivative at the point. -/
theorem hasFDerivAt_mul_of_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : V → ℂ} {A : V →L[ℝ] ℂ} {p : V} (hf : HasFDerivAt f A p) (h0 : f p = 0)
    (hg : ContinuousAt g p) : HasFDerivAt (fun y => f y * g y) (g p • A) p := by
  have h1 : (fun y => f y * (g y - g p)) =o[𝓝 p] fun y => y - p := by
    have h2 : f =O[𝓝 p] fun y => ‖y - p‖ := by simpa [h0] using hf.isBigO_sub.norm_right
    have h3 : (fun y => g y - g p) =o[𝓝 p] fun _ => (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 (by simpa using hg.sub_const (g p))
    simpa using h2.mul_isLittleO h3
  have h4 : HasFDerivAt (fun y => f y * g p) (g p • A) p := by
    simpa [mul_comm] using hf.const_mul (g p)
  have h5 : HasFDerivAt (fun y => f y * (g y - g p)) (0 : V →L[ℝ] ℂ) p := by
    refine .of_isLittleO ?_
    simpa [h0] using h1
  refine ((h4.add h5).congr_fderiv (add_zero _)).congr_of_eventuallyEq (Eventually.of_forall ?_)
  intro y
  simp only [Pi.add_apply]
  ring

variable {a : ℝ × ℝ × ℝ → ℝ} {b : ℝ × ℝ × ℝ → ℂ} {x₀ x₁ t₀ t₁ : ℝ}

/-- **The parity of the zeros in a homotopy of an annulus.**  For `0 ≤ s ≤ 1` the functions `a` and
`b` describe a map of the annulus, cut open along a segment, to the projective line.  It has no zeros
on the boundary circles, and for `s = 0` and `s = 1` it has finitely many nondegenerate zeros, none
of them on the segment.  Then the numbers of zeros for `s = 0` and `s = 1` have the same parity. -/
theorem card_zeros_eq_of_homotopy (hx : x₀ ≤ x₁) (ht : t₀ ≤ t₁)
    (ha : ContinuousOn a (Icc 0 1 ×ˢ Icc x₀ x₁ ×ˢ Icc t₀ t₁))
    (hb : ContinuousOn b (Icc 0 1 ×ˢ Icc x₀ x₁ ×ˢ Icc t₀ t₁))
    (hab : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc x₀ x₁ ×ˢ Icc t₀ t₁, normSq (b q) = a q * (1 - a q))
    (hper : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc t₀ t₁,
      a (s, x₁, t) = a (s, x₀, t) ∧ b (s, x₁, t) = b (s, x₀, t))
    (hend : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₀ x₁, a (s, x, t₀) ≠ 0 ∧ a (s, x, t₁) ≠ 0)
    {S : ℝ → Finset (ℝ × ℝ)}
    (hS : ∀ s ∈ ({0, 1} : Set ℝ), ∀ p, p ∈ S s ↔ p ∈ Icc x₀ x₁ ×ˢ Icc t₀ t₁ ∧ a (s, p) = 0)
    (hside : ∀ s ∈ ({0, 1} : Set ℝ), ∀ t ∈ Icc t₀ t₁, a (s, x₀, t) ≠ 0)
    (hd : ∀ s ∈ ({0, 1} : Set ℝ), ∀ p ∈ S s, ∃ A : ℝ × ℝ →L[ℝ] ℂ,
      HasFDerivAt (fun p => b (s, p)) A p ∧ Function.Injective A) :
    ((S 0).card : ZMod 2) = ((S 1).card : ZMod 2) := by
  have hx₀ : x₀ ∈ Icc x₀ x₁ := left_mem_Icc.2 hx
  have hx₁ : x₁ ∈ Icc x₀ x₁ := right_mem_Icc.2 hx
  have ht₀ : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.2 ht
  have ht₁ : t₁ ∈ Icc t₀ t₁ := right_mem_Icc.2 ht
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h01 : ∀ s ∈ ({0, 1} : Set ℝ), s ∈ Icc (0 : ℝ) 1 := by
    rintro s (rfl | rfl)
    exacts [h0, right_mem_Icc.2 zero_le_one]
  -- the lift
  obtain ⟨u, v, hu, hv, huv⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc x₀ x₁ ×ˢ Icc t₀ t₁)).exists_continuousOn_line
      (c := (0, x₀, t₀)) ⟨h0, hx₀, ht₀⟩
      (((convex_Icc 0 1).prod ((convex_Icc x₀ x₁).prod (convex_Icc t₀ t₁))).starConvex
        ⟨h0, hx₀, ht₀⟩) ha hb hab
  have hb0 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc x₀ x₁ ×ˢ Icc t₀ t₁, a q = 0 → b q = 0 := by
    intro q hq h
    have := hab q hq
    rwa [h, zero_mul, normSq_eq_zero] at this
  have hu0 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc x₀ x₁ ×ˢ Icc t₀ t₁, u q = 0 ↔ a q = 0 := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := huv q hq
    constructor
    · intro h
      rw [h, mul_zero, eq_comm, mul_eq_zero] at h3
      exact ofReal_eq_zero.1 (h3.resolve_right (h1.resolve_left (not_not.2 h)))
    · intro h
      rwa [h, hb0 q hq h, ofReal_zero, sub_zero, one_mul, zero_mul] at h2
  -- the quotient of the lifts at the two ends of the cut
  let N : ℝ × ℝ → ℂ := fun q =>
    u (q.1, x₀, q.2) * conj (u (q.1, x₀, q.2)) + v (q.1, x₀, q.2) * conj (v (q.1, x₀, q.2))
  let α : ℝ × ℝ → ℂ := fun q =>
    (u (q.1, x₁, q.2) * conj (u (q.1, x₀, q.2)) + v (q.1, x₁, q.2) * conj (v (q.1, x₀, q.2))) / N q
  have hvert : ∀ x ∈ Icc x₀ x₁, ∀ w : ℝ × ℝ × ℝ → ℂ,
      ContinuousOn w (Icc 0 1 ×ˢ Icc x₀ x₁ ×ˢ Icc t₀ t₁) →
      ContinuousOn (fun q : ℝ × ℝ => w (q.1, x, q.2)) (Icc 0 1 ×ˢ Icc t₀ t₁) := fun x hx w hw =>
    hw.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1, x, q.2)).continuousOn
      fun q hq => ⟨hq.1, hx, hq.2⟩
  have hN : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc t₀ t₁, N q ≠ 0 := by
    intro q hq h
    have h1 : N q = ((normSq (u (q.1, x₀, q.2)) + normSq (v (q.1, x₀, q.2)) : ℝ) : ℂ) := by
      simp only [N, mul_conj, ofReal_add]
    rw [h1, ofReal_eq_zero] at h
    have h2 := normSq_nonneg (u (q.1, x₀, q.2))
    have h3 := normSq_nonneg (v (q.1, x₀, q.2))
    rcases (huv (q.1, x₀, q.2) ⟨hq.1, hx₀, hq.2⟩).1 with h4 | h4
    · exact h4 (normSq_eq_zero.1 (by linarith))
    · exact h4 (normSq_eq_zero.1 (by linarith))
  have hα : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc t₀ t₁, u (q.1, x₁, q.2) = α q * u (q.1, x₀, q.2) ∧
      v (q.1, x₁, q.2) = α q * v (q.1, x₀, q.2) := by
    intro q hq
    obtain ⟨-, h1, h2⟩ := huv (q.1, x₀, q.2) ⟨hq.1, hx₀, hq.2⟩
    obtain ⟨-, h3, h4⟩ := huv (q.1, x₁, q.2) ⟨hq.1, hx₁, hq.2⟩
    obtain ⟨h5, h6⟩ := hper q.1 hq.1 q.2 hq.2
    rw [h5, h6] at h3 h4
    have h7 : u (q.1, x₁, q.2) * v (q.1, x₀, q.2) = u (q.1, x₀, q.2) * v (q.1, x₁, q.2) := by
      linear_combination v (q.1, x₀, q.2) * h3 - v (q.1, x₁, q.2) * h1 -
        u (q.1, x₁, q.2) * h2 + u (q.1, x₀, q.2) * h4
    have h8 := hN q hq
    constructor
    · simp only [α]
      rw [div_mul_eq_mul_div, eq_div_iff h8]
      simp only [N]
      linear_combination conj (v (q.1, x₀, q.2)) * h7
    · simp only [α]
      rw [div_mul_eq_mul_div, eq_div_iff h8]
      simp only [N]
      linear_combination -conj (u (q.1, x₀, q.2)) * h7
  have hα0 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc t₀ t₁, α q ≠ 0 := by
    intro q hq h
    obtain ⟨h1, h2⟩ := hα q hq
    rw [h, zero_mul] at h1 h2
    exact (huv (q.1, x₁, q.2) ⟨hq.1, hx₁, hq.2⟩).1.elim (fun h => h h1) fun h => h h2
  have hαc : ContinuousOn α (Icc 0 1 ×ˢ Icc t₀ t₁) := by
    have h1 := hvert x₀ hx₀ u hu
    have h2 := hvert x₀ hx₀ v hv
    have h3 := continuous_conj.comp_continuousOn h1
    have h4 := continuous_conj.comp_continuousOn h2
    exact (((hvert x₁ hx₁ u hu).mul h3).add ((hvert x₁ hx₁ v hv).mul h4)).div
      ((h1.mul h3).add (h2.mul h4)) hN
  -- logarithms on the two boundary circles and along the cut
  have hlog : ∀ {c d : ℝ}, c ≤ d → ∀ w : ℝ × ℝ → ℂ, ContinuousOn w (Icc 0 1 ×ˢ Icc c d) →
      (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c d, w q ≠ 0) →
      ∃ L : ℝ × ℝ → ℂ, ContinuousOn L (Icc 0 1 ×ˢ Icc c d) ∧
        ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c d, exp (L q) = w q := fun {c d} hcd w hw hw0 =>
    exists_continuousOn_log_of_starConvex (((convex_Icc 0 1).prod (convex_Icc c d)).starConvex
      (⟨h0, left_mem_Icc.2 hcd⟩ : ((0 : ℝ), c) ∈ Icc (0 : ℝ) 1 ×ˢ Icc c d))
      ⟨h0, left_mem_Icc.2 hcd⟩ hw hw0
  have hhor : ∀ t ∈ Icc t₀ t₁,
      ContinuousOn (fun q : ℝ × ℝ => u (q.1, q.2, t)) (Icc 0 1 ×ˢ Icc x₀ x₁) := fun t ht =>
    hu.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1, q.2, t)).continuousOn
      fun q hq => ⟨hq.1, hq.2, ht⟩
  obtain ⟨L₀, hL₀, he₀⟩ := hlog hx _ (hhor t₀ ht₀) fun q hq h =>
    (hend q.1 hq.1 q.2 hq.2).1 ((hu0 _ ⟨hq.1, hq.2, ht₀⟩).1 h)
  obtain ⟨L₁, hL₁, he₁⟩ := hlog hx _ (hhor t₁ ht₁) fun q hq h =>
    (hend q.1 hq.1 q.2 hq.2).2 ((hu0 _ ⟨hq.1, hq.2, ht₁⟩).1 h)
  obtain ⟨L, hL, he⟩ := hlog ht α hαc hα0
  -- the growth along the boundary of the cut annulus
  let T : ℝ → ℂ := fun s =>
    L₀ (s, x₁) - L₀ (s, x₀) + (L (s, t₁) - L (s, t₀)) - (L₁ (s, x₁) - L₁ (s, x₀))
  have hTc : ContinuousOn T (Icc 0 1) := by
    have h : ∀ {c d y : ℝ} {w : ℝ × ℝ → ℂ}, y ∈ Icc c d → ContinuousOn w (Icc 0 1 ×ˢ Icc c d) →
        ContinuousOn (fun s => w (s, y)) (Icc (0 : ℝ) 1) := fun hy hw =>
      hw.comp (by fun_prop) fun s hs => ⟨hs, hy⟩
    exact (((h hx₁ hL₀).sub (h hx₀ hL₀)).add ((h ht₁ hL).sub (h ht₀ hL))).sub
      ((h hx₁ hL₁).sub (h hx₀ hL₁))
  have hT1 : ∀ s ∈ Icc (0 : ℝ) 1, exp (T s) = exp 0 := by
    intro s hs
    have h1 := (hα (s, t₀) ⟨hs, ht₀⟩).1
    have h2 := (hα (s, t₁) ⟨hs, ht₁⟩).1
    have h3 := fun h => (hend s hs x₀ hx₀).1 ((hu0 (s, x₀, t₀) ⟨hs, hx₀, ht₀⟩).1 h)
    have h4 := fun h => (hend s hs x₀ hx₀).2 ((hu0 (s, x₀, t₁) ⟨hs, hx₀, ht₁⟩).1 h)
    have h5 := hα0 (s, t₀) ⟨hs, ht₀⟩
    have h6 := hα0 (s, t₁) ⟨hs, ht₁⟩
    simp only [T, exp_sub, exp_add, he₀ _ (⟨hs, hx₁⟩ : (s, x₁) ∈ _ ×ˢ _),
      he₀ _ (⟨hs, hx₀⟩ : (s, x₀) ∈ _ ×ˢ _), he₁ _ (⟨hs, hx₁⟩ : (s, x₁) ∈ _ ×ˢ _),
      he₁ _ (⟨hs, hx₀⟩ : (s, x₀) ∈ _ ×ˢ _), he _ (⟨hs, ht₀⟩ : (s, t₀) ∈ _ ×ˢ _),
      he _ (⟨hs, ht₁⟩ : (s, t₁) ∈ _ ×ˢ _), exp_zero]
    simp only at h1 h2
    rw [h1, h2]
    field_simp
  have hT : T 1 = T 0 := by
    have h := log_sub_log_eq_of_isPreconnected (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) hTc
      (continuousOn_const (c := (0 : ℂ))) hT1 h0 (right_mem_Icc.2 zero_le_one)
    rwa [sub_self, sub_eq_zero] at h
  -- the zeros of the two ends
  have hcount : ∀ s ∈ ({0, 1} : Set ℝ), ∃ k : ℤ, T s = k * (2 * π * I) ∧
      (k : ZMod 2) = ((S s).card : ZMod 2) := by
    intro s hs
    have hsI := h01 s hs
    have hus : ContinuousOn (fun p : ℝ × ℝ => u (s, p)) (Icc x₀ x₁ ×ˢ Icc t₀ t₁) :=
      hu.comp (by fun_prop) fun p hp => ⟨hsI, hp⟩
    have hside' : ∀ t ∈ Icc t₀ t₁, u (s, x₀, t) ≠ 0 := fun t ht' h =>
      hside s hs t ht' ((hu0 (s, x₀, t) ⟨hsI, hx₀, ht'⟩).1 h)
    have hbd : ∀ p ∈ rectBoundary x₀ x₁ t₀ t₁, u (s, p) ≠ 0 := by
      rintro ⟨x, t⟩ ⟨hp, hor⟩ h
      have ha0 := (hu0 (s, x, t) ⟨hsI, hp⟩).1 h
      rcases hor with e | e | e | e <;> simp only at e <;> subst e
      · exact hside s hs t hp.2 ha0
      · exact hside s hs t hp.2 ((hper s hsI t hp.2).1.symm.trans ha0)
      · exact (hend s hsI x hp.1).1 ha0
      · exact (hend s hsI x hp.1).2 ha0
    have hder : ∀ p ∈ S s, HasFDerivAt (fun p : ℝ × ℝ => u (s, p))
        (fderiv ℝ (fun p : ℝ × ℝ => u (s, p)) p) p ∧
        Function.Injective (fderiv ℝ (fun p : ℝ × ℝ => u (s, p)) p) := by
      intro p hp
      obtain ⟨hpr, hp0⟩ := (hS s hs p).1 hp
      obtain ⟨A, hA, hAi⟩ := hd s hs p hp
      have hpu := (hu0 (s, p) ⟨hsI, hpr⟩).2 hp0
      -- the rectangle is a neighbourhood of the zero
      have hnhds : Icc x₀ x₁ ×ˢ Icc t₀ t₁ ∈ 𝓝 p := by
        refine prod_mem_nhds (Icc_mem_nhds ?_ ?_) (Icc_mem_nhds ?_ ?_)
        · exact lt_of_le_of_ne hpr.1.1 fun e => hbd p ⟨hpr, Or.inl e.symm⟩ hpu
        · exact lt_of_le_of_ne hpr.1.2 fun e => hbd p ⟨hpr, Or.inr (Or.inl e)⟩ hpu
        · exact lt_of_le_of_ne hpr.2.1 fun e => hbd p ⟨hpr, Or.inr (Or.inr (Or.inl e.symm))⟩ hpu
        · exact lt_of_le_of_ne hpr.2.2 fun e => hbd p ⟨hpr, Or.inr (Or.inr (Or.inr e))⟩ hpu
      have hac : ContinuousAt (fun p : ℝ × ℝ => (a (s, p) : ℂ)) p :=
        continuous_ofReal.continuousAt.comp
          ((ha.comp (by fun_prop) fun p hp => ⟨hsI, hp⟩).continuousAt hnhds)
      have hvc : ContinuousAt (fun p : ℝ × ℝ => v (s, p)) p :=
        (hv.comp (by fun_prop) fun p hp => ⟨hsI, hp⟩).continuousAt hnhds
      have hg : ContinuousAt (fun p : ℝ × ℝ => v (s, p) / (1 - a (s, p))) p :=
        hvc.div (continuousAt_const.sub hac) (by simp [hp0])
      have h1 := hasFDerivAt_mul_of_eq_zero hA (hb0 _ ⟨hsI, hpr⟩ hp0) hg
      have h2 : HasFDerivAt (fun p : ℝ × ℝ => u (s, p)) ((v (s, p) / (1 - a (s, p))) • A) p := by
        refine h1.congr_of_eventuallyEq ?_
        have hne : ∀ᶠ y in 𝓝 p, (1 - a (s, y) : ℂ) ≠ 0 :=
          (continuousAt_const.sub hac).eventually_ne (by simp [hp0])
        filter_upwards [hnhds, hne] with y hy hy'
        rw [mul_div_assoc', eq_div_iff hy', mul_comm]
        exact (huv (s, y) ⟨hsI, hy⟩).2.1
      rw [h2.fderiv]
      refine ⟨h2, fun y y' hyy => hAi ?_⟩
      have hv0 : v (s, p) / (1 - a (s, p)) ≠ 0 := by
        rw [hp0, ofReal_zero, sub_zero, div_one]
        exact (huv (s, p) ⟨hsI, hpr⟩).1.resolve_left (not_not.2 hpu)
      exact mul_left_cancel₀ hv0 hyy
    obtain ⟨k, hk, hkS⟩ := exists_boundaryIncrement_eq_card hx ht hus
      (fun p => ((hS s hs p).trans (and_congr_right fun hp => (hu0 (s, p) ⟨hsI, hp⟩).symm)))
      hbd hder
    refine ⟨k, hk ▸ ?_, hkS⟩
    -- the growth along the boundary
    obtain ⟨ℓ, hℓ, heℓ⟩ := exists_log_Icc ht (continuousOn_vertical hus hx₀) hside'
    have hslice : ∀ {c d : ℝ} {w : ℝ × ℝ → ℂ}, ContinuousOn w (Icc 0 1 ×ˢ Icc c d) →
        ContinuousOn (fun y => w (s, y)) (Icc c d) := fun hw =>
      hw.comp (by fun_prop) fun y hy => ⟨hsI, hy⟩
    rw [boundaryIncrement, logIncrement_eq hx (hslice hL₀) fun x hx => he₀ (s, x) ⟨hsI, hx⟩,
      logIncrement_eq hx (hslice hL₁) fun x hx => he₁ (s, x) ⟨hsI, hx⟩,
      logIncrement_eq ht hℓ heℓ,
      logIncrement_eq (L := fun t => L (s, t) + ℓ t) ht ((hslice hL).add hℓ) fun t ht' => by
        rw [exp_add, he (s, t) ⟨hsI, ht'⟩, heℓ t ht']
        exact (hα (s, t) ⟨hsI, ht'⟩).1.symm]
    simp only [T]
    ring
  obtain ⟨k₀, hk₀, h₀⟩ := hcount 0 (Or.inl rfl)
  obtain ⟨k₁, hk₁, h₁⟩ := hcount 1 (Or.inr rfl)
  rw [hk₀, hk₁] at hT
  have hk : k₁ = k₀ := by exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero hT
  rw [← h₀, ← h₁, hk]

end Complex
