import Canon.Lemmas.Tangle.BigonCrossings

/-!
# The two outer arcs of a bigon on one closed component

Let the tangle `T'` be the tangle `T` with the strand of one window pushed over the strand of
another (`TangleB.IsBigonChange`).  In a code of `T'`, the arc that leaves the bigon along the
first window ends where the tangle enters the second window, and the arc that leaves the bigon
along the second window ends where the tangle enters the first, exactly when the two windows lie
on one closed component that has no crossing in `T`
(`TangleB.IsBigonChange.edge_cross_iff`).  This is one of the cases in which erasing the two
crossings of the bigon from the code closes a strand up.

The proof places an integer translate of the second window between the first window and its
translate by one period (`TangleB.exists_int_lt_add_and_add_lt`).
-/

open Set

namespace TangleB

/-- Two closed intervals, no point of the first of which differs from a point of the second by an
integer: a translate of the second by an integer lies strictly between the first and the
translate of the first by `1`. -/
theorem exists_int_lt_add_and_add_lt {loA hiA loB hiB : ℝ} (hA : loA ≤ hiA) (hB : loB ≤ hiB)
    (hdisj : ∀ s ∈ Icc loA hiA, ∀ t ∈ Icc loB hiB, ∀ z : ℤ, s - t ≠ z) :
    ∃ n : ℤ, hiA < loB + n ∧ hiB + n < loA + 1 := by
  have h1 := Int.lt_floor_add_one (hiA - loB)
  have h2 := Int.floor_le (hiA - loB)
  refine ⟨⌊hiA - loB⌋ + 1, by push_cast; linarith, ?_⟩
  by_contra hcon
  push_cast at hcon
  rw [not_lt] at hcon
  rcases le_total (loB + (⌊hiA - loB⌋ + 1)) (loA + 1) with h3 | h3
  · exact hdisj loA ⟨le_rfl, hA⟩ (loA + 1 - (⌊hiA - loB⌋ + 1)) ⟨by linarith, by linarith⟩
      ⌊hiA - loB⌋ (by ring)
  · exact hdisj (loB + (⌊hiA - loB⌋ + 1) - 1) ⟨by linarith, by linarith⟩ loB ⟨le_rfl, hB⟩
      ⌊hiA - loB⌋ (by ring)

/-- Two real numbers that differ by an integer and by less than `1` are equal. -/
theorem eq_of_sub_eq_intCast {p q : ℝ} {z : ℤ} (h : p - q = z) (h1 : -1 < p - q)
    (h2 : p - q < 1) : p = q := by
  have hz1 : (-1 : ℝ) < z := by rw [← h]; exact h1
  have hz2 : (z : ℝ) < 1 := by rw [← h]; exact h2
  have hz : z = 0 := by
    have a : (-1 : ℤ) < z := by exact_mod_cast hz1
    have b : z < 1 := by exact_mod_cast hz2
    omega
  rw [hz, Int.cast_zero] at h
  linarith

namespace IsBigonChange

variable {k l a b : ℕ} {T T' : TangleB k l} {x : Fin 2 → Fin k ⊕ Fin l} {lo hi σ τ : Fin 2 → ℝ}
  {D' : RawPD a b} {o' : D'.Orientation} {comp' : D'.Dart → Fin k ⊕ Fin l} {par' : D'.Dart → ℝ}

/-- If the two windows lie on one closed component, a translate of the second window by an
integer lies strictly between the first window and its translate by one period. -/
theorem exists_int_window (h : IsBigonChange T T' x lo hi σ τ) {c : Fin l}
    (hx0 : x 0 = Sum.inr c) (hx1 : x 1 = Sum.inr c) :
    ∃ n : ℤ, hi 0 < lo 1 + n ∧ hi 1 + n < lo 0 + 1 :=
  exists_int_lt_add_and_add_lt (h.base.lt 0).le (h.base.lt 1).le fun s hs t ht z hz =>
    h.base.disjoint 0 1 (by decide) (hx0.trans hx1.symm) s hs t ht (by rw [hx0]; exact ⟨z, hz⟩)

/-- **The outer arcs of a bigon on one closed component.**  In a code of the second tangle, the
arc that leaves the second crossing of the first window ends where the tangle enters the second
window, and the arc that leaves the second window ends where the tangle enters the first window,
exactly when the two windows lie on one closed component, which has no crossing in the first
tangle. -/
theorem edge_cross_iff (h : IsBigonChange T T' x lo hi σ τ) (hm' : D'.IsMarking o' T' comp' par')
    {f g : Fin 2} (hfg : τ f < τ g) {e₀ x₀ e₁ x₁ : D'.Crossing × ZMod 4}
    (he₀ : RawPD.markPoint T' comp' par' (Sum.inl e₀) = T'.curve (x 0) (σ 0))
    (hoe₀ : o'.out (Sum.inl e₀) = false)
    (hx₀ : RawPD.markPoint T' comp' par' (Sum.inl x₀) = T'.curve (x 0) (σ 1))
    (hox₀ : o'.out (Sum.inl x₀) = true)
    (he₁ : RawPD.markPoint T' comp' par' (Sum.inl e₁) = T'.curve (x 1) (τ f))
    (hoe₁ : o'.out (Sum.inl e₁) = false)
    (hx₁ : RawPD.markPoint T' comp' par' (Sum.inl x₁) = T'.curve (x 1) (τ g))
    (hox₁ : o'.out (Sum.inl x₁) = true) :
    (D'.edge (Sum.inl x₀) = Sum.inl e₁ ∧ D'.edge (Sum.inl x₁) = Sum.inl e₀) ↔
      (∃ c, x 0 = Sum.inr c ∧ ∀ t, proj (T.circle c t) ∉ T.crossings) ∧ x 0 = x 1 := by
  have hσ0 := h.mem₀ 0
  have hσ1 := h.mem₀ 1
  have hτf := h.mem₁ f
  have hτg := h.mem₁ g
  have hlt := h.lt
  have hfg' : ∀ i : Fin 2, i = f ∨ i = g := by
    have hne : f ≠ g := fun he => hfg.ne (by rw [he])
    intro i
    omega
  have hσle : ∀ i : Fin 2, σ 0 ≤ σ i ∧ σ i ≤ σ 1 := by
    intro i
    rcases fin_two_cases i with rfl | rfl
    · exact ⟨le_rfl, hlt.le⟩
    · exact ⟨hlt.le, le_rfl⟩
  have hτle : ∀ i : Fin 2, τ f ≤ τ i ∧ τ i ≤ τ g := by
    intro i
    rcases hfg' i with rfl | rfl
    · exact ⟨le_rfl, hfg.le⟩
    · exact ⟨hfg.le, le_rfl⟩
  constructor
  · rintro ⟨hed₀, hed₁⟩
    obtain ⟨δ, hδ, -, hpt, harc, hfree⟩ := hm'.exists_edge hox₀
    obtain ⟨δ', hδ', -, hpt', harc', hfree'⟩ := hm'.exists_edge hox₁
    obtain ⟨hc₀, hs₀⟩ := hm'.comp_eq_of_markPoint_eq (h.sigma_mem 1) hx₀
    obtain ⟨hc₁, hs₁⟩ := hm'.comp_eq_of_markPoint_eq (h.tau_mem g) hx₁
    have hcur₀ : ∀ θ, T'.curve (comp' (Sum.inl x₀)) (par' (Sum.inl x₀) + θ) =
        T'.curve (x 0) (σ 1 + θ) := fun θ => by
      rw [hc₀]
      exact T'.curve_eq_of_sameParam (hs₀.add_right θ)
    have hcur₁ : ∀ θ, T'.curve (comp' (Sum.inl x₁)) (par' (Sum.inl x₁) + θ) =
        T'.curve (x 1) (τ g + θ) := fun θ => by
      rw [hc₁]
      exact T'.curve_eq_of_sameParam (hs₁.add_right θ)
    rw [hed₀, he₁, hcur₀] at hpt
    rw [hed₁, he₀, hcur₁] at hpt'
    have hdom₀ : σ 1 + δ ∈ familyDomain (x 0) := by
      rcases hx0 : x 0 with i | c
      · have hmem : 0 < lo 0 ∧ hi 0 < 1 := by
          have := h.base.mem 0
          rw [hx0] at this
          exact this
        have hpar : par' (Sum.inl x₀) = σ 1 := by
          rw [hx0] at hs₀
          exact hs₀
        have h1 := harc i (hc₀.trans hx0)
        rw [hpar] at h1
        exact ⟨by linarith [hσ1.1], h1⟩
      · exact mem_univ _
    have hdom₁ : τ g + δ' ∈ familyDomain (x 1) := by
      rcases hx1 : x 1 with i | c
      · have hmem : 0 < lo 1 ∧ hi 1 < 1 := by
          have := h.base.mem 1
          rw [hx1] at this
          exact this
        have hpar : par' (Sum.inl x₁) = τ g := by
          rw [hx1] at hs₁
          exact hs₁
        have h1 := harc' i (hc₁.trans hx1)
        rw [hpar] at h1
        exact ⟨by linarith [hτg.1], h1⟩
      · exact mem_univ _
    obtain ⟨hx10, hsp⟩ := T'.curve_eq_imp (h.tau_mem f) hdom₀ hpt
    obtain ⟨-, hsp'⟩ := T'.curve_eq_imp (h.sigma_mem 0) hdom₁ hpt'
    refine ⟨?_, hx10.symm⟩
    rcases hx0 : x 0 with i | c
    · -- on an arc the tangle does not come back
      rw [hx10, hx0] at hsp
      rw [hx0] at hsp'
      have e1 : τ f = σ 1 + δ := hsp
      have e2 : σ 0 = τ g + δ' := hsp'
      linarith
    · have hx1 : x 1 = Sum.inr c := hx10.trans hx0
      refine ⟨c, rfl, fun t hcr => ?_⟩
      obtain ⟨n, hn1, hn2⟩ := h.exists_int_window hx0 hx1
      rw [hx1] at hsp
      rw [hx0] at hsp'
      obtain ⟨m, hm⟩ : ∃ z : ℤ, τ f - (σ 1 + δ) = z := hsp
      obtain ⟨m', hm''⟩ : ∃ z : ℤ, σ 0 - (τ g + δ') = z := hsp'
      -- the two free stretches reach the windows
      have hδge : τ f + n - σ 1 ≤ δ := by
        have h3 : ((n - 1 : ℤ) : ℝ) < ((-m : ℤ) : ℝ) := by
          push_cast
          linarith [hτf.2, hσ1.1]
        have h4 : n - 1 < -m := by exact_mod_cast h3
        have h5 : n ≤ -m := by omega
        have h6 : (n : ℝ) ≤ ((-m : ℤ) : ℝ) := by exact_mod_cast h5
        push_cast at h6
        linarith
      have hδ'ge : σ 0 + 1 - n - τ g ≤ δ' := by
        have h3 : ((-n : ℤ) : ℝ) < ((-m' : ℤ) : ℝ) := by
          push_cast
          linarith [hσ0.2, hτg.1]
        have h4 : -n < -m' := by exact_mod_cast h3
        have h5 : 1 - n ≤ -m' := by omega
        have h6 : ((1 - n : ℤ) : ℝ) ≤ ((-m' : ℤ) : ℝ) := by exact_mod_cast h5
        push_cast at h6
        linarith
      -- a crossing of the first tangle on the component
      obtain ⟨hout, -, hc'⟩ := h.of_mem_crossings (y := Sum.inr c) (mem_univ t) hcr
      have hfl1 := Int.floor_le (t - lo 0)
      have hfl2 := Int.lt_floor_add_one (t - lo 0)
      have hsame : ∀ z : ℤ, SameParam (Sum.inr c : Fin k ⊕ Fin l) (t - ⌊t - lo 0⌋ - z) t :=
        fun z => ⟨-⌊t - lo 0⌋ - z, by push_cast; ring⟩
      rcases le_or_gt (t - ⌊t - lo 0⌋) (hi 0) with h7 | h7
      · have := hsame 0
        rw [Int.cast_zero, sub_zero] at this
        exact hout 0 hx0 _ ⟨by linarith, h7⟩ this
      rcases lt_or_ge (t - ⌊t - lo 0⌋) (lo 1 + n) with h8 | h8
      · refine hfree (t - ⌊t - lo 0⌋ - σ 1) ⟨by linarith [hσ1.2], by linarith [hτf.1]⟩ ?_
        rw [hcur₀, hx0]
        have := hsame 0
        rw [Int.cast_zero, sub_zero] at this
        rw [show σ 1 + (t - ⌊t - lo 0⌋ - σ 1) = t - ⌊t - lo 0⌋ by ring,
          T'.curve_eq_of_sameParam this]
        exact hc'
      rcases le_or_gt (t - ⌊t - lo 0⌋) (hi 1 + n) with h9 | h9
      · exact hout 1 hx1 _ ⟨by linarith, by linarith⟩ (hsame n)
      · refine hfree' (t - ⌊t - lo 0⌋ - n - τ g) ⟨by linarith [hτg.2], by linarith [hσ0.1]⟩ ?_
        rw [hcur₁, hx1]
        rw [show τ g + (t - ⌊t - lo 0⌋ - n - τ g) = t - ⌊t - lo 0⌋ - n by ring,
          T'.curve_eq_of_sameParam (hsame n)]
        exact hc'
  · rintro ⟨⟨c, hx0, hfreeT⟩, hx01⟩
    have hx1 : x 1 = Sum.inr c := hx01.symm.trans hx0
    obtain ⟨n, hn1, hn2⟩ := h.exists_int_window hx0 hx1
    have hnoT : ∀ t, proj (T.curve (Sum.inr c) t) ∉ T.crossings := hfreeT
    constructor
    · refine hm'.edge_eq_of_curve (y := x 0) (t := σ 1) (δ := τ f + n - σ 1) (h.sigma_mem 1) hx₀
        hox₀ hoe₁ (by linarith [hτf.1, hσ1.2]) ?_ ?_ ?_
      · rw [he₁, hx0, hx1]
        exact T'.curve_eq_of_sameParam ⟨-n, by push_cast; ring⟩
      · intro i hi
        rw [hx0] at hi
        exact absurd hi Sum.inr_ne_inl
      · intro θ hθ hcr
        rw [hx0] at hcr
        rcases h.of_mem_crossings' (y := Sum.inr c) (mem_univ _) hcr with
          ⟨hT, -⟩ | ⟨-, i, hs⟩ | ⟨-, i, hs⟩
        · exact hnoT _ hT
        · obtain ⟨z, hz⟩ : ∃ z : ℤ, σ i - (σ 1 + θ) = z := hs
          have := eq_of_sub_eq_intCast hz
            (by linarith [(hσle i).1, hθ.2, hτf.2, hσ0.1])
            (by linarith [(hσle i).2, hθ.1])
          linarith [(hσle i).2, hθ.1]
        · obtain ⟨z, hz⟩ : ∃ z : ℤ, τ i - (σ 1 + θ) = z := hs
          have hz' : τ i + n - (σ 1 + θ) = ((z + n : ℤ) : ℝ) := by push_cast; linarith
          have := eq_of_sub_eq_intCast hz'
            (by linarith [(hτle i).1, hθ.2])
            (by linarith [(hτle i).2, hθ.1, hτg.2, hσ1.1, hσ0.1])
          linarith [(hτle i).1, hθ.2]
    · refine hm'.edge_eq_of_curve (y := x 1) (t := τ g) (δ := σ 0 + 1 - n - τ g) (h.tau_mem g) hx₁
        hox₁ hoe₀ (by linarith [hτg.2, hσ0.1]) ?_ ?_ ?_
      · rw [he₀, hx0, hx1]
        exact T'.curve_eq_of_sameParam ⟨n - 1, by push_cast; ring⟩
      · intro i hi
        rw [hx1] at hi
        exact absurd hi Sum.inr_ne_inl
      · intro θ hθ hcr
        rw [hx1] at hcr
        rcases h.of_mem_crossings' (y := Sum.inr c) (mem_univ _) hcr with
          ⟨hT, -⟩ | ⟨-, i, hs⟩ | ⟨-, i, hs⟩
        · exact hnoT _ hT
        · obtain ⟨z, hz⟩ : ∃ z : ℤ, σ i - (τ g + θ) = z := hs
          have hz' : σ i + 1 - n - (τ g + θ) = ((z + 1 - n : ℤ) : ℝ) := by push_cast; linarith
          have := eq_of_sub_eq_intCast hz'
            (by linarith [(hσle i).1, hθ.2])
            (by linarith [(hσle i).2, hθ.1, hσ1.2, hτg.1, hτf.1])
          linarith [(hσle i).1, hθ.2]
        · obtain ⟨z, hz⟩ : ∃ z : ℤ, τ i - (τ g + θ) = z := hs
          have := eq_of_sub_eq_intCast hz
            (by linarith [(hτle i).1, hθ.2, hτf.1, hσ0.2, hσ0.1])
            (by linarith [(hτle i).2, hθ.1])
          linarith [(hτle i).2, hθ.1]

end IsBigonChange

end TangleB
