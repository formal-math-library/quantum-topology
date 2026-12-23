/-
The signed count of the transversal zeros of a real function on an interval.
-/
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Compactness.Compact
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic

/-!
# Transversal zeros of a real function

A zero of a real function is transversal if the derivative does not vanish there.  A continuous
function on a compact interval whose zeros are transversal has finitely many zeros, and the
number of zeros with positive derivative minus the number of zeros with negative derivative only
depends on the signs of the function at the two ends of the interval.  This is the count of
crossings by which the spectral flow of a path of operators is defined, for one eigenvalue.

## Main results

* `SpectralFlow.finite_zeros_of_deriv_ne_zero`: finitely many zeros.
* `SpectralFlow.pos_sub_pos_eq_sign_deriv`: the change of sign at one transversal zero.
* `SpectralFlow.finsum_sign_deriv_eq`: the signed count of the zeros.
* `SpectralFlow.finsum_sign_deriv_add_eq`: the signed count of the crossings of a level `-ε`
  just below zero.
-/

namespace SpectralFlow

open Filter Topology SignType

variable {f : ℝ → ℝ} {α β : ℝ}

/-- A zero of a real function at which the derivative does not vanish is isolated. -/
theorem eventually_ne_zero_of_deriv_ne_zero {t₀ : ℝ} (h0 : f t₀ = 0) (hd : deriv f t₀ ≠ 0) :
    ∀ᶠ x in 𝓝[≠] t₀, f x ≠ 0 := by
  rcases lt_or_gt_of_ne hd with h | h
  · filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_neg h h0).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hne hfx
    rw [hfx, sign_zero] at hx
    exact hne (sub_eq_zero.mp (sign_eq_zero_iff.mp hx.symm)).symm
  · filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_pos h h0).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hne hfx
    rw [hfx, sign_zero] at hx
    exact hne (sub_eq_zero.mp (sign_eq_zero_iff.mp hx.symm))

/-- A continuous real function on a compact interval whose zeros are all transversal has
finitely many zeros. -/
theorem finite_zeros_of_deriv_ne_zero (hf : ContinuousOn f (Set.Icc α β))
    (hd : ∀ t ∈ Set.Icc α β, f t = 0 → deriv f t ≠ 0) :
    {t ∈ Set.Icc α β | f t = 0}.Finite := by
  by_contra hinf
  obtain ⟨x, hxK, hx⟩ := (Set.not_finite.mp hinf).exists_accPt_of_subset_isCompact
    isCompact_Icc (fun t ht => ht.1)
  have hclosed : IsClosed {t ∈ Set.Icc α β | f t = 0} :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
  have hfx : f x = 0 := (hclosed.closure_subset hx.clusterPt.mem_closure).2
  have hfreq := accPt_iff_frequently_nhdsNE.mp hx
  obtain ⟨y, hy1, hy2⟩ := (hfreq.and_eventually
    (eventually_ne_zero_of_deriv_ne_zero hfx (hd x hxK hfx))).exists
  exact hy2 hy1.2

/-- A continuous real function without zeros on an interval has the same sign at both ends. -/
theorem pos_iff_pos_of_continuousOn_ne_zero {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hne : ∀ t ∈ Set.Icc a b, f t ≠ 0) :
    0 < f a ↔ 0 < f b := by
  constructor
  · intro h
    by_contra hnot
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hab hf
      (show (0 : ℝ) ∈ Set.Icc (f b) (f a) from ⟨not_lt.mp hnot, h.le⟩)
    exact hne x hx hx0
  · intro h
    by_contra hnot
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hab hf
      (show (0 : ℝ) ∈ Set.Icc (f a) (f b) from ⟨not_lt.mp hnot, h.le⟩)
    exact hne x hx hx0

/-- **One transversal zero.** If a continuous real function on `[a, b]` has the single zero
`s`, inside the interval, and its derivative at `s` does not vanish, it passes there from
negative to positive values if the derivative is positive and from positive to negative values
if it is negative. -/
theorem pos_sub_pos_eq_sign_deriv {a b s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hf : ContinuousOn f (Set.Icc a b)) (h0 : f s = 0)
    (huniq : ∀ t ∈ Set.Icc a b, f t = 0 → t = s) (hd : deriv f s ≠ 0) :
    ((if 0 < f b then 1 else 0) - (if 0 < f a then 1 else 0) : ℤ) = sign (deriv f s) := by
  have key : ∀ x₁ ∈ Set.Ioo a s, ∀ x₂ ∈ Set.Ioo s b,
      (0 < f a ↔ 0 < f x₁) ∧ (0 < f x₂ ↔ 0 < f b) := by
    intro x₁ hx₁ x₂ hx₂
    refine ⟨pos_iff_pos_of_continuousOn_ne_zero hx₁.1.le
      (hf.mono (Set.Icc_subset_Icc le_rfl (hx₁.2.le.trans hs.2.le))) fun t ht ht0 => ?_,
      pos_iff_pos_of_continuousOn_ne_zero hx₂.2.le
      (hf.mono (Set.Icc_subset_Icc (hs.1.le.trans hx₂.1.le) le_rfl)) fun t ht ht0 => ?_⟩
    · have := huniq t ⟨ht.1, ht.2.trans (hx₁.2.le.trans hs.2.le)⟩ ht0
      linarith [ht.2, hx₁.2]
    · have := huniq t ⟨(hs.1.le.trans hx₂.1.le).trans ht.1, ht.2⟩ ht0
      linarith [ht.1, hx₂.1]
  rcases lt_or_gt_of_ne hd with h | h
  · have hev := eventually_nhdsWithin_sign_eq_of_deriv_neg h h0
    obtain ⟨x₁, hx₁s, hx₁⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT hs.1)).exists
    obtain ⟨x₂, hx₂s, hx₂⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT hs.2)).exists
    rw [sign_pos (sub_pos.mpr hx₁.2)] at hx₁s
    rw [sign_neg (sub_neg.mpr hx₂.1)] at hx₂s
    have h1 : 0 < f x₁ := sign_eq_one_iff.mp hx₁s
    have h2 : f x₂ < 0 := sign_eq_neg_one_iff.mp hx₂s
    obtain ⟨k1, k2⟩ := key x₁ hx₁ x₂ hx₂
    rw [if_pos (k1.mpr h1), if_neg (fun hb => absurd (k2.mpr hb) (not_lt.mpr h2.le)),
      sign_neg h]
    simp
  · have hev := eventually_nhdsWithin_sign_eq_of_deriv_pos h h0
    obtain ⟨x₁, hx₁s, hx₁⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT hs.1)).exists
    obtain ⟨x₂, hx₂s, hx₂⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT hs.2)).exists
    rw [sign_neg (sub_neg.mpr hx₁.2)] at hx₁s
    rw [sign_pos (sub_pos.mpr hx₂.1)] at hx₂s
    have h1 : f x₁ < 0 := sign_eq_neg_one_iff.mp hx₁s
    have h2 : 0 < f x₂ := sign_eq_one_iff.mp hx₂s
    obtain ⟨k1, k2⟩ := key x₁ hx₁ x₂ hx₂
    rw [if_pos (k2.mp h2), if_neg (fun ha => absurd (k1.mp ha) (not_lt.mpr h1.le)),
      sign_pos h]
    simp


/-- **The signed count of transversal zeros.** Let `f` be a continuous real function on
`[α, β]` that does not vanish at `α` and `β` and whose derivative does not vanish at its zeros.
Then `f` has finitely many zeros, and the number of those with positive derivative minus the
number of those with negative derivative is `1`, `-1` or `0` according as `f` passes from
negative to positive values, from positive to negative values, or keeps its sign. -/
theorem finsum_sign_deriv_eq (hαβ : α ≤ β) (hf : ContinuousOn f (Set.Icc α β)) (hα : f α ≠ 0)
    (hβ : f β ≠ 0) (hd : ∀ t ∈ Set.Icc α β, f t = 0 → deriv f t ≠ 0) :
    ∑ᶠ t ∈ {t ∈ Set.Ioo α β | f t = 0}, (sign (deriv f t) : ℤ) =
      (if 0 < f β then 1 else 0) - (if 0 < f α then 1 else 0) := by
  have hfin : ∀ b ∈ Set.Icc α β, {t ∈ Set.Ioo α b | f t = 0}.Finite := fun b hb =>
    (finite_zeros_of_deriv_ne_zero hf hd).subset fun t ht =>
      ⟨⟨ht.1.1.le, ht.1.2.le.trans hb.2⟩, ht.2⟩
  have main : ∀ n : ℕ, ∀ b ∈ Set.Icc α β, f b ≠ 0 →
      {t ∈ Set.Ioo α b | f t = 0}.ncard = n →
      ∑ᶠ t ∈ {t ∈ Set.Ioo α b | f t = 0}, (sign (deriv f t) : ℤ) =
        (if 0 < f b then 1 else 0) - (if 0 < f α then 1 else 0) := by
    intro n
    induction n with
    | zero =>
      intro b hb hfb hn
      have hempty : {t ∈ Set.Ioo α b | f t = 0} = ∅ := (Set.ncard_eq_zero (hfin b hb)).mp hn
      have hne : ∀ t ∈ Set.Icc α b, f t ≠ 0 := by
        intro t ht ht0
        rcases eq_or_lt_of_le ht.1 with h1 | h1
        · exact hα (h1 ▸ ht0)
        · rcases eq_or_lt_of_le ht.2 with h2 | h2
          · exact hfb (h2 ▸ ht0)
          · have hmem : t ∈ {t ∈ Set.Ioo α b | f t = 0} := ⟨⟨h1, h2⟩, ht0⟩
            rw [hempty] at hmem
            exact hmem
      have hiff := pos_iff_pos_of_continuousOn_ne_zero hb.1
        (hf.mono (Set.Icc_subset_Icc le_rfl hb.2)) hne
      rw [hempty, finsum_mem_empty]
      by_cases h : 0 < f α
      · rw [if_pos h, if_pos (hiff.mp h), sub_self]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), sub_self]
    | succ n ih =>
      intro b hb hfb hn
      have hZfin := hfin b hb
      have hZne : {t ∈ Set.Ioo α b | f t = 0}.Nonempty := by
        rw [← Set.ncard_pos hZfin, hn]
        exact Nat.succ_pos n
      -- the last zero `s`
      obtain ⟨s, hsZ, hsmax⟩ := Set.exists_max_image _ id hZfin hZne
      -- the zero before it, or `α`
      have hWfin : (insert α ({t ∈ Set.Ioo α b | f t = 0} \ {s})).Finite :=
        (hZfin.subset Set.sdiff_subset).insert α
      obtain ⟨p, hpW, hpmax⟩ := Set.exists_max_image _ id hWfin (Set.insert_nonempty _ _)
      have hps : p < s := by
        rcases hpW with rfl | hp
        · exact hsZ.1.1
        · exact lt_of_le_of_ne (hsmax p hp.1) hp.2
      have hαp : α ≤ p := hpmax α (Set.mem_insert _ _)
      set m := (p + s) / 2 with hm
      have hpm : p < m := by rw [hm]; linarith
      have hms : m < s := by rw [hm]; linarith
      have hmb : m ∈ Set.Icc α β := ⟨by linarith, by linarith [hsZ.1.2, hb.2]⟩
      have hW : {t ∈ Set.Ioo α m | f t = 0} = {t ∈ Set.Ioo α b | f t = 0} \ {s} := by
        ext t
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨⟨h1, by linarith [hsZ.1.2]⟩, h3⟩, fun hts => by
            rw [Set.mem_singleton_iff] at hts
            linarith⟩
        · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
          have : t ≤ p := hpmax t (Set.mem_insert_of_mem _ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩)
          exact ⟨⟨h1, by linarith⟩, h3⟩
      have hfm : f m ≠ 0 := by
        intro h0
        have hmem : m ∈ {t ∈ Set.Ioo α b | f t = 0} \ {s} :=
          ⟨⟨⟨by linarith, by linarith [hsZ.1.2]⟩, h0⟩, fun hts => by
            rw [Set.mem_singleton_iff] at hts
            linarith⟩
        have : m ≤ p := hpmax m (Set.mem_insert_of_mem _ hmem)
        linarith
      have hcard : {t ∈ Set.Ioo α m | f t = 0}.ncard = n := by
        rw [hW, Set.ncard_sdiff_singleton_of_mem hsZ, hn]
        rfl
      have hih := ih m hmb hfm hcard
      have hins : {t ∈ Set.Ioo α b | f t = 0} = insert s {t ∈ Set.Ioo α m | f t = 0} := by
        rw [hW, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hsZ]
      have hsnot : s ∉ {t ∈ Set.Ioo α m | f t = 0} := fun h => by linarith [h.1.2]
      have hone := pos_sub_pos_eq_sign_deriv (f := f) (a := m) (b := b) (s := s)
        ⟨hms, hsZ.1.2⟩ (hf.mono (Set.Icc_subset_Icc hmb.1 hb.2)) hsZ.2
        (fun t ht ht0 => by
          by_contra hts
          rcases eq_or_lt_of_le ht.1 with h1 | h1
          · exact hfm (h1 ▸ ht0)
          · rcases eq_or_lt_of_le ht.2 with h2 | h2
            · exact hfb (h2 ▸ ht0)
            · have hmem : t ∈ {t ∈ Set.Ioo α b | f t = 0} \ {s} :=
                ⟨⟨⟨by linarith [hmb.1], h2⟩, ht0⟩, hts⟩
              have : t ≤ p := hpmax t (Set.mem_insert_of_mem _ hmem)
              linarith)
        (hd s ⟨hsZ.1.1.le, hsZ.1.2.le.trans hb.2⟩ hsZ.2)
      rw [hins, finsum_mem_insert _ hsnot (hfin m hmb), hih, ← hone]
      ring
  exact main _ β ⟨hαβ, le_rfl⟩ hβ rfl

/-- **The signed count of the crossings of the level `-ε`.** Let `c` be a continuous real
function on `[α, β]` and `ε > 0` such that `c + ε'` does not vanish at `α` and `β` for
`0 < ε' ≤ ε` and the zeros of `c + ε` are transversal.  Then the number of zeros of `c + ε`
with positive derivative minus the number of those with negative derivative is `1`, `-1` or `0`
according as `c` passes from negative to non-negative values, from non-negative to negative
values, or neither: a zero of `c` at an end point counts as a positive value. -/
theorem finsum_sign_deriv_add_eq {c : ℝ → ℝ} {ε : ℝ} (hαβ : α ≤ β)
    (hc : ContinuousOn c (Set.Icc α β)) (hε : 0 < ε)
    (hα : ∀ ε' ∈ Set.Ioc 0 ε, c α + ε' ≠ 0) (hβ : ∀ ε' ∈ Set.Ioc 0 ε, c β + ε' ≠ 0)
    (hd : ∀ t ∈ Set.Icc α β, c t + ε = 0 → deriv c t ≠ 0) :
    ∑ᶠ t ∈ {t ∈ Set.Ioo α β | c t + ε = 0}, (sign (deriv c t) : ℤ) =
      (if 0 ≤ c β then 1 else 0) - (if 0 ≤ c α then 1 else 0) := by
  have hend : ∀ x : ℝ, (∀ ε' ∈ Set.Ioc 0 ε, x + ε' ≠ 0) → (0 < x + ε ↔ 0 ≤ x) := by
    intro x hx
    constructor
    · intro h
      by_contra hneg
      exact hx (-x) ⟨by linarith, by linarith⟩ (by ring)
    · intro h
      linarith
  have key := finsum_sign_deriv_eq (f := fun t => c t + ε) hαβ (hc.add continuousOn_const)
    (hα ε ⟨hε, le_rfl⟩) (hβ ε ⟨hε, le_rfl⟩)
    (fun t ht h0 => by rw [deriv_add_const]; exact hd t ht h0)
  simp only [deriv_add_const, hend (c β) hβ, hend (c α) hα] at key
  exact key

end SpectralFlow
