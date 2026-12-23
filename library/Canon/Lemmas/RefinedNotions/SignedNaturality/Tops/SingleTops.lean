/-
The highest generator of a graded complex.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.GradedTops

/-!
# A single highest generator

Let a complex of free abelian groups have a graded top and one generator of highest degree.  If the
boundary of this generator is even, then it vanishes, and the generator is a graded top.

## Main results

* `RefinedNotions.SignedNaturality.IsGradedTop.of_even`: the statement.
-/

open Finsupp

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {A : Type*} {d : (A →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ)} {M : A → ℤ} {e : ℤ} {t : A →₀ ℤ} {x : A}

/-- **The highest generator** is a graded top when its boundary is even. -/
theorem IsGradedTop.of_even (h : IsGradedTop d M e t) (hd : ShiftsDegree M M (-1) d)
    (hsq : ∀ s, d (d s) = 0) (hx : ∀ y, y ≠ x → M y < M x) (h2 : ∀ y, 2 ∣ d (single x 1) y) :
    IsGradedTop d M (M x) (single x 1) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : A →₀ ℤ, d (single x 1) = (2 : ℤ) • c :=
    ⟨(d (single x 1)).mapRange (· / 2) rfl, Finsupp.ext fun y => (Int.mul_ediv_cancel' (h2 y)).symm⟩
  have hone : ∀ s ∈ chainsOfDegree ℤ M (M x), s = s x • single x 1 := fun s hs => by
    refine Finsupp.ext fun y => ?_
    by_cases hy : y = x
    · simp [hy]
    · simp [(mem_supported' _ _).1 hs y (hx y hy).ne, single_eq_of_ne hy]
  have hzero : ∀ {k}, M x < k → ∀ s ∈ chainsOfDegree ℤ M k, s = 0 := fun hk s hs =>
    Finsupp.ext fun y => (mem_supported' _ _).1 hs y fun hy => by
      have := hx y (by rintro rfl; exact hk.ne hy)
      exact (this.trans hk).ne hy
  have hr : ∀ {k s}, s ∈ chainsOfDegree ℤ M k → s ∈ LinearMap.range d →
      ∃ b ∈ chainsOfDegree ℤ M (k + 1), d b = s := by
    rintro k _ hs ⟨b, rfl⟩
    exact ⟨b.filter (M · = k + 1), filter_mem_chainsOfDegree _ b, by
      rw [hd.filter, add_neg_cancel_right, filter_eq_self_of_mem hs]⟩
  have ht := h.isFreeTop
  have ht0 : t ≠ 0 := fun h0 => one_ne_zero (ht.eq_zero_of_smul_mem_range 1 ⟨0, by simp [h0]⟩)
  have he : e ≤ M x := not_lt.1 fun hlt => ht0 (hzero hlt t ht.mem)
  have hcd : c ∈ chainsOfDegree ℤ M (M x - 1) := (mem_supported' _ _).2 fun y hy => by
    have := (mem_supported' _ _).1 (hd x) y hy
    rw [hc, Finsupp.smul_apply, smul_eq_mul] at this
    omega
  have hc0 : d c = 0 :=
    (smul_eq_zero.1 (by rw [← map_smul, ← hc, hsq] : (2 : ℤ) • d c = 0)).resolve_left two_ne_zero
  have hcr : c ∈ LinearMap.range d → c = 0 := fun h' => by
    obtain ⟨b, hb, hbc⟩ := hr hcd h'
    rw [sub_add_cancel] at hb
    rw [hone b hb, map_smul, hc, smul_smul] at hbc
    have h3 : (b x * 2 - 1) • c = 0 := by rw [sub_smul, hbc, one_smul, sub_self]
    exact (smul_eq_zero.1 h3).resolve_left (by omega)
  -- the boundary of the highest generator is zero
  have hc1 : c = 0 := by
    rcases lt_trichotomy e (M x - 1) with hlt | rfl | hgt
    · exact hcr (h.mem_range hlt hcd hc0)
    · obtain ⟨q, hq⟩ := ht.exists_sub_smul_mem_range c hcd hc0
      have h3 : (2 * q) • t ∈ LinearMap.range d := by
        have := sub_mem (⟨single x 1, hc⟩ : (2 : ℤ) • c ∈ LinearMap.range d)
          (Submodule.smul_mem _ (2 : ℤ) hq)
        rwa [smul_sub, sub_sub_cancel, smul_smul] at this
      have := ht.eq_zero_of_smul_mem_range _ h3
      obtain rfl : q = 0 := by omega
      exact hcr (by rwa [zero_smul, sub_zero] at hq)
    · have hte := hone t ((by omega : e = M x) ▸ ht.mem)
      have h3 := ht.map_eq_zero
      rw [hte, map_smul, hc, smul_smul] at h3
      refine (smul_eq_zero.1 h3).resolve_left fun h4 => ht0 ?_
      rw [hte, (by omega : t x = 0), zero_smul]
  have hx0 : d (single x 1) = 0 := by rw [hc, hc1, smul_zero]
  have hxm : single x (1 : ℤ) ∈ chainsOfDegree ℤ M (M x) := single_mem_supported ℤ _ rfl
  obtain rfl : e = M x := he.eq_of_not_lt fun hlt => by
    obtain ⟨b, hb, hbx⟩ := hr hxm (h.mem_range hlt hxm hx0)
    rw [hzero (lt_add_one _) b hb, map_zero] at hbx
    exact single_ne_zero.2 one_ne_zero hbx.symm
  exact ⟨(ht.of_sub_smul_mem_range hxm hx0 (q := t x) ⟨0, by
    rw [map_zero, ← hone t ht.mem, sub_self]⟩).1, h.mem_range⟩

end RefinedNotions.SignedNaturality
