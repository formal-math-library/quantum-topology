/-
Differentials that are sums of functionals, modulo two.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ClusterValues

/-!
# Sums of functionals modulo two

If the differential at one generator is a sum of functionals, then modulo two its value is the
number of them.  This is seen through equivalences with other complexes.

## Main result

* `MonopoleFloer.IsFunctionalSum.intCast_mul_eq_card`
-/

open Finsupp

noncomputable section

namespace MonopoleFloer

/-- Units of the integers modulo two. -/
theorem intCast_eq_one_of_isUnit {R : Type*} [CommRing R] (h2 : (2 : R) = 0) {u : ℤ}
    (hu : IsUnit u) : (u : R) = 1 := by
  obtain rfl | rfl := Int.isUnit_iff.1 hu
  · exact Int.cast_one
  · rw [Int.cast_neg, Int.cast_one, neg_eq_iff_add_eq_zero, one_add_one_eq_two, h2]

/-- **The differential modulo two** between single generators `s` and `s'` of two complexes, seen in
a third one.  In a fourth complex it is a sum of functionals, and their number is its value. -/
theorem IsFunctionalSum.intCast_mul_eq_card {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    {Λ B B₀ B₁ B₂ Q : Type*} [Fintype Q] {A : Λ → ℝ} {a : ℝ} {lab : B → Λ} {lab₀ : B₀ → Λ}
    {lab₁ : B₁ → Λ} {lab₂ : B₂ → Λ} {deg : B → ℤ} {deg₀ : B₀ → ℤ} {deg₁ : B₁ → ℤ} {deg₂ : B₂ → ℤ}
    {δ : Module.End ℤ (B →₀ ℤ)} {δ₀ : Module.End ℤ (B₀ →₀ ℤ)} {δ₁ : Module.End ℤ (B₁ →₀ ℤ)}
    {δ₂ : Module.End ℤ (B₂ →₀ ℤ)} {l : Λ} {t : B} {ε : Q → ℤˣ} {ζ : Q → (B →₀ ℤ) →ₗ[ℤ] ℤ}
    (h : IsFunctionalSum A lab deg δ l t ε ζ) (hδ : IsClusterMap A a lab deg lab deg (-1) δ)
    (hδ₁ : IsClusterMap A a lab₁ deg₁ lab₁ deg₁ (-1) δ₁)
    (hδ₂ : IsClusterMap A a lab₂ deg₂ lab₂ deg₂ (-1) δ₂) {K₁ K₁' K₂ K₂' P P' H H'}
    (hK₁ : IsClusterEquiv A a lab₁ deg₁ lab₀ deg₀ δ₁ δ₀ K₁ K₁')
    (hK₂ : IsClusterEquiv A a lab₂ deg₂ lab₀ deg₀ δ₂ δ₀ K₂ K₂')
    (hP : IsClusterEquiv A a lab₀ deg₀ lab₂ deg₂ δ₀ δ₂ P P')
    (hH : IsClusterEquiv A a lab₂ deg₂ lab deg δ₂ δ H H') (hl : A l ≤ a) {s : B₁}
    (hs : lab₁ s = l ∧ deg₁ s = 0 ∧ ∀ g, lab₁ g = l → g = s) {m : Λ} (hm : A m ≤ a) {s' : B₂}
    (hs' : lab₂ s' = m ∧ deg₂ s' = 0 ∧ ∀ g, lab₂ g = m → g = s')
    (ht : lab t = m ∧ deg t = 0 ∧ ∀ g, lab g = m → g = t) :
    ((P (K₂ (single s' 1)) s' * P (δ₀ (K₁ (single s 1))) s' : ℤ) : R) = Fintype.card Q := by
  obtain ⟨rfl, hs0, hs1⟩ := hs
  obtain ⟨rfl, hs0', hs1'⟩ := hs'
  obtain ⟨ht, ht0, ht1⟩ := ht
  have hF := hK₁.trans hP
  have h1 : P (δ₀ (K₁ (single s 1))) = δ₂ (P (K₁ (single s 1))) :=
    hK₁.isClusterMap.isFilteredMap.congr (X := P ∘ₗ δ₀) (Y := δ₂ ∘ₗ P) hP.comp_differential hl
  have h3 := hδ₁.apply_differential_apply_eq hF.isClusterMap hF.comp_differential hH.isClusterMap
    hH.comp_differential hl hs0 hs1 hs1' ht ht0
  have h4 := h.apply_differential_eq hδ (hF.trans hH) rfl hl hs0 ht0 (ht ▸ ht1)
  have h5 : IsUnit (P (K₂ (single s' 1)) s') :=
    (hK₂.trans hP).isUnit_apply_single hδ₂ hm hs1' hs1'
  have h6 := hH.isUnit_apply_single hδ₂ hm hs1' ht1
  have h7 := congrArg (Int.cast (R := R)) (h3.symm.trans h4)
  have h8 (q : Q) :=
    intCast_eq_one_of_isUnit h2 (h.isUnit_apply hδ (hF.trans hH) rfl hl hs1 q)
  simp only [Int.cast_mul, Int.cast_sum, h8, intCast_eq_one_of_isUnit h2 h6,
    intCast_eq_one_of_isUnit h2 (ε _).isUnit, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h7
  rw [Int.cast_mul, intCast_eq_one_of_isUnit h2 h5, one_mul, h1]
  exact h7

end MonopoleFloer
