import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingHom
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the symmetrised multivariable Alexander polynomial

Alexander polynomials differ by a unit, which is a monomial up to sign, and of the products of one
with monomials at most one up to sign is unchanged up to sign under inverting the variables.
-/

noncomputable section

open AddMonoidAlgebra

namespace Canon

/-- A unit is a monomial with coefficient a sign. -/
theorem exists_eq_single_of_isUnit {ι : Type} {u : AddMonoidAlgebra ℤ (ι → ℤ)} (hu : IsUnit u) :
    ∃ (v : ι → ℤ) (c : ℤ), IsUnit c ∧ u = AddMonoidAlgebra.single v c := by
  classical
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hne : u.coeff.support.Nonempty ∧ w.coeff.support.Nonempty := by
    constructor <;> rw [Finsupp.support_nonempty_iff, ne_eq, coeff_eq_zero] <;> rintro rfl <;>
      simp at hw
  have hcard : ¬1 < u.coeff.support.card * w.coeff.support.card := fun h => by
    obtain ⟨p₁, hp₁, p₂, hp₂, hp, h₁, h₂⟩ := TwoUniqueSums.uniqueAdd_of_one_lt_card h
    have hz : ∀ p ∈ u.coeff.support ×ˢ w.coeff.support,
        UniqueAdd u.coeff.support w.coeff.support p.1 p.2 → p.1 + p.2 = 0 := by
      intro p hp h
      have := coeff_mul_add_of_uniqueAdd h
      rw [hw, AddMonoidAlgebra.one_def, coeff_single] at this
      rw [Finset.mem_product, Finsupp.mem_support_iff, Finsupp.mem_support_iff] at hp
      by_contra h0
      rw [Finsupp.single_eq_of_ne h0] at this
      exact mul_ne_zero hp.1 hp.2 this.symm
    rw [Finset.mem_product] at hp₂
    exact hp (Prod.ext_iff.2 <| h₁ hp₂.1 hp₂.2 <| (hz p₂ (Finset.mem_product.2 hp₂) h₂).trans
      (hz p₁ hp₁ h₁).symm).symm
  have h1 : u.coeff.support.card = 1 := by
    nlinarith [hne.1.card_pos, hne.2.card_pos]
  obtain ⟨v, c, -, hu'⟩ := Finsupp.card_support_eq_one'.1 h1
  refine ⟨v, c, ?_, AddMonoidAlgebra.ext (by rw [hu', coeff_single])⟩
  have h2 : w.coeff.support.card = 1 := by
    nlinarith [hne.1.card_pos, hne.2.card_pos]
  obtain ⟨v', d, -, hw'⟩ := Finsupp.card_support_eq_one'.1 h2
  have e : u * w = AddMonoidAlgebra.single (v + v') (c * d) := by
    rw [show u = AddMonoidAlgebra.single v c from AddMonoidAlgebra.ext (by rw [hu', coeff_single]),
      show w = AddMonoidAlgebra.single v' d from AddMonoidAlgebra.ext (by rw [hw', coeff_single]),
      AddMonoidAlgebra.single_mul_single]
  have hs := congrArg (fun q : AddMonoidAlgebra ℤ (ι → ℤ) => q.coeff 0) (e.symm.trans hw)
  simp only [coeff_single, AddMonoidAlgebra.one_def, Finsupp.single_apply] at hs
  split_ifs at hs
  · exact IsUnit.of_mul_eq_one d hs
  · simp at hs

/-- Two Alexander polynomials differ by a unit. -/
theorem IsMultivariableAlexanderPolynomial.associated {π ι : Type} [Group π]
    {φ : π →* Multiplicative (ι → ℤ)} {p q : AddMonoidAlgebra ℤ (ι → ℤ)}
    (hp : IsMultivariableAlexanderPolynomial φ p) (hq : IsMultivariableAlexanderPolynomial φ q) :
    Associated p q :=
  Ideal.span_singleton_eq_span_singleton.1 (IsModuleOrder.span_eq hp hq)

/-- The symmetrised polynomial is determined up to sign. -/
theorem IsSymmetrisedAlexanderPolynomial.eq_or_eq_neg {π ι : Type} [Group π]
    {φ : π →* Multiplicative (ι → ℤ)} {p q : AddMonoidAlgebra ℤ (ι → ℚ)}
    (hp : IsSymmetrisedAlexanderPolynomial φ p) (hq : IsSymmetrisedAlexanderPolynomial φ q) :
    q = p ∨ q = -p := by
  obtain ⟨⟨Δ, k, hΔ, rfl⟩, hps⟩ := hp
  obtain ⟨⟨Δ', k', hΔ', rfl⟩, hqs⟩ := hq
  obtain ⟨u, rfl⟩ := hΔ.associated hΔ'
  obtain ⟨v, c, hc, hu⟩ := exists_eq_single_of_isUnit u.isUnit
  set p : AddMonoidAlgebra ℤ (ι → ℚ) :=
    AddMonoidAlgebra.single (fun i => (k i : ℚ) / 2) 1 * rationalExponents Δ with hpdef
  set w : ι → ℚ := fun i => (k' i : ℚ) / 2 - (k i : ℚ) / 2 + v i with hwdef
  have hq' : AddMonoidAlgebra.single (fun i => (k' i : ℚ) / 2) 1 *
      rationalExponents (Δ * (u : AddMonoidAlgebra ℤ (ι → ℤ))) =
      AddMonoidAlgebra.single w c * p := by
    let f : (ι → ℤ) →+ (ι → ℚ) := AddMonoidHom.compLeft (Int.castAddHom ℚ) ι
    have hR : ∀ r, rationalExponents r = AddMonoidAlgebra.mapDomainRingHom ℤ f r := fun r => rfl
    rw [hR, map_mul, ← hR, ← hR, hu, hpdef, mul_comm (rationalExponents Δ),
      show rationalExponents (AddMonoidAlgebra.single v c) =
        AddMonoidAlgebra.single (fun i => (v i : ℚ)) c from AddMonoidAlgebra.mapDomain_single,
      ← mul_assoc, ← mul_assoc, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, one_mul, mul_one]
    congr 2
    funext i
    simp [hwdef]
    ring
  rw [hq'] at hqs ⊢
  rcases Int.isUnit_iff.1 hc with rfl | rfl
  all_goals
    by_cases hp0 : p = 0
    · left; simp [hp0]
    have hneg : ∀ r : AddMonoidAlgebra ℤ (ι → ℚ), AddMonoidAlgebra.mapDomain Neg.neg (-r) =
        -AddMonoidAlgebra.mapDomain Neg.neg r := fun r =>
      map_neg (AddMonoidAlgebra.mapDomainRingHom ℤ (negAddMonoidHom (α := ι → ℚ))) r
    have hn : AddMonoidAlgebra.mapDomain Neg.neg (AddMonoidAlgebra.single w (1 : ℤ) * p) =
        AddMonoidAlgebra.single (-w) (1 : ℤ) * AddMonoidAlgebra.mapDomain Neg.neg p := by
      have := map_mul (AddMonoidAlgebra.mapDomainRingHom ℤ (negAddMonoidHom (α := ι → ℚ)))
        (AddMonoidAlgebra.single w (1 : ℤ)) p
      simp only [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single] at this
      exact this
    have hw : w = 0 := by
      simp only [AddMonoidAlgebra.single_neg, neg_mul, hneg, hn] at hqs
      have key : AddMonoidAlgebra.single (-w) (1 : ℤ) * p = AddMonoidAlgebra.single w 1 * p ∨
          AddMonoidAlgebra.single (-w) (1 : ℤ) * p = -(AddMonoidAlgebra.single w 1 * p) := by
        rcases hps with e | e <;> rw [e] at hqs <;>
          (try simp only [mul_neg, neg_neg, neg_eq_iff_eq_neg] at hqs ⊢) <;> tauto
      rcases key with e | e
      · funext i
        have := congrFun (AddMonoidAlgebra.single_left_injective one_ne_zero
          (mul_right_cancel₀ hp0 e)) i
        simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
        linarith
      · rw [← neg_mul, ← AddMonoidAlgebra.single_neg] at e
        have := congrArg (fun r : AddMonoidAlgebra ℤ (ι → ℚ) => r.coeff (-w))
          (mul_right_cancel₀ hp0 e)
        simp only [coeff_single, Finsupp.single_eq_same] at this
        classical
        rw [Finsupp.single_apply] at this
        split_ifs at this; omega
    simp [hw, ← AddMonoidAlgebra.one_def]

/-- The symmetrised polynomial of a link is determined up to sign, whatever the base point. -/
theorem Link.IsSymmetrisedAlexanderPolynomial.eq_or_eq_neg {L : Link}
    {p q : AddMonoidAlgebra ℤ (Fin L.numComponents → ℚ)}
    (hp : L.IsSymmetrisedAlexanderPolynomial p) (hq : L.IsSymmetrisedAlexanderPolynomial q) :
    q = p ∨ q = -p := by
  obtain ⟨x, φ, hφ, hp'⟩ := hp
  obtain ⟨y, ψ, hψ, ⟨Δ, k, hΔ, e⟩, hq'⟩ := hq
  exact Canon.IsSymmetrisedAlexanderPolynomial.eq_or_eq_neg hp'
    ⟨⟨Δ, k, (hφ.isMultivariableAlexanderPolynomial_iff L hψ Δ).2 hΔ, e⟩, hq'⟩

end Canon
