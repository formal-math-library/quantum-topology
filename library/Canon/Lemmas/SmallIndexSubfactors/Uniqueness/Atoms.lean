import Canon.Lemmas.LambdaLattice.PrincipalGraph

/-!
# Atoms of a commutative algebra of a λ-lattice

A commutative finite-dimensional star-subalgebra of the union of a λ-lattice has a basis of
orthogonal minimal projections, and these add up to the unit.

## Main results

* `SmallIndexSubfactors.exists_atoms`: the basis.
-/

open Module

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- Two different minimal projections of a commutative algebra are orthogonal. -/
theorem mul_eq_zero_of_isMinimalProjection_ne {B : StarSubalgebra ℂ 𝔄}
    (hcomm : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x) {p q : 𝔄} (hp : IsMinimalProjection B p)
    (hq : IsMinimalProjection B q) (hne : p ≠ q) : p * q = 0 := by
  by_contra h0
  obtain ⟨c, hc⟩ := hp.2.2.2 q hq.1
  obtain ⟨c', hc'⟩ := hq.2.2.2 p hp.1
  rw [mul_assoc, hcomm q hq.1 p hp.1, ← mul_assoc, hp.2.1.isIdempotentElem.eq] at hc
  rw [hcomm q hq.1 p hp.1, mul_assoc, hq.2.1.isIdempotentElem.eq] at hc'
  have h1 : p * (p * q) = p * q := by rw [← mul_assoc, hp.2.1.isIdempotentElem.eq]
  have h2 : p * q * q = p * q := by rw [mul_assoc, hq.2.1.isIdempotentElem.eq]
  have e1 : c • (p * q) = p * q := by rw [← smul_mul_assoc, ← hc, h2]
  have e2 : c' • (p * q) = p * q := by rw [← mul_smul_comm, ← hc', h1]
  have hc1 : c = 1 := smul_left_injective ℂ h0 (e1.trans (one_smul ℂ _).symm)
  have hc2 : c' = 1 := smul_left_injective ℂ h0 (e2.trans (one_smul ℂ _).symm)
  rw [hc1, one_smul] at hc
  rw [hc2, one_smul] at hc'
  exact hne (hc.symm.trans hc')

/-- **Atoms.** A commutative algebra of dimension `n` has `n` orthogonal minimal projections with
sum one, and they span it. -/
theorem exists_atoms (L : LambdaLattice 𝔄) (B : StarSubalgebra ℂ 𝔄) [FiniteDimensional ℂ B]
    (hcomm : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x) {n : ℕ} (hn : finrank ℂ B = n) :
    ∃ p : Fin n → 𝔄, (∀ g, IsMinimalProjection B (p g)) ∧
      (∀ g h, g ≠ h → p g * p h = 0) ∧ ∑ g, p g = 1 ∧
      ∀ x ∈ B, ∃ v : Fin n → ℂ, x = ∑ g, v g • p g := by
  classical
  let ι := {q : 𝔄 // IsMinimalProjection B q}
  let f : ι → B := fun q => ⟨q.1, q.2.1⟩
  have horth : ∀ a b : ι, a ≠ b → a.1 * b.1 = 0 := fun a b h =>
    mul_eq_zero_of_isMinimalProjection_ne hcomm a.2 b.2 fun h' => h (Subtype.ext h')
  have hli : LinearIndependent ℂ f := by
    rw [linearIndependent_iff']
    intro s c hs a ha
    have h1 : a.1 * ∑ b ∈ s, c b • b.1 = c a • a.1 := by
      rw [Finset.mul_sum, Finset.sum_eq_single a]
      · rw [mul_smul_comm, a.2.2.1.isIdempotentElem.eq]
      · intro b _ hb
        rw [mul_smul_comm, horth a b (Ne.symm hb), smul_zero]
      · exact fun h => absurd ha h
    have h2 : (∑ b ∈ s, c b • b.1) = 0 := by
      have := congrArg (Subtype.val : B → 𝔄) hs
      simpa [f] using this
    rw [h2, mul_zero, eq_comm] at h1
    exact (smul_eq_zero.1 h1).resolve_right a.2.2.2.1
  have : Finite ι := hli.finite
  have := Fintype.ofFinite ι
  have hidem : ∀ a : ι, a.1 * (∑ b : ι, b.1) = a.1 := fun a => by
    rw [Finset.mul_sum, Finset.sum_eq_single a (fun b _ hb => horth a b (Ne.symm hb))
      (fun h => absurd (Finset.mem_univ a) h), a.2.2.1.isIdempotentElem.eq]
  have hsum : (∑ a : ι, a.1) = 1 := by
    have hp : IsStarProjection (1 - ∑ a : ι, a.1) := IsStarProjection.one_sub
      ⟨by change (∑ a : ι, a.1) * (∑ a : ι, a.1) = _
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => hidem a,
        by change star (∑ a : ι, a.1) = _
           rw [star_sum]; exact Finset.sum_congr rfl fun a _ => a.2.2.1.isSelfAdjoint.star_eq⟩
    by_contra hne
    obtain ⟨q, hq, hqr⟩ := L.exists_isMinimalProjection_mul_eq B
      (sub_mem (one_mem B) (sum_mem fun a _ => a.2.1)) hp
      (sub_ne_zero.2 (Ne.symm hne))
    have h0 : q * (1 - ∑ a : ι, a.1) = 0 := by rw [mul_sub, mul_one, hidem ⟨q, hq⟩, sub_self]
    rw [hcomm q hq.1 _ (sub_mem (one_mem B) (sum_mem fun a _ => a.2.1)), hqr] at h0
    exact hq.2.2.1 h0
  have hcorner : ∀ x ∈ B, ∃ v : ι → ℂ, x = ∑ a, v a • a.1 := by
    intro x hx
    choose v hv using fun a : ι => a.2.2.2.2 x hx
    refine ⟨v, ?_⟩
    calc x = ∑ a : ι, x * a.1 := by rw [← Finset.mul_sum, hsum, mul_one]
      _ = ∑ a : ι, v a • a.1 := Finset.sum_congr rfl fun a _ => by
        rw [← hv a, hcomm a.1 a.2.1 x hx, mul_assoc, a.2.2.1.isIdempotentElem.eq]
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range f) := fun x _ => by
    obtain ⟨v, hv⟩ := hcorner x.1 x.2
    have hx : x = ∑ a, v a • f a := Subtype.ext (by simpa [f] using hv)
    rw [hx]
    exact sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hcard : Fintype.card ι = n := by
    rw [← hn, Module.finrank_eq_card_basis (Basis.mk hli hspan)]
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun g => (e g).1, fun g => (e g).2, fun g h hgh => horth _ _ (e.injective.ne hgh),
    (e.sum_comp fun a => a.1).trans hsum, fun x hx => ?_⟩
  obtain ⟨v, hv⟩ := hcorner x hx
  exact ⟨fun g => v (e g), hv.trans (e.sum_comp fun a => v a • a.1).symm⟩

end SmallIndexSubfactors
