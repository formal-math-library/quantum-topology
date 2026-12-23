import Canon.Other.Proofs.Lemmas.QuantumGroup.AffineWeylGroup
import Canon.Other.Proofs.Lemmas.QuantumGroup.HighestRoot
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumDimensionFormula

/-!
# Pairings in the fundamental alcove

For a weight `μ` in the fundamental alcove at `l'` and a root conjugate to the simple root `α_j`
the pairing of `μ + ρ` with the root is strictly between zero and `l'_j d_j`. So all coordinates
of the Weyl orbit of `μ + ρ` are below the translation multiples, and the quantum dimension of the
Weyl module is not zero; it is zero on the walls of the affine Weyl group.

## Main results

* `Canon.CartanDatum.IsSimple.weightPairing_lt_of_mem_fundamentalAlcove`
* `Canon.CartanDatum.IsSimple.abs_apply_lt_translationMultiple`
* `Canon.CartanDatum.IsSimple.weylProduct_ne_zero_of_mem_fundamentalAlcove`
* `Canon.LusztigSpecialisation.trace_pivotalElement_weylModule_ne_zero`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I}

/-- The symmetriser of a simple root divides the pairing of every weight with its conjugates. -/
lemma d_dvd_weightPairing {g : (I →₀ ℤ) ≃ₗ[ℤ] (I →₀ ℤ)} (hg : g ∈ D.weylGroup) (j : I)
    (x : I → ℤ) : (D.d j : ℤ) ∣ D.weightPairing x (g (single j 1)) := by
  rw [weightPairing, linearCombination_apply]
  refine Finset.dvd_sum fun k _ => ?_
  show (D.d j : ℤ) ∣ g (single j 1) k * ((D.d k : ℤ) * x k)
  rw [← mul_assoc]
  exact (D.dvd_apply_mul_of_mem_weylGroup hg j k).mul_right _

/-- A weight with non-negative coordinates pairs monotonically with the root lattice. -/
lemma weightPairing_mono {x : I → ℤ} (hx : ∀ i, 0 ≤ x i) {y z : I →₀ ℤ} (h : y ≤ z) :
    D.weightPairing x y ≤ D.weightPairing x z := by
  rw [← sub_nonneg, ← map_sub, weightPairing, linearCombination_apply]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.2 (h i)) (mul_nonneg (Int.natCast_nonneg _) (hx i))

variable [Fintype I] {l : ℕ} {μ : I → ℤ}

/-- A symmetriser of a simple datum is the gcd of all of them or the lacing number times that. -/
lemma IsSimple.d_eq_or_eq (h : D.IsSimple) (i : I) :
    D.d i = D.symmetriserGcd ∨ D.d i = D.lacingNumber * D.symmetriserGcd := by
  obtain ⟨θ, hθ⟩ := h.exists_isHighestRoot
  obtain ⟨φ, hφ⟩ := h.exists_isHighestShortRoot
  have hi := h.form_eq_or_eq hθ hφ (D.single_one_mem_positiveRoots i)
  rw [form_single, dot_self, one_mul, one_mul, h.form_highestRoot hθ hφ,
    h.form_highestShortRoot hφ, mul_left_comm] at hi
  rcases hi with e | e
  · exact Or.inl (by exact_mod_cast mul_left_cancel₀ two_ne_zero e)
  · exact Or.inr (by exact_mod_cast mul_left_cancel₀ two_ne_zero e)

/-- A weight of the fundamental alcove pairs, shifted by `ρ`, with a positive root conjugate to
`α_j` strictly between zero and `l'_j d_j`. -/
theorem IsSimple.weightPairing_lt_of_mem_fundamentalAlcove (h : D.IsSimple)
    (hμ : μ ∈ D.fundamentalAlcove (reducedOrder l)) {g : (I →₀ ℤ) ≃ₗ[ℤ] (I →₀ ℤ)}
    (hg : g ∈ D.weylGroup) {j : I} (hpos : 0 ≤ g (single j 1)) :
    0 < D.weightPairing (μ + D.weylVector) (g (single j 1)) ∧
      D.weightPairing (μ + D.weylVector) (g (single j 1)) <
        D.translationMultiple l j * D.d j := by
  set ℓ := reducedOrder l with hℓ
  set x := μ + D.weylVector
  set β := g (single j 1)
  have hβ : β ∈ D.positiveRoots := ⟨⟨g, hg, j, rfl⟩, hpos⟩
  have hx : ∀ i, 0 ≤ x i := fun i => (hμ.1 i).le
  refine ⟨weightPairing_pos hμ.1 hpos (ne_zero_of_mem_positiveRoots hβ), ?_⟩
  obtain ⟨θ, hθ⟩ := h.exists_isHighestRoot
  obtain ⟨φ, hφ⟩ := h.exists_isHighestShortRoot
  have := h.2.1
  have hg0 := D.symmetriserGcd_pos
  have hθle := weightPairing_mono (D := D) hx (hθ.2 β hβ)
  by_cases hd : D.lacingNumber ∣ ℓ
  · have hb := hμ.2 φ θ hφ (by rw [IsAlcoveWallRoot, if_pos hd]; exact hθ)
    rw [h.form_highestShortRoot hφ] at hb
    have e : D.translationMultiple l j * D.d j = ℓ * D.symmetriserGcd := by
      rw [translationMultiple, ← hℓ]
      rcases h.d_eq_or_eq j with e | e <;> rw [e]
      · rw [Nat.div_self hg0, Nat.gcd_one_right, Nat.div_one]
      · rw [Nat.mul_div_cancel _ hg0, Nat.gcd_eq_right hd, ← mul_assoc, Nat.div_mul_cancel hd]
    have e' : (D.translationMultiple l j : ℤ) * D.d j = ℓ * D.symmetriserGcd := by exact_mod_cast e
    linarith
  · have hb := hμ.2 φ φ hφ (by rw [IsAlcoveWallRoot, if_neg hd]; exact hφ)
    rw [h.form_highestShortRoot hφ] at hb
    rcases h.d_eq_or_eq j with e | e
    · have hs : D.IsShortRoot β := ⟨Or.inl hβ, fun γ hγ => by
        rw [D.form_of_mem_weylGroup hg, form_single, dot_self, one_mul, one_mul, e,
          ← h.form_highestShortRoot hφ]
        exact hφ.1.2 γ hγ⟩
      have := weightPairing_mono (D := D) hx (hφ.2 β hs)
      have e' : D.translationMultiple l j = ℓ := by
        rw [translationMultiple, ← hℓ, e, Nat.div_self hg0, Nat.gcd_one_right, Nat.div_one]
      rw [e', e]
      linarith
    · have hd1 : D.lacingNumber ≠ 1 := fun h1 => hd (h1 ▸ one_dvd ℓ)
      have hd0 : D.lacingNumber ≠ 0 := fun h1 => by
        have := D.d_pos j
        simp [e, h1] at this
      have hcop : Nat.gcd ℓ D.lacingNumber = 1 := by
        have h3 := h.lacingNumber_le_three
        have hp : D.lacingNumber.Prime := by
          rcases (by omega : D.lacingNumber = 2 ∨ D.lacingNumber = 3) with q | q <;> rw [q]
          exacts [Nat.prime_two, Nat.prime_three]
        exact ((hp.coprime_iff_not_dvd).2 hd).symm
      have e' : D.translationMultiple l j = ℓ := by
        rw [translationMultiple, ← hℓ, e, Nat.mul_div_cancel _ hg0, hcop, Nat.div_one]
      have := weightPairing_mono (D := D) hx (h.highestRoot_le_lacingNumber_smul hθ hφ)
      rw [map_smul, smul_eq_mul] at this
      rw [e', e]
      have hd' : (0 : ℤ) < D.lacingNumber := by exact_mod_cast Nat.pos_of_ne_zero hd0
      push_cast
      nlinarith

/-- The coordinates of the Weyl orbit of `μ + ρ`, for `μ` in the fundamental alcove, are below the
translation multiples in absolute value. -/
theorem IsSimple.abs_apply_lt_translationMultiple (h : D.IsSimple)
    (hμ : μ ∈ D.fundamentalAlcove (reducedOrder l)) {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ D.weightLattice.weylGroup) (i : I) :
    |w (μ + D.weylVector) i| < D.translationMultiple l i := by
  obtain ⟨g, hg, -, hp⟩ := exists_pairing_companion hw
  have e : D.weightPairing (μ + D.weylVector) (g⁻¹ (single i 1)) =
      D.d i * w (μ + D.weylVector) i := by
    rw [← hp, ← LinearEquiv.mul_apply, mul_inv_cancel]
    simp
  have hd : (0 : ℤ) < D.d i := by exact_mod_cast D.d_pos i
  rw [abs_lt]
  rcases h.1.nonneg_or_nonpos (inv_mem hg) i with hc | hc
  · obtain ⟨h1, h2⟩ := h.weightPairing_lt_of_mem_fundamentalAlcove hμ (inv_mem hg) hc
    rw [e] at h1 h2
    constructor <;> nlinarith
  · have hneg : (g⁻¹ * D.simpleReflection i) (single i 1) = -g⁻¹ (single i 1) := by
      rw [LinearEquiv.mul_apply, simpleReflection_single_self, map_neg]
    obtain ⟨h1, h2⟩ := h.weightPairing_lt_of_mem_fundamentalAlcove hμ
      (mul_mem (inv_mem hg) (D.simpleReflection_mem_weylGroup i)) (j := i)
      (hneg ▸ neg_nonneg.2 hc)
    rw [hneg, map_neg, e] at h1 h2
    constructor <;> nlinarith

variable {k : Type*} [Field k] {ζ : kˣ}

/-- With symmetrisers of gcd one the Weyl product does not vanish on the fundamental alcove. -/
theorem IsSimple.weylProduct_ne_zero_of_mem_fundamentalAlcove (h : D.IsSimple)
    (hd : D.symmetriserGcd = 1) (hμ : μ ∈ D.fundamentalAlcove (orderOf (ζ ^ 2))) :
    D.weylProduct ζ (μ + D.weylVector) ≠ 0 := by
  have hr : orderOf (ζ ^ 2) = reducedOrder (orderOf ζ) := orderOf_pow' ζ two_ne_zero
  rw [Ne, h.1.weylProduct_eq_zero_iff, hr]
  rintro ⟨β, ⟨⟨g, hg, j, rfl⟩, hpos⟩, hdvd⟩
  rw [hr] at hμ
  obtain ⟨h1, h2⟩ := h.weightPairing_lt_of_mem_fundamentalAlcove hμ hg hpos
  obtain ⟨t, ht⟩ := D.d_dvd_weightPairing hg j (μ + D.weylVector)
  rw [ht] at hdvd h1 h2
  have hd0 : (0 : ℤ) < D.d j := by exact_mod_cast D.d_pos j
  have := Int.le_of_dvd (pos_of_mul_pos_right h1 hd0.le) (D.translationMultiple_dvd (l := orderOf ζ)
    (i := j) (m := t) (by rwa [hd, Nat.div_one, mul_comm]))
  nlinarith

/-- With symmetrisers of gcd one the Weyl product vanishes on the walls of the affine Weyl
group. -/
theorem IsFiniteType.weylProduct_eq_zero_of_dvd (h : D.IsFiniteType) (hd : D.symmetriserGcd = 1)
    {x : I → ℤ} {g : (I →₀ ℤ) ≃ₗ[ℤ] (I →₀ ℤ)} (hg : g ∈ D.weylGroup) {j : I}
    (hdvd : (D.translationMultiple (orderOf ζ) j * D.d j : ℤ) ∣
      D.weightPairing x (g (single j 1))) :
    D.weylProduct ζ x = 0 := by
  have hr : orderOf (ζ ^ 2) = reducedOrder (orderOf ζ) := orderOf_pow' ζ two_ne_zero
  have hℓ : (reducedOrder (orderOf ζ) : ℤ) ∣ D.weightPairing x (g (single j 1)) := by
    refine dvd_trans ?_ hdvd
    simpa [hd] using D.dvd_translationMultiple_mul (l := orderOf ζ) j
  rw [h.weylProduct_eq_zero_iff, hr]
  rcases h.nonneg_or_nonpos hg j with hc | hc
  · exact ⟨_, ⟨⟨g, hg, j, rfl⟩, hc⟩, hℓ⟩
  · have e : (g * D.simpleReflection j) (single j 1) = -g (single j 1) := by
      rw [LinearEquiv.mul_apply, simpleReflection_single_self, map_neg]
    exact ⟨_, ⟨⟨_, mul_mem hg (D.simpleReflection_mem_weylGroup j), j, e⟩, neg_nonneg.2 hc⟩,
      by rw [map_neg]; exact dvd_neg.2 hℓ⟩

/-- With symmetrisers of gcd one the Weyl product vanishes at a weight one of whose coordinates,
in some position of its Weyl orbit, is a multiple of the translation multiple. -/
theorem IsFiniteType.weylProduct_eq_zero_of_dvd_apply (h : D.IsFiniteType)
    (hd : D.symmetriserGcd = 1) {x : I → ℤ} {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ D.weightLattice.weylGroup) {i : I}
    (hdvd : (D.translationMultiple (orderOf ζ) i : ℤ) ∣ w x i) : D.weylProduct ζ x = 0 := by
  obtain ⟨g, hg, -, hp⟩ := exists_pairing_companion hw
  refine h.weylProduct_eq_zero_of_dvd hd (inv_mem hg) (j := i) ?_
  rw [← hp, ← LinearEquiv.mul_apply, mul_inv_cancel, mul_comm]
  simpa using mul_dvd_mul_left (D.d i : ℤ) hdvd

end Canon.CartanDatum

namespace Canon.LusztigSpecialisation

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}

/-- The trace of `K_{2ρ}` on the Weyl module of a weight of the fundamental alcove is not zero. -/
theorem trace_pivotalElement_weylModule_ne_zero (hD : D.IsSimple) (hd : D.symmetriserGcd = 1)
    {n : I → ℕ} (hn : (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove (orderOf (ζ ^ 2))) :
    LinearMap.trace k (WeylModule D ζ n)
      (Algebra.lsmul k k (WeylModule D ζ n) (pivotalElement D ζ)) ≠ 0 := fun e => by
  apply hD.weylProduct_ne_zero_of_mem_fundamentalAlcove hd hn
  rw [← trace_pivotalElement_mul_weylProduct ζ hD.1 n, e, zero_mul]

end Canon.LusztigSpecialisation

end
