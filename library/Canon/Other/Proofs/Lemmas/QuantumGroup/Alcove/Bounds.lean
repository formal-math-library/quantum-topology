import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Geometry
import Canon.Other.Proofs.Lemmas.QuantumGroup.CoxeterIdentity
import Canon.Other.Proofs.QuantumGroup.SimpleDatum

/-!
# The size of the fundamental alcove

The fundamental alcove of a simple datum is finite. When the lacing number `d` divides `ℓ` and
`d h^∨ ≤ ℓ`, for the dual Coxeter number `h^∨`, it contains the weight zero; so it does when `d`
does not divide `ℓ` and `ℓ` is at least the Coxeter number.

## Main results

* `Canon.CartanDatum.IsSimple.finite_fundamentalAlcove`
* `Canon.CartanDatum.IsSimple.zero_mem_fundamentalAlcove`
* `Canon.CartanDatum.IsLargeOrder.zero_mem_fundamentalAlcove`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I}

/-- The fundamental alcove of a simple datum is finite. -/
theorem IsSimple.finite_fundamentalAlcove (h : D.IsSimple) (ℓ : ℕ) :
    (D.fundamentalAlcove ℓ).Finite := by
  have hl : reducedOrder (2 * ℓ) = ℓ := by
    rw [reducedOrder, Nat.gcd_eq_right (Dvd.intro _ rfl), Nat.mul_div_cancel_left _ two_pos]
  refine (Set.Finite.pi fun i => Set.finite_Icc (0 : ℤ) (D.translationMultiple (2 * ℓ) i)).subset
    fun μ hμ i _ => ?_
  have h1 : |(μ + D.weylVector) i| < D.translationMultiple (2 * ℓ) i := by
    simpa using h.abs_apply_lt_translationMultiple (l := 2 * ℓ) (by rwa [hl])
      (one_mem D.weightLattice.weylGroup) i
  have h2 : 0 < (μ + D.weylVector) i := hμ.1 i
  rw [abs_of_pos h2] at h1
  have hρ : (μ + D.weylVector) i = μ i + 1 := rfl
  rw [hρ] at h1 h2
  exact ⟨by omega, by omega⟩

/-- The dominant weights of the fundamental alcove of a simple datum form a finite set. -/
theorem IsSimple.finite_natCast_mem_fundamentalAlcove (h : D.IsSimple) (ℓ : ℕ) :
    {n : I → ℕ | (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}.Finite :=
  (h.finite_fundamentalAlcove ℓ).preimage
    (fun _ _ _ _ e => funext fun i => Int.natCast_inj.1 (congrFun e i))

omit [Fintype I] in
/-- The coroot of the highest root takes the value `h^∨ - 1` on `ρ`, for `h^∨` the dual Coxeter
number. -/
theorem IsHighestRoot.two_mul_weightPairing_weylVector {θ : I →₀ ℤ}
    (hθ : D.IsHighestRoot θ) :
    2 * D.weightPairing D.weylVector θ = ((D.dualCoxeterNumber : ℤ) - 1) * D.form θ θ := by
  have hset : {β | D.IsHighestRoot β} = {θ} := by
    ext β
    exact ⟨fun hβ => hβ.unique hθ, fun e => e ▸ hθ⟩
  obtain ⟨⟨g, hg, j, hgj⟩, -⟩ := hθ.1
  obtain ⟨m, hm⟩ : (D.d j : ℤ) ∣ D.weightPairing D.weylVector θ :=
    hgj ▸ D.d_dvd_weightPairing hg j _
  have hlen : D.form θ θ = 2 * D.d j := by
    rw [← hgj, D.form_of_mem_weylGroup hg, form_single, dot_self, one_mul, one_mul]
  have hdj : (0 : ℤ) < D.d j := by exact_mod_cast D.d_pos j
  have hpos := weightPairing_mono (D := D) (x := D.weylVector)
    (fun i => by simp [weylVector]) hθ.1.2
  rw [map_zero, hm] at hpos
  rw [dualCoxeterNumber, hset, Set.image_singleton, csSup_singleton, hm, hlen,
    ← mul_assoc, Int.mul_ediv_cancel_left _ (by positivity), Nat.cast_add, Nat.cast_one,
    Int.toNat_of_nonneg (nonneg_of_mul_nonneg_right hpos hdj)]
  ring

/-- The weight zero lies in the fundamental alcove at a multiple of the lacing number that is at
least the lacing number times the dual Coxeter number. -/
theorem IsSimple.zero_mem_fundamentalAlcove (h : D.IsSimple) {ℓ : ℕ} (hd : D.lacingNumber ∣ ℓ)
    (hle : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ) :
    (0 : I → ℤ) ∈ D.fundamentalAlcove ℓ := by
  have := h.2.1
  refine ⟨fun i => by simp [weylVector], fun φ θ hφ hθ => ?_⟩
  rw [IsAlcoveWallRoot, if_pos hd] at hθ
  rw [zero_add, IsHighestRoot.two_mul_weightPairing_weylVector hθ, h.form_highestRoot hθ hφ,
    h.form_highestShortRoot hφ]
  have hg0 : (0 : ℤ) < D.symmetriserGcd := by exact_mod_cast D.symmetriserGcd_pos
  have hle' : (D.lacingNumber : ℤ) * D.dualCoxeterNumber ≤ ℓ := by exact_mod_cast hle
  have hl0 : (0 : ℤ) < D.lacingNumber := by
    have := h.1.form_self_pos hθ.1
    rw [h.form_highestRoot hθ hφ, h.form_highestShortRoot hφ] at this
    exact pos_of_mul_pos_left this (by positivity)
  nlinarith

omit [Fintype I] in
/-- The weight zero lies in the fundamental alcove at a level, not a multiple of the lacing number,
that is at least the Coxeter number. -/
theorem IsSimple.zero_mem_fundamentalAlcove_of_not_dvd (h : D.IsSimple) {ℓ : ℕ}
    (hd : ¬ D.lacingNumber ∣ ℓ) (hle : D.coxeterNumber ≤ ℓ) :
    (0 : I → ℤ) ∈ D.fundamentalAlcove ℓ := by
  refine ⟨fun i => by simp [weylVector], fun φ θ hφ hθ => ?_⟩
  rw [IsAlcoveWallRoot, if_neg hd] at hθ
  rw [zero_add, hθ.unique hφ, h.two_mul_weightPairing_weylVector_highestShortRoot hφ]
  have := h.1.form_self_pos hφ.mem_positiveRoots
  have : (D.coxeterNumber : ℤ) ≤ ℓ := by exact_mod_cast hle
  nlinarith

/-- At a large order the weight zero lies in the fundamental alcove. -/
theorem IsLargeOrder.zero_mem_fundamentalAlcove {l : ℕ} (h : D.IsLargeOrder l) :
    (0 : I → ℤ) ∈ D.fundamentalAlcove (reducedOrder l) := by
  by_cases hd : D.lacingNumber ∣ reducedOrder l
  · refine ⟨fun i => by simp [weylVector], fun φ θ hφ hθ => ?_⟩
    rw [IsAlcoveWallRoot, if_pos hd] at hθ
    have := h.2.1 hd θ hθ.1
    rw [zero_add, h.1.form_highestShortRoot hφ]
    linarith
  · exact h.1.zero_mem_fundamentalAlcove_of_not_dvd hd (h.2.2 hd).le

end Canon.CartanDatum

end
