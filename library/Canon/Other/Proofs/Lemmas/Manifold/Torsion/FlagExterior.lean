import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExponentChar
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagExponents
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagListing

/-!
# The simplices of a subdivision as flags read by their first faces

Let the cells of a simplicial complex be the flags that start in a set, with exponents that are
those between their first faces up to the coboundary of exponents of the flags. If at every point
the twisted complex of the cells has, up to sign, a fixed monomial times `f` as torsion, then so
has the complex of these flags twisted through their first faces.

## Main results

* `Canon.EndingFlag.exists_exponent_torsion_first`
-/

noncomputable section

open Complex
open Canon.BasedChainComplex (IsSquareZero twist ofFaces)

namespace Canon.EndingFlag

variable {ι : Type*} {lt : ι → ι → Prop} [IsTrans ι lt] {p q : ι → Prop} {m n : ℕ}
  [Fintype {f : EndingFlag lt q m // p f.first}] {V : Type} [LinearOrder V]
  {τ : Type*} [Fintype τ] {deg' : τ → ℕ} {simplex : τ → Finset V}

/-- If the simplices of the flags that start in the set, twisted by exponents, have up to sign a
fixed monomial times `f` as torsion, then so have these flags twisted through their first faces by
exponents that differ from these by a coboundary. -/
theorem exists_exponent_torsion_first {v : ι → V} (hv : Function.Injective v) {dim : ι → ℕ}
    (hdim : ∀ {r s}, lt r s → dim r < dim s)
    (φ : {f : EndingFlag lt q m // p f.first} ≃ τ) (hφ : ∀ r, deg' (φ r) = r.1.deg)
    (hsimplex : ∀ r, simplex (φ r) = Finset.univ.image (v ∘ r.1.seq rfl))
    (G : ι → ι → Fin n → ℤ) (g : τ → τ → Fin n → ℤ)
    (B : {f : EndingFlag lt q m // p f.first} → Fin n → ℤ)
    (hgB : ∀ r s : {f : EndingFlag lt q m // p f.first}, incidence r.1 s.1 ≠ 0 →
      g (φ r) (φ s) = G s.1.first r.1.first + B r - B s)
    {f : (Fin n → ℂ) → ℂ}
    (ha : ∀ u, IsSquareZero deg'
      (twist (fun r s => simplexIncidence (simplex r) (simplex s))
        fun r s => exponentChar u (g r s) : τ → τ → ℂ))
    (hcells : ∃ v : Fin n → ℤ, ∀ u : Fin n → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
      ((ofFaces deg' _ (ha u)).IsAcyclic ↔ f u ≠ 0) ∧
        ∀ h : (ofFaces deg' _ (ha u)).IsAcyclic, ∃ ε : ℤˣ,
          h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f u)
    (hE : ∀ u, IsSquareZero (fun r : {f : EndingFlag lt q m // p f.first} => r.1.deg)
      fun r s => (twist incidence (fun r s => exponentChar u (G s.first r.first)) r.1 s.1 : ℂ)) :
    ∃ v : Fin n → ℤ, ∀ u : Fin n → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
      ((ofFaces _ _ (hE u)).IsAcyclic ↔ f u ≠ 0) ∧ ∀ h : (ofFaces _ _ (hE u)).IsAcyclic,
        ∃ ε : ℤˣ, h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f u := by
  classical
  obtain ⟨η, hη⟩ := exists_sign_simplexIncidence (lt := lt) (q := q) (m := m) hv hdim
  obtain ⟨w, hw⟩ := hcells
  set B' : Fin n → ℤ := ∑ r, (-1 : ℤ) ^ r.1.deg • (-B r) with hB'
  refine ⟨w - 2 • B', fun u hu => ?_⟩
  obtain ⟨hiff, htor⟩ := hw u hu
  obtain ⟨hFiff, ε₁, hF⟩ := BasedChainComplex.exists_sign_torsion_ofFaces (hE u) (ha u) φ hφ
    (fun r => Units.map (Int.castRingHom ℂ : ℤ →* ℂ) (η r.1) * exponentChar u (B r))
    fun r s hrs => by
      simp only [twist, hsimplex, hη r.1 s.1 hrs, Units.val_mul, Int.cast_mul, Units.coe_map,
        MonoidHom.coe_coe, Int.coe_castRingHom]
      by_cases h0 : incidence r.1 s.1 = 0
      · simp [h0]
      rw [hgB r s h0]
      have he : (exponentChar u (G s.1.first r.1.first + B r - B s) : ℂ) * exponentChar u (B s) =
          exponentChar u (G s.1.first r.1.first) * exponentChar u (B r) := by
        rw [← Units.val_mul, ← Units.val_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
          sub_add_cancel]
      have hs2 : ((η s.1 : ℤ) : ℂ) * (η s.1 : ℤ) = 1 := by
        rcases Int.units_eq_one_or (η s.1) with h | h <;> simp [h]
      linear_combination (((η r.1 : ℤ) : ℂ) * (η s.1 : ℤ) * (incidence r.1 s.1 : ℂ) *
        (η s.1 : ℤ)) * he + (((η r.1 : ℤ) : ℂ) * (incidence r.1 s.1 : ℂ) *
        (exponentChar u (G s.1.first r.1.first) : ℂ) * exponentChar u (B r)) * hs2
  refine ⟨hFiff.trans hiff, fun h => ?_⟩
  obtain ⟨ε₂, h₂⟩ := htor (hFiff.1 h)
  set N : ℤˣ := ∏ r : {f : EndingFlag lt q m // p f.first}, η r.1
  refine ⟨ε₁ * N * ε₂, ?_⟩
  have hprod : ∏ r : {f : EndingFlag lt q m // p f.first},
      ((Units.map (Int.castRingHom ℂ : ℤ →* ℂ) (η r.1) * exponentChar u (B r) : ℂˣ) : ℂ) ^
        ((-1 : ℤ) ^ (r.1.deg + 1)) = ((N : ℤ) : ℂ) * exponentChar u B' := by
    rw [hB', ← BasedChainComplex.prod_addChar_zpow (exponentChar u)
      (fun r : {f : EndingFlag lt q m // p f.first} => r.1.deg) fun r => -B r,
      Units.coe_prod, Int.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Units.val_mul, mul_zpow]
    congr 1
    · rcases Int.units_eq_one_or (η r.1) with e | e <;>
        rcases neg_one_pow_eq_or ℤ (r.1.deg + 1) with e' | e' <;> simp [e, e']
    · rw [AddChar.map_neg_eq_inv, Units.val_inv_eq_inv_val, inv_zpow', pow_succ, mul_neg_one]
  have h' := (hF h (hFiff.1 h)).symm.trans h₂
  rw [hprod] at h'
  have hv' : exp (∑ i, ((w - 2 • B') i : ℂ) * u i) * (exponentChar u B' : ℂ) =
      exp (∑ i, (w i : ℂ) * u i) := by
    rw [coe_exponentChar, ← exp_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact congrArg exp (Finset.sum_congr rfl fun i _ => by simp; ring)
  rw [← hv'] at h'
  have hsq : ∀ z : ℤˣ, ((z : ℤ) : ℂ) * ((z : ℤ) : ℂ) = 1 := fun z => by
    rcases Int.units_eq_one_or z with rfl | rfl <;> simp
  simp only [Units.val_mul, Int.cast_mul]
  refine mul_right_cancel₀ (Units.ne_zero (exponentChar u B')) ?_
  linear_combination (((ε₁ : ℤ) : ℂ) * (N : ℤ)) * h' -
    (h.torsion * (exponentChar u B' : ℂ)) * (((N : ℤ) : ℂ) * (N : ℤ) * hsq ε₁ + hsq N)

end Canon.EndingFlag
