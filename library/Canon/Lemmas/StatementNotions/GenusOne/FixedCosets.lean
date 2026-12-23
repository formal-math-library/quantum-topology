import Canon.Lemmas.StatementNotions.CommutingPairs.FiniteOrderDensity
import Canon.Lemmas.StatementNotions.GenusOne.RootCount

/-!
# Commuting pairs in a torus and its normaliser

A point `m` of the normaliser of a torus acts on the characters `Λ` by an automorphism `v`.  Let `a`
be the quotient of `Λ` on which `v` is trivial, as in `exists_fixedQuotient`: it gives the subtorus
that `m` fixes.  Up to conjugation with the torus, a commuting pair of a point of the torus and a
point of the coset of `m` lies in the cosets of this subtorus by a point of finite order and by `m`.

## Main results

* `StatementNotions.GenusOne.finite_torsion`: a torus has finitely many points of a given order.
* `StatementNotions.GenusOne.exists_conj_coset`: the pairs, up to conjugation.
-/

noncomputable section

open AddMonoidAlgebra AffineGroup StatementNotions.CommutingPairs
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

variable {Λ X : Type} [AddCommGroup Λ] [AddCommGroup X] [Module.Free ℤ Λ]

variable (Λ) in
/-- A torus has finitely many points whose order divides a given number. -/
theorem finite_torsion [Module.Finite ℤ Λ] {N : ℕ} (hN : N ≠ 0) :
    Finite {c : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ // c ^ N = 1} := by
  have h (c : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ) (x) :
      (torusCharacter c (.ofAdd x) : ℂ) = characterValue x c := rfl
  have : Finite {c : Multiplicative Λ →* ℂˣ // c ^ N = 1} := Nat.finite_of_card_ne_zero
    (by rw [card_root hN]; exact pow_ne_zero _ hN)
  refine .of_injective (fun c => (⟨torusCharacter c.1, MonoidHom.ext fun x => Units.ext ?_⟩ :
    {c : Multiplicative Λ →* ℂˣ // c ^ N = 1})) fun c d hcd => Subtype.ext ?_
  · change (torusCharacter c.1 (.ofAdd x.toAdd) : ℂ) ^ N = 1
    rw [h, ← map_pow, c.2, map_one]
  · exact ext_characterValue fun x => congrArg (fun c => (c.1 (.ofAdd x) : ℂ)) hcd

omit [Module.Free ℤ Λ] in
/-- The values of the points of a subtorus. -/
theorem characterValue_mapDomain {a : Λ →+ X} (s : Points ℂ (AddMonoidAlgebra ℂ X) ℂ) (x : Λ) :
    characterValue x (torusPoints (mapDomainBialgHom ℂ a) s) = characterValue (a x) s :=
  congrArg s.hom (mapDomain_single ..)

variable {a : Λ →+ X} {v : Λ ≃ₗ[ℤ] Λ}
  (h : ∀ c : Λ →+ ℂ, ∃ (u : Λ →+ ℂ) (s : X →+ ℂ), ∀ x, c x = u (v x) - u x + s (a x))
include h

/-- A point that `v` fixes lies in the coset of the fixed subtorus by a point of finite order. -/
theorem exists_pow_eq_one_mul {N : ℕ} (hv : v ^ N = 1) (hav : ∀ x, a (v x) = a x)
    {σ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ}
    (hσ : ∀ x, characterValue (v x) σ = characterValue x σ) :
    ∃ c s, c ^ N = 1 ∧ σ = c * torusPoints (mapDomainBialgHom ℂ a) s := by
  obtain ⟨l, hl⟩ := exists_exp_eq_characterValue σ
  obtain ⟨u, s, hus⟩ := h l
  obtain ⟨c, hc⟩ := exists_characterValue_eq_exp (u.comp (v : Λ →+ Λ) - u)
  obtain ⟨s', hs'⟩ := exists_characterValue_eq_exp s
  have h1 : σ = c * torusPoints (mapDomainBialgHom ℂ a) s' := ext_characterValue fun x => by
    rw [map_mul, characterValue_mapDomain, hl, hc, hs', ← Complex.exp_add, hus]
    rfl
  have h2 (x) : characterValue (v x) c = characterValue x c := by
    have h3 := hσ x
    rw [h1, map_mul, map_mul, characterValue_mapDomain, characterValue_mapDomain, hav, hs'] at h3
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) h3
  have h3 (k : ℕ) (x) : characterValue ((v ^ k) x) c = characterValue x c := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, h2, ih]
  refine ⟨c, s', ext_characterValue fun x => ?_, h1⟩
  have h4 : ∑ k ∈ Finset.range N, (u.comp (v : Λ →+ Λ) - u) ((v ^ k) x) = 0 := by
    have h5 := Finset.sum_range_sub (fun k => u ((v ^ k) x)) N
    rw [hv, pow_zero, sub_self] at h5
    rw [← h5]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ', LinearEquiv.mul_apply]
    rfl
  rw [map_pow, map_one, ← Complex.exp_zero, ← h4, Complex.exp_sum]
  simp only [← hc, h3, Finset.prod_const, Finset.card_range]

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}
  {m : Points ℂ H ℂ} (hm : ∀ l : Λ →+ ℂ, PointDerivation.adjoint m.hom (torusLie φ₀ l) =
    torusLie φ₀ (l.comp (v : Λ →+ Λ)))
include hm

omit h in
/-- The points of the torus that commute with `m` are fixed by `v`. -/
theorem characterValue_eq_of_commute (hφ₀ : Function.Surjective φ₀)
    {σ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ} (hσ : Commute (torusPoints φ₀ σ) m) (x : Λ) :
    characterValue (v x) σ = characterValue x σ := by
  obtain ⟨l, hl⟩ := exists_exp_eq_characterValue σ
  obtain ⟨σ', hσ'⟩ := exists_characterValue_eq_exp (l.comp (v : Λ →+ Λ))
  have h : σ = σ' := torusPoints_injective hφ₀ (by
    rw [← conj_torusPoints_eq (hm l) hl hσ', ← hσ.eq, mul_inv_cancel_right])
  exact (hl (v x)).trans (by rw [h, hσ']; rfl)

/-- A point of the coset of `m` by the torus is conjugate to one of its coset by the fixed
subtorus. -/
theorem exists_conj_mul_torusPoints (w : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ) : ∃ z t,
    torusPoints φ₀ z * (m * torusPoints φ₀ w) * (torusPoints φ₀ z)⁻¹ =
      m * torusPoints φ₀ (torusPoints (mapDomainBialgHom ℂ a) t) := by
  obtain ⟨l, hl⟩ := exists_exp_eq_characterValue w
  obtain ⟨u, t, hut⟩ := h l
  obtain ⟨y, hy⟩ := exists_characterValue_eq_exp u
  obtain ⟨z, hz⟩ := exists_characterValue_eq_exp (u.comp (v : Λ →+ Λ))
  obtain ⟨t', ht'⟩ := exists_characterValue_eq_exp t
  have h1 : torusPoints φ₀ z * m = m * torusPoints φ₀ y := by
    rw [← conj_torusPoints_eq (hm u) hy hz, inv_mul_cancel_right]
  have h2 : y * w = torusPoints (mapDomainBialgHom ℂ a) t' * z := ext_characterValue fun x => by
    rw [map_mul, map_mul, characterValue_mapDomain, hy, hl, hz, ht', ← Complex.exp_add,
      ← Complex.exp_add, hut]
    congr 1
    change _ = _ + u (v x)
    ring
  refine ⟨z, t', mul_inv_eq_of_eq_mul ?_⟩
  rw [← mul_assoc, h1, mul_assoc, mul_assoc, ← map_mul, ← map_mul, h2]

/-- **Commuting pairs in a torus and its normaliser**, up to conjugation with the torus. -/
theorem exists_conj_coset {N : ℕ} (hφ₀ : Function.Surjective φ₀) (hv : v ^ N = 1)
    (hav : ∀ x, a (v x) = a x) {σ w : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ}
    (hσ : Commute (torusPoints φ₀ σ) (m * torusPoints φ₀ w)) :
    Commute (torusPoints φ₀ σ) m ∧ ∃ c s z t, c ^ N = 1 ∧
      σ = c * torusPoints (mapDomainBialgHom ℂ a) s ∧
      torusPoints φ₀ z * (m * torusPoints φ₀ w) * (torusPoints φ₀ z)⁻¹ =
        m * torusPoints φ₀ (torusPoints (mapDomainBialgHom ℂ a) t) := by
  have hσm : Commute (torusPoints φ₀ σ) m := by
    have h := hσ.mul_right ((commute_torus σ w⁻¹).map (torusPoints φ₀))
    rwa [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at h
  obtain ⟨c, s, hc, hs⟩ :=
    exists_pow_eq_one_mul h hv hav (characterValue_eq_of_commute hm hφ₀ hσm)
  obtain ⟨z, t, hz⟩ := exists_conj_mul_torusPoints h hm w
  exact ⟨hσm, c, s, z, t, hc, hs, hz⟩

end StatementNotions.GenusOne

end
