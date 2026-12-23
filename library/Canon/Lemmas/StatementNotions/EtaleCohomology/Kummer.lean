/-
Kummer theory of normal domains.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Dedekind
import Canon.Lemmas.StatementNotions.EtaleCohomology.IdealClass
import Canon.Lemmas.StatementNotions.EtaleCohomology.Torsion

/-!
# Kummer theory of normal domains

Let `R` be a normal domain with fraction field `F`, and `N` an invertible integer. A class of the
first cohomology of `N`-th roots of unity over `R` comes from an element of `F` that becomes an
`N`-th power on an étale cover of `R`. So the cohomology vanishes if all these elements are `N`-th
powers.

## Main results

* `EtaleCohomology.UnitsResolution.exists_torsion_d_eq_of_pow`: vanishing of the first cohomology.
-/

universe u

open Polynomial TensorProduct Algebra.TensorProduct

namespace StatementNotions.EtaleCohomology

/-- **Kummer theory of a normal domain** `R`: if every element of the fraction field `F` that
becomes an `N`-th power on an étale cover is an `N`-th power, then the first cohomology of `N`-th
roots of unity over `R` vanishes. -/
theorem UnitsResolution.exists_torsion_d_eq_of_pow {k : Type u} [CommRing k] (J : UnitsResolution k)
    {R F : Type u} [CommRing R] [IsIntegrallyClosed R] [Field F] [Algebra k R]
    [Algebra k F] [Algebra R F] [IsScalarTower k R F] [IsFractionRing R F]
    (hF : ∀ a : J.obj 1 F, J.d 1 F a = 0 → ∃ b, J.d 0 F b = a) {N : ℕ} (hN0 : N ≠ 0)
    (hN : IsUnit (N : R))
    (hR : ∀ f : F, f ≠ 0 → ∀ (S : Type u) [CommRing S] [Algebra R S] [Algebra.Etale R S]
      [Module.FaithfullyFlat R S] (w : F ⊗[R] S), w ^ N = f ⊗ₜ 1 → ∃ g, g ^ N = f)
    {a : J.obj 1 R} (hNa : N • a = 0) (ha : J.d 1 R a = 0) : ∃ r, N • r = 0 ∧ J.d 0 R r = a := by
  obtain ⟨b, hb⟩ := hF (J.map 1 (IsScalarTower.toAlgHom k R F) a) (by
    rw [J.d_map, ha, map_zero])
  obtain ⟨f, hf⟩ := (J.d_eq_zero_iff (N • b)).1 (by rw [map_nsmul, hb, ← map_nsmul, hNa, map_zero])
  obtain ⟨f, rfl⟩ := Additive.ofMul.surjective f
  obtain ⟨S, _, _, _, _, _, _, s, hNs, hs⟩ := J.exists_cover_torsion hN0 hN hNa ha
  let i : S →ₐ[k] F ⊗[R] S := (includeRight : S →ₐ[R] F ⊗[R] S).restrictScalars k
  let j : F →ₐ[k] F ⊗[R] S := includeLeft
  have hi : Function.Injective i := includeRight_injective (IsFractionRing.injective R F)
  obtain ⟨w, hw⟩ := (J.d_eq_zero_iff (J.map 0 i s - J.map 0 j b)).1 (by
    have h : i.comp (IsScalarTower.toAlgHom k R S) = j.comp (IsScalarTower.toAlgHom k R F) := by
      ext r
      simp [i, j, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    rw [map_sub, J.d_map, J.d_map, hs, hb, ← J.map_comp, ← J.map_comp, h, sub_self])
  obtain ⟨w, rfl⟩ := Additive.ofMul.surjective w
  -- the `N`-th power of the difference is the inverse of `f`
  have hwf : w ^ N * Units.map (j : F →* F ⊗[R] S) f = 1 := by
    have h := congrArg (N • ·) hw
    simp only [smul_sub, ← map_nsmul, hNs, ← hf, map_zero, zero_sub] at h
    refine congrArg Additive.toMul ((map_eq_zero_iff _ (J.ε_injective _)).1 (?_ :
      J.ε _ (N • .ofMul w + .ofMul (Units.map (j : F →* F ⊗[R] S) f)) = 0))
    rw [map_add, ← J.map_ε, h, neg_add_cancel]
  obtain ⟨g, hg⟩ := hR f f.ne_zero S (w⁻¹ : (F ⊗[R] S)ˣ) (by
    rw [← Units.val_pow_eq_pow_val, inv_pow, inv_eq_of_mul_eq_one_right hwf]
    rfl)
  have hg0 : g ≠ 0 := fun h => f.ne_zero (by rw [← hg, h, zero_pow hN0])
  let γ : Fˣ := Units.mk0 g hg0
  -- so the difference is a root of unity up to an element of `F`
  let v : (F ⊗[R] S)ˣ := w * Units.map (j : F →* F ⊗[R] S) γ
  have hv : v ^ N = 1 := by
    rw [mul_pow, ← map_pow, show γ ^ N = f from Units.ext hg, hwf]
  obtain ⟨z, hz⟩ := exists_one_tmul_eq_of_isIntegralElem (v := (v : F ⊗[R] S))
    ⟨X ^ N - 1, monic_X_pow_sub_C 1 hN0, by
      simp [← Units.val_pow_eq_pow_val, hv]⟩
  have hzN : z ^ N = 1 := hi (by
    rw [map_pow, show i z = v from hz, ← Units.val_pow_eq_pow_val, hv, Units.val_one, map_one])
  let ζ : Sˣ := Units.ofPowEqOne z N hzN hN0
  obtain ⟨r, hr⟩ := J.exists_map_eq_of_generic (F := F) (s := s - J.ε S (.ofMul ζ)) (a := a)
    (b := b - J.ε F (.ofMul γ)) (by
      rw [map_sub, hs, (J.d_eq_zero_iff _).2 ⟨_, rfl⟩, sub_zero]) (by
      change J.map 0 i _ = J.map 0 j _
      rw [map_sub, map_sub, J.map_ε, J.map_ε,
        show Units.map (i : S →* F ⊗[R] S) ζ = v from Units.ext hz, ofMul_mul, map_add, hw]
      abel)
  refine ⟨r, J.map_algebraMap_injective 0 (S := S) ?_, J.map_algebraMap_injective 1 (S := S) ?_⟩
  · rw [map_nsmul, hr, smul_sub, hNs, ← map_nsmul, ← ofMul_pow, Units.pow_ofPowEqOne, ofMul_one,
      map_zero, map_zero, sub_zero]
  · rw [← J.d_map, hr, map_sub, hs, (J.d_eq_zero_iff _).2 ⟨_, rfl⟩, sub_zero]

end StatementNotions.EtaleCohomology
