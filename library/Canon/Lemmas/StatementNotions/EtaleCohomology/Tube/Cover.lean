import Canon.Lemmas.StatementNotions.EtaleCohomology.Dedekind
import Canon.Lemmas.StatementNotions.EtaleCohomology.IdealClass
import Canon.Lemmas.StatementNotions.EtaleCohomology.Tube.Local

/-!
# Fractions that are powers on a cover

Let `R` be a normal domain with fraction field `F` and `S` an étale cover. If a fraction `f` becomes
an `N`-th power over `S`, its divisor is divisible by `N`: the element `1` is a sum of products
`b * b'` with `b ^ N * f` and `b' ^ N * f⁻¹` in `R`.

## Main result

* `EtaleTube.one_mem_span_rootProducts`.
-/

open TensorProduct Algebra.TensorProduct StatementNotions.EtaleCohomology

namespace StatementNotions.EtaleTube

variable {R S F : Type*} [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F] [CommRing S]
  [Algebra R S]

/-- A fraction that lies in a faithfully flat algebra lies in the domain. -/
theorem mem_range_of_tmul_eq [IsDomain R] [Module.FaithfullyFlat R S] {g : F} {s : S}
    (h : g ⊗ₜ[R] (1 : S) = 1 ⊗ₜ s) : g ∈ (algebraMap R F).range := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := R) g
  have hq0 : algebraMap R F q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
  have hp : algebraMap R S p = algebraMap R S q * s :=
    includeRight_injective (A := F) (IsFractionRing.injective R F) (by
      rw [map_mul, AlgHom.commutes, AlgHom.commutes, algebraMap_apply, algebraMap_apply,
        includeRight_apply, ← h, tmul_mul_tmul, mul_one, mul_div_cancel₀ _ hq0])
  have hpq : p ∈ Ideal.span {q} := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) (Ideal.span {q}), Ideal.mem_comap, hp,
      Ideal.map_span, Set.image_singleton]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hpq
  exact ⟨r, by rw [map_mul, mul_div_cancel_left₀ _ hq0]⟩

/-- A smooth algebra over a normal domain has all roots of unity of its base change to the fraction
field. -/
theorem exists_one_tmul_eq_of_pow_eq_one [IsIntegrallyClosed R] [Algebra.Smooth R S] {N : ℕ}
    (hN : N ≠ 0) {v : F ⊗[R] S} (hv : v ^ N = 1) : ∃ z : S, 1 ⊗ₜ z = v :=
  exists_one_tmul_eq_of_isIntegralElem ⟨Polynomial.X ^ N - Polynomial.C 1,
    Polynomial.monic_X_pow_sub_C 1 hN, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_one, hv, sub_self]⟩

/-- If a fraction `f` is the `N`-th power of `w` over a cover, some multiple `c * w` generates the
extension of an ideal, and the `N`-th powers of the elements of this ideal, divided by `c`, are
multiples of `f`. -/
theorem exists_map_eq_span_of_pow_eq [IsDomain R] [IsIntegrallyClosed R] [Algebra.Etale R S]
    [Module.FaithfullyFlat R S] {N : ℕ} (hN : N ≠ 0) {f : F} (hf : f ≠ 0) {w w' : F ⊗[R] S}
    (hw : w ^ N = f ⊗ₜ 1) (hww' : w * w' = 1) :
    ∃ (c : R) (I : Ideal R) (u : S), c ≠ 0 ∧ 1 ⊗ₜ u = c • w ∧
      I.map (algebraMap R S) = Ideal.span {u} ∧
      ∀ x ∈ I, (algebraMap R F x / algebraMap R F c) ^ N * f⁻¹ ∈ (algebraMap R F).range := by
  obtain ⟨⟨u, c⟩, hu⟩ := IsLocalizedModule.surj (nonZeroDivisors R) (TensorProduct.mk R F S 1) w
  replace hu : 1 ⊗ₜ u = (c : R) • w := hu.symm
  let p : F ⊗[R] S →ₐ[R] F ⊗[R] (S ⊗[R] S) := map (AlgHom.id R F) (includeLeft : S →ₐ[R] S ⊗[R] S)
  let q : F ⊗[R] S →ₐ[R] F ⊗[R] (S ⊗[R] S) := map (AlgHom.id R F) (includeRight : S →ₐ[R] S ⊗[R] S)
  -- the two pull-backs of `w` differ by a root of unity of `S ⊗ S`
  have : Algebra.Etale R (S ⊗[R] S) := .comp R S _
  have hpf (r : F) : p (r ⊗ₜ 1) = q (r ⊗ₜ 1) := by simp [p, q]
  have hpq : p w ^ N = q w ^ N := by rw [← map_pow, ← map_pow, hw, hpf]
  have hqw : q w * q w' = 1 := by rw [← map_mul, hww', map_one]
  obtain ⟨z, hz⟩ := exists_one_tmul_eq_of_pow_eq_one (R := R) hN
    (by rw [mul_pow, hpq, ← mul_pow, hqw, one_pow] : (p w * q w') ^ N = 1)
  have hzu : z * (includeRight : S →ₐ[R] S ⊗[R] S) u = (includeLeft : S →ₐ[R] S ⊗[R] S) u := by
    refine includeRight_injective (A := F) (IsFractionRing.injective R F) ?_
    have h1 : p (1 ⊗ₜ u) = 1 ⊗ₜ (includeLeft : S →ₐ[R] S ⊗[R] S) u := by simp [p]
    have h2 : q (1 ⊗ₜ u) = 1 ⊗ₜ (includeRight : S →ₐ[R] S ⊗[R] S) u := by simp [q]
    rw [map_mul, includeRight_apply, hz, includeRight_apply, ← h2]
    refine Eq.trans ?_ h1
    rw [hu, map_smul, map_smul, mul_smul_comm, mul_assoc, mul_comm (q w'), hqw,
      mul_one]
  refine ⟨c, _, u, nonZeroDivisors.ne_zero c.2, hu, map_comap_algebraMap_of_map_le ?_, ?_⟩
  · rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_singleton'.2 ⟨z, hzu⟩
  · intro x hx
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hx
    let i : S →ₐ[R] F ⊗[R] S := includeRight
    let j : F →ₐ[R] F ⊗[R] S := includeLeft
    have hc : algebraMap R F c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors c.2
    have h1 : j (algebraMap R F x) = i s * (j (algebraMap R F c) * w) := by
      rw [j.commutes, j.commutes, ← Algebra.smul_def, ← hu]
      refine Eq.trans ?_ (map_mul i s u)
      rw [hs, i.commutes]
    have h2 : j (algebraMap R F x / algebraMap R F c) = i s * w := by
      rw [div_eq_mul_inv, map_mul, h1]
      have h3 : j (algebraMap R F c) * j (algebraMap R F c)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hc, map_one]
      linear_combination (i s * w) * h3
    refine mem_range_of_tmul_eq (s := s ^ N) (?_ : j _ = i _)
    have h4 : j f * j f⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hf, map_one]
    rw [map_mul, map_pow, h2, mul_pow, show w ^ N = j f from hw, map_pow]
    linear_combination (i s) ^ N * h4

/-- If a fraction `f` of a normal domain is an `N`-th power over an étale cover, its divisor is
divisible by `N`. -/
theorem one_mem_span_rootProducts [IsDomain R] [IsIntegrallyClosed R] [Algebra.Etale R S]
    [Module.FaithfullyFlat R S] {N : ℕ} (hN : N ≠ 0) {f : F} (hf : f ≠ 0) {w : F ⊗[R] S}
    (hw : w ^ N = f ⊗ₜ 1) : 1 ∈ Submodule.span R (rootProducts R N f) := by
  let j : F →ₐ[R] F ⊗[R] S := includeLeft
  have hjf : j f * j f⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hf, map_one]
  obtain ⟨w', hww'⟩ : ∃ w', w * w' = 1 :=
    ((isUnit_pow_iff hN).1 (hw ▸ IsUnit.of_mul_eq_one _ hjf)).exists_right_inv
  have hw' : w' ^ N = j f⁻¹ := by
    have h : j f * w' ^ N = 1 := by rw [← show w ^ N = j f from hw, ← mul_pow, hww', one_pow]
    linear_combination j f⁻¹ * h - w' ^ N * hjf
  obtain ⟨c, I, u, hc, hu, hI, hIf⟩ := exists_map_eq_span_of_pow_eq hN hf hw hww'
  obtain ⟨c', I', u', hc', hu', hI', hIf'⟩ := exists_map_eq_span_of_pow_eq hN (inv_ne_zero hf) hw'
    (mul_comm w w' ▸ hww')
  -- the product of the two ideals is generated by `c * c'`
  have huu : u * u' = algebraMap R S (c * c') :=
    includeRight_injective (A := F) (IsFractionRing.injective R F) (by
      rw [map_mul, includeRight_apply, includeRight_apply, hu, hu', smul_mul_smul_comm, hww',
        AlgHom.commutes, Algebra.algebraMap_eq_smul_one])
  have hcc : c * c' ∈ I * I' := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) (I * I'), Ideal.mem_comap,
      Ideal.map_mul, hI, hI', Ideal.span_singleton_mul_span_singleton, huu]
    exact Ideal.mem_span_singleton_self _
  have h (y : R) (hy : y ∈ I * I') : algebraMap R F y / (algebraMap R F c * algebraMap R F c') ∈
      Submodule.span R (rootProducts R N f) := by
    induction hy using Submodule.mul_induction_on' with
    | mem_mul_mem x hx x' hx' =>
      refine Submodule.subset_span ⟨_, _, ?_, inv_inv f ▸ hIf' x' hx', hIf x hx⟩
      rw [map_mul, mul_comm, mul_comm (algebraMap R F c), mul_div_mul_comm]
    | add x _ y _ hx hy =>
      rw [map_add, add_div]
      exact add_mem hx hy
  have h1 := h _ hcc
  rwa [map_mul, div_self] at h1
  simp [hc, hc']

end StatementNotions.EtaleTube
