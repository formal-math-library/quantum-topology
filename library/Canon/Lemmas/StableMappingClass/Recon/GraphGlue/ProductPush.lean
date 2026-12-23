/-
Push-forwards along products of maps.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.Kunneth

/-!
# Push-forward along a product of two maps

Push-forward along a product of two maps takes a cross product to the cross product of the
push-forwards, when the integrals over the second factors kill the classes of odd degree: then a
push-forward changes the degrees that count by even numbers, and the signs agree.

## Main results

* `apply_pairClass_mul`: the integral of a product of cross products.
* `isPushforward_prodMap`: the push-forward.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {X X' Y Y' : Type 1} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  [TopologicalSpace Y']

/-- **The integral of a product of cross products**: only the parts of the second class with the
parity of the fourth count, so one sign appears. -/
theorem apply_pairClass_mul {I : ComplexCohomology X →ₗ[ℂ] ℂ}
    {I' : ComplexCohomology X' →ₗ[ℂ] ℂ} {Q : ComplexCohomology (X × X') →ₗ[ℂ] ℂ}
    (hQ : ∀ u w, Q (pairClass u w) = I u * I' w)
    (hI' : ∀ k, Odd k → ∀ y, IsPureDegree k y → I' y = 0) (x : ComplexCohomology X)
    (x' : ComplexCohomology X') {p q : ℕ} {c : ComplexCohomology X} {c' : ComplexCohomology X'}
    (hc : IsPureDegree p c) (hc' : IsPureDegree q c') :
    Q (pairClass x x' * pairClass c c') = (-1 : ℂ) ^ (p * q) * (I (x * c) * I' (x' * c')) := by
  obtain ⟨s, hs⟩ := exists_sum_degreePart x'
  rw [hs, pairClass, map_sum, Finset.mul_sum, Finset.sum_mul, map_sum, Finset.sum_mul, map_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr := isPureDegree_degreePart r x'
  have e : ComplexCohomology.pullback (ContinuousMap.fst : C(X × X', X)) x *
      ComplexCohomology.pullback (ContinuousMap.snd : C(X × X', X')) (degreePart X' r x') *
        pairClass c c' =
      (-1 : ℂ) ^ (r * p) • pairClass (x * c) (degreePart X' r x' * c') := by
    simp only [pairClass, map_mul, mul_assoc]
    rw [← mul_assoc _ _ (ComplexCohomology.pullback _ c'),
      mul_comm_of_isPureDegree (hr.pullback _) (hc.pullback _), smul_mul_assoc, mul_smul_comm,
      mul_assoc]
  rw [e, map_smul, hQ, smul_eq_mul]
  rcases Nat.even_or_odd (r + q) with h | h
  · have hsign : (-1 : ℂ) ^ (r * p) = (-1 : ℂ) ^ (p * q) := by
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := p * q)]
      congr 1
      rw [mul_comm r p, Nat.mul_mod, Nat.mul_mod p q]
      have := Nat.even_iff.1 h
      rw [Nat.add_mod] at this
      congr 2
      omega
    rw [hsign]
  · rw [hI' _ h _ (hr.mul hc')]
    ring

/-- **Push-forward along a product of two maps.** -/
theorem isPushforward_prodMap
    (hY : ∀ k, FiniteDimensional ℂ (singularCohomologyB ℂ Y ℂ k)) {f : C(X, Y)} {f' : C(X', Y')}
    {I : ComplexCohomology X →ₗ[ℂ] ℂ} {I' : ComplexCohomology X' →ₗ[ℂ] ℂ}
    {J : ComplexCohomology Y →ₗ[ℂ] ℂ} {J' : ComplexCohomology Y' →ₗ[ℂ] ℂ}
    {Q : ComplexCohomology (X × X') →ₗ[ℂ] ℂ} {R : ComplexCohomology (Y × Y') →ₗ[ℂ] ℂ}
    (hQ : ∀ u w, Q (pairClass u w) = I u * I' w) (hR : ∀ u w, R (pairClass u w) = J u * J' w)
    (hI' : ∀ k, Odd k → ∀ y, IsPureDegree k y → I' y = 0)
    (hJ' : ∀ k, Odd k → ∀ y, IsPureDegree k y → J' y = 0)
    {a : ComplexCohomology X} {a' : ComplexCohomology X'} {b : ComplexCohomology Y}
    {b' : ComplexCohomology Y'} (h : IsPushforward f I J a b)
    (h' : IsPushforward f' I' J' a' b') :
    IsPushforward (f.prodMap f') Q R (pairClass a a') (pairClass b b') := by
  intro γ
  induction mem_span_pairClass hY γ using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, c', p, q, hc, hc', rfl⟩ := hz
    have hpull : ComplexCohomology.pullback (f.prodMap f') (pairClass c c') =
        pairClass (ComplexCohomology.pullback f c) (ComplexCohomology.pullback f' c') := by
      simp only [pairClass, map_mul, singularCohomologyRingMap_map]
      rfl
    rw [hpull, apply_pairClass_mul hQ hI' a a' (hc.pullback f) (hc'.pullback f'),
      apply_pairClass_mul hR hJ' b b' hc hc', h c, h' c']
  | zero => simp
  | add y z _ _ hy hz => simp only [mul_add, map_add, hy, hz]
  | smul t y _ hy => simp only [mul_smul_comm, map_smul, hy]

end StableMappingClass.Recon
