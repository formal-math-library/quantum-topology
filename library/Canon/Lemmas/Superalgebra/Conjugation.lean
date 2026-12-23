import Canon.Lemmas.Superalgebra.CliffordTwo
import Canon.Lemmas.Superalgebra.GradedSimpleDichotomy

/-!
# Automorphisms of central simple superalgebras

An automorphism `σ` of a central simple superalgebra `A` gives an invertible bimodule: the algebra
`A` with its left action composed with `σ`.  If `σ` is conjugation by an invertible element of
degree `i`, by the sign rule, this bimodule is `A` with the parity shifted by `i`.

* `AdditionalLemmas.IsConjugation.unique`: the degree is unique.
* `AdditionalLemmas.isConjugation_parityAlgHom_of_odd_central`,
  `AdditionalLemmas.isConjugation_parityAlgHom_of_isomorphic`: the degree of the parity automorphism is
  odd if an odd element is central, and even for the endomorphisms of a super vector space.
* `AdditionalLemmas.isConjugation_comm_clifford`: the exchange of the two factors of
  `Cliff(1) ⊗ Cliff(1)` is odd.
-/

universe u

open scoped TensorProduct
open BrauerWall

namespace AdditionalLemmas

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A]

/-- The function `σ` on a superalgebra is conjugation by an invertible element of degree `i`, by the
sign rule. -/
def IsConjugation (𝒜 : ZMod 2 → Submodule k A) (i : ZMod 2) (σ : A → A) : Prop :=
  ∃ u ∈ 𝒜 i, ∃ v ∈ 𝒜 i, u * v = 1 ∧ v * u = 1 ∧
    ∀ j, ∀ a ∈ 𝒜 j, σ a * u = (-1 : k) ^ (i.val * j.val) • (u * a)

/-- The degree of a conjugation is unique. -/
theorem IsConjugation.unique {𝒜 : ZMod 2 → Submodule k A} [GradedAlgebra 𝒜]
    (h𝒜 : IsCentralSimple 𝒜) {i j : ZMod 2} {σ : A → A} (h : IsConjugation 𝒜 i σ)
    (h' : IsConjugation 𝒜 j σ) : i = j := by
  by_contra hij
  obtain ⟨u, hu, v, hv, huv, hvu, hσ⟩ := h
  obtain ⟨u', hu', v', hv', huv', hvu', hσ'⟩ := h'
  have h1 : i + j = 1 := (show ∀ i j : ZMod 2, i ≠ j → i + j = 1 by decide) i j hij
  have hz : v * u' ∈ 𝒜 1 := h1 ▸ SetLike.mul_mem_graded hv hu'
  have hs (l : ZMod 2) : (-1 : k) ^ (i.val * l.val) * (-1) ^ (j.val * l.val) =
      (-1) ^ ((1 : ZMod 2).val * l.val) := by
    rw [← pow_add]
    have h2 : ∀ i j l : ZMod 2, i + j = 1 →
        i.val * l.val + j.val * l.val = (1 : ZMod 2).val * l.val := by decide
    rw [h2 i j l h1]
  have hs' (i l : ZMod 2) : (-1 : k) ^ (i.val * l.val) * (-1) ^ (i.val * l.val) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hc (l : ZMod 2) (a : A) (ha : a ∈ 𝒜 l) :
      v * u' * a = (-1 : k) ^ ((1 : ZMod 2).val * l.val) • (a * (v * u')) := by
    have e1 : u' * a = (-1 : k) ^ (j.val * l.val) • (σ a * u') := by
      rw [hσ' l a ha, smul_smul, hs', one_smul]
    have e2 : v * σ a = (-1 : k) ^ (i.val * l.val) • (a * v) := by
      have h3 : σ a = (-1 : k) ^ (i.val * l.val) • (u * a * v) := by
        rw [← smul_mul_assoc, ← hσ l a ha, mul_assoc, huv, mul_one]
      rw [h3, mul_smul_comm, ← mul_assoc, ← mul_assoc, hvu, one_mul]
    rw [mul_assoc, e1, mul_smul_comm, ← mul_assoc, e2, smul_mul_assoc, smul_smul, mul_comm,
      hs, mul_assoc]
  obtain ⟨c, hc'⟩ := h𝒜.2.2.2 1 _ hz hc
  have h0 : v * u' = 0 := by
    have h4 : v * u' ∈ 𝒜 0 := hc' ▸ SetLike.algebraMap_mem_graded 𝒜 c
    by_contra h5
    exact absurd (DirectSum.degree_eq_of_mem_mem 𝒜 h4 hz h5) (by decide)
  have h6 : (1 : A) = 0 := by
    calc (1 : A) = v * u' * (v' * u) := by
          rw [mul_assoc, ← mul_assoc u', huv', one_mul, hvu]
      _ = 0 := by rw [h0, zero_mul]
  have := h𝒜.nontrivial
  exact one_ne_zero h6

/-- The parity automorphism is conjugation by an odd element that commutes with every element. -/
theorem isConjugation_parityAlgHom_of_odd_central {𝒜 : ZMod 2 → Submodule k A} [GradedAlgebra 𝒜]
    {u : A} (hu : u ∈ 𝒜 1) (huu : u * u = 1) (hc : ∀ a, u * a = a * u) :
    IsConjugation 𝒜 1 (Algebra.parityAlgHom 𝒜) := by
  refine ⟨u, hu, u, hu, huu, huu, fun j a ha => ?_⟩
  rw [Algebra.parityAlgHom_of_mem 𝒜 ha, hc]
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j
  · simp
  · simp [ZMod.val_one]

/-- The parity automorphism of the endomorphisms of a super vector space is conjugation by an even
element. -/
theorem isConjugation_parityAlgHom_of_isomorphic {𝒜 : ZMod 2 → Submodule k A} [GradedAlgebra 𝒜]
    {V : Type u} [AddCommGroup V] [Module k V] {𝒱 : ZMod 2 → Submodule k V}
    [DirectSum.Decomposition 𝒱] (h : GradedAlgebra.Isomorphic 𝒜 (endGrading 𝒱)) :
    IsConjugation 𝒜 0 (Algebra.parityAlgHom 𝒜) := by
  obtain ⟨φ, hφ⟩ := h
  have hu : φ.symm (parityPow 𝒱 1) ∈ 𝒜 0 :=
    GradedTensorProduct.symm_mem 𝒜 (endGrading 𝒱) φ hφ 0 _ (parityPow_mem_endGrading 𝒱 1)
  have huu : φ.symm (parityPow 𝒱 1) * φ.symm (parityPow 𝒱 1) = 1 := by
    rw [← map_mul, parityPow_mul_self, map_one]
  refine ⟨_, hu, _, hu, huu, huu, fun j a ha => φ.injective ?_⟩
  rw [Algebra.parityAlgHom_of_mem 𝒜 ha]
  obtain rfl | rfl := eq_zero_or_eq_one j
  · simp [mul_parityPow 𝒱 (hφ 0 a ha) 1]
  · simp [mul_parityPow 𝒱 (hφ 1 a ha) 1]

/-- An automorphism that exchanges two anticommuting odd generators, whose squares are the unit, is
conjugation by an odd element. -/
theorem isConjugation_of_exchange (h2 : (2 : k) ≠ 0) (𝒜 : ZMod 2 → Submodule k A) {x y : A}
    (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) (hxx : x * x = 1) (hyy : y * y = 1) (hyx : y * x = -(x * y))
    (h0 : ∀ a ∈ 𝒜 0, ∃ c d : k, c • 1 + d • (x * y) = a)
    (h1 : ∀ a ∈ 𝒜 1, ∃ c d : k, c • x + d • y = a) (σ : A →ₐ[k] A) (hσx : σ x = y)
    (hσy : σ y = x) : IsConjugation 𝒜 1 σ := by
  have e1 : x * (x * y) = y := by rw [← mul_assoc, hxx, one_mul]
  have e2 : x * y * x = -y := by rw [mul_assoc, hyx, mul_neg, e1]
  have e3 : x * y * y = x := by rw [mul_assoc, hyy, mul_one]
  have e4 : y * (x * y) = -x := by rw [← mul_assoc, hyx, neg_mul, e3]
  have huu : (x - y) * (x - y) = (2 : k) • 1 := by
    rw [sub_mul, mul_sub, mul_sub, hxx, hyy, hyx, two_smul]
    abel
  have hu : x - y ∈ 𝒜 1 := Submodule.sub_mem _ hx hy
  refine ⟨x - y, hu, (2⁻¹ : k) • (x - y), Submodule.smul_mem _ _ hu, ?_, ?_, fun j a ha => ?_⟩
  · rw [mul_smul_comm, huu, smul_smul, inv_mul_cancel₀ h2, one_smul]
  · rw [smul_mul_assoc, huu, smul_smul, inv_mul_cancel₀ h2, one_smul]
  obtain rfl | rfl := eq_zero_or_eq_one j
  · obtain ⟨c, d, rfl⟩ := h0 a ha
    simp only [map_add, map_smul, map_one, map_mul, hσx, hσy, hyx, add_mul, mul_add, mul_sub,
      sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, e1, e2, e3, e4,
      ZMod.val_zero, mul_zero, pow_zero, one_smul, smul_sub, smul_neg]
    abel
  · obtain ⟨c, d, rfl⟩ := h1 a ha
    simp only [map_add, map_smul, hσx, hσy, add_mul, mul_add, mul_sub, sub_mul,
      smul_mul_assoc, mul_smul_comm, hxx, hyy, hyx, smul_sub, smul_neg, smul_add]
    simp only [ZMod.val_one, mul_one, pow_one, neg_smul, one_smul]
    abel

/-- The exchange of the two factors of `A ⊗ A` is conjugation by an odd element, if `A` is spanned
by its unit and an odd element whose square is the unit. -/
theorem isConjugation_comm (h2 : (2 : k) ≠ 0) (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜] {e : A}
    (he : e ∈ 𝒜 1) (hee : e * e = 1) (h0 : ∀ a ∈ 𝒜 0, ∃ c : k, c • 1 = a)
    (h1 : ∀ a ∈ 𝒜 1, ∃ c : k, c • e = a) :
    IsConjugation (TenfoldWay.tensorGrading 𝒜 𝒜) 1
      (GradedTensorProduct.comm 𝒜 𝒜 : (𝒜 ᵍ⊗[k] 𝒜) →ₐ[k] 𝒜 ᵍ⊗[k] 𝒜) := by
  have hone : (1 : A) ∈ 𝒜 0 := SetLike.GradedOne.one_mem
  have hmul {i j : ZMod 2} {b c : A} (a d : A) (hb : b ∈ 𝒜 i) (hc : c ∈ 𝒜 j) :
      (a ᵍ⊗ₜ[k] b : 𝒜 ᵍ⊗[k] 𝒜) * (c ᵍ⊗ₜ[k] d) = (-1 : ℤˣ) ^ (i * j) • ((a * c) ᵍ⊗ₜ[k] (b * d)) :=
    GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 𝒜 a ⟨b, hb⟩ ⟨c, hc⟩ d
  have hcomm {i j : ZMod 2} {a b : A} (ha : a ∈ 𝒜 i) (hb : b ∈ 𝒜 j) :
      GradedTensorProduct.comm 𝒜 𝒜 (a ᵍ⊗ₜ[k] b) = (-1 : ℤˣ) ^ (j * i) • (b ᵍ⊗ₜ[k] a) :=
    GradedTensorProduct.comm_coe_tmul_coe 𝒜 𝒜 ⟨a, ha⟩ ⟨b, hb⟩
  have hsmul (c d : k) (a b : A) :
      ((c • a) ᵍ⊗ₜ[k] (d • b) : 𝒜 ᵍ⊗[k] 𝒜) = (c * d) • (a ᵍ⊗ₜ[k] b) :=
    (congrArg (GradedTensorProduct.of k 𝒜 𝒜) (TensorProduct.smul_tmul_smul c d a b)).trans
      (map_smul _ _ _)
  have hxy : (e ᵍ⊗ₜ[k] 1 : 𝒜 ᵍ⊗[k] 𝒜) * (1 ᵍ⊗ₜ[k] e) = e ᵍ⊗ₜ[k] e := by
    rw [hmul e e hone hone, mul_one, one_mul, mul_zero, uzpow_zero, one_smul]
  have hyx : (1 ᵍ⊗ₜ[k] e : 𝒜 ᵍ⊗[k] 𝒜) * (e ᵍ⊗ₜ[k] 1) = -(e ᵍ⊗ₜ[k] e) := by
    rw [hmul 1 1 he he, mul_one, one_mul, mul_one, uzpow_one, Units.neg_smul, one_smul]
  have hx := GradedTensorProduct.tmul_mem_tensorGrading 𝒜 𝒜 he hone
  have hy := GradedTensorProduct.tmul_mem_tensorGrading 𝒜 𝒜 hone he
  rw [add_zero] at hx
  rw [zero_add] at hy
  refine isConjugation_of_exchange h2 _ hx hy ?_ ?_ (hyx.trans (congrArg _ hxy.symm))
    (fun a ha => ?_) (fun a ha => ?_) _ ?_ ?_
  · rw [hmul e 1 hone he, zero_mul, uzpow_zero, one_smul, hee, one_mul]
    rfl
  · rw [hmul 1 e he hone, mul_zero, uzpow_zero, one_smul, hee, one_mul]
    rfl
  · rw [hxy]
    refine GradedTensorProduct.tensorGrading_induction 𝒜 𝒜
      (motive := fun z => ∃ c d : k, c • 1 + d • (e ᵍ⊗ₜ[k] e) = z) ha (fun j a b ha hb => ?_)
      ⟨0, 0, by rw [zero_smul, zero_smul, add_zero]⟩ ?_
    · obtain rfl | rfl := eq_zero_or_eq_one j
      · obtain ⟨c, rfl⟩ := h0 a ha
        obtain ⟨d, rfl⟩ := h0 b hb
        exact ⟨c * d, 0, by rw [zero_smul, add_zero, hsmul]; rfl⟩
      · obtain ⟨c, rfl⟩ := h1 a ha
        obtain ⟨d, rfl⟩ := h1 b hb
        exact ⟨0, c * d, by rw [zero_smul, zero_add, hsmul]⟩
    · rintro _ _ ⟨c, d, rfl⟩ ⟨c', d', rfl⟩
      exact ⟨c + c', d + d', by rw [add_smul, add_smul]; abel⟩
  · refine GradedTensorProduct.tensorGrading_induction 𝒜 𝒜
      (motive := fun z => ∃ c d : k, c • (e ᵍ⊗ₜ[k] 1) + d • (1 ᵍ⊗ₜ[k] e) = z) ha
      (fun j a b ha hb => ?_) ⟨0, 0, by rw [zero_smul, zero_smul, add_zero]⟩ ?_
    · obtain rfl | rfl := eq_zero_or_eq_one j
      · obtain ⟨c, rfl⟩ := h0 a ha
        obtain ⟨d, rfl⟩ := h1 b hb
        exact ⟨0, c * d, by rw [zero_smul, zero_add, hsmul]⟩
      · obtain ⟨c, rfl⟩ := h1 a ha
        obtain ⟨d, rfl⟩ := h0 b hb
        exact ⟨c * d, 0, by rw [zero_smul, add_zero, hsmul]⟩
    · rintro _ _ ⟨c, d, rfl⟩ ⟨c', d', rfl⟩
      exact ⟨c + c', d + d', by rw [add_smul, add_smul]; abel⟩
  · refine (hcomm he hone).trans ?_
    rw [zero_mul, uzpow_zero, one_smul]
  · refine (hcomm hone he).trans ?_
    rw [mul_zero, uzpow_zero, one_smul]

/-- The exchange of the two factors of `Cliff(1) ⊗ Cliff(1)` is conjugation by an odd element. -/
theorem isConjugation_comm_clifford (h2 : (2 : k) ≠ 0) :
    IsConjugation (TenfoldWay.tensorGrading (cliffordGrading (1 : k)) (cliffordGrading (1 : k))) 1
      (GradedTensorProduct.comm (cliffordGrading (1 : k)) (cliffordGrading (1 : k)) :
        (cliffordGrading (1 : k) ᵍ⊗[k] cliffordGrading (1 : k)) →ₐ[k] _) :=
  isConjugation_comm h2 _ (e := QuadraticAlgebra.omega) (mem_cliffordGrading_one.2 rfl)
    (QuadraticAlgebra.omega_mul_omega_eq_mk.trans rfl)
    (fun a ha => ⟨a.re, QuadraticAlgebra.ext (mul_one _)
      ((mul_zero _).trans (mem_cliffordGrading_zero.1 ha).symm)⟩)
    fun a ha => ⟨a.im, QuadraticAlgebra.ext ((mul_zero _).trans (mem_cliffordGrading_one.1 ha).symm)
      (mul_one _)⟩

end AdditionalLemmas
