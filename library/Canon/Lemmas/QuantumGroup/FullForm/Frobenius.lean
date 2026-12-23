/-
The quantum Frobenius homomorphism extends to Lusztig's quantum group.
-/
import Canon.Lemmas.QuantumGroup.FullForm.Coproduct
import Canon.Lemmas.QuantumGroup.FullForm.FrobeniusTorus
import Canon.Lemmas.QuantumGroup.FullForm.PolynomialFunctions
import Canon.Lemmas.QuantumGroup.FullForm.Weights

/-!
# The quantum Frobenius homomorphism on Lusztig's quantum group

At a root of unity `q` of odd order `ℓ`, prime to the symmetrizers, a homomorphism of Hopf algebras
from the restricted quantum group to `U(𝔤)` with the laws of the quantum Frobenius homomorphism
extends to Lusztig's quantum group, and `[K_μ; 0 choose n]` goes to the binomial of `h_μ` and
`n / ℓ`.
-/

noncomputable section

open Polynomial

open scoped IsMulCommutative TensorProduct

namespace QuantumGroup.ReductiveDatum

open KBinomial Uq

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) {q : ℂˣ}

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Cartan part of the full form acts on `U(𝔤)`-modules through the values at `ℓ` times the
weights: `K_μ` goes to `1`, and `[K_μ; c choose t]` to the polynomial in `h_μ` with the values
`[ℓ m + c choose t]`. -/
theorem exists_torusForm_algHom (hodd : Odd (orderOf q))
    (hd : ∀ i, Nat.Coprime (orderOf q) (G.cartan.d i)) :
    letI := LusztigUq.laurentAlgebra q (G.envelopingAlgebra ℂ)
    ∃ f₀ : torusForm (genericLaurent ℚ) (genericParameter ℚ) G.latticeDatum →ₐ[genericLaurent ℚ]
        G.envelopingAlgebra ℂ,
      (∀ μ, f₀ (torusForm.K _ _ _ μ) = 1) ∧
      (∀ μ c t (p : ℂ[X]), (∀ m : ℤ, p.eval (m : ℂ) = qBinomialInt q (orderOf q * m + c) t) →
        f₀ (torusForm.binom _ _ _ μ c t) =
          aeval (envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ μ)) p) ∧
      ∀ i c t (p : ℂ[X]), (∀ m : ℤ, p.eval (m : ℂ) =
          qBinomialInt (q ^ G.cartan.d i) (orderOf q * m + c) t) →
        f₀ (torusForm.rootBinom _ _ _ i c t) =
          aeval (envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ (G.coroot i))) p := by
  let := fieldSpecializationAlgebra ℚ ℂ q
  let := LusztigUq.laurentAlgebra q (G.envelopingAlgebra ℂ)
  let S := Algebra.adjoin ℂ
    (Set.range fun μ : Λ →+ ℤ => envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ μ))
  have hS : IsMulCommutative S := Algebra.isMulCommutative_adjoin ℂ <| by
    rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩
    have h : envelopingAlgebra.ι G ℂ ⁅lieAlgebra.h G ℂ μ, lieAlgebra.h G ℂ ν⁆ = _ :=
      (UniversalEnvelopingAlgebra.ι ℂ).map_lie (lieAlgebra.h G ℂ μ) (lieAlgebra.h G ℂ ν)
    rw [lieAlgebra.lie_h_h] at h
    exact sub_eq_zero.1 ((LieRing.of_associative_ring_bracket _ _).symm.trans
      (h.symm.trans (envelopingAlgebra.ιLinear G ℂ).map_zero))
  let := LusztigUq.laurentAlgebra q S
  have : IsScalarTower (genericLaurent ℚ) ℂ S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (genericLaurent ℚ) ℂ (G.envelopingAlgebra ℂ) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let H : (Λ →+ ℤ) →+ S := AddMonoidHom.mk'
    (fun μ => ⟨_, Algebra.subset_adjoin (Set.mem_range_self μ)⟩) fun μ ν => Subtype.ext <| by
      change envelopingAlgebra.ιLinear G ℂ _ = envelopingAlgebra.ιLinear G ℂ _ +
        envelopingAlgebra.ιLinear G ℂ _
      rw [lieAlgebra.h_add, map_add]
  choose χ hχK hχ hχi using fun x : Λ => LusztigUq.exists_value G q (orderOf q • x)
  have hq := IsPrimitiveRoot.orderOf q
  have hv : ∀ i, IsPrimitiveRoot (q ^ G.cartan.d i) (orderOf q) := fun i =>
    hq.pow_of_coprime _ (hd i).symm
  have hK : ∀ μ x, χ x (torusForm.K _ _ _ μ) = 1 := fun μ x => by
    rw [hχK, map_nsmul, nsmul_eq_mul, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow,
      Units.val_one]
  obtain ⟨f, hf⟩ := exists_algHom_of_polynomial_values χ H
    (torusForm.adjoin_generators (A := genericLaurent ℚ) (q := genericParameter ℚ)
      (R := G.latticeDatum)) <| by
    rintro _ ((⟨μ, rfl⟩ | ⟨μ, c, t, rfl⟩) | ⟨i, c, t, rfl⟩)
    · exact ⟨0, 1, fun x => by rw [hK, eval_one]⟩
    · obtain ⟨p, hp⟩ := exists_polynomial_qBinomialInt (k := ℂ) hq hodd c t
      exact ⟨μ, p, fun x => by rw [hχ, hp, map_nsmul, nsmul_eq_mul]⟩
    · obtain ⟨p, hp⟩ := exists_polynomial_qBinomialInt (k := ℂ) (hv i) hodd c t
      exact ⟨G.coroot i, p, fun x => by rw [hχi, hp, map_nsmul, nsmul_eq_mul]⟩
  have haeval : ∀ μ (p : ℂ[X]), S.val (aeval (H μ) p) =
      aeval (envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ μ)) p := fun μ p =>
    (aeval_algHom_apply S.val (H μ) p).symm
  refine ⟨(S.val.restrictScalars (genericLaurent ℚ)).comp f, fun μ => ?_, fun μ c t p hp => ?_,
    fun i c t p hp => ?_⟩
  · have h := hf (torusForm.K _ _ _ μ) 0 1 fun x => by rw [hK, eval_one]
    exact (congrArg S.val h).trans (by rw [map_one, map_one])
  · have h := hf (torusForm.binom _ _ _ μ c t) μ p fun x => by
      rw [hχ, hp, map_nsmul, nsmul_eq_mul]
    exact (congrArg S.val h).trans (haeval μ p)
  · have h := hf (torusForm.rootBinom _ _ _ i c t) (G.coroot i) p fun x => by
      rw [hχi, hp, map_nsmul, nsmul_eq_mul]
    exact (congrArg S.val h).trans (haeval _ p)

/-- If `[h, x] = c x`, then `h x^m = x^m (h + m c)` in the enveloping algebra. -/
theorem envelopingAlgebra.ι_mul_pow {k : Type*} [Field k] [CharZero k] {h x : G.lieAlgebra k}
    {c : k} (hx : ⁅h, x⁆ = c • x) (m : ℕ) : ι G k h * ι G k x ^ m =
      ι G k x ^ m * (ι G k h + algebraMap k (G.envelopingAlgebra k) (m * c)) := by
  have h1 : ι G k ⁅h, x⁆ = _ := (UniversalEnvelopingAlgebra.ι k).map_lie h x
  have h2 : ι G k h * ι G k x = ι G k x * (ι G k h + algebraMap k (G.envelopingAlgebra k) c) := by
    rw [mul_add, ← Algebra.commutes, ← Algebra.smul_def, ← sub_eq_iff_eq_add']
    refine (LieRing.of_associative_ring_bracket _ _).symm.trans (h1.symm.trans ?_)
    rw [hx]
    exact (ιLinear G k).map_smul c x
  induction m with
  | zero => rw [pow_zero, one_mul, mul_one, Nat.cast_zero, zero_mul, map_zero, add_zero]
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, add_mul, h2, Algebra.commutes, ← mul_add, ← mul_assoc,
      add_assoc, ← map_add, Nat.cast_succ, add_one_mul, add_comm c]

variable {G}

/-- A homomorphism from the restricted quantum group with the laws of the quantum Frobenius
homomorphism extends to a homomorphism of algebras on Lusztig's quantum group. -/
theorem IsQuantumFrobenius.exists_algHom {Fr : G.HopfHom q} (hFr : G.IsQuantumFrobenius q Fr)
    (hodd : Odd (orderOf q)) (hd : ∀ i, Nat.Coprime (orderOf q) (G.cartan.d i)) :
    ∃ Φ : LusztigUq G.latticeDatum q →ₐ[ℂ] G.envelopingAlgebra ℂ,
      (∀ x, Φ (LusztigUq.ofRestricted G.latticeDatum q x) = Fr x) ∧
      ∀ μ n, Φ (LusztigUq.binom G.latticeDatum q μ n) =
        if orderOf q ∣ n then envelopingAlgebra.binom G ℂ μ (n / orderOf q) else 0 := by
  let := LusztigUq.laurentAlgebra q (G.envelopingAlgebra ℂ)
  obtain ⟨f₀, hK, hbin, hroot⟩ := exists_torusForm_algHom G hodd hd
  have hq := IsPrimitiveRoot.orderOf q
  have key : ∀ (y : G.lieAlgebra ℂ) (μ : Λ →+ ℤ) (s : ℤ), ⁅lieAlgebra.h G ℂ μ, y⁆ = (s : ℂ) • y →
      ∀ (m : ℕ) (a : ℂ) c t,
        f₀ (torusForm.binom _ _ _ μ c t) * (a • envelopingAlgebra.ι G ℂ y ^ m) =
          (a • envelopingAlgebra.ι G ℂ y ^ m) *
            f₀ (torusForm.binom _ _ _ μ (c + s * ((orderOf q * m : ℕ) : ℤ)) t) :=
    fun y μ s hy m a c t => by
      obtain ⟨p, hp⟩ := exists_polynomial_qBinomialInt (k := ℂ) hq hodd c t
      rw [hbin μ c t p hp, hbin μ _ t (p.comp (X + C (m * (s : ℂ)))) fun x => by
        rw [eval_comp, eval_add, eval_X, eval_C]
        have h := hp (x + m * s)
        push_cast at h
        rw [h]
        congr 1
        push_cast
        ring]
      rw [mul_smul_comm, smul_mul_assoc,
        aeval_mul_of_mul_eq (envelopingAlgebra.ι_mul_pow G hy m)]
  obtain ⟨Φ, h1, h2⟩ := LusztigUq.exists_algHom
    (Fr : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] G.envelopingAlgebra ℂ) f₀
    (fun μ => (map_K_eq_one Fr μ).trans (hK μ).symm)
    (fun i c t => by
      obtain ⟨p, hp⟩ := exists_polynomial_qBinomialInt (k := ℂ)
        (hq.pow_of_coprime _ (hd i).symm) hodd c t
      exact (hFr.map_kBinomial_eq_aeval hodd i (hd i) c t hp).trans (hroot i c t p hp).symm)
    (fun i n μ c t => by
      change _ * Fr _ = Fr _ * _
      rw [hFr.map_E]
      split_ifs with hn
      · obtain ⟨m, rfl⟩ := hn
        rw [Nat.mul_div_cancel_left _ hodd.pos]
        exact key _ μ (μ (G.root i)) (lieAlgebra.lie_h_e G ℂ μ i) m _ c t
      · rw [mul_zero, zero_mul])
    (fun i n μ c t => by
      change _ * Fr _ = Fr _ * _
      rw [hFr.map_F]
      split_ifs with hn
      · obtain ⟨m, rfl⟩ := hn
        rw [Nat.mul_div_cancel_left _ hodd.pos, ← neg_mul]
        exact key _ μ (-μ (G.root i)) ((lieAlgebra.lie_h_f G ℂ μ i).trans (by
          rw [Int.cast_neg, neg_smul])) m _ c t
      · rw [mul_zero, zero_mul])
  refine ⟨Φ, h1, fun μ n => (h2 μ n).trans ?_⟩
  rw [hbin μ 0 n (if orderOf q ∣ n then ((n / orderOf q).factorial : ℂ)⁻¹ •
    descPochhammer ℂ (n / orderOf q) else 0) fun m => by
      rw [add_zero, qBinomialInt_order_mul hq hodd]
      split_ifs
      · exact eval_descPochhammer_intCast m _
      · exact eval_zero]
  split_ifs
  · exact map_smul _ _ _
  · exact map_zero _

variable (G) in
/-- The binomials of two commuting elements satisfy the Chu–Vandermonde identity. -/
theorem _root_.Polynomial.aeval_descPochhammer_add {k A : Type*} [Field k] [CharZero k] [Ring A]
    [Algebra k A] {x y : A} (h : Commute x y) (n : ℕ) :
    (n.factorial : k)⁻¹ • aeval (x + y) (descPochhammer k n) =
      ∑ ij ∈ Finset.antidiagonal n, ((ij.1.factorial : k)⁻¹ • aeval x (descPochhammer k ij.1)) *
        ((ij.2.factorial : k)⁻¹ • aeval y (descPochhammer k ij.2)) := by
  have hz (z : A) (n : ℕ) : aeval z (descPochhammer k n) = (descPochhammer ℤ n).smeval z := by
    rw [← descPochhammer_map (algebraMap ℤ k), aeval_map_algebraMap, aeval_eq_smeval]
  have hn : ∀ n : ℕ, (n.factorial : k) ≠ 0 := fun n => Nat.cast_ne_zero.2 n.factorial_ne_zero
  simp only [hz]
  rw [Ring.descPochhammer_smeval_add n h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
  obtain rfl := Finset.mem_antidiagonal.1 hab
  rw [smul_mul_smul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul k, smul_smul]
  congr 1
  have := hn a
  have := hn b
  have := hn (a + b)
  field_simp
  rw [Nat.choose_symm_add]
  exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial a b

namespace envelopingAlgebra

variable (G) (k : Type*) [Field k] [CharZero k] (μ : Λ →+ ℤ) (n : ℕ)

/-- The coproduct of a binomial of `h_μ`. -/
theorem comul_binom : Coalgebra.comul (R := k) (binom G k μ n) =
    ∑ ij ∈ Finset.antidiagonal n, binom G k μ ij.1 ⊗ₜ[k] binom G k μ ij.2 := by
  let H := ι G k (lieAlgebra.h G k μ)
  have h1 : Coalgebra.comul (R := k) (binom G k μ n) =
      (n.factorial : k)⁻¹ • aeval (H ⊗ₜ[k] (1 : G.envelopingAlgebra k) + 1 ⊗ₜ[k] H)
        (descPochhammer k n) := by
    refine (map_smul (Bialgebra.comulAlgHom k (G.envelopingAlgebra k)) _ _).trans ?_
    rw [← aeval_algHom_apply]
    congr 3
    exact comul_ι G k _
  rw [h1, aeval_descPochhammer_add]
  · refine Finset.sum_congr rfl fun ij _ => ?_
    have hl : ∀ p : k[X], aeval (H ⊗ₜ[k] (1 : G.envelopingAlgebra k)) p =
        aeval H p ⊗ₜ[k] (1 : G.envelopingAlgebra k) := fun p =>
      aeval_algHom_apply (Algebra.TensorProduct.includeLeft :
        G.envelopingAlgebra k →ₐ[k] G.envelopingAlgebra k ⊗[k] G.envelopingAlgebra k) H p
    have hr : ∀ p : k[X], aeval ((1 : G.envelopingAlgebra k) ⊗ₜ[k] H) p =
        (1 : G.envelopingAlgebra k) ⊗ₜ[k] aeval H p := fun p =>
      aeval_algHom_apply (Algebra.TensorProduct.includeRight :
        G.envelopingAlgebra k →ₐ[k] G.envelopingAlgebra k ⊗[k] G.envelopingAlgebra k) H p
    rw [hl, hr, TensorProduct.smul_tmul', ← TensorProduct.tmul_smul]
    refine (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans ?_
    rw [mul_one, one_mul]
    rfl
  · refine (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans
      (Eq.trans ?_ (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm)
    rw [mul_one, one_mul]

/-- The counit of a binomial of `h_μ`. -/
theorem counit_binom : Coalgebra.counit (R := k) (binom G k μ n) = if n = 0 then 1 else 0 := by
  refine (map_smul (Bialgebra.counitAlgHom k (G.envelopingAlgebra k)) _ _).trans ?_
  rw [← aeval_algHom_apply]
  have h : Bialgebra.counitAlgHom k (G.envelopingAlgebra k) (ι G k (lieAlgebra.h G k μ)) = 0 :=
    counit_ι G k _
  rw [h, coe_aeval_eq_eval, descPochhammer_eval_zero]
  split_ifs with hn
  · rw [hn, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
  · rw [smul_zero]

end envelopingAlgebra

/-- A homomorphism of Hopf algebras from the restricted quantum group with the laws of the quantum
Frobenius homomorphism extends to Lusztig's quantum group. -/
theorem IsQuantumFrobenius.exists_isLusztigFrobenius {Fr : G.HopfHom q}
    (hFr : G.IsQuantumFrobenius q Fr) (hodd : Odd (orderOf q))
    (hd : ∀ i, Nat.Coprime (orderOf q) (G.cartan.d i)) :
    ∃ Fr' : LusztigUq G.latticeDatum q →ₐc[ℂ] G.envelopingAlgebra ℂ,
      G.IsLusztigFrobenius q Fr' := by
  obtain ⟨Φ, h1, h2⟩ := hFr.exists_algHom hodd hd
  refine ⟨BialgHom.ofAlgHom Φ (AlgHom.ext_of_adjoin_eq_top
      (LusztigUq.adjoin_range_ofRestricted_union G.latticeDatum q) ?_)
    (AlgHom.ext_of_adjoin_eq_top
      (LusztigUq.adjoin_range_ofRestricted_union G.latticeDatum q) ?_), ?_, ?_, h2⟩
  · rintro _ (⟨x, rfl⟩ | ⟨μ, n, rfl⟩)
    · refine (congrArg _ (h1 x)).trans ((CoalgHomClass.counit_comp_apply Fr x).trans
        (CoalgHomClass.counit_comp_apply (LusztigUq.ofRestricted G.latticeDatum q) x).symm)
    · refine (congrArg _ (h2 μ n)).trans (Eq.trans ?_ (LusztigUq.counit_binom _ q μ n).symm)
      by_cases hn : orderOf q ∣ n
      · obtain ⟨m, rfl⟩ := hn
        rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hodd.pos]
        refine (envelopingAlgebra.counit_binom G ℂ μ m).trans ?_
        simp only [mul_eq_zero, hodd.pos.ne', false_or]
      · rw [if_neg hn, if_neg (by rintro rfl; exact hn (dvd_zero _))]
        exact map_zero (Bialgebra.counitAlgHom ℂ (G.envelopingAlgebra ℂ))
  · rintro _ (⟨x, rfl⟩ | ⟨μ, n, rfl⟩)
    · refine Eq.trans ?_ ((CoalgHomClass.map_comp_comul_apply Fr x).trans
        (congrArg (Coalgebra.comul (R := ℂ)) (h1 x).symm))
      refine (congrArg (Algebra.TensorProduct.map Φ Φ) (CoalgHomClass.map_comp_comul_apply
        (LusztigUq.ofRestricted G.latticeDatum q) x).symm).trans ?_
      generalize Coalgebra.comul (R := ℂ) x = y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add y y' hy hy' => simp only [map_add, hy, hy']
      | tmul y y' => exact congrArg₂ (fun a b => a ⊗ₜ[ℂ] b) (h1 y) (h1 y')
    · refine (congrArg (Algebra.TensorProduct.map Φ Φ) (LusztigUq.comul_binom _ q μ n)).trans
        (Eq.trans ?_ (congrArg (Coalgebra.comul (R := ℂ)) (h2 μ n)).symm)
      have hK : ∀ μ, Φ (LusztigUq.K G.latticeDatum q μ) = 1 := fun μ => by
        rw [← LusztigUq.ofRestricted_K, h1, map_K_eq_one]
      have hj : ∀ j, Algebra.TensorProduct.map Φ Φ
          ((LusztigUq.K G.latticeDatum q μ ^ j * LusztigUq.binom G.latticeDatum q μ (n - j)) ⊗ₜ[ℂ]
            (LusztigUq.K G.latticeDatum q (-μ) ^ (n - j) * LusztigUq.binom G.latticeDatum q μ j)) =
          (if orderOf q ∣ n - j then envelopingAlgebra.binom G ℂ μ ((n - j) / orderOf q)
            else 0) ⊗ₜ[ℂ]
            (if orderOf q ∣ j then envelopingAlgebra.binom G ℂ μ (j / orderOf q) else 0) :=
        fun j => by
          rw [Algebra.TensorProduct.map_tmul, map_mul, map_mul, map_pow, map_pow, hK, hK, one_pow,
            one_pow, one_mul, one_mul, h2, h2]
      rw [map_sum, Finset.sum_congr rfl fun j _ => hj j]
      by_cases hn : orderOf q ∣ n
      · obtain ⟨m, rfl⟩ := hn
        rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hodd.pos,
          envelopingAlgebra.comul_binom]
        refine (Finset.sum_of_injOn (fun ij : ℕ × ℕ => orderOf q * ij.2) ?_ ?_ ?_ ?_).symm
        · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
          have h1 := Finset.mem_antidiagonal.1 hab
          have h2 := Finset.mem_antidiagonal.1 hab'
          have h3 : b = b' := Nat.eq_of_mul_eq_mul_left hodd.pos h
          simp only [Prod.mk.injEq] at h1 h2 ⊢
          omega
        · rintro ⟨a, b⟩ hab
          have h1 := Finset.mem_antidiagonal.1 hab
          exact Finset.mem_coe.2 (Finset.mem_range_succ_iff.2 (Nat.mul_le_mul_left _ (by
            simp only at h1; omega)))
        · intro j hj hj'
          rw [if_neg (fun h : orderOf q ∣ j => hj' ?_), TensorProduct.tmul_zero]
          obtain ⟨b, rfl⟩ := h
          have hb : b ≤ m :=
            Nat.le_of_mul_le_mul_left (Finset.mem_range_succ_iff.1 hj) hodd.pos
          exact ⟨(m - b, b), Finset.mem_coe.2 (Finset.mem_antidiagonal.2 (by simp only; omega)),
            rfl⟩
        · rintro ⟨a, b⟩ hab
          obtain rfl := Finset.mem_antidiagonal.1 hab
          simp only
          rw [← Nat.mul_sub, Nat.add_sub_cancel, if_pos (dvd_mul_right _ _),
            if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hodd.pos,
            Nat.mul_div_cancel_left _ hodd.pos]
      · rw [if_neg hn, map_zero]
        refine Finset.sum_eq_zero fun j hj => ?_
        by_cases h : orderOf q ∣ j
        · rw [if_neg fun h' => hn ((Nat.dvd_sub_iff_left (Finset.mem_range_succ_iff.1 hj) h).1 h'),
            TensorProduct.zero_tmul]
        · rw [if_neg h, TensorProduct.tmul_zero]
  · exact fun i n => (congrArg Φ (LusztigUq.ofRestricted_E _ q i n)).symm.trans
      ((h1 _).trans (hFr.map_E i n))
  · exact fun i n => (congrArg Φ (LusztigUq.ofRestricted_F _ q i n)).symm.trans
      ((h1 _).trans (hFr.map_F i n))

end QuantumGroup.ReductiveDatum

end
