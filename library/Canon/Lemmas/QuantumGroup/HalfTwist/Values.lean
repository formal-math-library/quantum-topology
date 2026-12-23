/-
The values of the half-twist at the extremal vectors of a highest weight module, and its square.
-/
import Canon.Lemmas.QuantumGroup.HalfTwist.Conjugation
import Canon.Lemmas.QuantumGroup.HalfTwist.ReducedWord
import Canon.Lemmas.RootSystem.AffineWeylNormalForm

/-!
# The values of the half-twist

Let `v` be a vector of weight `x` that every `E_i` kills, in a finite-dimensional module of the
quantum group of a Cartan datum of finite type, let `w` be a reduced word of the longest element of
the Weyl group and let `T_w u = v` for the product `T_w` of Lusztig's operators `T''_{i,1}` along
`w`. This file computes the half-twist `X = J T_w` at `u` and `v`, and its square.

* `QuantumGroup.HalfTwist.prod_reverse_lusztigT_prod_lusztigT_apply`: the vector `T_(b⁻¹) T_b v` for
  every reduced word `b`.
* `QuantumGroup.HalfTwist.operator_apply_of_prod_lusztigT_apply`:
  `X u = q ^ ((x, x) / 2 + (x, ρ)) v`.
* `QuantumGroup.HalfTwist.operator_apply_of_forall_E_smul`:
  `X v = (-1) ^ ⟨x, 2 ρ^∨⟩ q ^ ((x, x) / 2 + (x, ρ)) u`.
* `QuantumGroup.HalfTwist.operator_mul_operator`: if `v` generates the module, then `X ^ 2` is
  multiplication by `(-1) ^ ⟨x, 2 ρ^∨⟩ q ^ ((x, x) + 2 (x, ρ))`.
-/

open Finsupp

namespace QuantumGroup.HalfTwist

open CartanDatum Uq

variable {I : Type*} {C : CartanDatum I}

section Weights

variable [Fintype I] [DecidableEq I]

/-- A weight and its image under an element of the Weyl group differ by an element of the root
lattice. -/
theorem exists_toWeight_eq_sub_weightWord (w : List I) (x : I → ℤ) :
    ∃ n : I → ℤ, C.toWeight n = x - C.weightWord w x := by
  induction w with
  | nil => exact ⟨0, by rw [C.toWeight_zero, C.weightWord_nil, sub_self]⟩
  | cons i w ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + C.weightWord w x i • Pi.single i 1, ?_⟩
    rw [C.toWeight_add, hn, C.toWeight_smul, C.toWeight_single, C.weightWord_cons, simpleReflection]
    abel

/-- If `x - u⁻¹ x = ∑ n_i α_i`, then `∑ n_i` is the sum of the numbers `⟨x, β^∨⟩` over the roots `β`
attached to the letters of the word `u`. -/
theorem sum_corootPairing_wordRoot (hC : C.IsFiniteType) (u : List I) {x n : I → ℤ}
    (hn : C.toWeight n = x - C.weightWord u.reverse x) :
    ∑ r, C.corootPairing (C.wordRoot u r) x = ∑ i, n i := by
  induction u generalizing x n with
  | nil =>
    have h0 : n = 0 := hC.toWeight_injective (by
      rw [hn, C.toWeight_zero, List.reverse_nil, C.weightWord_nil, sub_self])
    simp [h0]
  | cons i u ih =>
    have h0 : C.wordRoot (i :: u) 0 = single i 1 := by simp [wordRoot, wordProd]
    have h1 : C.toWeight (n - x i • Pi.single i 1) =
        C.simpleReflection i x - C.weightWord u.reverse (C.simpleReflection i x) := by
      rw [C.toWeight_sub, hn, C.toWeight_smul, C.toWeight_single, List.reverse_cons,
        C.weightWord_append, C.weightWord_cons, C.weightWord_nil]
      nth_rw 2 [simpleReflection]
      abel
    have h2 := ih h1
    have h3 : ∀ r : Fin u.length, C.corootPairing (C.wordRoot (i :: u) r.succ) x =
        C.corootPairing (C.wordRoot u r) (C.simpleReflection i x) := fun r => by
      rw [C.wordRoot_cons_succ, C.coe_rootLatticeReflection, C.corootPairing_rootReflection_left]
    refine (Fin.sum_univ_succ _).trans ?_
    simp only [h3, h2, Pi.sub_apply, Finset.sum_sub_distrib]
    change C.corootPairing (C.wordRoot (i :: u) 0) x + _ = _
    rw [h0, single_eq_pi_single, C.corootPairing_single_left]
    simp [Pi.single_apply]

/-- For a longest word `w` the height of `x - w x` is the sum of the numbers `⟨x, β^∨⟩` over the
positive roots `β`, which is `⟨x, 2ρ^∨⟩`. -/
theorem finsum_corootPairing {w : List I} (hw : C.IsLongestWord w) {x n : I → ℤ}
    (hn : C.toWeight n = x - C.weightWord w x) :
    ∑ᶠ β ∈ C.positiveRoots, C.corootPairing β x = ∑ i, n i := by
  have hw' := IsLongestWord.reverse C hw
  rw [← sum_corootPairing_wordRoot (IsLongestWord.isFiniteType C hw) w.reverse
    (by rwa [List.reverse_reverse]), ← IsLongestWord.range_coe_wordRoot C hw', finsum_mem_range
    fun r s h => IsReducedWord.wordRoot_injective C hw'.1 (DFunLike.coe_injective h),
    finsum_eq_sum_of_fintype]

end Weights

section Square

variable {k : Type*} [Field k] {q : kˣ}
  {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M] [FiniteDimensional k M]

/-- If `E_i` kills a vector `u` of weight `x`, then `T_i (T_i u) = (-q_i) ^ ⟨x, α_i^∨⟩ u`. -/
theorem lusztigT_lusztigT_apply_of_E_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (i : I) {x : I → ℤ} {u : M}
    (hu : u ∈ weightSpace q (RootDatum.rootLattice C) M (C.weight x))
    (hE : E k q (RootDatum.rootLattice C) i • u = 0) :
    lusztigT q (RootDatum.rootLattice C) M i (lusztigT q (RootDatum.rootLattice C) M i u) =
      (((-q ^ C.d i) ^ x i : kˣ) : k) • u := by
  have hE' := exists_E_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := M) hq i
  have hF' := exists_F_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := M) hq i
  have hK : K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • u =
      (((q ^ C.d i) ^ x i : kˣ) : k) • u := by
    change K k q _ (single i 1) • u = _
    rw [hu, weight_single, one_mul, zpow_mul, zpow_natCast]
  rcases lt_or_ge (x i) 0 with hx | hx
  · rw [(isQuantumSl2Triple q (RootDatum.rootLattice C) M i).eq_zero_of_E_apply_eq_zero_of_neg
      (zpow_ne_one_of_not_root (zpow_ne_one_of_pow_ne_one hq) i)
      (exists_toEnd_pow_apply_eq_zero hF') hx hK hE, map_zero, map_zero, smul_zero]
  · obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hx
    rw [hN] at hK ⊢
    have h0 := lusztigT_dividedPower_smul hq hsup i hE' hF' (Nat.zero_le N) hE hK
    have h1 := lusztigT_dividedPower_smul hq hsup i hE' hF' le_rfl hE hK
    rw [dividedPower_zero, one_smul, Nat.sub_zero] at h0
    rw [Nat.sub_self, dividedPower_zero, one_smul] at h1
    rw [h0, map_smul, h1, smul_smul]
    congr 1
    rw [add_zero, Nat.cast_zero, zero_mul, add_zero, mul_zero, sub_zero, ← two_mul N, pow_mul,
      neg_one_sq, one_pow, one_mul]
    have h2 : (N : ℤ) - 2 * N + N * (N - N + 1) = 0 := by ring
    rw [h2, zpow_zero, Units.val_one, mul_one, zpow_natCast, zpow_natCast]
    push_cast
    rw [← mul_pow, neg_one_mul]

variable [Fintype I] [DecidableEq I]

/-- Let every `E_j` kill the vector `v` of weight `x`, let `b` be a reduced word and
`x - b x = ∑ n_i α_i`. Then `T_(b⁻¹) T_b v` is the multiple of `v` by the product of the numbers
`(-q_i) ^ n_i`. -/
theorem prod_reverse_lusztigT_prod_lusztigT_apply (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) {x : I → ℤ} {v : M}
    (hv : v ∈ weightSpace q (RootDatum.rootLattice C) M (C.weight x))
    (hE : ∀ j, E k q (RootDatum.rootLattice C) j • v = 0) {b : List I} (hb : C.IsReducedWord b)
    {n : I → ℤ} (hn : C.toWeight n = x - C.weightWord b x) :
    (b.reverse.map (lusztigT q (RootDatum.rootLattice C) M)).prod
        ((b.map (lusztigT q (RootDatum.rootLattice C) M)).prod v) =
      ((∏ i, (-q ^ C.d i) ^ n i : kˣ) : k) • v := by
  induction b generalizing n with
  | nil =>
    have h0 : n = 0 := hC.toWeight_injective (by
      rw [hn, C.weightWord_nil, sub_self, C.toWeight_zero])
    simp [h0]
  | cons i u ih =>
    have hu := IsReducedWord.of_append_right (u := [i]) C hb
    have hn' : C.toWeight (n - C.weightWord u x i • Pi.single i 1) = x - C.weightWord u x := by
      rw [C.toWeight_sub, hn, C.toWeight_smul, C.toWeight_single, C.weightWord_cons,
        simpleReflection]
      abel
    have hm : ∏ j, (-q ^ C.d j) ^ (C.weightWord u x i • Pi.single i 1 : I → ℤ) j =
        (-q ^ C.d i) ^ C.weightWord u x i := by
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_cons,
      List.prod_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Module.End.mul_apply,
      Module.End.mul_apply, lusztigT_lusztigT_apply_of_E_smul hq hsup i
        (prod_lusztigT_mem_weightSpace hC hq hsup u hv)
        (E_smul_prod_lusztigT_apply hC hq hsup hv hE hb), map_smul, ih hu hn', smul_smul,
      ← Units.val_mul]
    rw [← hm, ← Finset.prod_mul_distrib]
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_add, Pi.sub_apply, add_sub_cancel]

end Square

variable [Fintype I] [DecidableEq I] {k : Type*} [Field k] {t : kˣ}
  {M : Type*} [AddCommGroup M] [Module k M]
  [Module (Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)) M]

/-- If `x - w x = ∑ n_i α_i`, then the product of `q ^ ((w x, w x) / 2 + (w x, ρ))` and the numbers
`(-q_i) ^ n_i` is `(-1) ^ (∑ n_i) q ^ ((x, x) / 2 + (x, ρ))`. -/
theorem zpow_exponent_mul_prod {w : List I} {x n : I → ℤ}
    (hn : C.toWeight n = x - C.weightWord w x) :
    t ^ exponent C (C.weightWord w x) * ∏ i, (-((t ^ 2) ^ C.index) ^ C.d i) ^ n i =
      (-1) ^ (∑ i, n i) * t ^ exponent C x := by
  have h1 : exponent C x = exponent C (C.weightWord w x) + 2 * (C.index * C.form n C.rho) := by
    rw [← C.scaledWeightForm_toWeight_left, hn, exponent, exponent, C.scaledWeightForm_weightWord,
      sub_eq_add_neg, C.scaledWeightForm_add_left, C.scaledWeightForm_neg_left]
    ring
  have h2 : ∏ i, (-((t ^ 2) ^ C.index) ^ C.d i) ^ n i =
      (-1) ^ (∑ i, n i) * t ^ (2 * (C.index * C.form n C.rho)) := by
    have h3 (c : kˣ) (f : I → ℤ) : c ^ ∑ i, f i = ∏ i, c ^ f i :=
      map_prod (zpowersHom kˣ c) (fun i => Multiplicative.ofAdd (f i)) Finset.univ
    rw [form, Finset.mul_sum, Finset.mul_sum, h3, h3, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [neg_eq_neg_one_mul, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      ← zpow_mul, rho]
    push_cast
    ring_nf
  rw [h1, zpow_add, h2]
  exact mul_left_comm _ _ _

section

variable (hM : ⨆ μ, weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M μ = ⊤) {w : List I}
  {x : I → ℤ} {u v : M}
  (hv : v ∈ weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M (C.weight x))
  (hu : (w.map (lusztigT ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M)).prod u = v)

include hM hv hu

/-- The half-twist `X = J T_w` maps a vector `u` for which `v = T_w u` has the weight `x` to
`q ^ ((x, x) / 2 + (x, ρ)) v`. -/
theorem operator_apply_of_prod_lusztigT_apply
    (hq : ∀ n : ℕ, n ≠ 0 → ((t ^ 2) ^ C.index) ^ n ≠ 1) :
    operator C t M w u = ((t ^ exponent C x : kˣ) : k) • v := by
  rw [operator, Module.End.mul_apply, hu, diagonal_apply hq hM hv]

variable [Algebra ℚ k] [FiniteDimensional k M]
  (ht : Transcendental ℚ (((t ^ 2) ^ C.index : kˣ) : k)) (hw : C.IsLongestWord w)
  (hE : ∀ i, E k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) i • v = 0)

include ht hw hE

/-- Let every `E_i` kill the vector `v = T_w u` of weight `x`, for a reduced word `w` of the longest
element. Then the half-twist `X = J T_w` maps `v` to
`(-1) ^ ⟨x, 2 ρ^∨⟩ q ^ ((x, x) / 2 + (x, ρ)) u`, where `⟨x, 2 ρ^∨⟩` is the sum of the numbers
`⟨x, β^∨⟩` over the positive roots `β`. -/
theorem operator_apply_of_forall_E_smul :
    operator C t M w v =
      (((-1) ^ (∑ᶠ β ∈ C.positiveRoots, C.corootPairing β x) * t ^ exponent C x : kˣ) : k) • u := by
  obtain ⟨σ, hσ⟩ := exists_ringHom_map_X ht
  have hq := pow_ne_one_of_map_X hσ
  have hC := IsLongestWord.isFiniteType C hw
  obtain ⟨n, hn⟩ := exists_toWeight_eq_sub_weightWord (C := C) w x
  have hw' := IsLongestWord.reverse C hw
  have h := prod_reverse_lusztigT_prod_lusztigT_apply hC hq hM hv hE hw.1 hn
  rw [prod_lusztigT_eq_of_isReducedWord hC ht hM hw'.1 hw.1
    (IsLongestWord.wordProd_eq C hw' hw)] at h
  nth_rw 2 [← hu] at h
  rw [← map_smul] at h
  rw [operator_apply hq hM hC w hv, prod_lusztigT_injective hq hM w h, smul_smul,
    ← Units.val_mul, zpow_exponent_mul_prod hn, finsum_corootPairing hw hn]

/-- The square of the half-twist at a vector `v` of weight `x` that every `E_i` kills. -/
theorem operator_operator_apply :
    operator C t M w (operator C t M w v) =
      (((-1) ^ (∑ᶠ β ∈ C.positiveRoots, C.corootPairing β x) * t ^ (2 * exponent C x) : kˣ) : k) •
        v := by
  obtain ⟨σ, hσ⟩ := exists_ringHom_map_X ht
  rw [operator_apply_of_forall_E_smul hM hv hu ht hw hE, map_smul,
    operator_apply_of_prod_lusztigT_apply hM hv hu (pow_ne_one_of_map_X hσ), smul_smul,
    ← Units.val_mul, mul_assoc, ← zpow_add, two_mul]

end

variable [Algebra ℚ k] [FiniteDimensional k M]
  (ht : Transcendental ℚ (((t ^ 2) ^ C.index : kˣ) : k))
  (hM : ⨆ μ, weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M μ = ⊤) {w : List I}
  (hw : C.IsLongestWord w)

include ht hM hw

/-- The square of the half-twist commutes with the quantum group. -/
theorem operator_operator_smul (a : Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)) (v : M) :
    operator C t M w (operator C t M w (a • v)) = a • operator C t M w (operator C t M w v) := by
  have hC := IsLongestWord.isFiniteType C hw
  obtain ⟨τ₀, hτ₀, -⟩ := existsUnique_isOppositionInvolution hC
  have h := reversesGenerators_operator hC ht hM hτ₀ hw
  refine LinearMap.congr_fun (Hopf.isRepHom_of_adjoin_eq_top
    (ρ := Algebra.lsmul k k M) (σ := Algebra.lsmul k k M) (f := operator C t M w * operator C t M w)
    adjoin_generators ?_ a) v
  simp only [← Module.End.mul_eq_comp]
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
  · rw [mul_assoc, h.E, mul_neg, ← mul_assoc, h.F, neg_mul, neg_neg, hτ₀.involutive, mul_assoc]
  · rw [mul_assoc, h.F, mul_neg, ← mul_assoc, h.E, neg_mul, neg_neg, hτ₀.involutive, mul_assoc]
  · have hκ : C.wordProd w (C.wordProd w μ) = μ := by
      have hw' := IsLongestWord.reverse C hw
      nth_rw 1 [IsLongestWord.wordProd_eq C hw hw']
      exact C.wordProd_reverse_apply w μ
    rw [mul_assoc, h.K, ← mul_assoc, h.K, hκ, mul_assoc]

/-- **The square of the half-twist.** If the vector `v` of weight `x`, which every `E_i` kills,
generates the module, then the square of the half-twist is multiplication by
`(-1) ^ ⟨x, 2 ρ^∨⟩ q ^ ((x, x) + 2 (x, ρ))`. -/
theorem operator_mul_operator {x : I → ℤ} {v : M}
    (hv : v ∈ weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M (C.weight x))
    (hE : ∀ i, E k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) i • v = 0)
    (hspan : Submodule.span (Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)) {v} = ⊤) :
    operator C t M w * operator C t M w =
      (((-1) ^ (∑ᶠ β ∈ C.positiveRoots, C.corootPairing β x) * t ^ (2 * exponent C x) : kˣ) : k) •
        1 := by
  refine LinearMap.ext fun u => ?_
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hspan ▸ Submodule.mem_top : u ∈ _)
  obtain ⟨σ, hσ⟩ := exists_ringHom_map_X ht
  have h := prod_lusztigT_injective (pow_ne_one_of_map_X hσ) hM w
  obtain ⟨v', hv'⟩ := LinearMap.injective_iff_surjective.1 h v
  rw [Module.End.mul_apply, operator_operator_smul ht hM hw,
    operator_operator_apply hM hv hv' ht hw hE, smul_comm]
  rfl

end QuantumGroup.HalfTwist
