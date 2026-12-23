/-
Irreducible representations of a quantum torus in terms of generators of its central exponents.
-/
import Canon.Lemmas.QuantumTorus.RootOfUnity.Classification
import Mathlib.Algebra.Module.BigOperators

/-!
# Representations and generators of the central exponents

Let `T = Skein.QuantumTorus k q ω` be a quantum torus of the lattice `ι → ℤ`, let `q ^ 2` be a
primitive `N`-th root of unity with `N` odd, and suppose that the central exponents are the
weights congruent modulo `N` to an integral combination of finitely many weights `v j`, which are
independent modulo `N`.  An irreducible representation is then described by the scalars `x i` of
the `N`-th powers of the generators and the scalars `y j` of `e (v j)`, subject to
`y j ^ N = q ^ (-(N ^ 2 * Q (v j))) * ∏ i, x i ^ v j i`.  Here `Q` is an integer function on the
lattice with `Q (a + b) ≡ Q a + Q b + ω a b` modulo `2`, such as the exponent of the Weyl
ordering.

## Main results

* `Skein.QuantumTorus.exists_centralData`: the scalars of an irreducible representation.
* `Skein.QuantumTorus.exists_linearEquiv_of_centralData`: they determine the representation.
* `Skein.QuantumTorus.exists_irreducible_of_centralData`: all scalars subject to the equations
  occur.
* `Skein.QuantumTorus.even_weylExponent_add`: the exponent of the Weyl ordering is such a `Q`.
-/

namespace Skein

namespace QuantumTorus

universe u v w w'

/-! ### Homomorphisms on a subgroup given by generators modulo `N` -/

section Lattice

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {κ : Type w'} [Fintype κ]
  {N : ℕ} {C : AddSubgroup (ι → ℤ)} {v : κ → ι → ℤ}

omit [Fintype ι] in
/-- The generators of a subgroup described modulo `N` lie in it. -/
theorem single_mem_and_mem_of_mem_iff
    (hC : ∀ a, a ∈ C ↔ ∃ c : κ → ℤ, ∀ i, (N : ℤ) ∣ a i - ∑ j, c j * v j i) :
    (∀ i, (Pi.single i (N : ℤ) : ι → ℤ) ∈ C) ∧ ∀ j, v j ∈ C := by
  classical
  refine ⟨fun i => (hC _).2 ⟨0, fun i' => ?_⟩,
    fun j => (hC _).2 ⟨Pi.single j 1, fun i' => ?_⟩⟩
  · by_cases h : i' = i
    · subst h; simp
    · simp [h]
  · rw [Finset.sum_eq_single j (fun j' _ hne => by simp [hne])
      (fun h => absurd (Finset.mem_univ j) h)]
    simp

/-- Every element of a subgroup described modulo `N` is an integral combination of its
generators. -/
theorem exists_combination_of_mem
    (hC : ∀ a, a ∈ C ↔ ∃ c : κ → ℤ, ∀ i, (N : ℤ) ∣ a i - ∑ j, c j * v j i) {a : ι → ℤ}
    (ha : a ∈ C) : ∃ (d : ι → ℤ) (c : κ → ℤ),
      ∑ i, d i • (Pi.single i (N : ℤ) : ι → ℤ) + ∑ j, c j • v j = a := by
  obtain ⟨c, hc⟩ := (hC a).1 ha
  choose d hd using hc
  refine ⟨d, c, funext fun i => ?_⟩
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  linear_combination -(hd i)

/-- An additive subgroup containing the generators contains the whole of a subgroup described
modulo `N`. -/
theorem le_of_generators_mem
    (hC : ∀ a, a ∈ C ↔ ∃ c : κ → ℤ, ∀ i, (N : ℤ) ∣ a i - ∑ j, c j * v j i)
    {D : AddSubgroup (ι → ℤ)} (hd : ∀ i, (Pi.single i (N : ℤ) : ι → ℤ) ∈ D)
    (hv : ∀ j, v j ∈ D) : C ≤ D := by
  intro a ha
  obtain ⟨d, c, rfl⟩ := exists_combination_of_mem hC ha
  exact D.add_mem (D.sum_mem fun i _ => D.zsmul_mem (hd i) _)
    (D.sum_mem fun j _ => D.zsmul_mem (hv j) _)

/-- **Extension from the generators.**  If the weights `v j` are independent modulo `N`, values
`x i` at the weight `N` on one index and `y j` at `v j` extend to an additive function on the
subgroup exactly under the relations `N • y j = ∑ i, v j i • x i`. -/
theorem exists_additive_of_relations {M : Type*} [AddCommGroup M] (hN : N ≠ 0)
    (hC : ∀ a, a ∈ C ↔ ∃ c : κ → ℤ, ∀ i, (N : ℤ) ∣ a i - ∑ j, c j * v j i)
    (hind : ∀ c : κ → ℤ, (∀ i, (N : ℤ) ∣ ∑ j, c j * v j i) → ∀ j, (N : ℤ) ∣ c j)
    (x : ι → M) (y : κ → M) (hxy : ∀ j, (N : ℤ) • y j = ∑ i, v j i • x i) :
    ∃ φ : C →+ M, (∀ i (h : (Pi.single i (N : ℤ) : ι → ℤ) ∈ C), φ ⟨_, h⟩ = x i) ∧
      ∀ j (h : v j ∈ C), φ ⟨_, h⟩ = y j := by
  classical
  let π : (ι → ℤ) → (κ → ℤ) → ι → ℤ := fun d c i => (N : ℤ) * d i + ∑ j, c j * v j i
  let Ψ : (ι → ℤ) → (κ → ℤ) → M := fun d c => ∑ i, d i • x i + ∑ j, c j • y j
  have hwd : ∀ d c d' c', π d c = π d' c' → Ψ d c = Ψ d' c' := by
    intro d c d' c' h
    have hi : ∀ i, ∑ j, (c j - c' j) * v j i = (N : ℤ) * (d' i - d i) := fun i => by
      have := congrFun h i
      simp only [π] at this
      simp only [sub_mul, Finset.sum_sub_distrib]
      linear_combination this
    choose e he using hind (fun j => c j - c' j) fun i => ⟨_, hi i⟩
    have hd : ∀ i, d' i - d i = ∑ j, e j * v j i := fun i => by
      refine mul_left_cancel₀ (Int.natCast_ne_zero.2 hN) ?_
      rw [← hi i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [he j, mul_assoc]
    have h1 : ∑ j, (c j - c' j) • y j = ∑ i, (d' i - d i) • x i := by
      calc ∑ j, (c j - c' j) • y j = ∑ j, e j • ∑ i, v j i • x i :=
            Finset.sum_congr rfl fun j _ => by rw [he j, ← hxy j, smul_smul, mul_comm]
        _ = ∑ i, ∑ j, (e j * v j i) • x i := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => by simp only [Finset.smul_sum, smul_smul]
        _ = _ := Finset.sum_congr rfl fun i _ => by rw [hd i, Finset.sum_smul]
    simp only [sub_smul, Finset.sum_sub_distrib] at h1
    simp only [Ψ]
    rw [sub_eq_sub_iff_add_eq_add] at h1
    rw [add_comm, h1, add_comm]
  have hex : ∀ a : C, ∃ d c, π d c = (a : ι → ℤ) := by
    intro a
    obtain ⟨c, hc⟩ := (hC a).1 a.2
    choose d hd using hc
    exact ⟨d, c, funext fun i => by simp only [π]; linear_combination -(hd i)⟩
  choose dd cc hdc using hex
  refine ⟨AddMonoidHom.mk' (fun a => Ψ (dd a) (cc a)) fun a b => ?_, fun i h => ?_, fun j h => ?_⟩
  · rw [hwd (dd (a + b)) (cc (a + b)) (dd a + dd b) (cc a + cc b)]
    · simp only [Ψ, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      abel
    · rw [hdc, AddSubgroup.coe_add, ← hdc a, ← hdc b]
      funext i
      simp only [π, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      ring
  · rw [AddMonoidHom.mk'_apply, hwd _ _ (Pi.single i 1) 0]
    · simp [Ψ, Pi.single_apply, ite_smul]
    · rw [hdc]
      funext i'
      simp [π, Pi.single_apply]
  · rw [AddMonoidHom.mk'_apply, hwd _ _ 0 (Pi.single j 1)]
    · simp [Ψ, Pi.single_apply, ite_smul]
    · rw [hdc]
      funext i'
      simp [π, Pi.single_apply, ite_mul]

end Lattice

/-! ### Signs -/

section Sign

variable {k : Type u} [Field k] {q : kˣ} {N : ℕ}

/-- If `(q ^ 2) ^ N = 1` and `N` is odd, `q` raised to a multiple of `N` is the sign `q ^ N`
raised to the same exponent. -/
theorem zpow_eq_pow_zpow_of_dvd (hq : IsPrimitiveRoot (q ^ 2) N) (hN : Odd N) {z : ℤ}
    (hz : (N : ℤ) ∣ z) : q ^ z = (q ^ N) ^ z := by
  obtain ⟨t, rfl⟩ := hz
  obtain ⟨r, hr⟩ := hN
  rw [← zpow_natCast q N, ← zpow_mul,
    show (N : ℤ) * ((N : ℤ) * t) = (N : ℤ) * t + (2 * (N : ℤ)) * ((r : ℤ) * t) by
      rw [hr]; push_cast; ring, zpow_add,
    zpow_mul q (2 * (N : ℤ)), zpow_mul q 2, zpow_ofNat, zpow_natCast, hq.pow_eq_one, one_zpow,
    mul_one]

/-- The sign `q ^ N` only depends on the parity of the exponent. -/
theorem pow_zpow_eq_of_even_sub (hq : IsPrimitiveRoot (q ^ 2) N) {y z : ℤ} (h : Even (y - z)) :
    (q ^ N) ^ y = (q ^ N) ^ z := by
  obtain ⟨t, ht⟩ := h
  rw [show y = z + 2 * t by omega, zpow_add, zpow_mul, zpow_ofNat, ← pow_mul, mul_comm N 2,
    pow_mul, hq.pow_eq_one, one_zpow, mul_one]

end Sign

/-- For `a` with `ω a a = 0`, the generator of `N • a` is the `N`-th power of that of `a`. -/
theorem e_nsmul_eq_pow {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ]
    {ω : Λ →+ Λ →+ ℤ} (a : Λ) (h : ω a a = 0) (n : ℕ) : e q ω (n • a) = e q ω a ^ n := by
  have h1 := congrArg Units.val (eUnit_zpow (q := q) a h (n : ℤ))
  rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_eUnit, coe_eUnit, natCast_zsmul] at h1
  exact h1.symm

variable {k : Type u} [Field k] {q : kˣ} {ι : Type v} [Fintype ι] [DecidableEq ι]
  {ω : (ι → ℤ) →+ (ι → ℤ) →+ ℤ} {κ : Type w'} [Fintype κ] {N : ℕ} {v : κ → ι → ℤ}

omit [Fintype ι] [DecidableEq ι] in
/-- On the central exponents of an alternating form the cocycle `q ^ ω a b` is the sign
`(q ^ N) ^ ω a b`. -/
theorem zpow_form_eq_of_mem_centralExponents (hq : IsPrimitiveRoot (q ^ 2) N) (hN : Odd N)
    (hskew : ∀ a b, ω b a = -ω a b) {a : ι → ℤ} (ha : a ∈ centralExponents q ω) (b : ι → ℤ) :
    q ^ ω a b = (q ^ N) ^ ω a b := by
  refine zpow_eq_pow_zpow_of_dvd hq hN ((hq.zpow_eq_one_iff_dvd _).1 ?_)
  have h := ha b
  rw [hskew a b, sub_neg_eq_add, ← two_mul, zpow_mul, zpow_ofNat] at h
  exact h

variable {V : Type w} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- **The scalars of an irreducible representation.**  The `N`-th powers of the generators and
the `e (v j)` act by non-zero scalars `x i` and `y j`, and these satisfy
`y j ^ N = q ^ (-(N ^ 2 * Q (v j))) * ∏ i, x i ^ v j i`. -/
theorem exists_centralData [IsAlgClosed k] [Nontrivial V]
    (hq : IsPrimitiveRoot (q ^ 2) N) (hN : Odd N) (hskew : ∀ a b, ω b a = -ω a b)
    (hC : ∀ a, a ∈ centralExponents q ω ↔
      ∃ c : κ → ℤ, ∀ i, (N : ℤ) ∣ a i - ∑ j, c j * v j i)
    (Q : (ι → ℤ) → ℤ) (hQ : ∀ a b, Even (Q (a + b) - Q a - Q b - ω a b))
    (hQN : ∀ i, Q (Pi.single i (N : ℤ)) = 0)
    (ρ : QuantumTorus k q ω →ₐ[k] Module.End k V)
    (hρ : ∀ W : Submodule k V, (∀ x, ∀ v ∈ W, ρ x v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ (x : ι → kˣ) (y : κ → kˣ),
      (∀ i, ρ (e q ω (Pi.single i 1) ^ N) = (x i : k) • 1) ∧
      (∀ j, ρ (e q ω (v j)) = (y j : k) • 1) ∧
      ∀ j, y j ^ N = q ^ (-((N : ℤ) ^ 2 * Q (v j))) * ∏ i, x i ^ v j i := by
  classical
  have hex : ∀ a : centralExponents q ω,
      ∃ c : kˣ, ρ (e q ω (a : ι → ℤ)) = (c : k) • 1 := fun a => by
    obtain ⟨⟨c, hc, -⟩, hne⟩ := existsUnique_apply_e_eq_smul_one ρ hρ a.2
    exact ⟨Units.mk0 c (hne c hc), hc⟩
  choose χ hχ using hex
  obtain ⟨hsingle, hv⟩ := single_mem_and_mem_of_mem_iff hC
  -- the untwisted character
  let φ : centralExponents q ω →+ Additive kˣ := AddMonoidHom.mk'
    (fun a => Additive.ofMul ((q ^ N) ^ Q (a : ι → ℤ) * χ a)) fun a b => by
      have h : χ a * χ b = q ^ ω (a : ι → ℤ) b * χ (a + b) := Units.ext (by
        rw [Units.val_mul, Units.val_mul]
        exact mul_eq_of_apply_e_eq_smul_one ρ (hχ a) (hχ b) (hχ (a + b)))
      rw [← ofMul_mul, AddSubgroup.coe_add, mul_mul_mul_comm, h, ← zpow_add, ← mul_assoc,
        zpow_form_eq_of_mem_centralExponents hq hN hskew a.2, ← zpow_add]
      congr 2
      refine pow_zpow_eq_of_even_sub hq ?_
      obtain ⟨t, ht⟩ := hQ (a : ι → ℤ) b
      exact ⟨t + 0, by omega⟩
  refine ⟨fun i => χ ⟨_, hsingle i⟩, fun j => χ ⟨_, hv j⟩, fun i => ?_, fun j => hχ ⟨_, hv j⟩,
    fun j => ?_⟩
  · have h0 : ω (Pi.single i 1) (Pi.single i 1) = 0 := by
      have := hskew (Pi.single i 1) (Pi.single i 1)
      omega
    rw [← e_nsmul_eq_pow _ h0, ← Pi.single_smul, nsmul_one]
    exact hχ ⟨_, hsingle i⟩
  · have hsum : (N : ℤ) • (⟨v j, hv j⟩ : centralExponents q ω) =
        ∑ i, v j i • (⟨Pi.single i (N : ℤ), hsingle i⟩ : centralExponents q ω) := by
      refine Subtype.ext (funext fun i' => ?_)
      rw [AddSubgroup.coe_zsmul, AddSubgroup.val_finsetSum]
      simp [Pi.single_apply, Finset.sum_apply, mul_comm]
    have h := congrArg φ hsum
    simp only [map_sum, map_zsmul, φ, AddMonoidHom.mk'_apply] at h
    have h' := congrArg Additive.toMul h
    simp only [toMul_zsmul, toMul_ofMul, toMul_sum, hQN, zpow_zero, one_mul, zpow_natCast,
      mul_pow] at h'
    have hsign : q ^ (-((N : ℤ) ^ 2 * Q (v j))) * ((q ^ N) ^ Q (v j)) ^ N = 1 := by
      rw [← zpow_natCast ((q ^ N) ^ Q (v j)), ← zpow_natCast q N, ← zpow_mul, ← zpow_mul,
        ← zpow_add, show -((N : ℤ) ^ 2 * Q (v j)) + (N : ℤ) * (Q (v j) * (N : ℤ)) = 0 by ring,
        zpow_zero]
    rw [← h', ← mul_assoc, hsign, one_mul]

omit [FiniteDimensional k V] [Fintype ι] [DecidableEq ι] in
/-- If `e a` acts by the non-zero scalar `c` and `ω a a = 0`, then `e (-a)` acts by `c⁻¹`. -/
theorem apply_e_neg_eq (σ : QuantumTorus k q ω →ₐ[k] Module.End k V) {a : ι → ℤ}
    (h0 : ω a a = 0) {c : k} (hc : c ≠ 0) (hσ : σ (e q ω a) = c • 1) :
    σ (e q ω (-a)) = c⁻¹ • 1 := by
  have h := congrArg σ (e_mul_e_neg (q := q) (ω := ω) a)
  rw [h0, neg_zero, zpow_zero, Units.val_one, one_smul, map_one, map_mul, hσ, smul_mul_assoc,
    one_mul] at h
  rw [← h, inv_smul_smul₀ hc]

/-- **The scalars determine the representation.**  Two irreducible representations with the
same scalars on the generators of the central exponents are isomorphic. -/
theorem exists_linearEquiv_of_centralData [IsAlgClosed k] [Nontrivial V]
    [Finite ((ι → ℤ) ⧸ centralExponents q ω)]
    (hskew : ∀ a b, ω b a = -ω a b)
    (hC : ∀ a, a ∈ centralExponents q ω ↔
      ∃ c : κ → ℤ, ∀ i, (N : ℤ) ∣ a i - ∑ j, c j * v j i)
    {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W] [Nontrivial W]
    (ρ₁ : QuantumTorus k q ω →ₐ[k] Module.End k V)
    (h₁ : ∀ U : Submodule k V, (∀ x, ∀ v ∈ U, ρ₁ x v ∈ U) → U = ⊥ ∨ U = ⊤)
    (ρ₂ : QuantumTorus k q ω →ₐ[k] Module.End k W)
    (h₂ : ∀ U : Submodule k W, (∀ x, ∀ v ∈ U, ρ₂ x v ∈ U) → U = ⊥ ∨ U = ⊤)
    (x : ι → k) (y : κ → k)
    (hx₁ : ∀ i, ρ₁ (e q ω (Pi.single i 1) ^ N) = x i • 1)
    (hy₁ : ∀ j, ρ₁ (e q ω (v j)) = y j • 1)
    (hx₂ : ∀ i, ρ₂ (e q ω (Pi.single i 1) ^ N) = x i • 1)
    (hy₂ : ∀ j, ρ₂ (e q ω (v j)) = y j • 1) :
    ∃ L : V ≃ₗ[k] W, ∀ z u, L (ρ₁ z u) = ρ₂ z (L u) := by
  obtain ⟨hsingle, hv⟩ := single_mem_and_mem_of_mem_iff hC
  let D : AddSubgroup (ι → ℤ) :=
    { carrier := {a | ∃ c : k, c ≠ 0 ∧ ρ₁ (e q ω a) = c • 1 ∧ ρ₂ (e q ω a) = c • 1}
      zero_mem' := ⟨1, one_ne_zero, by simp [e_zero], by simp [e_zero]⟩
      add_mem' := fun {a b} ⟨c, hc, hc₁, hc₂⟩ ⟨d, hd, hd₁, hd₂⟩ =>
        ⟨((q ^ (-ω a b) : kˣ) : k) * (c * d),
          mul_ne_zero (Units.ne_zero _) (mul_ne_zero hc hd),
          by rw [e_add q ω, map_smul, map_mul, hc₁, hd₁, smul_mul_smul_comm, one_mul, smul_smul],
          by rw [e_add q ω, map_smul, map_mul, hc₂, hd₂, smul_mul_smul_comm, one_mul, smul_smul]⟩
      neg_mem' := fun {a} ⟨c, hc, hc₁, hc₂⟩ => by
        have h0 : ω a a = 0 := by have := hskew a a; omega
        exact ⟨c⁻¹, inv_ne_zero hc, apply_e_neg_eq ρ₁ h0 hc hc₁, apply_e_neg_eq ρ₂ h0 hc hc₂⟩ }
  have hmem : ∀ a ∈ centralExponents q ω, ∀ c : k,
      ρ₁ (e q ω a) = c • 1 → ρ₂ (e q ω a) = c • 1 → a ∈ D := fun a ha c hc hc' =>
    ⟨c, (existsUnique_apply_e_eq_smul_one ρ₁ h₁ ha).2 c hc, hc, hc'⟩
  have hle : centralExponents q ω ≤ D := le_of_generators_mem hC
    (fun i => by
      have h0 : ω (Pi.single i 1) (Pi.single i 1) = 0 := by
        have := hskew (Pi.single i 1) (Pi.single i 1)
        omega
      refine hmem _ (hsingle i) (x i) ?_ ?_
      · rw [← hx₁ i, ← e_nsmul_eq_pow _ h0, ← Pi.single_smul, nsmul_one]
      · rw [← hx₂ i, ← e_nsmul_eq_pow _ h0, ← Pi.single_smul, nsmul_one])
    (fun j => hmem _ (hv j) (y j) (hy₁ j) (hy₂ j))
  exact exists_linearEquiv_of_apply_e_eq ρ₁ h₁ ρ₂ h₂ fun a ha => by
    obtain ⟨c, -, hc⟩ := hle ha
    exact ⟨c, hc⟩

/-- **All data occur.**  Non-zero scalars subject to
`y j ^ N = q ^ (-(N ^ 2 * Q (v j))) * ∏ i, x i ^ v j i` are those of an irreducible
representation. -/
theorem exists_irreducible_of_centralData [Finite ((ι → ℤ) ⧸ centralExponents q ω)]
    (hq : IsPrimitiveRoot (q ^ 2) N) (hN : Odd N) (hskew : ∀ a b, ω b a = -ω a b)
    (hC : ∀ a, a ∈ centralExponents q ω ↔
      ∃ c : κ → ℤ, ∀ i, (N : ℤ) ∣ a i - ∑ j, c j * v j i)
    (hind : ∀ c : κ → ℤ, (∀ i, (N : ℤ) ∣ ∑ j, c j * v j i) → ∀ j, (N : ℤ) ∣ c j)
    (Q : (ι → ℤ) → ℤ) (hQ : ∀ a b, Even (Q (a + b) - Q a - Q b - ω a b))
    (hQN : ∀ i, Q (Pi.single i (N : ℤ)) = 0) (x : ι → kˣ) (y : κ → kˣ)
    (hxy : ∀ j, y j ^ N = q ^ (-((N : ℤ) ^ 2 * Q (v j))) * ∏ i, x i ^ v j i) :
    ∃ (n : ℕ) (ρ : QuantumTorus k q ω →ₐ[k] Module.End k (Fin n → k)),
      Nontrivial (Fin n → k) ∧
      (∀ W : Submodule k (Fin n → k), (∀ x, ∀ v ∈ W, ρ x v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      (∀ i, ρ (e q ω (Pi.single i 1) ^ N) = (x i : k) • 1) ∧
      ∀ j, ρ (e q ω (v j)) = (y j : k) • 1 := by
  classical
  obtain ⟨hsingle, hv⟩ := single_mem_and_mem_of_mem_iff hC
  obtain ⟨φ, hφx, hφy⟩ := exists_additive_of_relations (M := Additive kˣ) hN.pos.ne' hC hind
    (fun i => Additive.ofMul (x i)) (fun j => Additive.ofMul ((q ^ N) ^ Q (v j) * y j))
    fun j => by
      apply Additive.toMul.injective
      simp only [toMul_zsmul, toMul_ofMul, toMul_sum, zpow_natCast, mul_pow]
      rw [hxy j, ← mul_assoc, ← zpow_natCast ((q ^ N) ^ Q (v j)), ← zpow_natCast q N, ← zpow_mul,
        ← zpow_mul, ← zpow_add,
        show (N : ℤ) * (Q (v j) * (N : ℤ)) + -((N : ℤ) ^ 2 * Q (v j)) = 0 by ring, zpow_zero,
        one_mul]
  let χ : (ι → ℤ) → k := fun a => if ha : a ∈ centralExponents q ω then
    (((q ^ N) ^ Q a * (φ ⟨a, ha⟩).toMul : kˣ) : k) else 0
  have heven : ∀ z : ℤ, (q ^ N) ^ (z + z) = 1 := fun z => by
    rw [pow_zpow_eq_of_even_sub hq (z := 0) (by exact ⟨z, by omega⟩), zpow_zero]
  have hχ₀ : χ 0 = 1 := by
    simp only [χ, dif_pos (centralExponents q ω).zero_mem]
    have h := hQ 0 0
    simp only [add_zero, sub_self, zero_sub, map_zero, sub_zero,
      even_neg] at h
    rw [show (⟨0, (centralExponents q ω).zero_mem⟩ : centralExponents q ω) = 0 from rfl, map_zero,
      toMul_zero, mul_one, pow_zpow_eq_of_even_sub hq (z := 0) (by rwa [sub_zero]), zpow_zero,
      Units.val_one]
  have hχ : ∀ a ∈ centralExponents q ω, ∀ b ∈ centralExponents q ω,
      χ a * χ b = ((q ^ ω a b : kˣ) : k) * χ (a + b) := by
    intro a ha b hb
    simp only [χ, dif_pos ha, dif_pos hb, dif_pos ((centralExponents q ω).add_mem ha hb),
      ← Units.val_mul]
    congr 1
    rw [show (⟨a + b, (centralExponents q ω).add_mem ha hb⟩ : centralExponents q ω) =
        ⟨a, ha⟩ + ⟨b, hb⟩ from rfl, map_add, toMul_add, mul_mul_mul_comm, ← zpow_add,
      zpow_form_eq_of_mem_centralExponents hq hN hskew ha, ← mul_assoc ((q ^ N) ^ ω a b),
      ← zpow_add]
    congr 1
    refine pow_zpow_eq_of_even_sub hq ?_
    obtain ⟨t, ht⟩ := hQ a b
    exact ⟨-(t + ω a b), by omega⟩
  obtain ⟨n, ρ, hn, hirr, hρ⟩ := exists_irreducible_apply_e_eq (q := q) (ω := ω) χ hχ₀ hχ
  refine ⟨n, ρ, hn, hirr, fun i => ?_, fun j => ?_⟩
  · have h0 : ω (Pi.single i 1) (Pi.single i 1) = 0 := by
      have := hskew (Pi.single i 1) (Pi.single i 1)
      omega
    rw [← e_nsmul_eq_pow _ h0, ← Pi.single_smul, nsmul_one, hρ _ (hsingle i)]
    simp only [χ, dif_pos (hsingle i), hφx, toMul_ofMul, hQN, zpow_zero, one_mul]
  · rw [hρ _ (hv j)]
    simp only [χ, dif_pos (hv j), hφy, toMul_ofMul, ← mul_assoc, ← zpow_add, heven, one_mul]

omit [DecidableEq ι] in
/-- The exponent `∑ i < j, σ i j * a i * a j` of the Weyl ordering refines an alternating form
with matrix `σ` modulo `2`. -/
theorem even_weylExponent_add [LinearOrder ι] (σ : ι → ι → ℤ) (hσ : ∀ i j, σ j i = -σ i j)
    (hω : ∀ a b, ω a b = ∑ i, ∑ j, σ i j * (a i * b j)) (a b : ι → ℤ) :
    Even ((∑ i, ∑ j, if i < j then σ i j * ((a + b) i * (a + b) j) else 0) -
      (∑ i, ∑ j, if i < j then σ i j * (a i * a j) else 0) -
      (∑ i, ∑ j, if i < j then σ i j * (b i * b j) else 0) - ω a b) := by
  have hsum : ω a b =
      ∑ i, ∑ j, if i < j then σ i j * (a i * b j) + σ j i * (a j * b i) else 0 := by
    have h : ∀ i j, σ i j * (a i * b j) = (if i < j then σ i j * (a i * b j) else 0) +
        (if j < i then σ i j * (a i * b j) else 0) := fun i j => by
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.asymm]
      · subst h
        have := hσ i i
        simp [show σ i i = 0 by omega]
      · simp [h, h.asymm]
    rw [hω, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j]
    simp only [Finset.sum_add_distrib]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      split_ifs <;> simp
  refine ⟨∑ i, ∑ j, if i < j then σ i j * (a j * b i) else 0, ?_⟩
  rw [hsum]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [hσ i j, Pi.add_apply, Pi.add_apply]
    ring
  · ring

end QuantumTorus

end Skein
