/-
The quasi-R-matrix of quantum `sl₂`: the family of its components over a field.
-/
import Canon.Lemmas.QuantumGroup.MonomialSpan
import Canon.Lemmas.QuantumGroup.RestrictedQuasiR

/-!
# The quasi-R-matrix of quantum `sl₂`

For a Cartan datum on an index set with one element, with generators `E`, `F`, `K = K_α` and
`v = q ^ d`, the family `Θ_(n α) = c n • F ^ n ⊗ E ^ n` (`Uq.rankOneFamily`) has the properties
of a quasi-R-matrix for the coproduct `Δ E = E ⊗ 1 + K ⊗ E`, `Δ F = F ⊗ K⁻¹ + 1 ⊗ F` as soon
as `c 0 = 1` and `c (m + 1) [m + 1] / (v - v⁻¹) = -v ^ (-m) c m` for all `m`:

* `Uq.rankOneFamily_zero`: `Θ_0 = 1 ⊗ 1`;
* `Uq.rankOneFamily_mem_span`: `Θ_ν` lies in `U⁻_ν ⊗ U⁺_ν`;
* `Uq.rankOneFamily_comul_E_mul`, `Uq.rankOneFamily_comul_F_mul`: `Δ(u) Θ = Θ Δ̄(u)` for
  `u = E` and `u = F`, degree by degree.

The coefficients `quasiRTermCoeff v n / [n]! ^ 2`, with
`quasiRTermCoeff v n = (-1) ^ n v ^ (-n (n - 1) / 2) (v - v⁻¹) ⋯ (v ^ n - v ^ (-n))`, satisfy
the recursion (`Uq.quasiRTermCoeff_mul_inv_sq_succ`).
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} [Unique I] {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

/-- The family `Θ_(n α) = c n • F ^ n ⊗ E ^ n`, `n ≥ 0`, in the tensor square of a quantum group
of rank one; it is zero in the degrees `n α` with `n < 0`. -/
noncomputable def rankOneFamily (c : ℕ → k) : (I →₀ ℤ) →
    Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) := fun ν =>
  if 0 ≤ ν default then
    c (ν default).toNat • ((F k q (RootDatum.rootLattice C) default ^ (ν default).toNat) ⊗ₜ[k]
      (E k q (RootDatum.rootLattice C) default ^ (ν default).toNat))
  else 0

variable {q C}

/-- The family in the degree `n α`, `n ≥ 0`. -/
theorem rankOneFamily_of_eq (c : ℕ → k) {ν : I →₀ ℤ} {n : ℕ} (hν : ν default = n) :
    rankOneFamily q C c ν = c n • ((F k q (RootDatum.rootLattice C) default ^ n) ⊗ₜ[k]
      (E k q (RootDatum.rootLattice C) default ^ n)) := by
  unfold rankOneFamily
  rw [if_pos (by omega), hν, Int.toNat_natCast]

/-- The family in the degrees `n α`, `n < 0`. -/
theorem rankOneFamily_of_neg (c : ℕ → k) {ν : I →₀ ℤ} (hν : ν default < 0) :
    rankOneFamily q C c ν = 0 := by
  unfold rankOneFamily
  rw [if_neg (by omega)]

/-- In rank one an element of the root lattice is a multiple of the simple root. -/
theorem eq_single_default (ν : I →₀ ℤ) : ν = Finsupp.single default (ν default) := by
  ext
  rw [Finsupp.single_eq_same]

/-- The coefficient of `ν - α`. -/
theorem sub_root_default (ν : I →₀ ℤ) :
    (ν - (RootDatum.rootLattice C).root default) default = ν default - 1 := by
  rw [Finsupp.sub_apply, LatticeDatum.rootLattice_root, Finsupp.single_eq_same]

/-- The `n`-th power of `x` lies in the piece of degree `n α`. -/
theorem pow_mem_monomialSpan (x : I → Uq k q (RootDatum.rootLattice C)) {ν : I →₀ ℤ} {n : ℕ}
    (hν : ν default = n) : x default ^ n ∈ monomialSpan k q C x ν := by
  refine Submodule.subset_span ⟨List.replicate n default, ?_, ?_⟩
  · rw [List.map_replicate, List.sum_replicate, LatticeDatum.rootLattice_root,
      eq_single_default ν, hν, Finsupp.smul_single, nsmul_eq_mul, mul_one]
  · rw [List.map_replicate, List.prod_replicate]

/-- The component of degree zero of the family is `1` when `c 0 = 1`. -/
theorem rankOneFamily_zero {c : ℕ → k} (hc0 : c 0 = 1) : rankOneFamily q C c 0 = 1 := by
  rw [rankOneFamily_of_eq c (n := 0) (by simp), hc0, one_smul, pow_zero, pow_zero]
  rfl

/-- The component of degree `ν` of the family lies in `U⁻_ν ⊗ U⁺_ν`. -/
theorem rankOneFamily_mem_span (c : ℕ → k) (ν : I →₀ ℤ) :
    rankOneFamily q C c ν ∈ Submodule.span k {t | ∃ x ∈ monomialSpan k q C (F k q _) ν,
      ∃ y ∈ monomialSpan k q C (E k q _) ν, t = x ⊗ₜ[k] y} := by
  rcases lt_or_ge (ν default) 0 with h0 | h0
  · rw [rankOneFamily_of_neg c h0]
    exact Submodule.zero_mem _
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    rw [rankOneFamily_of_eq c hn]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨_, pow_mem_monomialSpan _ hn, _, pow_mem_monomialSpan _ hn, rfl⟩

/-- `Δ(E) Θ = Θ Δ̄(E)` in degree `ν`, for the family `Θ_(n α) = c n • F ^ n ⊗ E ^ n` with
`c 0 = 1` and `c (m + 1) [m + 1] / (v - v⁻¹) = -v ^ (-m) c m`, `v = q ^ d`. -/
theorem rankOneFamily_comul_E_mul {c : ℕ → k} (hc0 : c 0 = 1)
    (hc : ∀ m, c (m + 1) * ((((q ^ C.d default : kˣ) : k) -
        (((q ^ C.d default)⁻¹ : kˣ) : k))⁻¹ * qInt (q ^ C.d default) ((m : ℤ) + 1)) =
      -((((q ^ C.d default)⁻¹ : kˣ) : k) ^ m * c m)) (ν : I →₀ ℤ) (i : I) :
    (E k q _ i ⊗ₜ[k] 1) * rankOneFamily q C c ν +
        (K k q _ ((RootDatum.rootLattice C).root i) ⊗ₜ[k] E k q _ i) *
          rankOneFamily q C c (ν - (RootDatum.rootLattice C).root i) =
      rankOneFamily q C c ν * (E k q _ i ⊗ₜ[k] 1) +
        rankOneFamily q C c (ν - (RootDatum.rootLattice C).root i) *
          (K k q _ (-(RootDatum.rootLattice C).root i) ⊗ₜ[k] E k q _ i) := by
  have rel := rel_root k q (RootDatum.rootLattice C) (default : I)
  set v : kˣ := q ^ C.d default with hv
  set d : k := ((v : k) - ((v⁻¹ : kˣ) : k))⁻¹ with hd
  set e := E k q (RootDatum.rootLattice C) default with he
  set f := F k q (RootDatum.rootLattice C) default with hf
  set g := K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root default) with hg
  set g' := K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root default) with hg'
  have hxy : ∀ m : ℕ, (v : k) ^ m * ((v⁻¹ : kˣ) : k) ^ m = 1 := fun m => by
    rw [← mul_pow, Units.mul_inv, one_pow]
  have keyE : ∀ m : ℕ, c (m + 1) • (e * f ^ (m + 1) - f ^ (m + 1) * e) =
      c m • (f ^ m * g' - g * f ^ m) := by
    intro m
    rw [rel.E_mul_F_pow_succ m, rel.K_mul_F_pow m]
    simp only [mul_sub, smul_sub, mul_smul_comm, smul_smul]
    have h1 : c (m + 1) * (d * qInt v ((m : ℤ) + 1) * ((v⁻¹ : kˣ) : k) ^ m) =
        -(c m * ((v⁻¹ : kˣ) : k) ^ (2 * m)) := by
      linear_combination ((v⁻¹ : kˣ) : k) ^ m * hc m
    have h2 : c (m + 1) * (d * qInt v ((m : ℤ) + 1) * (v : k) ^ m) = -c m := by
      linear_combination (v : k) ^ m * hc m - c m * hxy m
    rw [h1, h2]
    module
  rw [Unique.eq_default i]
  rcases lt_trichotomy (ν default) 0 with h0 | h0 | h0
  · rw [rankOneFamily_of_neg c h0,
      rankOneFamily_of_neg c (by rw [sub_root_default]; omega)]
    simp
  · rw [rankOneFamily_of_eq c (n := 0) (by simpa using h0),
      rankOneFamily_of_neg c (by rw [sub_root_default]; omega), hc0, one_smul, pow_zero,
      pow_zero, ← Algebra.TensorProduct.one_def, mul_one, one_mul, mul_zero, zero_mul]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, ν default = ((m + 1 : ℕ) : ℤ) :=
      ⟨(ν default - 1).toNat, by push_cast; omega⟩
    rw [rankOneFamily_of_eq c hm,
      rankOneFamily_of_eq c (n := m) (by rw [sub_root_default, hm]; push_cast; ring)]
    simp only [mul_smul_comm, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, ← he, ← hf, ← hg, ← hg', ← pow_succ, ← pow_succ']
    have h := congrArg (fun x => x ⊗ₜ[k] (e ^ (m + 1))) (keyE m)
    simp only [TensorProduct.sub_tmul, smul_sub] at h
    simp only [TensorProduct.smul_tmul']
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel

/-- `Δ(F) Θ = Θ Δ̄(F)` in degree `ν`, for the family `Θ_(n α) = c n • F ^ n ⊗ E ^ n` with
`c 0 = 1` and `c (m + 1) [m + 1] / (v - v⁻¹) = -v ^ (-m) c m`, `v = q ^ d`. -/
theorem rankOneFamily_comul_F_mul {c : ℕ → k} (hc0 : c 0 = 1)
    (hc : ∀ m, c (m + 1) * ((((q ^ C.d default : kˣ) : k) -
        (((q ^ C.d default)⁻¹ : kˣ) : k))⁻¹ * qInt (q ^ C.d default) ((m : ℤ) + 1)) =
      -((((q ^ C.d default)⁻¹ : kˣ) : k) ^ m * c m)) (ν : I →₀ ℤ) (i : I) :
    (1 ⊗ₜ[k] F k q _ i) * rankOneFamily q C c ν +
        (F k q _ i ⊗ₜ[k] K k q _ (-(RootDatum.rootLattice C).root i)) *
          rankOneFamily q C c (ν - (RootDatum.rootLattice C).root i) =
      rankOneFamily q C c ν * (1 ⊗ₜ[k] F k q _ i) +
        rankOneFamily q C c (ν - (RootDatum.rootLattice C).root i) *
          (F k q _ i ⊗ₜ[k] K k q _ ((RootDatum.rootLattice C).root i)) := by
  have rel := rel_root k q (RootDatum.rootLattice C) (default : I)
  set v : kˣ := q ^ C.d default with hv
  set d : k := ((v : k) - ((v⁻¹ : kˣ) : k))⁻¹ with hd
  set e := E k q (RootDatum.rootLattice C) default with he
  set f := F k q (RootDatum.rootLattice C) default with hf
  set g := K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root default) with hg
  set g' := K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root default) with hg'
  have hxy : ∀ m : ℕ, (v : k) ^ m * ((v⁻¹ : kˣ) : k) ^ m = 1 := fun m => by
    rw [← mul_pow, Units.mul_inv, one_pow]
  have keyF : ∀ m : ℕ, c (m + 1) • (f * e ^ (m + 1) - e ^ (m + 1) * f) =
      c m • (e ^ m * g - g' * e ^ m) := by
    intro m
    rw [rel.swap.E_mul_F_pow_succ m, rel.Kinv_mul_E_pow m]
    simp only [mul_sub, smul_sub, mul_smul_comm, smul_smul]
    have h1 : c (m + 1) * (d * qInt v ((m : ℤ) + 1) * ((v⁻¹ : kˣ) : k) ^ m) =
        -(c m * ((v⁻¹ : kˣ) : k) ^ (2 * m)) := by
      linear_combination ((v⁻¹ : kˣ) : k) ^ m * hc m
    have h2 : c (m + 1) * (d * qInt v ((m : ℤ) + 1) * (v : k) ^ m) = -c m := by
      linear_combination (v : k) ^ m * hc m - c m * hxy m
    rw [h1, h2]
    module
  rw [Unique.eq_default i]
  rcases lt_trichotomy (ν default) 0 with h0 | h0 | h0
  · rw [rankOneFamily_of_neg c h0,
      rankOneFamily_of_neg c (by rw [sub_root_default]; omega)]
    simp
  · rw [rankOneFamily_of_eq c (n := 0) (by simpa using h0),
      rankOneFamily_of_neg c (by rw [sub_root_default]; omega), hc0, one_smul, pow_zero,
      pow_zero, ← Algebra.TensorProduct.one_def, mul_one, one_mul, mul_zero, zero_mul]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, ν default = ((m + 1 : ℕ) : ℤ) :=
      ⟨(ν default - 1).toNat, by push_cast; omega⟩
    rw [rankOneFamily_of_eq c hm,
      rankOneFamily_of_eq c (n := m) (by rw [sub_root_default, hm]; push_cast; ring)]
    simp only [mul_smul_comm, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, ← he, ← hf, ← hg, ← hg', ← pow_succ, ← pow_succ']
    have h := congrArg (fun x => (f ^ (m + 1)) ⊗ₜ[k] x) (keyF m)
    simp only [TensorProduct.tmul_sub, smul_sub, TensorProduct.tmul_smul] at h
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel

end Uq

section coeff

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The coefficient `(-1) ^ n v ^ (-n (n - 1) / 2) (v - v⁻¹) (v² - v⁻²) ⋯ (v ^ n - v ^ (-n))` of
`F^(n) ⊗ E^(n)` in the quasi-R-matrix of quantum `sl₂` at `v`, written in the divided powers. -/
def quasiRTermCoeff (n : ℕ) : R :=
  (-1) ^ n * ((v⁻¹ : Rˣ) : R) ^ n.choose 2 *
    ∏ a ∈ Finset.range n, ((v : R) ^ (a + 1) - ((v⁻¹ : Rˣ) : R) ^ (a + 1))

/-- The coefficient of the term of degree zero is `1`. -/
@[simp]
theorem quasiRTermCoeff_zero : quasiRTermCoeff v 0 = 1 := by
  simp [quasiRTermCoeff]

/-- The coefficient of the term of degree one is `-(v - v⁻¹)`. -/
theorem quasiRTermCoeff_one : quasiRTermCoeff v 1 = -((v : R) - ((v⁻¹ : Rˣ) : R)) := by
  simp [quasiRTermCoeff]

/-- The recursion of the coefficients. -/
theorem quasiRTermCoeff_succ (n : ℕ) :
    quasiRTermCoeff v (n + 1) = -(((v⁻¹ : Rˣ) : R) ^ n *
      ((v : R) ^ (n + 1) - ((v⁻¹ : Rˣ) : R) ^ (n + 1))) * quasiRTermCoeff v n := by
  unfold quasiRTermCoeff
  rw [Finset.prod_range_succ, Nat.choose_succ_succ' n 1, Nat.choose_one_right, pow_add,
    pow_succ (-1 : R)]
  ring

/-- Ring homomorphisms carry the coefficients to the coefficients. -/
theorem map_quasiRTermCoeff {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    f (quasiRTermCoeff v n) = quasiRTermCoeff (Units.map (f : R →* S) v) n := by
  unfold quasiRTermCoeff
  rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_one, map_prod]
  refine congrArg₂ _ rfl (Finset.prod_congr rfl fun a _ => ?_)
  rw [map_sub, map_pow, map_pow]
  rfl

/-- The coefficient of the term of degree `n` vanishes when `v ^ (2 a) = 1` for some
`1 ≤ a ≤ n`. -/
theorem quasiRTermCoeff_eq_zero {a n : ℕ} (ha : a ≠ 0) (han : a ≤ n)
    (h : (v : R) ^ a = ((v⁻¹ : Rˣ) : R) ^ a) : quasiRTermCoeff v n = 0 := by
  unfold quasiRTermCoeff
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_of_succ_le han))
    (sub_eq_zero.mpr h), mul_zero]

end coeff

namespace Uq

variable {I : Type*} [Unique I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- When the quantum factorials at `v = q ^ d` do not vanish, the coefficients
`c_n = (-1) ^ n v ^ (-n (n - 1) / 2) (v - v⁻¹) ⋯ (v ^ n - v ^ (-n)) / [n]! ^ 2` satisfy
`c (m + 1) [m + 1] / (v - v⁻¹) = -v ^ (-m) c m`. -/
theorem quasiRTermCoeff_mul_inv_sq_succ
    (hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0)
    (hfac : ∀ n, qFactorial (q ^ C.d default) n ≠ 0) (m : ℕ) :
    quasiRTermCoeff (q ^ C.d default) (m + 1) *
        ((qFactorial (q ^ C.d default) (m + 1))⁻¹) ^ 2 *
        ((((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k))⁻¹ *
          qInt (q ^ C.d default) ((m : ℤ) + 1)) =
      -((((q ^ C.d default)⁻¹ : kˣ) : k) ^ m *
        (quasiRTermCoeff (q ^ C.d default) m * ((qFactorial (q ^ C.d default) m)⁻¹) ^ 2)) := by
  have h1 := sub_inv_mul_qInt (q ^ C.d default) ((m : ℤ) + 1)
  have h2 : qInt (q ^ C.d default) ((m : ℤ) + 1) ≠ 0 := by
    have := hfac (m + 1)
    rw [qFactorial_succ] at this
    exact right_ne_zero_of_mul this
  have h3 : (((q ^ C.d default) ^ ((m : ℤ) + 1) : kˣ) : k) =
      ((q ^ C.d default : kˣ) : k) ^ (m + 1) := by
    rw [← Units.val_pow_eq_pow_val]
    congr 1
  have h4 : (((q ^ C.d default) ^ (-((m : ℤ) + 1)) : kˣ) : k) =
      (((q ^ C.d default)⁻¹ : kˣ) : k) ^ (m + 1) := by
    rw [← Units.val_pow_eq_pow_val, inv_pow]
    congr 1
  rw [h3, h4] at h1
  rw [quasiRTermCoeff_succ, qFactorial_succ, ← h1]
  have h5 := hfac m
  field_simp


end Uq

end QuantumGroup
