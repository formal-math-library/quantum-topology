import Canon.Lemmas.QuantumGroup.Sl2RMatrix.TensorPower
import Canon.Lemmas.QuantumGroup.Sl2Weight.Basic
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.Braiding

/-!
# The relations of quantum `sl₂` on a tensor power of a Weyl module

The operators `eAll`, `fAll` and `kSet … univ` on the `m`-th tensor power of the Weyl module of
highest weight `n` satisfy the relations of quantum `sl₂`, so that the tensor power is a weight
representation for the weight function `weight n m`; the braidings on neighbouring sites commute
with `eAll`.

## Main results

* `QuantumGroup.Sl2RMatrix.Rel.coprod`: the coproduct of two commuting families that satisfy the
  relations of quantum `sl₂` satisfies them; `QuantumGroup.Sl2RMatrix.Rel.extend`: the relations
  pass from `m` sites to `m + 1` sites.
* `QuantumGroup.Sl2RMatrix.braiding_commute_eAll`: the braiding on two neighbouring sites
  commutes with `E` on the tensor power.
* `QuantumGroup.Sl2RMatrix.rel_eAll_fAll`: the relations on the tensor power.
* `QuantumGroup.Sl2RMatrix.isRep_eAll_fAll`, `QuantumGroup.Sl2RMatrix.isRep_extend`: the tensor
  power, and its first `m` factors inside the `(m + 1)`-st tensor power, are weight
  representations.
* `QuantumGroup.Sl2RMatrix.extend_casimir`: the Casimir operator of the first `m` factors.
-/

namespace QuantumGroup

namespace Sl2RMatrix

open SiteMatrix

section Abstract

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {v : kˣ} {d : k}

/-- The coproduct of two families that satisfy the relations of quantum `sl₂`, every member of
the first commuting with every member of the second: the elements `E₁ + K₁ E₂`,
`F₁ K₂⁻¹ + F₂`, `K₁ K₂` and `K₁⁻¹ K₂⁻¹` satisfy the relations again. -/
theorem Rel.coprod {E₁ F₁ K₁ L₁ E₂ F₂ K₂ L₂ : A} (h₁ : Rel v d E₁ F₁ K₁ L₁)
    (h₂ : Rel v d E₂ F₂ K₂ L₂)
    (hc : ∀ x ∈ ({E₁, F₁, K₁, L₁} : Set A), ∀ y ∈ ({E₂, F₂, K₂, L₂} : Set A), Commute x y) :
    Rel v d (E₁ + K₁ * E₂) (F₁ * L₂ + F₂) (K₁ * K₂) (L₁ * L₂) := by
  have cEF : E₁ * F₂ = F₂ * E₁ := (hc E₁ (by simp) F₂ (by simp)).eq
  have cEK : E₁ * K₂ = K₂ * E₁ := (hc E₁ (by simp) K₂ (by simp)).eq
  have cEL : E₁ * L₂ = L₂ * E₁ := (hc E₁ (by simp) L₂ (by simp)).eq
  have cFE : F₁ * E₂ = E₂ * F₁ := (hc F₁ (by simp) E₂ (by simp)).eq
  have cFK : F₁ * K₂ = K₂ * F₁ := (hc F₁ (by simp) K₂ (by simp)).eq
  have cKE : K₁ * E₂ = E₂ * K₁ := (hc K₁ (by simp) E₂ (by simp)).eq
  have cKF : K₁ * F₂ = F₂ * K₁ := (hc K₁ (by simp) F₂ (by simp)).eq
  have cKK : K₁ * K₂ = K₂ * K₁ := (hc K₁ (by simp) K₂ (by simp)).eq
  have cKL : K₁ * L₂ = L₂ * K₁ := (hc K₁ (by simp) L₂ (by simp)).eq
  have cLK : L₁ * K₂ = K₂ * L₁ := (hc L₁ (by simp) K₂ (by simp)).eq
  have hv : (v : k) ^ 2 * ((v⁻¹ : kˣ) : k) ^ 2 = 1 := Rel.sq_mul_inv_sq v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc K₁ * K₂ * (L₁ * L₂) = K₁ * (K₂ * L₁) * L₂ := by simp only [mul_assoc]
      _ = K₁ * L₁ * (K₂ * L₂) := by rw [← cLK]; simp only [mul_assoc]
      _ = 1 := by rw [h₁.K_mul_Kinv, h₂.K_mul_Kinv, one_mul]
  · calc L₁ * L₂ * (K₁ * K₂) = L₁ * (L₂ * K₁) * K₂ := by simp only [mul_assoc]
      _ = L₁ * K₁ * (L₂ * K₂) := by rw [← cKL]; simp only [mul_assoc]
      _ = 1 := by rw [h₁.Kinv_mul_K, h₂.Kinv_mul_K, one_mul]
  · calc K₁ * K₂ * (E₁ + K₁ * E₂)
        = K₁ * (K₂ * E₁) + K₁ * (K₂ * K₁) * E₂ := by rw [mul_add]; simp only [mul_assoc]
      _ = K₁ * E₁ * K₂ + K₁ * K₁ * (K₂ * E₂) := by rw [← cEK, ← cKK]; simp only [mul_assoc]
      _ = ((v : k) ^ 2) • (E₁ * K₁ * K₂ + K₁ * K₁ * (E₂ * K₂)) := by
          rw [h₁.K_mul_E, h₂.K_mul_E, smul_add, smul_mul_assoc, mul_smul_comm]
      _ = ((v : k) ^ 2) • ((E₁ + K₁ * E₂) * (K₁ * K₂)) := by
          rw [add_mul, mul_assoc K₁ E₂, ← mul_assoc E₂, ← cKE]; simp only [mul_assoc]
  · calc K₁ * K₂ * (F₁ * L₂ + F₂)
        = K₁ * (K₂ * F₁) * L₂ + K₁ * (K₂ * F₂) := by rw [mul_add]; simp only [mul_assoc]
      _ = K₁ * F₁ * (K₂ * L₂) + K₁ * (K₂ * F₂) := by rw [← cFK]; simp only [mul_assoc]
      _ = (((v⁻¹ : kˣ) : k) ^ 2) • (F₁ * K₁ + K₁ * (F₂ * K₂)) := by
          rw [h₁.K_mul_F, h₂.K_mul_F, h₂.K_mul_Kinv, mul_one, smul_add, mul_smul_comm]
      _ = (((v⁻¹ : kˣ) : k) ^ 2) • ((F₁ * L₂ + F₂) * (K₁ * K₂)) := by
          rw [add_mul, mul_assoc F₁ L₂, ← mul_assoc L₂, ← cKL, mul_assoc K₁ L₂, h₂.Kinv_mul_K,
            mul_one, ← mul_assoc F₂, ← cKF, mul_assoc]
  · have e1 : E₂ * L₂ = ((v : k) ^ 2) • (L₂ * E₂) := by
      rw [h₂.Kinv_mul_E, smul_smul, hv, one_smul]
    have e2 : K₁ * E₂ * (F₁ * L₂) = F₁ * L₂ * (K₁ * E₂) := by
      calc K₁ * E₂ * (F₁ * L₂) = K₁ * (E₂ * F₁) * L₂ := by simp only [mul_assoc]
        _ = K₁ * F₁ * (E₂ * L₂) := by rw [← cFE]; simp only [mul_assoc]
        _ = F₁ * K₁ * (L₂ * E₂) := by
            rw [h₁.K_mul_F, e1, smul_mul_smul_comm, mul_comm, hv, one_smul]
        _ = F₁ * L₂ * (K₁ * E₂) := by
            rw [mul_assoc F₁ K₁, ← mul_assoc K₁ L₂, cKL]; simp only [mul_assoc]
    have e3 : E₁ * (F₁ * L₂) - F₁ * L₂ * E₁ = d • ((K₁ - L₁) * L₂) := by
      rw [mul_assoc F₁ L₂, ← cEL, ← mul_assoc, ← mul_assoc, ← sub_mul, h₁.comm, smul_mul_assoc]
    have e4 : K₁ * E₂ * F₂ - F₂ * (K₁ * E₂) = d • (K₁ * (K₂ - L₂)) := by
      rw [← mul_assoc F₂, ← cKF, mul_assoc, mul_assoc, ← mul_sub, h₂.comm, mul_smul_comm]
    calc (E₁ + K₁ * E₂) * (F₁ * L₂ + F₂) - (F₁ * L₂ + F₂) * (E₁ + K₁ * E₂)
        = (E₁ * (F₁ * L₂) - F₁ * L₂ * E₁) + (E₁ * F₂ - F₂ * E₁) +
            (K₁ * E₂ * (F₁ * L₂) - F₁ * L₂ * (K₁ * E₂)) +
            (K₁ * E₂ * F₂ - F₂ * (K₁ * E₂)) := by
          rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add]
          abel
      _ = d • (K₁ * K₂ - L₁ * L₂) := by
          rw [e3, e4, cEF, e2, sub_self, sub_self, add_zero, add_zero, ← smul_add, sub_mul,
            mul_sub]
          congr 1
          abel

end Abstract

section FieldCoprod

variable {K : Type*} [Field K] (v : Kˣ) (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Over a field in which the quantum factorials and `v - v⁻¹` do not vanish, the `R`-matrix
intertwines the coproduct `E ⊗ 1 + K ⊗ E` with the opposite coproduct. -/
theorem rSite_mul_coprodE_field (hfac : ∀ m, qFactorial v m ≠ 0)
    (hd : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0) {i j : ι} (hij : i ≠ j) :
    rSite v n i j *
        (single i (Sl2Weyl.E v n) + single i (Sl2Weyl.K v n) * single j (Sl2Weyl.E v n)) =
      (single j (Sl2Weyl.E v n) + single j (Sl2Weyl.K v n) * single i (Sl2Weyl.E v n)) *
        rSite v n i j := by
  rw [rSite_eq_rmat v n hfac]
  exact rmat_mul_coprod (rel_weyl v n (inv_mul_cancel₀ hd))
    (fun i j hij x y => single_commute hij x y) (cartanRel_weyl v n) (coeff_succ v hfac hd)
    (Sl2Weyl.E_pow_succ v n) hij

end FieldCoprod

section MapCoprod

variable {k : Type*} [CommRing k] {S : Type*} [CommRing S] (f : k →+* S) (v : kˣ) (n : ℕ)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ring homomorphisms carry the coproduct `E ⊗ 1 + K ⊗ E` on two sites to the coproduct for
the image of the unit. -/
theorem map_coprodE (i j : ι) :
    (single i (Sl2Weyl.E v n) + single i (Sl2Weyl.K v n) * single j (Sl2Weyl.E v n)).map f =
      single i (Sl2Weyl.E (Units.map (f : k →* S) v) n) +
        single i (Sl2Weyl.K (Units.map (f : k →* S) v) n) *
          single j (Sl2Weyl.E (Units.map (f : k →* S) v) n) := by
  have h : ∀ M : Matrix (ι → Fin (n + 1)) (ι → Fin (n + 1)) k, M.map f = f.mapMatrix M :=
    fun M => rfl
  rw [h, map_add, map_mul, ← h, ← h, ← h, map_single, map_single, map_single, Sl2Weyl.map_E,
    Sl2Weyl.map_K]

end MapCoprod

section Coprod

variable {k : Type*} [CommRing k] (v : kˣ) (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `R`-matrix intertwines the coproduct `E ⊗ 1 + K ⊗ E` with the opposite coproduct, over
any commutative ring. -/
theorem rSite_mul_coprodE {i j : ι} (hij : i ≠ j) :
    rSite v n i j *
        (single i (Sl2Weyl.E v n) + single i (Sl2Weyl.K v n) * single j (Sl2Weyl.E v n)) =
      (single j (Sl2Weyl.E v n) + single j (Sl2Weyl.K v n) * single i (Sl2Weyl.E v n)) *
        rSite v n i j := by
  have hF := rSite_mul_coprodE_field fieldUnit n qFactorial_fieldUnit_ne_zero
    fieldUnit_sub_inv_ne_zero hij
  have hL : rSite genericUnit n i j *
        (single i (Sl2Weyl.E genericUnit n) +
          single i (Sl2Weyl.K genericUnit n) * single j (Sl2Weyl.E genericUnit n)) =
      (single j (Sl2Weyl.E genericUnit n) +
        single j (Sl2Weyl.K genericUnit n) * single i (Sl2Weyl.E genericUnit n)) *
          rSite genericUnit n i j := by
    apply Matrix.map_injective
      (IsFractionRing.injective (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)))
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_mul, map_rSite, map_coprodE, map_coprodE]
    exact hF
  have hk := congrArg (fun M => M.map (evalHom v)) hL
  beta_reduce at hk
  rw [Matrix.map_mul, Matrix.map_mul, map_rSite, map_coprodE, map_coprodE,
    map_evalHom_genericUnit] at hk
  exact hk

/-- The braiding on the sites `i`, `j` commutes with the coproduct `E ⊗ 1 + K ⊗ E` on these two
sites. -/
theorem braiding_commute_coprodE {i j : ι} (hij : i ≠ j) :
    Commute (braiding v n i j)
      (single i (Sl2Weyl.E v n) + single i (Sl2Weyl.K v n) * single j (Sl2Weyl.E v n)) := by
  unfold braiding
  change permRows (Equiv.swap i j) (rSite v n i j) * _ = _ * permRows (Equiv.swap i j) _
  rw [permRows_mul, mul_permRows, permConj_add, permConj_mul, permConj_single, permConj_single,
    permConj_single, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right,
    rSite_mul_coprodE v n hij]

end Coprod

section Extend

variable {k : Type*} [CommRing k] {v : kˣ} {d : k} {n m : ℕ}

/-- Operators on the first `m` sites that satisfy the relations of quantum `sl₂` still satisfy
them as operators on `m + 1` sites. -/
theorem Rel.extend {E F K L : Matrix (Fin m → Fin (n + 1)) (Fin m → Fin (n + 1)) k}
    (h : Rel v d E F K L) :
    Rel v d (SiteMatrix.extend E) (SiteMatrix.extend F) (SiteMatrix.extend K)
      (SiteMatrix.extend L) where
  K_mul_Kinv := by rw [← extend_mul, h.K_mul_Kinv, extend_one]
  Kinv_mul_K := by rw [← extend_mul, h.Kinv_mul_K, extend_one]
  K_mul_E := by rw [← extend_mul, h.K_mul_E, extend_smul, extend_mul]
  K_mul_F := by rw [← extend_mul, h.K_mul_F, extend_smul, extend_mul]
  comm := by
    have h1 : E * F + d • L = d • K + F * E := by
      have h2 := h.comm
      rw [smul_sub] at h2
      exact sub_eq_sub_iff_add_eq_add.mp h2
    have h3 := congrArg SiteMatrix.extend h1
    rw [extend_add, extend_add, extend_mul, extend_mul, extend_smul, extend_smul] at h3
    rw [smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr h3

end Extend

section Ring

variable {k : Type*} [CommRing k] (v : kˣ) (n m : ℕ)

/-- The braiding on two neighbouring sites commutes with the action of `E` on the tensor
power. -/
theorem braiding_commute_eAll {i j : Fin m} (hij : (i : ℕ) + 1 = (j : ℕ)) :
    Commute (braiding v n i j) (eAll v n m) := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have hIio : Finset.Iio j = insert i (Finset.Iio i) := by
    ext l
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
    omega
  have hi : i ∉ Finset.Iio i := by simp
  have hj : j ∉ Finset.Iio i := by
    simp only [Finset.mem_Iio, Fin.lt_def]
    omega
  have hmem : j ∈ (Finset.univ : Finset (Fin m)).erase i :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
  unfold eAll
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hmem,
    ← add_assoc]
  refine Commute.add_right ?_ (Commute.sum_right _ _ _ fun l hl => ?_)
  · have h1 : kSet v n (Finset.Iio i) * single i (Sl2Weyl.E v n) +
        kSet v n (Finset.Iio j) * single j (Sl2Weyl.E v n) =
        kSet v n (Finset.Iio i) *
          (single i (Sl2Weyl.E v n) + single i (Sl2Weyl.K v n) * single j (Sl2Weyl.E v n)) := by
      rw [hIio, kSet_insert v n hi, mul_add, ← mul_assoc (kSet v n (Finset.Iio i)),
        (kSet_commute_single v n hi (Sl2Weyl.K v n)).eq]
    rw [h1]
    exact (braiding_commute_kSet v n v hne ⟨fun h => absurd h hi, fun h => absurd h hj⟩).mul_right
      (braiding_commute_coprodE v n hne)
  · have hlj : l ≠ j := Finset.ne_of_mem_erase hl
    have hli : l ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
    refine (braiding_commute_kSet v n v hne ?_).mul_right (braiding_commute_single v n hli hlj _)
    simp only [Finset.mem_Iio, Fin.lt_def]
    have h1 : (l : ℕ) ≠ (i : ℕ) := fun h => hli (Fin.ext h)
    have h2 : (l : ℕ) ≠ (j : ℕ) := fun h => hlj (Fin.ext h)
    omega

/-- The relations of quantum `sl₂` hold on the tensor power. -/
theorem rel_eAll_fAll {d : k} (hd : d * ((v : k) - ((v⁻¹ : kˣ) : k)) = 1) :
    Rel v d (eAll v n m) (fAll v n m) (kSet v n Finset.univ) (kSet v⁻¹ n Finset.univ) := by
  induction m with
  | zero =>
    have hE : eAll v n 0 = 0 := by
      unfold eAll
      exact Finset.sum_empty
    have hF : fAll v n 0 = 0 := by
      unfold fAll
      exact Finset.sum_empty
    have hK : ∀ w : kˣ, kSet w n (Finset.univ : Finset (Fin 0)) = 1 := fun w => by
      rw [Finset.univ_eq_empty, kSet_empty]
    rw [hE, hF, hK, hK]
    exact ⟨one_mul 1, one_mul 1, by rw [mul_zero, zero_mul, smul_zero],
      by rw [mul_zero, zero_mul, smul_zero], by rw [mul_zero, sub_self, sub_self, smul_zero]⟩
  | succ m ih =>
    have h₂ := (rel_weyl v n hd).map
      (singleHom (k := k) (I := Fin (n + 1)) (Fin.last m))
    simp only [singleHom_apply] at h₂
    have hc : ∀ x ∈ ({SiteMatrix.extend (eAll v n m), SiteMatrix.extend (fAll v n m),
          SiteMatrix.extend (kSet v n Finset.univ),
          SiteMatrix.extend (kSet v⁻¹ n Finset.univ)} :
          Set (Matrix (Fin (m + 1) → Fin (n + 1)) (Fin (m + 1) → Fin (n + 1)) k)),
        ∀ y ∈ ({single (Fin.last m) (Sl2Weyl.E v n), single (Fin.last m) (Sl2Weyl.F v n),
          single (Fin.last m) (Sl2Weyl.K v n), single (Fin.last m) (Sl2Weyl.Kinv v n)} :
          Set (Matrix (Fin (m + 1) → Fin (n + 1)) (Fin (m + 1) → Fin (n + 1)) k)),
        Commute x y := by
      intro x hx y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        exact commute_extend_single_last n m _ _
    have h := ih.extend.coprod h₂ hc
    rw [eAll_succ_last, fAll_succ_last, kSet_univ_succ_last, kSet_univ_succ_last, K_inv]
    exact h

end Ring

section Field

open QuantumGroup.Sl2Weight

variable {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ) (n m : ℕ)

/-- The operator `K` on all the sites is the operator `K` of the weight function. -/
theorem kSet_univ_eq_kMat (w : 𝕜ˣ) :
    kSet w n (Finset.univ : Finset (Fin m)) = kMat w (weight n m) :=
  rfl

/-- The tensor power of the Weyl module is a weight representation. -/
theorem isRep_eAll_fAll {d : 𝕜} (hd : d * ((v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜)) = 1)
    (hv : ∀ a : ℤ, v ^ a = 1 → a = 0) :
    IsRep v d (weight n m) (eAll v n m) (fAll v n m) where
  rel := rel_eAll_fAll v n m hd
  generic := hv
  inv := hd

/-- The operator `K` of a weight function of the first `m` sites, as an operator on `m + 1`
sites. -/
theorem extend_kMat (w : 𝕜ˣ) (wt : (Fin m → Fin (n + 1)) → ℤ) :
    extend (kMat w wt) = kMat w fun a : Fin (m + 1) → Fin (n + 1) => wt (Fin.init a) :=
  extend_diagonal _

/-- The first `m` tensor factors of the `(m + 1)`-st tensor power form a weight
representation, for the weight of the first `m` sites. -/
theorem isRep_extend {d : 𝕜} (hd : d * ((v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜)) = 1)
    (hv : ∀ a : ℤ, v ^ a = 1 → a = 0) :
    IsRep v d (fun a : Fin (m + 1) → Fin (n + 1) => weight n m (Fin.init a))
      (extend (eAll v n m)) (extend (fAll v n m)) where
  rel := by
    have h := (rel_eAll_fAll v n m hd).extend
    rwa [kSet_univ_eq_kMat, kSet_univ_eq_kMat, extend_kMat, extend_kMat] at h
  generic := hv
  inv := hd

/-- The Casimir operator of the first `m` tensor factors, as an operator on the
`(m + 1)`-st tensor power. -/
theorem extend_casimir (d : 𝕜) :
    extend (casimir v d (weight n m) (eAll v n m) (fAll v n m)) =
      casimir v d (fun a : Fin (m + 1) → Fin (n + 1) => weight n m (Fin.init a))
        (extend (eAll v n m)) (extend (fAll v n m)) := by
  unfold casimir
  rw [extend_add, extend_mul, extend_smul, extend_add, extend_smul, extend_smul, extend_kMat,
    extend_kMat]

end Field

end Sl2RMatrix

end QuantumGroup
