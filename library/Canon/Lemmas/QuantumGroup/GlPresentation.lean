/-
The quantum group of gl_N is presented by its usual generators and relations.
-/
import Canon.Lemmas.KLR.Gamma.Serre
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.QuantumGroup.GlVector

/-!
# The generators and relations of `U_q(gl_N)`

Jimbo's quantum group `U_q(gl_N)` has the generators `E_i`, `F_i` for `i < N` and invertible
generators `K_1, …, K_N`.  The quantum group of the lattice data `QuantumGroup.glLattice` is this
algebra.

## Main results

* `QuantumGroup.Uq.existsUnique_algHom_glLattice_iff`: the generators and relations.
-/

namespace QuantumGroup.Uq

variable {k : Type*} [Field k] {q : kˣ} {n : ℕ} {A : Type*} [Ring A] [Algebra k A]

/-- Algebra maps that agree on the `E_i`, the `F_i` and the `K_a` are equal. -/
theorem hom_ext_glLattice {φ ψ : Uq k q (glLattice (n + 1)) →ₐ[k] A}
    (hE : ∀ i, φ (E k q _ i) = ψ (E k q _ i)) (hF : ∀ i, φ (F k q _ i) = ψ (F k q _ i))
    (hK : ∀ a, φ (K k q _ (Pi.single a 1)) = ψ (K k q _ (Pi.single a 1))) : φ = ψ := by
  refine hom_ext hE hF fun μ => ?_
  let toHom (χ : Uq k q (glLattice (n + 1)) →ₐ[k] A) : (Fin (n + 1) →₀ ℤ) →+ Additive A :=
    { toFun := fun ν => Additive.ofMul (χ (K k q _ ν))
      map_zero' := by rw [Finsupp.coe_zero, K_zero, map_one]; rfl
      map_add' := fun ν ν' => by rw [Finsupp.coe_add, ← K_mul_K, map_mul]; rfl }
  have h : toHom φ = toHom ψ := by
    refine Finsupp.addHom_ext' fun i => AddMonoidHom.ext_int ?_
    have := hK i
    rw [← Finsupp.single_eq_pi_single] at this
    exact congrArg Additive.ofMul this
  exact congrArg Additive.toMul (DFunLike.congr_fun h (Finsupp.equivFunOnFinite.symm μ))

/-- **The generators and relations of `U_q(gl_N)`**: elements `e i`, `f i` and units `κ a` of an
algebra are the images of the generators `E_i`, `F_i` and `K_a` under exactly one algebra map if and
only if they satisfy Jimbo's relations. -/
theorem existsUnique_algHom_glLattice_iff {e f : Fin n → A} {κ : Fin (n + 1) → Aˣ} :
    (∃! φ : Uq k q (glLattice (n + 1)) →ₐ[k] A, (∀ i, φ (E k q _ i) = e i) ∧
        (∀ i, φ (F k q _ i) = f i) ∧ ∀ a, φ (K k q _ (Pi.single a 1)) = κ a) ↔
      (∀ a b, κ a * κ b = κ b * κ a) ∧
      (∀ a i, κ a * e i * (κ a)⁻¹.1 =
        (q ^ ((if a = i.castSucc then 1 else 0) - (if a = i.succ then 1 else 0) : ℤ)).1 • e i) ∧
      (∀ a i, κ a * f i * (κ a)⁻¹.1 =
        (q ^ ((if a = i.succ then 1 else 0) - (if a = i.castSucc then 1 else 0) : ℤ)).1 • f i) ∧
      (∀ i j, e i * f j - f j * e i = if i = j then (q.1 - q⁻¹.1)⁻¹ •
        ((κ i.castSucc * (κ i.succ)⁻¹).1 - ((κ i.castSucc)⁻¹ * κ i.succ).1) else 0) ∧
      ∀ x, x = e ∨ x = f → ∀ i j : Fin n,
        ((i : ℕ) + 1 < j → x i * x j = x j * x i) ∧ ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
          x i ^ 2 * x j - (q.1 + q⁻¹.1) • (x i * x j * x i) + x j * x i ^ 2 = 0) := by
  have hd : ∀ i : Fin n, (glCartan (n + 1)).d i = 1 := fun _ => rfl
  have hp : ∀ (i : Fin n) a, (glLattice (n + 1)).pairing i (Pi.single a 1) =
      (if a = i.castSucc then 1 else 0) - (if a = i.succ then 1 else 0) := fun i a => by
    show (Pi.single a 1 : Fin (n + 1) → ℤ) i.castSucc - (Pi.single a 1 : Fin (n + 1) → ℤ) i.succ = _
    simp only [Pi.single_apply, eq_comm]
  have hr : ∀ i : Fin n, (glLattice (n + 1)).root i = Pi.single i.castSucc 1 - Pi.single i.succ 1 :=
    fun _ => rfl
  have hs : ∀ i j : Fin n, i ≠ j → (glCartan (n + 1)).serreExp i j =
      if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 2 else 1 := fun i j hij => by
    show (1 - CartanMatrix.A n i j).toNat = _
    have := Fin.val_ne_of_ne hij
    simp only [CartanMatrix.A, Matrix.of_apply, if_neg hij]
    split_ifs <;> omega
  constructor
  · rintro ⟨φ, ⟨hE, hF, hK⟩, -⟩
    have hK' : ∀ a, (κ a)⁻¹.1 = φ (K k q _ (-Pi.single a 1)) := fun a =>
      Units.inv_eq_of_mul_eq_one_right (by rw [← hK, ← map_mul, K_mul_K_neg, map_one])
    refine ⟨fun a b => Units.ext ?_, fun a i => ?_, fun a i => ?_, fun i j => ?_, ?_⟩
    · simp only [Units.val_mul, ← hK, ← map_mul, K_mul_K, add_comm]
    · rw [← hK, ← hE, hK', ← map_mul, ← map_mul, K_mul_E, hp, smul_mul_assoc, mul_assoc,
        K_mul_K_neg, mul_one, map_smul]
    · rw [← hK, ← hF, hK', ← map_mul, ← map_mul, K_mul_F, hp, smul_mul_assoc, mul_assoc,
        K_mul_K_neg, mul_one, map_smul, neg_sub]
    · split_ifs with hij
      · subst hij
        rw [Units.val_mul, Units.val_mul, ← hK, ← hK, hK', hK', ← hE, ← hF, ← map_mul, ← map_mul,
          ← map_mul, ← map_mul, ← map_sub, ← map_sub, E_mul_F_sub, hd, pow_one, hr, K_mul_K,
          K_mul_K, map_smul, ← sub_eq_add_neg, neg_sub, neg_add_eq_sub]
      · rw [← hE, ← hF, ← map_mul, ← map_mul, E_mul_F_comm hij, sub_self]
    · rintro x hx i j
      have h : ∀ i j : Fin n, i ≠ j →
          qSerre k q (if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 2 else 1) (x i) (x j) = 0 :=
        fun i j hij => by
          have h1 := congrArg φ (qSerre_E (k := k) (q := q) (R := glLattice (n + 1)) hij)
          have h2 := congrArg φ (qSerre_F (k := k) (q := q) (R := glLattice (n + 1)) hij)
          rw [map_qSerre, map_zero, hs i j hij, hd, pow_one] at h1 h2
          rcases hx with rfl | rfl
          · rwa [hE, hE] at h1
          · rwa [hF, hF] at h2
      refine ⟨fun hij => ?_, fun hij => ?_⟩
      · have h1 := h i j (Fin.ne_of_val_ne (by omega))
        rw [if_neg (by omega), qSerre_one_eq] at h1
        exact sub_eq_zero.1 h1
      · have h1 := h i j (Fin.ne_of_val_ne (by omega))
        rwa [if_pos hij, qSerre_two_eq] at h1
  · rintro ⟨h1, h2, h3, h4, h5⟩
    let σ : (Fin (n + 1) → ℤ) ≃+ (Fin (n + 1) →₀ ℤ) :=
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin (n + 1))).symm.toAddEquiv
    let τ (μ : Fin (n + 1) → ℤ) : Aˣ := torusHom κ h1 (Multiplicative.ofAdd (σ μ))
    have hσ : ∀ a, σ (Pi.single a 1) = Finsupp.single a 1 := fun a =>
      Finsupp.linearEquivFunOnFinite_symm_single ..
    have hτ : ∀ a, τ (Pi.single a 1) = κ a := fun a => by simp only [τ, hσ, torusHom_single]
    have hτm : ∀ μ ν, τ (μ + ν) = τ μ * τ ν := fun μ ν => by
      simp only [τ, map_add, ofAdd_add, map_mul]
    have hτi : ∀ μ, τ (-μ) = (τ μ)⁻¹ := fun μ => by simp only [τ, map_neg, ofAdd_neg, map_inv]
    have hτs : ∀ μ ν, τ (μ - ν) = τ μ * (τ ν)⁻¹ := fun μ ν => by rw [sub_eq_add_neg, hτm, hτi]
    have hτn : ∀ μ ν, τ (-(μ - ν)) = (τ μ)⁻¹ * τ ν := fun μ ν => by
      rw [neg_sub, sub_eq_neg_add, hτm, hτi]
    have key : ∀ (p : (Fin (n + 1) → ℤ) →+ ℤ) (x : A),
        (∀ a, (κ a : A) * x = (q ^ p (Pi.single a 1)).1 • (x * κ a)) →
          ∀ μ, (τ μ : A) * x = (q ^ p μ).1 • (x * τ μ) := fun p x hx μ => by
      have h := torusHom_mul_eq_smul κ h1 q (p.comp σ.symm.toAddMonoidHom) x
        (fun a => by simpa [← hσ] using hx a) (σ μ)
      simpa using h
    have hx : ∀ x, x = e ∨ x = f → ∀ i j : Fin n, i ≠ j →
        qSerre k (q ^ (glCartan (n + 1)).d i) ((glCartan (n + 1)).serreExp i j) (x i) (x j) = 0 :=
      fun x hx i j hij => by
        rw [hs i j hij, hd, pow_one]
        split_ifs with h
        · rw [qSerre_two_eq]
          exact (h5 x hx i j).2 h
        · rw [qSerre_one_eq, sub_eq_zero]
          have := Fin.val_ne_of_ne hij
          rcases lt_or_gt_of_ne this with h' | h'
          · exact (h5 x hx i j).1 (by omega)
          · exact ((h5 x hx j i).1 (by omega)).symm
    refine ⟨Uq.lift e f (fun μ => (τ μ : A)) (by simp [τ]) (fun μ ν => by rw [hτm, Units.val_mul])
      (fun μ i => ?_) (fun μ i => ?_) (fun i => ?_) (fun i j hij => ?_) (hx e (.inl rfl))
      (hx f (.inr rfl)), ⟨fun i => ?_, fun i => ?_, fun a => ?_⟩, fun ψ hψ =>
        hom_ext_glLattice (fun i => ?_) (fun i => ?_) fun a => ?_⟩
    · exact key _ _ (fun a => by
        rw [hp]
        exact units_mul_eq_smul_of_conj _ _ _ (h2 a i)) μ
    · exact key (-(glLattice (n + 1)).pairing i) _ (fun a => by
        rw [AddMonoidHom.neg_apply, hp, neg_sub]
        exact units_mul_eq_smul_of_conj _ _ _ (h3 a i)) μ
    · rw [hd, pow_one, hr, h4, if_pos rfl, hτs, hτn, hτ, hτ]
    · exact sub_eq_zero.1 ((h4 i j).trans (if_neg hij))
    · exact lift_E ..
    · exact lift_F ..
    · exact (lift_K ..).trans (congrArg Units.val (hτ a))
    · exact (hψ.1 i).trans (lift_E ..).symm
    · exact (hψ.2.1 i).trans (lift_F ..).symm
    · refine (hψ.2.2 a).trans (Eq.symm ?_)
      exact (lift_K ..).trans (congrArg Units.val (hτ a))

end QuantumGroup.Uq
