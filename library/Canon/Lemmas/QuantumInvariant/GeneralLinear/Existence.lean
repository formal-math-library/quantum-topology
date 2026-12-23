/-
The braiding of a direct sum of simple modules of the quantum group of `gl_N`.
-/
import Canon.Lemmas.QuantumInvariant.GeneralLinear.DirectSum
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.RootSystem.TypeAForm

/-!
# Existence of the braiding

The braiding of a direct sum of simple modules of `U_q(gl_N)` exists, and on two summands `V_a` and
`V_b` it is the braiding of `U_q(sl_N)` times `q ^ (|a| |b| / N)`, where `|a|` is the sum of the
exponents of the highest weight.

## Main results

* `QuantumInvariant.exists_isGlBraiding`.
-/

open scoped Kronecker

namespace QuantumInvariant

open QuantumGroup Checks.GlRestriction IsLinkValue

variable {K : Type*} [Field K] {n : ℕ} {s : Kˣ}

/-- The form of `gl_N` and the one of `sl_N`. -/
theorem zpow_index_sum_mul (μ ν : Fin (n + 1) → ℤ) :
    (s ^ (CartanDatum.typeA n).index) ^ (∑ j, μ j * ν j) =
      s ^ ((∑ j, μ j) * (∑ j, ν j)) *
        s ^ (CartanDatum.typeA n).scaledWeightForm (diff μ) (diff ν) := by
  have h : ∀ μ : Fin (n + 1) → ℤ, diff μ = CartanDatum.typeAWeight n μ := fun μ => by
    funext i
    rfl
  rw [h, h, CartanDatum.scaledWeightForm_typeAWeight, ← zpow_mul, ← zpow_add,
    CartanDatum.index_typeA]
  congr 1
  ring

/-- The tensor product of two matrices on a tensor product of vectors. -/
theorem kronecker_mulVec_tmul {α α' β β' : Type*} [Fintype β] [Fintype β'] (A : Matrix α β K)
    (B : Matrix α' β' K) (x : β → K) (y : β' → K) :
    (A ⊗ₖ B).mulVec (fun p => x p.1 * y p.2) = fun p => A.mulVec x p.1 * B.mulVec y p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Homomorphisms of modules on the tensor square. -/
theorem kronecker_mul_tensor {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    [DecidableEq β] {C : CartanDatum (Fin n)}
    {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}
    {ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix β β K} {A B : Matrix β ι K}
    (hA : ∀ u, A * ρ u = ρ' u * A) (hB : ∀ u, B * ρ u = ρ' u * B) (i : Fin n) :
    (A ⊗ₖ B) * tensorE C s ρ i = tensorE C s ρ' i * (A ⊗ₖ B) ∧
      (A ⊗ₖ B) * tensorF C s ρ i = tensorF C s ρ' i * (A ⊗ₖ B) := by
  constructor
  · simp only [tensorE, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, hA, hB,
      Matrix.mul_one, Matrix.one_mul]
  · simp only [tensorF, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, hA, hB,
      Matrix.mul_one, Matrix.one_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {col : ι → Fin n → ℤ}
  {ρS : Uq K (s ^ (CartanDatum.typeA n).index) (RootDatum.rootLattice (CartanDatum.typeA n)) →ₐ[K]
    Matrix ι ι K}
  {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {d : Λ → ℕ} {l : Λ → Fin (n + 1) → ℤ}
  {ρ : ∀ c, Uq K (s ^ (CartanDatum.typeA n).index) (glLattice (n + 1)) →ₐ[K]
    Matrix (Fin (d c)) (Fin (d c)) K}

/-- **The braiding of a direct sum of simple modules of `U_q(gl_N)`.** -/
theorem exists_isGlBraiding
    (hq : ∀ m : ℕ, 0 < m → (s ^ (CartanDatum.typeA n).index) ^ m ≠ 1)
    (h : ∀ c, IsGlHighestWeightModule _ (l c) (glModule (ρ c)))
    {T : Λ → Matrix (Σ c, Fin (d c)) ι K} {U : Λ → Matrix ι (Σ c, Fin (d c)) K}
    (hT : ∀ c u, T c * ρS u = slRestrict s (blockSum ρ) u * T c)
    (hU : ∀ c u, U c * slRestrict s (blockSum ρ) u = ρS u * U c)
    (hUT : ∀ c, U c * T c = Matrix.diagonal fun a => if col a = diff (l c) then 1 else 0)
    (hUT' : ∀ c c', c ≠ c' → U c * T c' = 0)
    (hTU : ∀ c, T c * U c = summandIncl d K c * summandProj d K c)
    {c₀ : Matrix (ι × ι) (ι × ι) K} (hbr : IsBraiding (CartanDatum.typeA n) s ρS c₀)
    (hexch : ∀ p q, c₀ p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1) (hdet : IsUnit c₀.det) :
    ∃ R, IsGlBraiding (blockSum ρ) R ∧ IsUnit R.det ∧ ∀ a b, R * (T a ⊗ₖ T b) =
      ((s ^ ((∑ j, l a j) * (∑ j, l b j)) : Kˣ) : K) • ((T b ⊗ₖ T a) * c₀) := by
  have hsum : ∑ c, T c * U c = 1 := by
    simp only [hTU]
    exact sum_summandIncl_mul_summandProj
  have hTUT : ∀ c, T c * (U c * T c) = T c := fun c => by
    calc T c * (U c * T c) = ∑ c', T c' * (U c' * T c) :=
          (Finset.sum_eq_single (f := fun c' => T c' * (U c' * T c)) c
            (fun c' _ hc => by rw [hUT' c' c hc, Matrix.mul_zero])
            fun hc => absurd (Finset.mem_univ c) hc).symm
      _ = T c := by
          simp only [← Matrix.mul_assoc]
          rw [← Matrix.sum_mul, hsum, Matrix.one_mul]
  set R : Matrix ((Σ c, Fin (d c)) × Σ c, Fin (d c)) ((Σ c, Fin (d c)) × Σ c, Fin (d c)) K :=
    ∑ a, ∑ b, ((s ^ ((∑ j, l a j) * (∑ j, l b j)) : Kˣ) : K) •
      ((T b ⊗ₖ T a) * c₀ * (U a ⊗ₖ U b)) with hR
  -- the relation with the braiding of `U_q(sl_N)`
  have hrel : ∀ a b, R * (T a ⊗ₖ T b) =
      ((s ^ ((∑ j, l a j) * (∑ j, l b j)) : Kˣ) : K) • ((T b ⊗ₖ T a) * c₀) := by
    intro a b
    have hcomm : c₀ * ((U a * T a) ⊗ₖ (U b * T b)) = ((U b * T b) ⊗ₖ (U a * T a)) * c₀ := by
      rw [hUT, hUT, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal]
      ext p q
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h0 : c₀ p q = 0
      · rw [h0, zero_mul, mul_zero]
      · rw [(hexch p q h0).1, (hexch p q h0).2, mul_comm]
        congr 1
        exact mul_comm _ _
    have hterm : ∀ a' b', (T b' ⊗ₖ T a') * c₀ * (U a' ⊗ₖ U b') * (T a ⊗ₖ T b) =
        if a' = a ∧ b' = b then (T b ⊗ₖ T a) * c₀ else 0 := by
      intro a' b'
      rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]
      split_ifs with hab
      · obtain ⟨rfl, rfl⟩ := hab
        rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hTUT, hTUT]
      · rcases not_and_or.1 hab with hne | hne
        · rw [hUT' a' a hne, Matrix.zero_kronecker, Matrix.mul_zero]
        · rw [hUT' b' b hne, Matrix.kronecker_zero, Matrix.mul_zero]
    rw [hR, Matrix.sum_mul, Finset.sum_eq_single a]
    · rw [Matrix.sum_mul, Finset.sum_eq_single b]
      · rw [Matrix.smul_mul, hterm, if_pos ⟨rfl, rfl⟩]
      · intro b' _ hb
        rw [Matrix.smul_mul, hterm, if_neg fun h => hb h.2, smul_zero]
      · exact fun hb => absurd (Finset.mem_univ b) hb
    · intro a' _ ha
      rw [Matrix.sum_mul]
      exact Finset.sum_eq_zero fun b' _ => by
        rw [Matrix.smul_mul, hterm, if_neg fun h => ha h.1, smul_zero]
    · exact fun ha => absurd (Finset.mem_univ a) ha
  have hsum2 : ∑ a, ∑ b, (T b * U b) ⊗ₖ (T a * U a) = 1 := by
    rw [← Matrix.one_kronecker_one, ← hsum]
    ext p q
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
    rw [Finset.sum_comm, Finset.sum_mul_sum]
  -- the inverse
  have hinv : R * ∑ a, ∑ b, ((s ^ (-((∑ j, l a j) * (∑ j, l b j))) : Kˣ) : K) •
      ((T a ⊗ₖ T b) * c₀⁻¹ * (U b ⊗ₖ U a)) = 1 := by
    rw [← hsum2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hrel, Matrix.smul_mul,
      Matrix.smul_mul, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_smul, Matrix.mul_assoc _ c₀, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one,
      ← Matrix.mul_kronecker_mul]
  refine ⟨R, ?_, Matrix.isUnit_det_of_right_inverse hinv, hrel⟩
  have hcommR : ∀ {M : Matrix (ι × ι) (ι × ι) K} {M' : Matrix ((Σ c, Fin (d c)) × Σ c, Fin (d c))
      ((Σ c, Fin (d c)) × Σ c, Fin (d c)) K}, (∀ a b, (T a ⊗ₖ T b) * M = M' * (T a ⊗ₖ T b)) →
      (∀ a b, (U a ⊗ₖ U b) * M' = M * (U a ⊗ₖ U b)) → c₀ * M = M * c₀ → R * M' = M' * R := by
    intro M M' hTM hUM hM
    simp only [hR, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_assoc, hUM, ← Matrix.mul_assoc, Matrix.mul_assoc _ c₀, hM, ← Matrix.mul_assoc,
      hTM]
    simp only [Matrix.mul_assoc]
  refine (isHighestGenerated_blockSum h).isGlBraiding (fun i => ?_) (fun i => ?_)
    fun {μ ν x y} hx hy hy0 => ?_
  · exact hcommR (M := tensorE (CartanDatum.typeA n) s ρS i)
      (fun a b => tensorE_slRestrict (blockSum ρ) i ▸ (kronecker_mul_tensor (hT a) (hT b) i).1)
      (fun a b => tensorE_slRestrict (blockSum ρ) i ▸ (kronecker_mul_tensor (hU a) (hU b) i).1)
      (hbr.1 i)
  · exact hcommR (M := tensorF (CartanDatum.typeA n) s ρS i)
      (fun a b => tensorF_slRestrict (blockSum ρ) i ▸ (kronecker_mul_tensor (hT a) (hT b) i).2)
      (fun a b => tensorF_slRestrict (blockSum ρ) i ▸ (kronecker_mul_tensor (hU a) (hU b) i).2)
      (hbr.2.1 i)
  · have hUTU : ∀ c, U c * (T c * U c) = U c := fun c => by
      calc U c * (T c * U c) = ∑ c', U c * (T c' * U c') :=
            (Finset.sum_eq_single (f := fun c' => U c * (T c' * U c')) c (fun c' _ hc => by
              rw [← Matrix.mul_assoc, hUT' c c' (Ne.symm hc), Matrix.zero_mul])
              fun hc => absurd (Finset.mem_univ c) hc).symm
        _ = U c := by rw [← Matrix.mul_sum, hsum, Matrix.mul_one]
    have hwt : ∀ {μ : Fin (n + 1) → ℤ} {x : (Σ c, Fin (d c)) → K} (c : Λ),
        IsGlWeightVector (blockSum ρ) μ x → (U c).mulVec x ≠ 0 → ∑ j, l c j = ∑ j, μ j := by
      intro μ x c hx hne
      refine (IsGlWeightVector.sum_eq (h c) hq
        (hx.map fun u => summandProj_mul_blockSum ρ u c) fun h0 => hne ?_).symm
      rw [← hUTU, hTU, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    have hslw : ∀ {μ : Fin (n + 1) → ℤ} {x : (Σ c, Fin (d c)) → K} (c : Λ),
        IsGlWeightVector (blockSum ρ) μ x →
          IsWeightVector (CartanDatum.typeA n) s ρS (diff μ) ((U c).mulVec x) := fun c hx i => by
      rw [Matrix.mulVec_mulVec, ← hU, ← Matrix.mulVec_mulVec, hx.slRestrict i, Matrix.mulVec_smul]
    have hsls : ∀ c, IsSingular (CartanDatum.typeA n) s ρS ((U c).mulVec y) := fun c i => by
      rw [Matrix.mulVec_mulVec, ← hU, ← Matrix.mulVec_mulVec, hy0.slRestrict i, Matrix.mulVec_zero]
    have hterm : ∀ a b, (((s ^ ((∑ j, l a j) * (∑ j, l b j)) : Kˣ) : K) •
        ((T b ⊗ₖ T a) * c₀ * (U a ⊗ₖ U b))).mulVec (fun p => x p.1 * y p.2) =
        (((((s ^ (CartanDatum.typeA n).index) ^ (∑ j, μ j * ν j) : Kˣ) : K)) •
          ((T b * U b) ⊗ₖ (T a * U a))).mulVec fun p => y p.1 * x p.2 := by
      intro a b
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        kronecker_mulVec_tmul, hbr.2.2.2 _ _ _ _ (hslw a hx) (hslw b hy) (hsls b),
        Matrix.mulVec_smul, kronecker_mulVec_tmul, Matrix.smul_mulVec, kronecker_mulVec_tmul,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, smul_smul, zpow_index_sum_mul, Units.val_mul]
      by_cases ha : (U a).mulVec x = 0
      · have h0 : (T a * U a).mulVec x = 0 := by rw [← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero]
        funext p
        simp [h0]
      · by_cases hb : (U b).mulVec y = 0
        · have h0 : (T b * U b).mulVec y = 0 := by
            rw [← Matrix.mulVec_mulVec, hb, Matrix.mulVec_zero]
          funext p
          simp [h0]
        · rw [hwt a hx ha, hwt b hy hb]
    simp only [hR, Matrix.sum_mulVec, hterm]
    simp only [← Matrix.sum_mulVec, ← Finset.smul_sum]
    rw [hsum2, Matrix.smul_mulVec, Matrix.one_mulVec]

end QuantumInvariant
