import Canon.Lemmas.ModularGroup.Congruence
import Canon.Lemmas.ModularData.ProjectiveRep
import Canon.Lemmas.LinearAlgebra.TraceRootsOfUnity

/-!
# The congruence subgroup theorem for modular data, in matrix form

Let `ρ : SL(2, ℤ) →* PGL(ι, k)` send `S` and `T` to the classes of invertible matrices `A` and
`B = diagonal θ`, with `θ a ^ N = 1`, and let `S₀` be a matrix with `A * S₀` a non-zero scalar
matrix (the S-matrix; `A` is a multiple of its inverse).  The modular group acts on the square
matrices by conjugation through `ρ` (`ModularData.projConj`).

Suppose that for every index `a` there are two families of matrices `ΘL a m l`, `ΘR a l m` whose
entries are traces of powers of endomorphisms of finite-dimensional spaces, the `m`-th (`l`-th)
power of the endomorphism being the ratio of twists, that the two families are intertwined by
`S₀`, and that `S₀` diagonalises the matrices `ΘL a 1 0` (the fusion matrices) as in Verlinde's
formula.  Then the principal congruence subgroup `Γ(N)` lies in the kernel of `ρ`
(`ModularData.Gamma_le_ker_of_trace_families`).

This is the argument of Ng and Schauenburg for the congruence subgroup theorem, with the
categorical input isolated in the hypotheses: the abstract congruence lemma
`ModularGroup.smul_eq_of_mem_Gamma` is applied to the conjugation action, its Galois symmetry
comes from the fact that all the matrices involved have entries in the cyclotomic field of
`N`-th roots of unity, and a matrix commuting with the fusion matrices and with their diagonal
forms is scalar.
-/

namespace ModularData

open Matrix MatrixGroups ModularGroup CongruenceSubgroup

section Conj

variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]

/-- Conjugation by an invertible matrix, as a permutation of the square matrices. -/
def conjPerm : GL ι k →* Equiv.Perm (Matrix ι ι k) where
  toFun g :=
    { toFun := fun M => (g : Matrix ι ι k) * M * ((g⁻¹ : GL ι k) : Matrix ι ι k)
      invFun := fun M => ((g⁻¹ : GL ι k) : Matrix ι ι k) * M * (g : Matrix ι ι k)
      left_inv := fun M => by
        simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left]
      right_inv := fun M => by
        simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left] }
  map_one' := by
    ext M : 1
    simp
  map_mul' g h := by
    ext M : 1
    simp [mul_assoc]

/-- Conjugation by an invertible matrix, written out. -/
theorem conjPerm_apply (g : GL ι k) (M : Matrix ι ι k) :
    conjPerm g M = (g : Matrix ι ι k) * M * ((g⁻¹ : GL ι k) : Matrix ι ι k) :=
  rfl

/-- Conjugation by a class of the projective general linear group, as a permutation of the
square matrices. -/
def projConj : ProjGenLinGroup ι k →* Equiv.Perm (Matrix ι ι k) :=
  ProjGenLinGroup.lift conjPerm (by
    ext u M : 2
    rw [MonoidHom.comp_apply, conjPerm_apply, ← map_inv, GeneralLinearGroup.coe_scalar,
      GeneralLinearGroup.coe_scalar, Matrix.scalar_comm _ (Commute.all _), mul_assoc,
      ← map_mul]
    simp)

/-- Conjugation by the class of an invertible matrix, written out. -/
theorem projConj_mk (g : GL ι k) (M : Matrix ι ι k) :
    projConj (ProjGenLinGroup.mk g) M = (g : Matrix ι ι k) * M * ((g⁻¹ : GL ι k) : Matrix ι ι k) :=
  rfl

/-- Conjugation by the class of an invertible matrix fixes exactly the matrices that commute
with it. -/
theorem projConj_mk_eq_self_iff (g : GL ι k) (M : Matrix ι ι k) :
    projConj (ProjGenLinGroup.mk g) M = M ↔ (g : Matrix ι ι k) * M = M * (g : Matrix ι ι k) := by
  rw [projConj_mk]
  constructor
  · intro h
    calc (g : Matrix ι ι k) * M
        = (g : Matrix ι ι k) * M * ((g⁻¹ : GL ι k) : Matrix ι ι k) * (g : Matrix ι ι k) := by
          rw [mul_assoc _ _ (g : Matrix ι ι k), Units.inv_mul, mul_one]
      _ = M * (g : Matrix ι ι k) := by rw [h]
  · intro h
    rw [h, mul_assoc, Units.mul_inv, mul_one]

/-- The action of the modular group on the square matrices by conjugation through a projective
representation. -/
abbrev conjAction (ρ : SL(2, ℤ) →* ProjGenLinGroup ι k) : MulAction SL(2, ℤ) (Matrix ι ι k) :=
  MulAction.compHom (Matrix ι ι k) (projConj.comp ρ)

/-- The conjugation action through a projective representation, written out. -/
theorem conjAction_smul (ρ : SL(2, ℤ) →* ProjGenLinGroup ι k) (g : SL(2, ℤ))
    (M : Matrix ι ι k) :
    letI := conjAction ρ
    g • M = projConj (ρ g) M :=
  rfl

/-- If `A * s` is a non-zero scalar matrix, the inverse of `A` is a multiple of `s`. -/
theorem coe_inv_eq_smul_of_mul_eq_smul {A : GL ι k} {s : Matrix ι ι k} {c : k}
    (hAs : (A : Matrix ι ι k) * s = c • (1 : Matrix ι ι k)) (hc : c ≠ 0) :
    ((A⁻¹ : GL ι k) : Matrix ι ι k) = c⁻¹ • s := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [Matrix.mul_smul, hAs, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- If `A * s` is a non-zero scalar matrix, so is `s * A`. -/
theorem mul_eq_smul_of_mul_eq_smul {A : GL ι k} {s : Matrix ι ι k} {c : k}
    (hAs : (A : Matrix ι ι k) * s = c • (1 : Matrix ι ι k)) (hc : c ≠ 0) :
    s * (A : Matrix ι ι k) = c • (1 : Matrix ι ι k) := by
  have h := coe_inv_eq_smul_of_mul_eq_smul hAs hc
  have h2 : s = c • ((A⁻¹ : GL ι k) : Matrix ι ι k) := by
    rw [h, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [h2, Matrix.smul_mul, Units.inv_mul]

/-- The class of an invertible matrix with entries in a subfield `F` comes from the projective
general linear group over `F`. -/
theorem mk_mem_range_map {F : Subfield k} (g : GL ι k) (hg : ∀ i j, g i j ∈ F) :
    ProjGenLinGroup.mk g ∈ (ProjGenLinGroup.map (n := ι) F.subtype).range := by
  let M : Matrix ι ι F := fun i j => ⟨g i j, hg i j⟩
  have hM : F.subtype.mapMatrix M = (g : Matrix ι ι k) := by
    ext i j
    rfl
  have hdet : M.det ≠ 0 := by
    intro h
    have h2 : (g : Matrix ι ι k).det = 0 := by
      rw [← hM, ← RingHom.map_det, h, map_zero]
    exact (Matrix.isUnits_det_units g).ne_zero h2
  refine ⟨ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero M hdet), ?_⟩
  rw [ProjGenLinGroup.map_mk]
  congr 1
  ext i j
  rw [GeneralLinearGroup.map_apply]
  rfl

/-- Conjugation by a class that comes from the projective general linear group over a subfield
`F` preserves the matrices with entries in `F`. -/
theorem projConj_mem_of_mem_range {F : Subfield k} {x : ProjGenLinGroup ι k}
    (hx : x ∈ (ProjGenLinGroup.map (n := ι) F.subtype).range) {M : Matrix ι ι k}
    (hM : ∀ i j, M i j ∈ F) (i j : ι) : projConj x M i j ∈ F := by
  obtain ⟨y, rfl⟩ := hx
  induction y using ProjGenLinGroup.induction_on with | mk g =>
  rw [ProjGenLinGroup.map_mk, projConj_mk, ← map_inv, Matrix.mul_apply]
  refine F.sum_mem fun a _ => F.mul_mem ?_ ?_
  · rw [Matrix.mul_apply]
    refine F.sum_mem fun b _ => F.mul_mem ?_ (hM b a)
    rw [GeneralLinearGroup.map_apply]
    exact (g i b).2
  · rw [GeneralLinearGroup.map_apply]
    exact (g⁻¹ a j).2

end Conj

section Main

universe w

variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]

/-- A matrix that commutes with the diagonal matrices `diagonal (fun i => s i a / s i zero)`,
for a matrix `s` with `s * A` a non-zero scalar matrix and no zero in the column `zero`, is
diagonal: the rows of `s` are pairwise non-proportional. -/
theorem eq_zero_of_commute_diagonal {A s M : Matrix ι ι k} {c : k} {zero : ι}
    (hsA : s * A = c • (1 : Matrix ι ι k)) (hc : c ≠ 0) (hs0 : ∀ a, s a zero ≠ 0)
    (hM : ∀ a, M * Matrix.diagonal (fun i => s i a / s i zero) =
      Matrix.diagonal (fun i => s i a / s i zero) * M)
    {i j : ι} (hij : i ≠ j) : M i j = 0 := by
  by_contra h
  have h1 : ∀ a, s i a = s i zero / s j zero * s j a := by
    intro a
    have h2 := congrFun (congrFun (hM a) i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h2
    have h3 : s j a / s j zero = s i a / s i zero := mul_left_cancel₀ h (by rw [h2]; ring)
    field_simp [hs0 i, hs0 j] at h3 ⊢
    linear_combination -h3
  have h4 := congrFun (congrFun hsA i) i
  have h5 := congrFun (congrFun hsA j) i
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h4
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne hij.symm, smul_zero] at h5
  apply hc
  rw [← h4]
  calc ∑ x, s i x * A x i = ∑ x, s i zero / s j zero * (s j x * A x i) :=
        Finset.sum_congr rfl fun x _ => by rw [h1 x, mul_assoc]
    _ = 0 := by rw [← Finset.mul_sum, h5, mul_zero]

/-- **The congruence subgroup theorem for modular data, in matrix form.**  Let `ρ` be a
homomorphism from `SL(2, ℤ)` to the projective general linear group sending `S` and `T` to the
classes of `A` and of `B = diagonal θ`, with `θ a ^ N = 1`, and let `s` be a matrix with `A * s`
a non-zero scalar matrix, with `s zero zero = 1`, with symmetric and nowhere zero column `zero`.
Let `F` be a subfield containing the `N`-th roots of unity and the traces of the endomorphisms
of finite-dimensional spaces whose `N`-th power is the identity, over which the traces of
powers have the Galois symmetry `hGal`.  Suppose that for every index `a` the matrices
`ΘL a m l` and `ΘR a l m` have as entries the traces of the `l`-th and `m`-th powers of
endomorphisms whose `m`-th and `l`-th powers are the ratios `θ c / θ b` and `θ c / θ i`, that
`s * ΘL a m l = ΘR a l m * s`, that `s * ΘL a 1 0 = diagonal (s i a / s i zero) * s` and that
the entry of `ΘL a 1 0` at `(a, zero)` is not zero.  Then `Γ(N)` lies in the kernel of `ρ`. -/
theorem Gamma_le_ker_of_trace_families
    (ρ : SL(2, ℤ) →* ProjGenLinGroup ι k) {A B : GL ι k}
    (hS : ρ S = ProjGenLinGroup.mk A) (hT : ρ T = ProjGenLinGroup.mk B)
    {s : Matrix ι ι k} {θ : ι → k} {c : k} {zero : ι} {N : ℕ} (hN : 0 < N)
    (hAs : (A : Matrix ι ι k) * s = c • (1 : Matrix ι ι k)) (hc : c ≠ 0)
    (hB : (B : Matrix ι ι k) = Matrix.diagonal θ) (hθ : ∀ a, θ a ^ N = 1)
    (hs00 : s zero zero = 1) (hsymm : ∀ a, s a zero = s zero a) (hs0 : ∀ a, s a zero ≠ 0)
    (F : Subfield k) (hroot : ∀ x : k, x ^ N = 1 → x ∈ F)
    (hInt : ∀ (V : Type w) [AddCommGroup V] [Module k V] [Module.Finite k V]
      (E : Module.End k V), E ^ N = 1 → LinearMap.trace k V E ∈ F)
    (hGal : ∀ (V : Type w) [AddCommGroup V] [Module k V] [Module.Finite k V]
      (E : Module.End k V) (l m a : ℕ), E ^ (l * N) = 1 → LinearMap.trace k V (E ^ m) ∈ F →
      a ≡ 1 [MOD N] → Nat.Coprime a l →
      LinearMap.trace k V (E ^ (a * m)) = LinearMap.trace k V (E ^ m))
    (ΘL ΘR : ι → ℕ → ℕ → Matrix ι ι k)
    (hL : ∀ a m x b, 1 ≤ m → ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module.Finite k V) (E : Module.End k V),
      E ^ m = (θ x / θ b) • (1 : Module.End k V) ∧
        ∀ l, ΘL a m l x b = LinearMap.trace k V (E ^ l))
    (hR : ∀ a l i x, 1 ≤ l → ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module.Finite k V) (E : Module.End k V),
      E ^ l = (θ x / θ i) • (1 : Module.End k V) ∧
        ∀ m, ΘR a l m i x = LinearMap.trace k V (E ^ m))
    (hF : ∀ a m l, 1 ≤ m → 1 ≤ l → s * ΘL a m l = ΘR a l m * s)
    (hV : ∀ a, s * ΘL a 1 0 = Matrix.diagonal (fun i => s i a / s i zero) * s)
    (hunit : ∀ a, ΘL a 1 0 a zero ≠ 0) :
    Gamma N ≤ ρ.ker := by
  classical
  let _ : MulAction SL(2, ℤ) (Matrix ι ι k) := conjAction ρ
  have hAinv : ((A⁻¹ : GL ι k) : Matrix ι ι k) = c⁻¹ • s :=
    coe_inv_eq_smul_of_mul_eq_smul hAs hc
  have hsA : s * (A : Matrix ι ι k) = c • (1 : Matrix ι ι k) :=
    mul_eq_smul_of_mul_eq_smul hAs hc
  have hθ0 : ∀ a, θ a ≠ 0 := by
    intro a h
    have h2 := hθ a
    rw [h, zero_pow hN.ne'] at h2
    exact zero_ne_one h2
  have hBinv : ((B⁻¹ : GL ι k) : Matrix ι ι k) = Matrix.diagonal fun a => (θ a)⁻¹ := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hB, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (hθ0 a)
  -- the action of the generators
  have actS : ∀ M : Matrix ι ι k, (S : SL(2, ℤ)) • M = c⁻¹ • ((A : Matrix ι ι k) * M * s) := by
    intro M
    rw [conjAction_smul, hS, projConj_mk, hAinv, Matrix.mul_smul]
  have actSinv : ∀ M : Matrix ι ι k,
      (S⁻¹ : SL(2, ℤ)) • M = c⁻¹ • (s * M * (A : Matrix ι ι k)) := by
    intro M
    rw [conjAction_smul, map_inv, hS, ← map_inv, projConj_mk, inv_inv, hAinv, Matrix.smul_mul,
      Matrix.smul_mul]
  have actT : ∀ (M : Matrix ι ι k) (i j : ι),
      ((T : SL(2, ℤ)) • M) i j = θ i * M i j * (θ j)⁻¹ := by
    intro M i j
    rw [conjAction_smul, hT, projConj_mk, hBinv, hB, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have actTinv : ∀ (M : Matrix ι ι k) (i j : ι),
      ((T⁻¹ : SL(2, ℤ)) • M) i j = (θ i)⁻¹ * M i j * θ j := by
    intro M i j
    rw [conjAction_smul, map_inv, hT, ← map_inv, projConj_mk, inv_inv, hBinv, hB,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
  -- `T ^ N` acts trivially
  have hTN : ∀ x : Matrix ι ι k, (T : SL(2, ℤ)) ^ N • x = x := by
    intro x
    have h1 : B ^ N = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, hB, Matrix.diagonal_pow, Units.val_one, ← Matrix.diagonal_one]
      congr 1
      funext a
      exact hθ a
    rw [conjAction_smul, map_pow, hT, ← map_pow, h1, map_one, map_one, Equiv.Perm.one_apply]
  -- the diagonal form of the fusion matrices
  obtain ⟨D, hD⟩ : ∃ D : ι → Matrix ι ι k,
      ∀ a, D a = Matrix.diagonal (fun i => s i a / s i zero) := ⟨_, fun _ => rfl⟩
  have hSinvn : ∀ a, (S⁻¹ : SL(2, ℤ)) • ΘL a 1 0 = D a := by
    intro a
    rw [actSinv, hV a, Matrix.mul_assoc, hsA, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ hc, one_smul, hD]
  have hTD : ∀ (a : ι) (e : ℤ), (T : SL(2, ℤ)) ^ e • D a = D a := by
    intro a e
    have h1 : (T : SL(2, ℤ)) ∈ MulAction.stabilizer SL(2, ℤ) (D a) := by
      rw [MulAction.mem_stabilizer_iff]
      ext i j
      rw [actT]
      rcases eq_or_ne i j with rfl | hij
      · rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ (hθ0 i), one_mul]
      · rw [hD, Matrix.diagonal_apply_ne _ hij, mul_zero, zero_mul]
    exact MulAction.mem_stabilizer_iff.1 (Subgroup.zpow_mem _ h1 e)
  -- the hypotheses of the abstract congruence lemma, for every index
  have hLT : ∀ a m l, 1 ≤ m → ΘL a m (l + m) = (T : SL(2, ℤ)) • ΘL a m l := by
    intro a m l hm
    ext x b
    obtain ⟨V, _, _, _, E, hE, htr⟩ := hL a m x b hm
    rw [actT, htr, htr, pow_add, hE, mul_smul_comm, mul_one, map_smul, smul_eq_mul]
    field_simp
  have hRT : ∀ a l m, 1 ≤ l → ΘR a l (m + l) = (T⁻¹ : SL(2, ℤ)) • ΘR a l m := by
    intro a l m hl
    ext i x
    obtain ⟨V, _, _, _, E, hE, htr⟩ := hR a l i x hl
    rw [actTinv, htr, htr, pow_add, hE, mul_smul_comm, mul_one, map_smul, smul_eq_mul]
    field_simp
  have hSS : ∀ a m l, 1 ≤ m → 1 ≤ l → ΘR a l m = (S⁻¹ : SL(2, ℤ)) • ΘL a m l := by
    intro a m l hm hl
    rw [actSinv, hF a m l hm hl, Matrix.mul_assoc, hsA, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hU : ∀ (a : ι) (e : ℤ), (S * T ^ e * S⁻¹ : SL(2, ℤ)) • ΘL a 1 0 = ΘL a 1 0 := by
    intro a e
    rw [mul_smul, mul_smul, hSinvn, hTD, ← hSinvn, smul_inv_smul]
  -- Euclid: the diagonal form is a matrix of traces
  have hEuclid : ∀ a, ΘL a N 1 = D a := by
    intro a
    have h1 := thetaL_eq_smul (ΘL := ΘL a) (ΘR := ΘR a) (n := ΘL a 1 0) rfl (hLT a) (hRT a)
      (fun m l => hSS a m l) (hU a) (m := N) (l := 1) hN
      (g := S * T ^ (-(N : ℤ)) * S⁻¹ * (S⁻¹ * 1))
      (by rw [lower_mul_apply_zero_one, S_inv_mul_apply_zero_one]; simp)
      (by rw [lower_mul_apply_one_one, S_inv_mul_apply_zero_one, S_inv_mul_apply_one_one]; simp)
    have h2 : (T : SL(2, ℤ)) ^ (-(N : ℤ)) • (S⁻¹ : SL(2, ℤ)) • D a = (S⁻¹ : SL(2, ℤ)) • D a := by
      have := T_zpow_mul_smul_of_pow_smul hTN (-1) ((S⁻¹ : SL(2, ℤ)) • D a)
      rwa [mul_neg_one] at this
    rw [h1, mul_one, mul_smul, mul_smul, mul_smul, hSinvn, h2, smul_inv_smul]
  -- the entries of `s` lie in `F`
  have hratio : ∀ a b, s b a / s b zero ∈ F := by
    intro a b
    obtain ⟨V, _, _, _, E, hE, htr⟩ := hL a N b b hN
    have h1 := htr 1
    rw [hEuclid a, hD, Matrix.diagonal_apply_eq, pow_one] at h1
    rw [h1]
    apply hInt V E
    rw [hE, div_self (hθ0 b), one_smul]
  have hsF : ∀ b a, s b a ∈ F := by
    have h1 : ∀ a, s zero a ∈ F := by
      intro a
      have := hratio a zero
      rwa [hs00, div_one] at this
    intro b a
    have h2 : s b a = s b a / s b zero * s b zero := by
      field_simp [hs0 b]
    rw [h2]
    exact F.mul_mem (hratio a b) (by rw [hsymm b]; exact h1 b)
  -- every class `ρ g` comes from the projective general linear group over `F`
  have hrange : ∀ g : SL(2, ℤ), ρ g ∈ (ProjGenLinGroup.map (n := ι) F.subtype).range := by
    have hSmem : ρ S ∈ (ProjGenLinGroup.map (n := ι) F.subtype).range := by
      let sGL : GL ι k := ⟨s, c⁻¹ • (A : Matrix ι ι k),
        by rw [Matrix.mul_smul, hsA, smul_smul, inv_mul_cancel₀ hc, one_smul],
        by rw [Matrix.smul_mul, hAs, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
      have h1 : ProjGenLinGroup.mk sGL ∈ (ProjGenLinGroup.map (n := ι) F.subtype).range :=
        mk_mem_range_map sGL fun i j => hsF i j
      have h2 : ProjGenLinGroup.mk (A * sGL) = 1 :=
        mk_eq_one_of_coe_eq_smul_one (c := c) (by rw [Units.val_mul]; exact hAs)
      rw [map_mul, mul_eq_one_iff_eq_inv] at h2
      rw [hS, h2]
      exact inv_mem h1
    have hTmem : ρ T ∈ (ProjGenLinGroup.map (n := ι) F.subtype).range := by
      rw [hT]
      apply mk_mem_range_map
      intro i j
      rw [hB]
      rcases eq_or_ne i j with rfl | hij
      · rw [Matrix.diagonal_apply_eq]
        exact hroot _ (hθ i)
      · rw [Matrix.diagonal_apply_ne _ hij]
        exact F.zero_mem
    have h3 : Subgroup.closure {S, T} ≤
        ((ProjGenLinGroup.map (n := ι) F.subtype).range).comap ρ := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact hSmem
      · exact hTmem
    rw [SpecialLinearGroup.SL2Z_generators] at h3
    exact fun g => h3 (Subgroup.mem_top g)
  have hnF : ∀ a i j, ΘL a 1 0 i j ∈ F := by
    intro a i j
    obtain ⟨V, _, _, _, E, -, htr⟩ := hL a 1 i j le_rfl
    rw [htr 0, pow_zero, LinearMap.trace_one]
    exact natCast_mem F _
  have hRF : ∀ a l m, 1 ≤ l → 1 ≤ m → Nat.Coprime l m → ∀ i j, ΘR a l m i j ∈ F := by
    intro a l m hl hm hlm i j
    have hgcd : (l : ℤ) * Nat.gcdA l m + m * Nat.gcdB l m = 1 := by
      have := Nat.gcd_eq_gcd_ab l m
      rw [hlm.gcd_eq_one] at this
      exact_mod_cast this.symm
    let g : SL(2, ℤ) := ⟨!![-Nat.gcdA l m, m; -Nat.gcdB l m, -l], by
      rw [Matrix.det_fin_two_of]
      linear_combination hgcd⟩
    have h1 := thetaR_eq_smul (ΘL := ΘL a) (ΘR := ΘR a) (n := ΘL a 1 0) rfl (hLT a) (hRT a)
      (fun m l => hSS a m l) (hU a) hl hm (g := g) rfl rfl
    rw [h1, conjAction_smul]
    exact projConj_mem_of_mem_range (hrange g) (hnF a) i j
  have hG : ∀ a l m e, 1 ≤ l → 1 ≤ m → Nat.Coprime l m → e ≡ 1 [MOD N] → Nat.Coprime e l →
      ΘR a l (e * m) = ΘR a l m := by
    intro a l m e hl hm hlm he hel
    ext i x
    obtain ⟨V, _, _, _, E, hE, htr⟩ := hR a l i x hl
    rw [htr, htr]
    refine hGal V E l m e ?_ ?_ he hel
    · rw [pow_mul, hE, smul_pow, one_pow, div_pow, hθ, hθ, div_one, one_smul]
    · rw [← htr]
      exact hRF a l m hl hm hlm i x
  -- the congruence lemma
  have hfix : ∀ a (g : SL(2, ℤ)), g ∈ Gamma N → g • ΘL a 1 0 = ΘL a 1 0 := by
    intro a g hg
    exact smul_eq_of_mem_Gamma (ΘL := ΘL a) (ΘR := ΘR a) (n := ΘL a 1 0) rfl (hLT a) (hRT a)
      (fun m l => hSS a m l) (hU a) hTN (fun l m e => hG a l m e) hg
  -- conclusion: the image of an element of `Γ(N)` is the class of a scalar matrix
  intro g hg
  rw [MonoidHom.mem_ker]
  obtain ⟨M, hM⟩ := ProjGenLinGroup.mk_surjective (ρ g)
  have hcomm : ∀ a, (M : Matrix ι ι k) * ΘL a 1 0 = ΘL a 1 0 * (M : Matrix ι ι k) := by
    intro a
    have h1 := hfix a g hg
    rwa [conjAction_smul, ← hM, projConj_mk_eq_self_iff] at h1
  have hcommD : ∀ a, (M : Matrix ι ι k) * Matrix.diagonal (fun i => s i a / s i zero) =
      Matrix.diagonal (fun i => s i a / s i zero) * (M : Matrix ι ι k) := by
    intro a
    have hg' : S * g * S⁻¹ ∈ Gamma N := (Gamma_normal N).conj_mem g hg S
    have h1 := hfix a _ hg'
    rw [mul_smul, mul_smul, hSinvn] at h1
    have h2 : g • D a = D a := by
      have h3 : (S⁻¹ : SL(2, ℤ)) • (S : SL(2, ℤ)) • g • D a = (S⁻¹ : SL(2, ℤ)) • ΘL a 1 0 :=
        congrArg _ h1
      rwa [inv_smul_smul, hSinvn] at h3
    rwa [conjAction_smul, ← hM, projConj_mk_eq_self_iff, hD] at h2
  have hdiag : ∀ i j, i ≠ j → (M : Matrix ι ι k) i j = 0 := fun i j hij =>
    eq_zero_of_commute_diagonal hsA hc hs0 hcommD hij
  have hscal : ∀ a, (M : Matrix ι ι k) a a = (M : Matrix ι ι k) zero zero := by
    intro a
    have h1 := congrFun (congrFun (hcomm a) a) zero
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single a, Finset.sum_eq_single zero]
      at h1
    · exact mul_right_cancel₀ (hunit a) (by rw [h1, mul_comm])
    · intro b _ hb
      rw [hdiag b zero hb, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      rw [hdiag a b hb.symm, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [← hM]
  apply mk_eq_one_of_coe_eq_smul_one (c := (M : Matrix ι ι k) zero zero)
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hscal]
  · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, hdiag i j hij]

/-- **The congruence subgroup theorem for modular data, in matrix form**, over a field of
characteristic zero containing a primitive `N`-th root of unity: the hypotheses of
`ModularData.Gamma_le_ker_of_trace_families` on the field of definition hold for the subfield
generated by the `N`-th roots of unity. -/
theorem Gamma_le_ker_of_trace_families_of_isPrimitiveRoot [CharZero k]
    (ρ : SL(2, ℤ) →* ProjGenLinGroup ι k) {A B : GL ι k}
    (hS : ρ S = ProjGenLinGroup.mk A) (hT : ρ T = ProjGenLinGroup.mk B)
    {s : Matrix ι ι k} {θ : ι → k} {c : k} {zero : ι} {N : ℕ} (hN : 0 < N)
    {ζ : k} (hζ : IsPrimitiveRoot ζ N)
    (hAs : (A : Matrix ι ι k) * s = c • (1 : Matrix ι ι k)) (hc : c ≠ 0)
    (hB : (B : Matrix ι ι k) = Matrix.diagonal θ) (hθ : ∀ a, θ a ^ N = 1)
    (hs00 : s zero zero = 1) (hsymm : ∀ a, s a zero = s zero a) (hs0 : ∀ a, s a zero ≠ 0)
    (ΘL ΘR : ι → ℕ → ℕ → Matrix ι ι k)
    (hL : ∀ a m x b, 1 ≤ m → ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module.Finite k V) (E : Module.End k V),
      E ^ m = (θ x / θ b) • (1 : Module.End k V) ∧
        ∀ l, ΘL a m l x b = LinearMap.trace k V (E ^ l))
    (hR : ∀ a l i x, 1 ≤ l → ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module.Finite k V) (E : Module.End k V),
      E ^ l = (θ x / θ i) • (1 : Module.End k V) ∧
        ∀ m, ΘR a l m i x = LinearMap.trace k V (E ^ m))
    (hF : ∀ a m l, 1 ≤ m → 1 ≤ l → s * ΘL a m l = ΘR a l m * s)
    (hV : ∀ a, s * ΘL a 1 0 = Matrix.diagonal (fun i => s i a / s i zero) * s)
    (hunit : ∀ a, ΘL a 1 0 a zero ≠ 0) :
    Gamma N ≤ ρ.ker := by
  refine Gamma_le_ker_of_trace_families ρ hS hT hN hAs hc hB hθ hs00 hsymm hs0
    (IntermediateField.adjoin ℚ {x : k | x ^ N = 1}).toSubfield ?_ ?_ ?_ ΘL ΘR hL hR hF hV hunit
  · intro x hx
    exact IntermediateField.subset_adjoin ℚ _ hx
  · intro V _ _ _ E hE
    have h := Module.End.trace_pow_mem_adjoin_of_pow_eq_one hN hζ hE 1
    rwa [pow_one] at h
  · intro V _ _ _ E l m a hE hmem ha hal
    exact Module.End.trace_pow_mul_eq_of_modEq_one hE ha hal m hmem

end Main

end ModularData
