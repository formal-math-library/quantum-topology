import Canon.NumberTheory.ModularForms.Hecke.DoubleCoset
import Canon.NumberTheory.ModularForms.Nebentypus
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

open scoped MatrixGroups ModularForm HeckeCosetModule

open UpperHalfPlane CongruenceSubgroup

noncomputable section

namespace CongruenceSubgroup

/-- `Δ(N)`: the integer matrices `α` with `n = det α > 0` prime to `N` and `α ≡ (1 0; 0 n) mod N`,
as a submonoid of `GL(2, ℝ)`.
Original citation: Milne, Modular Functions and Modular Forms, p. 83.
See more: Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, §7.1, Definition 7.1.
Catalogue: nt-def-n-the-matrix-set-for-the-hecke-algebra-of-n. -/
def gammaHeckeMonoid (N : ℕ) : Submonoid (GL (Fin 2) ℝ) where
  carrier := {g | ∃ M : Matrix (Fin 2) (Fin 2) ℤ, (Int.castRingHom ℝ).mapMatrix M = g ∧
    0 < M.det ∧ IsCoprime M.det (N : ℤ) ∧
    (M 0 0 : ZMod N) = 1 ∧ (M 0 1 : ZMod N) = 0 ∧ (M 1 0 : ZMod N) = 0}
  mul_mem' := by
    rintro g h ⟨M, hM, hd, hc, h00, h01, h10⟩ ⟨M', hM', hd', hc', h00', h01', h10'⟩
    refine ⟨M * M', by rw [map_mul, hM, hM', Units.val_mul],
      by rw [Matrix.det_mul]; exact mul_pos hd hd', by rw [Matrix.det_mul]; exact hc.mul_left hc',
      ?_⟩
    simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h00', h01', h10']
  one_mem' := ⟨1, by rw [map_one, Units.val_one], by rw [Matrix.det_one]; exact one_pos,
    by rw [Matrix.det_one]; exact isCoprime_one_left, by simp⟩

/-- The diamond matrix `R_d ∈ Γ(1)`, `R_d ≡ (d⁻¹ 0; 0 d) mod N`, for `d ∈ (ℤ/Nℤ)^×`: explicitly
`(x, -Ny²; N, e(1 + Ny))` with `e = d.val` and Bézout `ex + Ny = 1`.
Original citation: Milne, Modular Functions and Modular Forms, p. 84.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 15; Wiese, Computational
Arithmetic of Modular Forms, arXiv:1809.04645.
Catalogue: nt-def-diamond-operator-3. -/
def diamondMatrix (N : ℕ) [NeZero N] (d : (ZMod N)ˣ) : SL(2, ℤ) :=
  ⟨!![Nat.gcdA (d : ZMod N).val N, -(N * Nat.gcdB (d : ZMod N).val N ^ 2);
      N, (d : ZMod N).val * (1 + N * Nat.gcdB (d : ZMod N).val N)], by
    have h := Nat.gcd_eq_gcd_ab (d : ZMod N).val N
    rw [(ZMod.val_coe_unit_coprime d).gcd_eq_one, Nat.cast_one] at h
    rw [Matrix.det_fin_two_of]
    linear_combination (-(1 + N * Nat.gcdB (d : ZMod N).val N)) * h⟩

end CongruenceSubgroup

namespace ModularForm

/-- `T^N(a, d) ∈ H(Γ(N), Δ(N))`: the double coset `Γ(N) α Γ(N)` of
`α = (1 - Ny, -Ny²d; Na, ad(1 + Ny)) = R·(a 0; 0 d) ∈ Δ(N)` (`y` a Bézout coefficient of
`(a, N)`), the element corresponding to `T(a, d)` under Lemma 5.33; `0` if `ad = 0` or
`(ad, N) ≠ 1`.
Original citation: Milne, Modular Functions and Modular Forms, p. 83.
See more: Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, §7.1, Definition 7.1.
Catalogue: nt-def-the-elements-t-n-a-d-t-n-n-of-h-n-n. -/
def heckeDiagGamma (N a d : ℕ) :
    𝕋 (gammaHeckeMonoid N) (Gamma N : Subgroup (GL (Fin 2) ℝ)) ℤ :=
  if h : Nat.Coprime (a * d) N ∧ a * d ≠ 0 then
    let y : ℤ := Nat.gcdB a N
    let M : Matrix (Fin 2) (Fin 2) ℤ :=
      !![1 - N * y, -(N * y ^ 2 * d); N * a, a * d * (1 + N * y)]
    have hM : M.det = a * d := by simp only [M, Matrix.det_fin_two_of]; ring
    HeckeRing.doubleCoset _ ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero
        ((Int.castRingHom ℝ).mapMatrix M) (by rw [← RingHom.map_det, hM]; simpa using h.2),
      ⟨M, (Matrix.GeneralLinearGroup.val_mkOfDetNeZero _ _).symm,
        by rw [hM]; exact_mod_cast Nat.pos_of_ne_zero h.2,
        by rw [hM, ← Nat.cast_mul]; exact Nat.isCoprime_iff_coprime.2 h.1,
        by simp [M], by simp [M], by simp [M]⟩⟩
  else 0

/-- `T^N(n) = Σ_{a ∣ d, ad = n} T^N(a, d) ∈ H(Γ(N), Δ(N))`, corresponding to `T(n)`; `T^N(0) = 0`.
Original citation: Milne, Modular Functions and Modular Forms, p. 83.
See more: Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, §7.1, Definition 7.1.
Catalogue: nt-def-the-elements-t-n-a-d-t-n-n-of-h-n-n. -/
def heckeTGamma (N n : ℕ) : 𝕋 (gammaHeckeMonoid N) (Gamma N : Subgroup (GL (Fin 2) ℝ)) ℤ :=
  ∑ x ∈ n.divisorsAntidiagonal with x.1 ∣ x.2, heckeDiagGamma N x.1 x.2

/-- `V(ζ) = {f ∈ M_k(Γ(N)) | f ∣[k] U^m = ζ^m f for all m}`, `U = (1 1; 0 1)`, so
`f(z + m) = ζ^m f(z)`: the `ζ`-eigenspace of the action `m ↦ f ∣[k] U^m` of `ℤ/Nℤ`
(`U^N ∈ Γ(N)`); it is `0` unless `ζ^N = 1`.
Original citation: Milne, Modular Functions and Modular Forms, p. 84.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 15; Wiese, Computational
Arithmetic of Modular Forms, arXiv:1809.04645.
Catalogue: nt-con-the-translation-operator-u-and-the-root-of-unity-decompositi. -/
def translationEigenspace (N : ℕ) (k : ℤ) (ζ : ℂ) : Submodule ℂ (ModularForm (Gamma N) k) where
  carrier := {f | ∀ m : ℤ, ⇑f ∣[k] (ModularGroup.T ^ m) = ζ ^ m • ⇑f}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, FunLike.coe_zero, SlashAction.zero_slash, smul_zero,
      implies_true]
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    intro m
    rw [FunLike.coe_add, SlashAction.add_slash, hf m, hg m, smul_add]
  smul_mem' c f hf := by
    simp only [Set.mem_ofPred_eq] at hf ⊢
    intro m
    rw [FunLike.coe_smul, SL_smul_slash, hf m, smul_comm]

/-- `M_k(Γ(N), ε) = V(ε) = {f ∈ M_k(Γ(N)) | f ∣[k] R_d = ε(d) f for all d ∈ (ℤ/Nℤ)^×}`, for a
character `ε` of `(ℤ/Nℤ)^×` (a Dirichlet character mod `N`), `N ≥ 1`.
Original citation: Milne, Modular Functions and Modular Forms, p. 84.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 15; Wiese, Computational
Arithmetic of Modular Forms, arXiv:1809.04645.
Catalogue: nt-def-diamond-operator-3. -/
def diamondEigenspace (N : ℕ) [NeZero N] (k : ℤ) (ε : DirichletCharacter ℂ N) :
    Submodule ℂ (ModularForm (Gamma N) k) where
  carrier := {f | ∀ d : (ZMod N)ˣ, ⇑f ∣[k] diamondMatrix N d = ε d • ⇑f}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, FunLike.coe_zero, SlashAction.zero_slash, smul_zero,
      implies_true]
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    intro d
    rw [FunLike.coe_add, SlashAction.add_slash, hf d, hg d, smul_add]
  smul_mem' c f hf := by
    simp only [Set.mem_ofPred_eq] at hf ⊢
    intro d
    rw [FunLike.coe_smul, SL_smul_slash, hf d, smul_comm]

/-- `V(t) = ⊕_ζ V(ζ)` over the primitive `(N/t)`-th roots of unity `ζ`, for `t ∣ N`; `0` if `t ∤ N`.
Original citation: Milne, Modular Functions and Modular Forms, p. 84.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 15; Wiese, Computational
Arithmetic of Modular Forms, arXiv:1809.04645.
Catalogue: nt-con-the-subspace-v-t-for-t-n. -/
def primitiveTranslationSubspace (N : ℕ) (k : ℤ) (t : ℕ) :
    Submodule ℂ (ModularForm (Gamma N) k) :=
  ⨆ (ζ : ℂ) (_ : t ∣ N ∧ IsPrimitiveRoot ζ (N / t)), translationEigenspace N k ζ

/-- `T^t(m) f = m^{k-1} Σ_{0 ≤ b < m} f|_k (1, bN/t; 0, m)` (Milne, weight `2k`), i.e.
`Σ_{0 ≤ b < m} f ∣[k] (1, bN/t; 0, m)` in Mathlib's weight `k`, on functions `ℍ → ℂ`; Milne takes
`m` divisible only by primes dividing `N` and `t ∣ N`. `T^t(0) = 0`.
Original citation: Milne, Modular Functions and Modular Forms, p. 84.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 15; Wiese, Computational
Arithmetic of Modular Forms, arXiv:1809.04645.
Catalogue: nt-def-the-operators-t-t-m-and-t-t-n. -/
def heckeOperatorBadPart (N t : ℕ) (k : ℤ) (m : ℕ) (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ b ∈ Finset.range m, f ∣[k] heckeMatrix 1 m ((b * (N / t) : ℕ) : ℤ)

/-- `T^t(n) = T^N(n') · T^t(m)` for `n = mn'`, `m = gcd(n, N^n)` the largest divisor of `n`
supported on the primes dividing `N` and `(n', N) = 1`; `T^N(n')` acts by the rule (9).
Original citation: Milne, Modular Functions and Modular Forms, p. 84.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 15; Wiese, Computational
Arithmetic of Modular Forms, arXiv:1809.04645.
Catalogue: nt-def-the-operators-t-t-m-and-t-t-n. -/
def heckeOperatorOfDivisor (N t : ℕ) (k : ℤ) (n : ℕ) (f : ℍ → ℂ) : ℍ → ℂ :=
  HeckeRing.slashAction k (heckeTGamma N (n / Nat.gcd n (N ^ n)))
    (heckeOperatorBadPart N t k (Nat.gcd n (N ^ n)) f)

end ModularForm
