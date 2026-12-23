import Canon.LinearAlgebra.TensorProduct.Elementary
import Mathlib.RingTheory.FractionalIdeal.Basic

namespace TensorProductElementarySanity

open scoped TensorProduct nonZeroDivisors Kronecker

/-- A commutative ring `A` is an `A`-algebra,
with structure map the identity of `A` and scalar action `c • α = c * α` the ring multiplication.
Original citation: Milne, Algebraic Number Theory, p. 14.
See more: Sharifi, Abstract Algebra, Definition 5.9.2, Remark 5.9.3; Stacks Project, Tag 09JF.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Definition 16.1.
Catalogue: nt-def-algebra-over-a-commutative-ring. -/
theorem algebra_self (A : Type*) [CommRing A] :
    algebraMap A A = RingHom.id A ∧ ∀ c α : A, c • α = c * α :=
  ⟨Algebra.algebraMap_self, fun c α => smul_eq_mul c α⟩

/-- Milne's form of `nt-def-algebra-over-a-commutative-ring`: a ring homomorphism `f : A → B` of
commutative rings makes `B` an `A`-algebra whose structure map is `f`.
Original citation: Milne, Algebraic Number Theory, p. 14.
See more: Sharifi, Abstract Algebra, Definition 5.9.2, Remark 5.9.3.
Catalogue: nt-def-algebra-over-a-commutative-ring. -/
theorem algebraMap_ringHom_toAlgebra {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    @algebraMap A B _ _ f.toAlgebra = f :=
  RingHom.algebraMap_toAlgebra f

/-- Shoup's law for `nt-def-algebra-over-a-commutative-ring`: in an `A`-algebra `B`,
`c(αβ) = (cα)β = α(cβ)`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Definition 16.1.
Catalogue: nt-def-algebra-over-a-commutative-ring. -/
theorem smul_mul_eq_smul_mul_and_mul_smul {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    (c : A) (x y : B) : c • (x * y) = (c • x) * y ∧ c • (x * y) = x * (c • y) :=
  ⟨(smul_mul_assoc c x y).symm, (mul_smul_comm c x y).symm⟩

/-- `nt-def-bilinear-map`, an instance and a non-instance: multiplication `ℤ × ℤ → ℤ` is
`ℤ`-bilinear, and addition is not (`(0 + 0) + 1 ≠ (0 + 1) + (0 + 1)`).
Original citation: Milne, Algebraic Number Theory, p. 21.
See more: Sharifi, Abstract Algebra, Definition 8.4.6(b); Lemma 8.4.19; Miller, Lectures on Algebraic
Topology, Example 20.2.
Catalogue: nt-def-bilinear-map. -/
theorem isBilinearMap_mul_and_not_add :
    IsBilinearMap ℤ (fun a b : ℤ => a * b) ∧ ¬ IsBilinearMap ℤ (fun a b : ℤ => a + b) := by
  refine ⟨⟨fun x x' y => add_mul x x' y, fun c x y => smul_mul_assoc c x y,
    fun x y y' => mul_add x y y', fun c x y => mul_smul_comm c x y⟩, fun h => ?_⟩
  have := h.add_left 0 0 1
  norm_num at this

/-- `nt-def-bilinear-map`, degenerate case: the zero map `M × N → P` is bilinear.
Original citation: Milne, Algebraic Number Theory, p. 21.
See more: Sharifi, Abstract Algebra, Definition 8.4.6(b); Lemma 8.4.19; Miller, Lectures on Algebraic
Topology, Example 20.2.
Catalogue: nt-def-bilinear-map. -/
theorem isBilinearMap_zero {A M N P : Type*} [CommRing A] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [Module A M] [Module A N] [Module A P] :
    IsBilinearMap A (fun (_ : M) (_ : N) => (0 : P)) :=
  ⟨fun _ _ _ => (add_zero 0).symm, fun c _ _ => (smul_zero c).symm,
    fun _ _ _ => (add_zero 0).symm, fun c _ _ => (smul_zero c).symm⟩

/-- `nt-con-tensor-product-of-linear-maps` at the identity: `id ⊗ id = id` on `M ⊗_A N`.
Original citation: Milne, Algebraic Number Theory, p. 21.
See more: Sharifi, Abstract Algebra, Definition 8.4.6(b); Lemma 8.4.19; Miller, Lectures on Algebraic
Topology, Example 20.2.
Catalogue: nt-con-tensor-product-of-linear-maps. -/
theorem map_id_id {A M N : Type*} [CommRing A] [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] :
    TensorProduct.map (LinearMap.id : M →ₗ[A] M) (LinearMap.id : N →ₗ[A] N) = LinearMap.id :=
  TensorProduct.map_id

/-- `nt-con-tensor-product-of-linear-maps`, degenerate case: `0 ⊗ β = 0`.
Original citation: Milne, Algebraic Number Theory, p. 21.
See more: Sharifi, Abstract Algebra, Definition 8.4.6(b); Lemma 8.4.19; Miller, Lectures on Algebraic
Topology, Example 20.2.
Catalogue: nt-con-tensor-product-of-linear-maps. -/
theorem map_zero_left {A M M' N N' : Type*} [CommRing A] [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup N] [AddCommGroup N'] [Module A M] [Module A M'] [Module A N] [Module A N']
    (β : N →ₗ[A] N') :
    TensorProduct.map (0 : M →ₗ[A] M') β = 0 :=
  TensorProduct.map_zero_left β

/-- Orientation of `nt-con-kronecker-product`: the `(0, 1), (1, 0)` entry of
`!![1, 2; 3, 4] ⊗ₖ !![0, 1; 1, 0]` is `a₀₁ b₁₀ = 2`, as in Milne's block `(i, j) = a_ij B`; the
transposed convention `b_kl A` would give `3`.
Original citation: Milne, Algebraic Number Theory, Remark 1.16.
See more: Conrad, Tensor products II, Example 2.2; Montessinos, Algebraic algorithms for vector
bundles over curves, arXiv:2403.09449; Saeedi, Markov, Synthesis and Optimization of Reversible
Circuits - A Survey, arXiv:1110.2574.
Catalogue: nt-con-kronecker-product. -/
theorem kronecker_orientation :
    ((!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℤ) ⊗ₖ (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ))
      (0, 1) (1, 0) = 2 := by
  simp

/-- `nt-con-kronecker-product` is the matrix of the tensor product of linear maps: for
`f : Aᵐ → Aᵐ'` and `g : Aⁿ → Aⁿ'`, the matrix of `f ⊗ g` in the tensor products of the standard
bases is the Kronecker product of the matrices of `f` and `g`.
Original citation: Milne, Algebraic Number Theory, Remark 1.16.
See more: Conrad, Tensor products II, Example 2.2 (end); Heunen, Vicary, Categorical Quantum
Mechanics: An Introduction (lecture notes), Definition 0.53.
Catalogue: nt-con-kronecker-product. -/
theorem toMatrix_map_basisFun {A : Type*} [CommRing A] {m n m' n' : ℕ}
    (f : (Fin m → A) →ₗ[A] (Fin m' → A)) (g : (Fin n → A) →ₗ[A] (Fin n' → A)) :
    LinearMap.toMatrix ((Pi.basisFun A (Fin m)).tensorProduct (Pi.basisFun A (Fin n)))
        ((Pi.basisFun A (Fin m')).tensorProduct (Pi.basisFun A (Fin n')))
        (TensorProduct.map f g) =
      LinearMap.toMatrix' f ⊗ₖ LinearMap.toMatrix' g := by
  rw [TensorProduct.toMatrix_map]
  rfl

/-- Milne's formula for `nt-con-extension-of-scalars`: for commutative `B`,
`b(b' ⊗ m) = bb' ⊗ m` in `B ⊗_A M`.
Original citation: Milne, Algebraic Number Theory, p. 23.
See more: Conrad, Tensor products, Theorem 6.4; Wikipedia, Change of rings.
Catalogue: nt-con-extension-of-scalars. -/
theorem smul_tmul_eq_mul_tmul {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] (b b' : B) (m : M) :
    b • (b' ⊗ₜ[A] m) = (b * b') ⊗ₜ[A] m := by
  rw [TensorProduct.smul_tmul', smul_eq_mul]

/-- `nt-con-extension-of-scalars`, degenerate case: extending scalars from `ℤ` to `ℚ` kills the
torsion module `ℤ/5`, so `ℚ ⊗_ℤ ℤ/5 = 0`.
Original citation: Milne, Algebraic Number Theory, p. 23.
See more: Conrad, Tensor products, Theorem 6.4 with (6.1); Tensor products II (tensorprod2.pdf),
Theorem 7.1.
Catalogue: nt-con-extension-of-scalars. -/
theorem subsingleton_rat_tensor_zmod_five : Subsingleton (ℚ ⊗[ℤ] ZMod 5) := by
  suffices h : ∀ z : ℚ ⊗[ℤ] ZMod 5, z = 0 from ⟨fun x y => (h x).trans (h y).symm⟩
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | tmul q m =>
    have hq : q = (5 : ℤ) • (q / 5) := by rw [zsmul_eq_mul]; push_cast; ring
    have hm : (5 : ℤ) • m = 0 := by revert m; decide
    rw [hq, TensorProduct.smul_tmul, hm, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- Milne's structure map for `nt-con-tensor-product-of-algebras`: in `B ⊗_A C`,
`f(a) ⊗ 1 = 1 ⊗ g(a)`.
Original citation: Milne, Algebraic Number Theory, p. 23.
See more: Conrad, Tensor products, Theorem 6.4; Wikipedia, Change of rings.
Catalogue: nt-con-tensor-product-of-algebras. -/
theorem algebraMap_tmul_one_eq_one_tmul {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (a : A) :
    algebraMap A B a ⊗ₜ[A] (1 : C) = (1 : B) ⊗ₜ[A] algebraMap A C a := by
  rw [← Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']

/-- `nt-con-tensor-product-of-algebras`, degenerate case: `ℤ/2 ⊗_ℤ ℤ/3 = 0`.
Original citation: Milne, Algebraic Number Theory, p. 23.
See more: Conrad, Tensor products, Theorem 6.4 with (6.1); Tensor products II (tensorprod2.pdf),
Theorem 7.1.
Catalogue: nt-con-tensor-product-of-algebras. -/
theorem subsingleton_zmod_two_tensor_zmod_three : Subsingleton (ZMod 2 ⊗[ℤ] ZMod 3) := by
  suffices h : ∀ z : ZMod 2 ⊗[ℤ] ZMod 3, z = 0 from ⟨fun x y => (h x).trans (h y).symm⟩
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | tmul a b =>
    have ha : a = (3 : ℤ) • a - (2 : ℤ) • a := by rw [← sub_smul]; norm_num
    have h2 : (2 : ℤ) • a = 0 := by revert a; decide
    have h3 : (3 : ℤ) • b = 0 := by revert b; decide
    rw [ha, TensorProduct.sub_tmul, TensorProduct.smul_tmul, h2, h3, TensorProduct.tmul_zero,
      TensorProduct.zero_tmul, sub_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- A nonzero fractional ideal `I` of an integral domain `A`
with field of fractions `K` has rank `1` as an `A`-module, and `K ⊗_A I` has dimension `1` over
`K` (Milne's form of the rank).
See more: Sharifi, Algebraic Number Theory, Definition 1.4.21.
Catalogue: nt-def-rank-of-a-module. -/
theorem rank_fractionalIdeal_eq_one {A K : Type*} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] (I : FractionalIdeal A⁰ K) (hI : I ≠ 0) :
    Module.rank A (I : Submodule A K) = 1 ∧
      Module.rank K (K ⊗[A] (I : Submodule A K)) = 1 := by
  have : Module.IsTorsionFree A K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (IsFractionRing.injective A K)
  have hA : Module.rank A (I : Submodule A K) = 1 := by
    apply le_antisymm
    · calc Module.rank A (I : Submodule A K) ≤ Module.rank A K := Submodule.rank_le _
        _ = Module.rank K K := (IsFractionRing.rank_right_eq (R := A) (S := K) (N := K)).symm
        _ = 1 := Module.rank_self K
    · rw [Cardinal.one_le_iff_pos, rank_pos_iff_exists_ne_zero]
      obtain ⟨x, hx, hx0⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (FractionalIdeal.coeToSubmodule_ne_bot.mpr hI)
      exact ⟨⟨x, hx⟩, fun h => hx0 (congrArg Subtype.val h)⟩
  refine ⟨hA, ?_⟩
  rw [(TensorProduct.isBaseChange A (I : Submodule A K) K).rank_eq, hA]

/-- `nt-def-rank-of-a-module`, free and torsion cases: `ℤ²` has rank `2` over `ℤ`, and the
torsion module `ℤ/5` has rank `0` (not `1`, its minimal number of generators).
See more: Sharifi, Algebraic Number Theory, Definition 1.4.21; Sharifi, Abstract Algebra, Definition
8.8.11.
Catalogue: nt-def-rank-of-a-module. -/
theorem rank_fin_two_and_zmod_five :
    Module.rank ℤ (Fin 2 → ℤ) = 2 ∧ Module.rank ℤ (ZMod 5) = 0 := by
  refine ⟨by rw [rank_fin_fun]; rfl, rank_eq_zero_iff.mpr fun x => ⟨5, by norm_num, ?_⟩⟩
  revert x; decide

/-- `nt-def-torsion-free-module`, instances and a non-instance: `ℤ` and the zero module are
torsion-free, and `ℤ/4` is not (`2 • 2 = 0`).
See more: Milne, *Arithmetic Duality Theorems*, §I.0, p. 2, prose.
Catalogue: nt-def-torsion-free-module. -/
theorem isAddTorsionFree_int_not_zmod_four_punit :
    IsAddTorsionFree ℤ ∧ ¬ IsAddTorsionFree (ZMod 4) ∧ IsAddTorsionFree PUnit := by
  refine ⟨inferInstance, fun h => ?_, inferInstance⟩
  have : (2 : ZMod 4) = 0 :=
    h.nsmul_right_injective two_ne_zero (by decide : 2 • (2 : ZMod 4) = 2 • 0)
  exact absurd this (by decide)

/-- `nt-def-torsion-free-module`: for an abelian group, Mathlib's `IsAddTorsionFree M` is the
torsion-freeness of `M` as a `ℤ`-module.
See more: Milne, *Arithmetic Duality Theorems*, §I.0, p. 2, prose.
Catalogue: nt-def-torsion-free-module. -/
theorem isAddTorsionFree_iff_isTorsionFree_int {M : Type*} [AddCommGroup M] :
    IsAddTorsionFree M ↔ Module.IsTorsionFree ℤ M :=
  Module.isTorsionFree_int_iff_isAddTorsionFree.symm

end TensorProductElementarySanity
