import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.PolynomialCohomology

/-!
# Values of polynomials in variables with given derivatives

Let a Lie ring `L` act on a ring `S` and on an `S`-algebra `C`, and let `y j` be elements of `C`
whose derivatives are one-cocycles `c j` with values in `S`.  The polynomials with coefficients in
an equivariant `S`-module `N` in variables with derivatives `c j` have values in `C ⊗ N`, and taking
values is horizontal.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension.value`: the value.
* `SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension.value_lie`: it is horizontal.
-/

open scoped TensorProduct

open ClassicalLanglands

noncomputable section

attribute [local instance] SatakeTheory.CoarseFunctor.Fibres.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension

open Finsupp (single)

/-- The derivative of a monomial. -/
theorem lie_prod_pow {L C ι : Type*} [LieRing L] [CommRing C] [LieRingModule L C]
    [IsEquivariantModule C L C] [Fintype ι] (x : L) (y : ι → C) (m : ι →₀ ℕ) :
    ⁅x, m.prod fun j n => y j ^ n⁆ =
      ∑ j, m j • (⁅x, y j⁆ * (m - single j 1).prod fun j n => y j ^ n) := by
  classical
  have hlie (a b : C) : ⁅x, a * b⁆ = ⁅x, a⁆ * b + a * ⁅x, b⁆ := IsEquivariantModule.lie_smul x a b
  let P (m : ι →₀ ℕ) : C := m.prod fun j n => y j ^ n
  have hP (m m' : ι →₀ ℕ) : P (m + m') = P m * P m' :=
    Finsupp.prod_add_index' (fun j => pow_zero (y j)) fun j => pow_add (y j)
  have hsub (m m' : ι →₀ ℕ) (j : ι) :
      m j • (⁅x, y j⁆ * P (m + m' - single j 1)) =
        m j • (⁅x, y j⁆ * P (m - single j 1)) * P m' := by
    rcases Nat.eq_zero_or_pos (m j) with h | h
    · simp [h]
    · rw [← tsub_add_eq_add_tsub (Finsupp.single_le_iff.2 h), hP, ← mul_assoc, smul_mul_assoc]
  have hadd (m m' : ι →₀ ℕ) (h : ⁅x, P m⁆ = ∑ j, m j • (⁅x, y j⁆ * P (m - single j 1)))
      (h' : ⁅x, P m'⁆ = ∑ j, m' j • (⁅x, y j⁆ * P (m' - single j 1))) :
      ⁅x, P (m + m')⁆ = ∑ j, (m + m') j • (⁅x, y j⁆ * P (m + m' - single j 1)) := by
    simp only [Finsupp.add_apply, add_smul, Finset.sum_add_distrib, hsub]
    rw [hP, hlie, h, h', Finset.sum_mul, mul_comm (P m), Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [add_comm m, hsub]
  have h0 : ⁅x, P 0⁆ = ∑ j, (0 : ι →₀ ℕ) j • (⁅x, y j⁆ * P (0 - single j 1)) := by
    have := hlie 1 1
    simpa [P] using this
  induction m using Finsupp.induction_linear with
  | zero => exact h0
  | add m m' h h' => exact hadd m m' h h'
  | single i n =>
    induction n with
    | zero =>
      rw [Finsupp.single_zero]
      exact h0
    | succ n ih =>
      rw [Finsupp.single_add]
      refine hadd _ _ ih ?_
      simp [P, Finsupp.single_apply]

section Value

variable {A L S C : Type*} [CommRing A] [LieRing L] [Module A L] [CommRing S] [Module A S]
  [LieRingModule L S] [CommRing C] [Algebra S C] {ι : Type*} (c : ι → oneCocycles A L S) (y : ι → C)
  (N : Type*) [AddCommGroup N] [Module S N]

/-- The value of a polynomial. -/
def value : PolynomialExtension c N →+ C ⊗[S] N :=
  Finsupp.liftAddHom fun m =>
    (TensorProduct.mk S C N (m.prod fun j n => y j ^ n)).toAddMonoidHom

variable {N}

theorem value_monomial (m : ι →₀ ℕ) (n : N) :
    value c y N (monomial c m n) = (m.prod fun j n => y j ^ n) ⊗ₜ n :=
  Finsupp.liftAddHom_apply_single _ m n

/-- Taking values commutes with scalars that act on the coefficients. -/
theorem value_smul {R : Type*} [Semiring R] [Module R N] [Module R (C ⊗[S] N)]
    (h : ∀ (r : R) (a : C) (n : N), r • a ⊗ₜ[S] n = a ⊗ₜ (r • n)) (r : R)
    (p : PolynomialExtension c N) : value c y N (r • p) = r • value c y N p := by
  suffices e : (value c y N).comp (DistribSMul.toAddMonoidHom _ r) =
      (DistribSMul.toAddMonoidHom _ r).comp (value c y N) from DFunLike.congr_fun e p
  ext m n : 2
  simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, smul_monomial,
    value_monomial, h]

theorem value_map {N' : Type*} [AddCommGroup N'] [Module S N'] (f : N →ₗ[S] N')
    (p : PolynomialExtension c N) :
    value c y N' (map c f.toAddMonoidHom p) = f.lTensor C (value c y N p) := by
  suffices e : (value c y N').comp (map c f.toAddMonoidHom) =
      (f.lTensor C).toAddMonoidHom.comp (value c y N) from DFunLike.congr_fun e p
  ext m n : 2
  simp only [AddMonoidHom.comp_apply, map_monomial, value_monomial, LinearMap.toAddMonoidHom_coe,
    LinearMap.lTensor_tmul]

variable [Fintype ι] [LieRingModule L C] [LieRingModule L N] [IsEquivariantModule C L C]
  [IsEquivariantModule S L C] [IsEquivariantModule S L N]

/-- **Taking values is horizontal.** -/
theorem value_lie (hy : ∀ (x : L) j, ⁅x, y j⁆ = algebraMap S C ((c j).1 x)) (x : L)
    (p : PolynomialExtension c N) : value c y N ⁅x, p⁆ = ⁅x, value c y N p⁆ := by
  suffices h : (value c y N).comp (lieAddHom _ x) = (lieAddHom _ x).comp (value c y N) from
    DFunLike.congr_fun h p
  ext m n : 2
  change value c y N ⁅x, monomial c m n⁆ = ⁅x, value c y N (monomial c m n)⁆
  rw [lie_monomial, value_monomial, lie_tmul, lie_prod_pow, map_add, value_monomial, add_comm,
    map_sum, TensorProduct.sum_tmul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_nsmul, value_monomial, hy, ← Algebra.smul_def, ← TensorProduct.smul_tmul,
    TensorProduct.smul_tmul']

end Value

section Comparison

/-- The tensor product with an equivariant module over an algebra is one. -/
instance {S C L E N : Type*} [CommRing S] [CommRing C] [Algebra S C] [LieRing L]
    [LieRingModule L S] [LieRingModule L C] [AddCommGroup E] [Module S E] [Module C E]
    [IsScalarTower S C E] [LieRingModule L E] [IsEquivariantModule S L E]
    [IsEquivariantModule C L E] [AddCommGroup N] [Module S N] [LieRingModule L N]
    [IsEquivariantModule S L N] : IsEquivariantModule C L (E ⊗[S] N) where
  lie_smul x a t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e n =>
      rw [TensorProduct.smul_tmul', lie_tmul, lie_tmul, IsEquivariantModule.lie_smul,
        TensorProduct.add_tmul, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        TensorProduct.smul_tmul']
      abel
    | add s t hs ht =>
      simp only [lie_add, smul_add, hs, ht]
      abel

variable {A L S C : Type*} [CommRing A] [LieRing L] [Module A L] [CommRing S] [Algebra A S]
  [LieRingModule L S] [CommRing C] [Algebra A C] [Algebra S C] [IsScalarTower A S C]
  [LieRingModule L C] {ι κ : Type*} (c : ι → oneCocycles A L S) (y : ι → C)
  (l : κ → oneCocycles A L C) (N : Type*) [AddCommGroup N] [Module A N] [Module S N]
  [IsScalarTower A S N]

/-- **The comparison map**: the values of polynomials with coefficients in `N`, as constants among
the polynomials with coefficients in `C ⊗ N` in other variables. -/
def comparison : PolynomialExtension c N →ₗ[A] PolynomialExtension l (C ⊗[S] N) :=
  constants l _ ∘ₗ
    { toFun := value c y N
      map_add' := map_add _
      map_smul' := value_smul c y fun a b n => (TensorProduct.tmul_smul a b n).symm }

variable {N}

variable [Fintype ι] [Fintype κ] [LieRingModule L N] [IsEquivariantModule C L C]
  [IsEquivariantModule S L C] [IsEquivariantModule S L N]

/-- **The comparison map is horizontal.** -/
theorem isHorizontal_comparison (hy : ∀ (x : L) j, ⁅x, y j⁆ = algebraMap S C ((c j).1 x))
    {Λ : Type*} [Ring Λ] [Module Λ N] [Module Λ (C ⊗[S] N)]
    (h : ∀ (r : Λ) (a : C) (n : N), r • a ⊗ₜ[S] n = a ⊗ₜ (r • n)) :
    IsHorizontal Λ L (comparison c y l N) where
  map_lie x p := by
    refine Eq.trans ?_ (lie_monomial_zero x _).symm
    exact congrArg (monomial l 0) (value_lie c y hy x p)
  map_smul r p := by
    refine Eq.trans ?_ (smul_monomial r 0 _).symm
    exact congrArg (monomial l 0) (value_smul c y h r p)

end Comparison

end SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension
