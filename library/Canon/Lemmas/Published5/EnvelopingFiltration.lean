import Canon.Algebra.Lie.UniversalEnveloping.HopfAlgebra
import Canon.Published5.FilteredBialgebra

/-!
# The filtration of an enveloping algebra by the degree

The products of at most `n` elements of a Lie algebra `L` span the `n`-th subspace of a filtration
of its enveloping algebra, which makes it a filtered bialgebra.
-/

noncomputable section

open TensorProduct
open UniversalEnvelopingAlgebra (ι)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published5.EnvelopingFiltration

variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

/-- The elements of the enveloping algebra of degree at most one: sums of a scalar and an element of
the Lie algebra. -/
def linearPart : Submodule K (UniversalEnvelopingAlgebra K L) :=
  1 ⊔ LinearMap.range (ι K : L →ₗ⁅K⁆ UniversalEnvelopingAlgebra K L).toLinearMap

/-- The filtration of the enveloping algebra of a Lie algebra by the degree: its `n`-th subspace is
spanned by the products of at most `n` elements of the Lie algebra. -/
def filtration : IncreasingFiltration K (UniversalEnvelopingAlgebra K L) where
  toFun n := linearPart K L ^ n
  monotone := monotone_nat_of_le_succ fun n => by
    rw [pow_succ]
    calc linearPart K L ^ n = linearPart K L ^ n * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul' le_rfl le_sup_left

variable {L} in
theorem ι_mem (x : L) : ι K x ∈ filtration K L 1 := by
  change _ ∈ linearPart K L ^ 1
  rw [pow_one]
  exact Submodule.mem_sup_right ⟨x, rfl⟩

theorem one_mem (n : ℕ) : 1 ∈ filtration K L n :=
  (filtration K L).monotone (Nat.zero_le n) (Submodule.one_le.1 (pow_zero (linearPart K L)).ge)

theorem mul_le (p q : ℕ) : filtration K L p * filtration K L q ≤ filtration K L (p + q) :=
  (pow_add (linearPart K L) p q).ge

variable {K L} in
theorem tmul_mem {n p q : ℕ} (h : p + q = n) {a b : UniversalEnvelopingAlgebra K L}
    (ha : a ∈ filtration K L p) (hb : b ∈ filtration K L q) :
    a ⊗ₜ[K] b ∈ Submodule.tensorAntidiagonal (filtration K L) n :=
  Submodule.mem_iSup_of_mem (p, q) (Submodule.mem_iSup_of_mem h (Submodule.apply_mem_map₂ _ ha hb))

theorem tensorAntidiagonal_mul_le (m n : ℕ) :
    Submodule.tensorAntidiagonal (filtration K L) m *
      Submodule.tensorAntidiagonal (filtration K L) n ≤
        Submodule.tensorAntidiagonal (filtration K L) (m + n) := by
  rw [Submodule.tensorAntidiagonal, Submodule.tensorAntidiagonal]
  simp only [Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup₂_le fun rs hrs => iSup₂_le fun pq hpq => ?_
  rw [Submodule.map₂_eq_span_image2, Submodule.map₂_eq_span_image2, Submodule.span_mul_span,
    Submodule.span_le]
  rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, _, ⟨c, hc, d, hd, rfl⟩, rfl⟩
  simp only [TensorProduct.mk_apply, Algebra.TensorProduct.tmul_mul_tmul]
  exact tmul_mem (n := m + n) (p := pq.1 + rs.1) (q := pq.2 + rs.2) (by omega)
    (mul_le K L _ _ (Submodule.mul_mem_mul ha hc)) (mul_le K L _ _ (Submodule.mul_mem_mul hb hd))

attribute [local instance] UniversalEnvelopingAlgebra.hopfAlgebra

theorem comul_ι (x : L) : Coalgebra.comul (R := K) (ι K x) = ι K x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] ι K x :=
  UniversalEnvelopingAlgebra.hopfAlgebra.comul_ι K L x

theorem map_comul_le (n : ℕ) : (linearPart K L ^ n).map
    (Bialgebra.comulAlgHom K (UniversalEnvelopingAlgebra K L)).toLinearMap ≤
      Submodule.tensorAntidiagonal (filtration K L) n := by
  have hone : ∀ n, (1 : Submodule K (UniversalEnvelopingAlgebra K L)).map
      (Bialgebra.comulAlgHom K (UniversalEnvelopingAlgebra K L)).toLinearMap ≤
        Submodule.tensorAntidiagonal (filtration K L) n := by
    rintro n _ ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hx
    rw [AlgHom.toLinearMap_apply, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.TensorProduct.one_def]
    exact Submodule.smul_mem _ _ (tmul_mem (zero_add n) (one_mem K L 0) (one_mem K L n))
  induction n with
  | zero => exact pow_zero (linearPart K L) ▸ hone 0
  | succ n ih =>
    rw [pow_succ, Submodule.map_mul]
    refine (mul_le_mul' ih ?_).trans (tensorAntidiagonal_mul_le K L n 1)
    rw [linearPart, Submodule.map_sup]
    refine sup_le (hone 1) ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact (comul_ι K L x).symm ▸ add_mem (tmul_mem (add_zero 1) (ι_mem K x) (one_mem K L 0))
      (tmul_mem (zero_add 1) (one_mem K L 0) (ι_mem K x))

/-- The enveloping algebra of a Lie algebra, with the filtration by the degree, is a filtered
bialgebra. -/
instance isFilteredBialgebra : IsFilteredBialgebra (.increasing (filtration K L)) where
  one_mem := one_mem K L 0
  mul_le := mul_le K L
  comul_mem n a ha := map_comul_le K L n ⟨a, ha, rfl⟩

end Published5.EnvelopingFiltration
