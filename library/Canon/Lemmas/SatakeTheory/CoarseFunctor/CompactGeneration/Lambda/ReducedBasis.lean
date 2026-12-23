/-
Bases of vector bundles on a curve that split them up to bounded length.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Lines

/-!
# Reduced bases

A basis of the generic fibre of a vector bundle on a curve is reduced if the bundle is the sum of
lines spanned by its members, up to poles bounded by a divisor of small degree.  A vector of large
degree then has coordinates only where the lines have large degree.

## Main definitions

* `SatakeTheory.CoarseFunctor.Lambda.ReducedBasis`

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.ReducedBasis.le_of_repr_ne_zero`,
  `SatakeTheory.CoarseFunctor.Lambda.ReducedBasis.le_of_repr_apply_ne_zero`: the coordinates of
  vectors and endomorphisms of large degree.
-/

open AlgebraicSet Module CurveField

namespace SatakeTheory.CoarseFunctor.Lambda

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]

/-- A basis of the generic fibre of a bundle `L` with a divisor for each member.  The functions of
the divisor carry the member into `L`, and the coordinates of `L` are such functions with additional
poles in a fixed divisor, the defect. -/
structure ReducedBasis (L : Place k K → Submodule k V) (ι : Type*) where
  /-- The basis. -/
  basis : Basis ι K V
  /-- The divisors of the lines of its members. -/
  divisor : ι → Place k K →₀ ℤ
  /-- The divisor that bounds the additional poles. -/
  defect : Place k K →₀ ℤ
  smul_mem : ∀ i x, ∀ f ∈ divisorLattice (divisor i) x, f • basis i ∈ L x
  repr_mem : ∀ x, ∀ v ∈ L x, ∀ i, basis.repr v i ∈ divisorLattice (divisor i + defect) x

namespace ReducedBasis

variable {L : Place k K → Submodule k V} {ι : Type*} (R : ReducedBasis L ι) {m : ℤ}

/-- The degree of the line of a member. -/
def deg (i : ι) : ℤ :=
  degree (R.divisor i)

omit [IsScalarTower k K V] in
/-- A coordinate is a map to the line bundle of a divisor. -/
theorem coord_mem (i : ι) (x : Place k K) :
    R.basis.coord i ∈ homLattice L (divisorLattice (R.divisor i + R.defect)) x :=
  fun v hv => R.repr_mem x v hv i

/-- The map to the `i`th member given by the `j`th coordinate. -/
noncomputable def elementary (i j : ι) : V →ₗ[K] V :=
  (R.basis.coord j).smulRight (R.basis i)

/-- The regular multiples of the map to the `i`th member given by the `j`th coordinate. -/
theorem smul_elementary_mem (i j : ι) {x : Place k K} {f : K}
    (hf : f ∈ divisorLattice (R.divisor i - (R.divisor j + R.defect)) x) :
    f • R.elementary i j ∈ homLattice L L x := fun v hv => by
  rw [LinearMap.smul_apply, elementary, LinearMap.smulRight_apply, smul_smul]
  refine R.smul_mem i x _ ?_
  have h := mul_mem_ordGE hf (R.coord_mem j x v hv)
  rwa [← neg_add, ← Finsupp.add_apply, sub_add_cancel] at h

/-- **The degree of the map to the `i`th member given by the `j`th coordinate.** -/
theorem degreeGE_elementary (i j : ι) :
    DegreeGE (homLattice L L) (R.deg i - R.deg j - degree R.defect) (R.elementary i j) :=
  ⟨R.divisor i - (R.divisor j + R.defect), by rw [degree_sub, degree_add, deg, deg,
    sub_add_eq_sub_sub], fun _ _ hf => R.smul_elementary_mem i j hf⟩

omit [IsScalarTower k K V] in
/-- An endomorphism is the sum of its entries. -/
theorem sum_smul_elementary [Fintype ι] (T : V →ₗ[K] V) :
    ∑ i, ∑ j, R.basis.repr (T (R.basis j)) i • R.elementary i j = T := by
  refine LinearMap.ext fun v => ?_
  conv_rhs => rw [← R.basis.sum_repr v, map_sum, ← R.basis.sum_repr (∑ j, _)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, elementary, LinearMap.smulRight_apply,
    Basis.coord_apply, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, Finset.sum_smul, smul_smul, smul_eq_mul, mul_comm]

variable [IsAlgClosed k] [IsCurveField k K]

omit [IsScalarTower k K V] in
/-- **The coordinates of a vector of large degree.** -/
theorem le_of_repr_ne_zero {v : V} (hv : DegreeGE L m v) {i : ι} (hi : R.basis.repr v i ≠ 0) :
    m ≤ R.deg i + degree R.defect := by
  rw [deg, ← degree_add]
  exact (hv.map fun x => R.coord_mem i x).le_degree hi

/-- **The coordinates of an endomorphism of large degree.** -/
theorem le_of_repr_apply_ne_zero {T : V →ₗ[K] V} (hT : DegreeGE (homLattice L L) m T) {i j : ι}
    (hij : R.basis.repr (T (R.basis j)) i ≠ 0) : m ≤ R.deg i - R.deg j + degree R.defect := by
  have h1 : DegreeGE L (R.deg j) (R.basis j) := ⟨R.divisor j, le_rfl, R.smul_mem j⟩
  have h2 := R.le_of_repr_ne_zero (hT.map₂ h1 LinearMap.id fun x S hS => hS) hij
  omega

end ReducedBasis

end SatakeTheory.CoarseFunctor.Lambda
