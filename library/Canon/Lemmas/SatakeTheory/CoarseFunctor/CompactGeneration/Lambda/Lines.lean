/-
Vectors of large degree in a vector bundle on a curve.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Canonical

/-!
# Vectors of large degree

A vector of the generic fibre of a vector bundle on a curve has degree at least `m` if its multiples
by the functions of a divisor of degree `m` are regular.  Degrees add up under bilinear maps, and a
function that is not zero has degree at most zero.

## Main definitions

* `SatakeTheory.CoarseFunctor.Lambda.DegreeGE`: vectors of degree at least `m`.
* `SatakeTheory.CoarseFunctor.Lambda.homLattice`: the bundle of maps between two bundles.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.DegreeGE.map₂`: degrees add up.
* `SatakeTheory.CoarseFunctor.Lambda.DegreeGE.nonpos`: the degree of a function.
-/

open AlgebraicSet Module CurveField

namespace SatakeTheory.CoarseFunctor.Lambda

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {V V' V'' : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  [AddCommGroup V'] [Module k V'] [Module K V'] [IsScalarTower k K V']
  [AddCommGroup V''] [Module k V''] [Module K V''] [IsScalarTower k K V'']

/-- The line of `v` in the bundle `L` has degree at least `m`: the multiples of `v` by the functions
of some divisor of degree at least `m` are regular. -/
def DegreeGE (L : Place k K → Submodule k V) (m : ℤ) (v : V) : Prop :=
  ∃ D : Place k K →₀ ℤ, m ≤ degree D ∧ ∀ x, ∀ f ∈ divisorLattice D x, f • v ∈ L x

/-- The bundle of maps from the bundle `L` to the bundle `L'`. -/
def homLattice (L : Place k K → Submodule k V) (L' : Place k K → Submodule k V') (x : Place k K) :
    Submodule k (V →ₗ[K] V') where
  carrier := {T | ∀ v ∈ L x, T v ∈ L' x}
  add_mem' hT hS v hv := (L' x).add_mem (hT v hv) (hS v hv)
  zero_mem' _ _ := (L' x).zero_mem
  smul_mem' c _ hT v hv := (L' x).smul_mem c (hT v hv)

variable {L : Place k K → Submodule k V} {L' : Place k K → Submodule k V'}
  {L'' : Place k K → Submodule k V''} {m m' : ℤ}

omit [IsScalarTower k K V] in
/-- Membership in the bundle of maps. -/
theorem mem_homLattice {x : Place k K} {T : V →ₗ[K] V'} :
    T ∈ homLattice L L' x ↔ ∀ v ∈ L x, T v ∈ L' x :=
  Iff.rfl

omit [IsScalarTower k K V] in
/-- The condition gets weaker when the bound gets smaller. -/
theorem DegreeGE.mono {v : V} (h : DegreeGE L m v) (hm : m' ≤ m) : DegreeGE L m' v :=
  let ⟨D, hD, hv⟩ := h
  ⟨D, hm.trans hD, hv⟩

/-- The degree of the sum of two divisors. -/
theorem degree_add (D E : Place k K →₀ ℤ) : degree (D + E) = degree D + degree E :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

/-- The degree of a sum of divisors. -/
theorem degree_sum {ι : Type*} [Fintype ι] (D : ι → Place k K →₀ ℤ) :
    degree (∑ i, D i) = ∑ i, degree (D i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, degree_add, ih]

omit [IsScalarTower k K V] in
/-- A map of bundles does not lower degrees. -/
theorem DegreeGE.map {v : V} (h : DegreeGE L m v) {T : V →ₗ[K] V'}
    (hT : ∀ x, T ∈ homLattice L L' x) : DegreeGE L' m (T v) := by
  obtain ⟨D, hD, hv⟩ := h
  exact ⟨D, hD, fun x f hf => by rw [← map_smul]; exact hT x _ (hv x f hf)⟩

/-- A function with a pole of order at most `(D + D') x` is a product. -/
theorem exists_mul_eq {D D' : Place k K →₀ ℤ} {x : Place k K} {f : K}
    (hf : f ∈ divisorLattice (D + D') x) :
    ∃ g ∈ divisorLattice D x, ∃ g' ∈ divisorLattice D' x, g * g' = f := by
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have h1 : ∀ n : ℤ, π ^ n ∈ ordGE x n := fun n => Or.inr (by rw [ord_zpow, hπ, mul_one])
  refine ⟨π ^ (-D x), h1 _, π ^ D x * f, ?_, ?_⟩
  · have h := mul_mem_ordGE (h1 (D x)) hf
    rwa [Finsupp.add_apply, neg_add, add_neg_cancel_left] at h
  · rw [← mul_assoc, ← zpow_add₀ hπ0, neg_add_cancel, zpow_zero, one_mul]

omit [IsScalarTower k K V] [IsScalarTower k K V'] in
/-- **Degrees add up** under a bilinear map of bundles. -/
theorem DegreeGE.map₂ {v : V} {v' : V'} (h : DegreeGE L m v) (h' : DegreeGE L' m' v')
    (β : V →ₗ[K] V' →ₗ[K] V'') (hβ : ∀ x, ∀ v ∈ L x, β v ∈ homLattice L' L'' x) :
    DegreeGE L'' (m + m') (β v v') := by
  obtain ⟨D, hD, hv⟩ := h
  obtain ⟨D', hD', hv'⟩ := h'
  refine ⟨D + D', ?_, fun x f hf => ?_⟩
  · rw [degree_add]
    exact add_le_add hD hD'
  · obtain ⟨g, hg, g', hg', rfl⟩ := exists_mul_eq hf
    have h1 := hβ x _ (hv x g hg) _ (hv' x g' hg')
    rwa [LinearMap.map_smul₂, map_smul, smul_smul] at h1

variable [IsAlgClosed k] [IsCurveField k K]

/-- **A section of the line bundle of a divisor** has at most its degree. -/
theorem DegreeGE.le_degree {E : Place k K →₀ ℤ} {f : K} (h : DegreeGE (divisorLattice E) m f)
    (hf : f ≠ 0) : m ≤ degree E := by
  obtain ⟨D, hD, h⟩ := h
  rw [← add_zero (degree E), ← degree_principal (k := k) f, ← degree_add]
  refine hD.trans ?_
  rw [← sub_nonneg, ← degree_sub]
  refine Finsupp.sum_nonneg fun x _ => ?_
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have h1 : π ^ (-D x) ≠ 0 := zpow_ne_zero _ hπ0
  have h2 := (h x (π ^ (-D x)) (Or.inr (by rw [ord_zpow, hπ, mul_one]))).resolve_left
    (smul_ne_zero h1 hf)
  rw [smul_eq_mul, ord_mul x h1 hf, ord_zpow, hπ] at h2
  rw [Finsupp.sub_apply, Finsupp.add_apply, principal_apply]
  omega

/-- A function that is not zero has degree at most zero. -/
theorem DegreeGE.nonpos {f : K} (h : DegreeGE (k := k) (K := K) regular m f) (hf : f ≠ 0) :
    m ≤ 0 :=
  DegreeGE.le_degree (E := (0 : Place k K →₀ ℤ))
    (by rwa [show divisorLattice (0 : Place k K →₀ ℤ) = regular from funext fun x => by
      rw [divisorLattice, Finsupp.zero_apply, neg_zero, ordGE_zero]]) hf

end SatakeTheory.CoarseFunctor.Lambda
