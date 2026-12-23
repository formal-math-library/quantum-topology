/-
Linear independence of a family that is triangular with respect to a basis with degrees, and the
injectivity of a sum of twisted copies of a linear map that it gives.
-/
import Mathlib.Algebra.Algebra.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Triangular families are independent

Let `b` be a basis of a module, each of whose vectors has a degree, a natural number.  A family
of vectors `v i`, each the sum of a basis vector `b (φ i)` and of a combination of basis vectors
of smaller degree, is linearly independent as soon as `φ` is injective.

Let moreover `c` be a linear map from a module with a basis `b'` to an algebra and `m a` elements
of the algebra.  If the products `c (b' q) * m a` are linearly independent, the sum of the maps
`y ↦ c y * m a` over `a` is injective on the finitely supported families.

## Main results

* `Module.Basis.linearIndependent_of_sub_mem_span_lt`: triangular families are independent.
* `Module.Basis.injective_sum_mul_of_linearIndependent`: the sum of the maps `y ↦ c y * m a` is
  injective.
-/

namespace Module.Basis

/-- **Triangular families are independent.**  Let `b` be a basis of a module and `deg` a function
from its index type to the natural numbers.  If `φ` is injective and each `v i` differs from the
basis vector `b (φ i)` by a combination of basis vectors of degree smaller than that of `φ i`,
then the family `v` is linearly independent. -/
theorem linearIndependent_of_sub_mem_span_lt {R M I J : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (b : Module.Basis J R M) (deg : J → ℕ) {φ : I → J} (hφ : Function.Injective φ)
    {v : I → M}
    (hv : ∀ i, v i - b (φ i) ∈ Submodule.span R (b '' {j | deg j < deg (φ i)})) :
    LinearIndependent R v := by
  classical
  -- the coordinate at an index of degree at least `d` kills the basis vectors of degree below `d`
  have hker : ∀ (d : ℕ) (j₀ : J), d ≤ deg j₀ → ∀ u ∈ Submodule.span R (b '' {j | deg j < d}),
      b.coord j₀ u = 0 := by
    intro d j₀ hd u hu
    have hle : Submodule.span R (b '' {j | deg j < d}) ≤ LinearMap.ker (b.coord j₀) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩
      have hne : j ≠ j₀ := fun h => absurd hd (not_le.2 (h ▸ hj))
      change b.coord j₀ (b j) = 0
      rw [coord_apply, repr_self, Finsupp.single_apply, if_neg hne]
    exact hle hu
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hne
  obtain ⟨i₁, hi₁s, hi₁⟩ : ∃ i ∈ s, g i ≠ 0 := by
    by_contra h
    exact hne fun i hi => by_contra fun hi0 => h ⟨i, hi, hi0⟩
  -- an index of the relation with a nonzero coefficient and the greatest degree
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (s.filter fun i => g i ≠ 0)
    (fun i => deg (φ i)) ⟨i₁, Finset.mem_filter.2 ⟨hi₁s, hi₁⟩⟩
  rw [Finset.mem_filter] at hi₀
  have h1 := congrArg (b.coord (φ i₀)) hsum
  rw [map_sum, map_zero] at h1
  have h2 : ∀ i ∈ s, b.coord (φ i₀) (g i • v i) = if i = i₀ then g i₀ else 0 := by
    intro i hi
    by_cases hg : g i = 0
    · rw [hg, zero_smul, map_zero]
      split_ifs with h
      · rw [← h, hg]
      · rfl
    · have hle : deg (φ i) ≤ deg (φ i₀) := hmax i (Finset.mem_filter.2 ⟨hi, hg⟩)
      have h3 : b.coord (φ i₀) (v i - b (φ i)) = 0 := hker _ _ hle _ (hv i)
      have h4 : b.coord (φ i₀) (v i) = b.coord (φ i₀) (b (φ i)) := by
        rwa [map_sub, sub_eq_zero] at h3
      rw [map_smul, smul_eq_mul, h4, coord_apply, repr_self, Finsupp.single_apply]
      by_cases h : i = i₀
      · subst h
        rw [if_pos rfl, if_pos rfl, mul_one]
      · rw [if_neg fun h' => h (hφ h'), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' s i₀ fun _ => g i₀, if_pos hi₀.1] at h1
  exact hi₀.2 h1

/-- **From independence of products to injectivity of a sum.**  Let `b` be a basis of a module
`K₁`, `c` a linear map from `K₁` to an algebra `K` and `m a`, for `a : α`, elements of `K`.  If
the products `c (b q) * m a` form a linearly independent family, then the map sending a finitely
supported family `x` of elements of `K₁` to the sum of the `c (x a) * m a` is injective. -/
theorem injective_sum_mul_of_linearIndependent {R K₁ K Q α : Type*} [CommRing R]
    [AddCommGroup K₁] [Module R K₁] [Ring K] [Algebra R K] (b : Module.Basis Q R K₁)
    (c : K₁ →ₗ[R] K) (m : α → K)
    (h : LinearIndependent R fun p : Q × α => c (b p.1) * m p.2) :
    Function.Injective fun x : α →₀ K₁ => x.sum fun a y => c y * m a := by
  have hv : LinearIndependent R fun p : α × Q => c (b p.2) * m p.1 :=
    h.comp (Equiv.prodComm α Q) (Equiv.injective _)
  -- the sum is the combination of the products with the coordinates of the family
  have key : ∀ x : α →₀ K₁, (x.sum fun a y => c y * m a) =
      Finsupp.linearCombination R (fun p : α × Q => c (b p.2) * m p.1)
        (x.mapRange b.repr (map_zero _)).uncurry := by
    intro x
    rw [Finsupp.linearCombination_apply, Finsupp.sum_uncurry_index,
      Finsupp.sum_mapRange_index
        (h := fun a (f : Q →₀ R) => f.sum fun q r => r • (c (b q) * m a))
        fun a => Finsupp.sum_zero_index]
    refine Finsupp.sum_congr fun a _ => ?_
    conv_lhs => rw [← b.linearCombination_repr (x a), Finsupp.linearCombination_apply]
    rw [map_finsuppSum, Finsupp.sum_mul]
    refine Finsupp.sum_congr fun q _ => ?_
    rw [map_smul, smul_mul_assoc]
  intro x x' hxx'
  have h1 : (x.mapRange b.repr (map_zero _)).uncurry = (x'.mapRange b.repr (map_zero _)).uncurry :=
    (linearIndependent_iff_injective_finsuppLinearCombination.1 hv) (by
      rw [← key, ← key]
      exact hxx')
  refine Finsupp.mapRange_injective b.repr (map_zero _) b.repr.injective ?_
  ext a q
  have h2 := DFunLike.congr_fun h1 (a, q)
  rwa [Finsupp.uncurry_apply_pair, Finsupp.uncurry_apply_pair] at h2

end Module.Basis
