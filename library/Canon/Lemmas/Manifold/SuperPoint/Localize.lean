import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Algebra.Algebra.Operations

/-!
# Homomorphisms of smooth functions into algebras with nilpotent augmentation ideal

A point of a supermanifold with odd parameters is a homomorphism `φ` from the smooth functions on
a manifold to an algebra `A` with an augmentation `ε : A → ℝ` whose kernel is nilpotent, lying
over a point `x₀`: `ε (φ f) = f x₀`.  Such a homomorphism, and any derivation along it, only
depends on germs at `x₀`, and both are determined by their values on a system of functions in
which Hadamard's lemma holds at `x₀`.

## Main results

* `Manifold.SuperPoint.map_eq_zero_of_eventuallyEq_zero`: `φ` kills functions vanishing near `x₀`.
* `Manifold.SuperPoint.derivation_eq_zero_of_eventuallyEq_zero`: so does a derivation along `φ`.
* `Manifold.SuperPoint.algHom_ext_coords`: two such homomorphisms equal on coordinates are equal.
* `Manifold.SuperPoint.derivation_ext_coords`: the same for derivations along `φ`.
* `Manifold.SuperPoint.derivation_chain_rule`: a derivation along `φ` is the sum of its values on
  the coordinates times the partial derivatives.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace Manifold.SuperPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {A : Type*} [Ring A] [Algebra ℝ A] {ε : A →ₐ[ℝ] ℝ} {N : ℕ} {x₀ : M}

/-- A function vanishing near `x₀` is a product of itself with any power of a function vanishing
at `x₀`. -/
theorem exists_eq_mul_pow_of_eventuallyEq_zero {f : C^∞⟮I, M; ℝ⟯}
    (hf : ⇑f =ᶠ[𝓝 x₀] 0) :
    ∃ χ : C^∞⟮I, M; ℝ⟯, χ x₀ = 0 ∧ ∀ n : ℕ, f = f * χ ^ n := by
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1 hf
  refine ⟨1 - ⟨⇑b, b.contMDiff⟩, ?_, ?_⟩
  · show (1 : ℝ) - b x₀ = 0
    rw [b.eq_one, sub_self]
  · have h1 : f * (1 - ⟨⇑b, b.contMDiff⟩) = f := by
      ext x
      show f x * (1 - b x) = f x
      by_cases hx : x ∈ tsupport b
      · have h0 : f x = 0 := hb hx
        rw [h0, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx, sub_zero, mul_one]
    intro n
    induction n with
    | zero => rw [pow_zero, mul_one]
    | succ n ih => rw [pow_succ, ← mul_assoc, ← ih, h1]

variable {φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] A} (hN : LinearMap.ker ε.toLinearMap ^ N = ⊥)
  (hx : ∀ f, ε (φ f) = f x₀)

include hN hx

/-- A homomorphism over `x₀` kills the functions vanishing near `x₀`. -/
theorem map_eq_zero_of_eventuallyEq_zero {f : C^∞⟮I, M; ℝ⟯} (hf : ⇑f =ᶠ[𝓝 x₀] 0) :
    φ f = 0 := by
  obtain ⟨χ, hχ, h⟩ := exists_eq_mul_pow_of_eventuallyEq_zero hf
  have hk : φ χ ^ N ∈ LinearMap.ker ε.toLinearMap ^ N := by
    refine Submodule.pow_mem_pow _ ?_ N
    rw [LinearMap.mem_ker]
    exact (hx χ).trans hχ
  rw [hN, Submodule.mem_bot] at hk
  rw [h N, map_mul, map_pow, hk, mul_zero]

/-- A homomorphism over `x₀` only depends on germs at `x₀`. -/
theorem map_eq_of_eventuallyEq {f g : C^∞⟮I, M; ℝ⟯} (h : ⇑f =ᶠ[𝓝 x₀] ⇑g) : φ f = φ g := by
  refine sub_eq_zero.1 ?_
  rw [← map_sub]
  refine map_eq_zero_of_eventuallyEq_zero hN hx ?_
  filter_upwards [h] with y hy
  show f y - g y = 0
  rw [hy, sub_self]

/-- A derivation along a homomorphism over `x₀` kills the functions vanishing near `x₀`. -/
theorem derivation_eq_zero_of_eventuallyEq_zero {D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] A}
    (hD : ∀ f g, D (f * g) = D f * φ g + φ f * D g) {f : C^∞⟮I, M; ℝ⟯}
    (hf : ⇑f =ᶠ[𝓝 x₀] 0) : D f = 0 := by
  obtain ⟨χ, hχ, h⟩ := exists_eq_mul_pow_of_eventuallyEq_zero hf
  have hk : φ χ ^ N ∈ LinearMap.ker ε.toLinearMap ^ N := by
    refine Submodule.pow_mem_pow _ ?_ N
    rw [LinearMap.mem_ker]
    exact (hx χ).trans hχ
  rw [hN, Submodule.mem_bot] at hk
  rw [h N, hD, map_pow, hk, mul_zero, map_eq_zero_of_eventuallyEq_zero hN hx hf, zero_mul,
    add_zero]

/-- A derivation along a homomorphism over `x₀` only depends on germs at `x₀`. -/
theorem derivation_eq_of_eventuallyEq {D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] A}
    (hD : ∀ f g, D (f * g) = D f * φ g + φ f * D g) {f g : C^∞⟮I, M; ℝ⟯}
    (h : ⇑f =ᶠ[𝓝 x₀] ⇑g) : D f = D g := by
  refine sub_eq_zero.1 ?_
  rw [← map_sub]
  refine derivation_eq_zero_of_eventuallyEq_zero hN hx hD ?_
  filter_upwards [h] with y hy
  show f y - g y = 0
  rw [hy, sub_self]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] hN hx in
/-- A derivation along a homomorphism kills the constants. -/
theorem derivation_algebraMap {D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] A}
    (hD : ∀ f g, D (f * g) = D f * φ g + φ f * D g) (c : ℝ) : D (algebraMap ℝ _ c) = 0 := by
  have h := hD 1 1
  rw [mul_one, map_one φ, mul_one, one_mul] at h
  have h1 : D 1 = 0 := left_eq_add.1 h
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] hx in
/-- A map which at every `f` is a combination of its values with coefficients in the augmentation
ideal vanishes. -/
theorem eq_zero_of_forall_eq_sum_mul {ι : Type*} [Fintype ι] (Δ : C^∞⟮I, M; ℝ⟯ → A) (ν : ι → A)
    (hν : ∀ i, ε (ν i) = 0)
    (h : ∀ f, ∃ g : ι → C^∞⟮I, M; ℝ⟯, Δ f = ∑ i, ν i * Δ (g i)) (f : C^∞⟮I, M; ℝ⟯) :
    Δ f = 0 := by
  suffices key : ∀ n ≤ N, ∀ f, ∀ k ∈ LinearMap.ker ε.toLinearMap ^ (N - n), k * Δ f = 0 by
    have := key N le_rfl f 1 (by rw [Nat.sub_self, pow_zero]; exact Submodule.one_le.1 le_rfl)
    rwa [one_mul] at this
  intro n
  induction n with
  | zero =>
    intro _ f k hk
    rw [Nat.sub_zero, hN, Submodule.mem_bot] at hk
    rw [hk, zero_mul]
  | succ n ih =>
    intro hn f k hk
    obtain ⟨g, hg⟩ := h f
    rw [hg, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← mul_assoc]
    refine ih (Nat.le_of_succ_le hn) (g i) _ ?_
    have e : N - n = (N - (n + 1)) + 1 := by omega
    rw [e, pow_succ]
    exact Submodule.mul_mem_mul hk (LinearMap.mem_ker.2 (hν i))

variable {ι : Type*} [Fintype ι] {Y : ι → C^∞⟮I, M; ℝ⟯}
  (hY : ∀ f : C^∞⟮I, M; ℝ⟯, ∃ g : ι → C^∞⟮I, M; ℝ⟯, ⇑f =ᶠ[𝓝 x₀]
    ⇑(algebraMap ℝ C^∞⟮I, M; ℝ⟯ (f x₀) + ∑ i, (Y i - algebraMap ℝ _ (Y i x₀)) * g i))

include hY

/-- Two homomorphisms over `x₀` which agree on coordinates at `x₀` are equal. -/
theorem algHom_ext_coords {ψ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] A} (hx' : ∀ f, ε (ψ f) = f x₀)
    (h : ∀ i, φ (Y i) = ψ (Y i)) : φ = ψ := by
  refine AlgHom.ext fun f => sub_eq_zero.1 ?_
  refine eq_zero_of_forall_eq_sum_mul hN (fun f => φ f - ψ f)
    (fun i => φ (Y i - algebraMap ℝ _ (Y i x₀))) (fun i => ?_) (fun f => ?_) f
  · rw [map_sub, map_sub, AlgHom.commutes, hx, AlgHom.commutes]
    exact sub_self _
  · obtain ⟨g, hg⟩ := hY f
    refine ⟨g, ?_⟩
    rw [map_eq_of_eventuallyEq hN hx hg, map_eq_of_eventuallyEq hN hx' hg, map_add, map_add,
      AlgHom.commutes, AlgHom.commutes, add_sub_add_left_eq_sub, map_sum, map_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul, map_sub, AlgHom.commutes, h i, mul_sub]

/-- Two derivations along a homomorphism over `x₀` which agree on coordinates at `x₀` are
equal. -/
theorem derivation_ext_coords {D D' : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] A}
    (hD : ∀ f g, D (f * g) = D f * φ g + φ f * D g)
    (hD' : ∀ f g, D' (f * g) = D' f * φ g + φ f * D' g)
    (h : ∀ i, D (Y i) = D' (Y i)) : D = D' := by
  refine LinearMap.ext fun f => sub_eq_zero.1 ?_
  refine eq_zero_of_forall_eq_sum_mul hN (fun f => D f - D' f)
    (fun i => φ (Y i - algebraMap ℝ _ (Y i x₀))) (fun i => ?_) (fun f => ?_) f
  · rw [map_sub, map_sub, AlgHom.commutes, hx, AlgHom.commutes]
    exact sub_self _
  · obtain ⟨g, hg⟩ := hY f
    refine ⟨g, ?_⟩
    rw [derivation_eq_of_eventuallyEq hN hx hD hg, derivation_eq_of_eventuallyEq hN hx hD' hg,
      map_add, map_add, derivation_algebraMap hD, derivation_algebraMap hD', zero_add, zero_add,
      map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hD, hD', map_sub, derivation_algebraMap hD, derivation_algebraMap hD', sub_zero,
      h i, add_sub_add_left_eq_sub, mul_sub]

/-- **Chain rule**: a derivation along a homomorphism over `x₀` is the sum of its values on the
coordinates times the homomorphism applied to the partial derivatives. -/
theorem derivation_chain_rule {D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] A}
    (hD : ∀ f g, D (f * g) = D f * φ g + φ f * D g) (hc : ∀ f g, Commute (φ f) (D g))
    [DecidableEq ι] (P : ι → C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (hP : ∀ i f g, ⇑(P i (f * g)) =ᶠ[𝓝 x₀] ⇑(P i f * g + f * P i g))
    (hPY : ∀ i j, ⇑(P i (Y j)) =ᶠ[𝓝 x₀] fun _ => if i = j then 1 else 0)
    (f : C^∞⟮I, M; ℝ⟯) : D f = ∑ i, D (Y i) * φ (P i f) := by
  let D' : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] A :=
    ∑ i, (LinearMap.mulLeft ℝ (D (Y i))).comp (φ.toLinearMap.comp (P i))
  have hD'app : ∀ f, D' f = ∑ i, D (Y i) * φ (P i f) := fun f => by
    simp [D']
  rw [← hD'app]
  refine LinearMap.congr_fun (derivation_ext_coords hN hx hY hD (fun f g => ?_) fun j => ?_) f
  · simp only [hD'app, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_eq_of_eventuallyEq hN hx (hP i f g), map_add, map_mul, map_mul, mul_add, mul_assoc,
      ← mul_assoc (φ f), (hc f (Y i)).eq, mul_assoc]
  · rw [hD'app, Finset.sum_eq_single j]
    · have h1 : φ (P j (Y j)) = 1 := by
        rw [map_eq_of_eventuallyEq hN hx (g := 1), map_one]
        filter_upwards [hPY j j] with y hy
        rw [hy, if_pos rfl]
        rfl
      rw [h1, mul_one]
    · intro i _ hij
      have h0 : φ (P i (Y j)) = 0 := by
        refine map_eq_zero_of_eventuallyEq_zero hN hx ?_
        filter_upwards [hPY i j] with y hy
        rw [hy, if_neg hij]
        rfl
      rw [h0, mul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h

end Manifold.SuperPoint
