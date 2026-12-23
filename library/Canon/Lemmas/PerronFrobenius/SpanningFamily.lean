import Canon.Lemmas.PerronFrobenius.Basic
import Canon.RingTheory.FrobeniusPerronDim
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The largest eigenvalue of left multiplication, from a positive character on a spanning family

Let `A` be a ring, `s` a finite family that spans `A` as an abelian group, and `x : A` such
that each `x * s j` is a combination of the `s i` with coefficients in `ℕ`. If `χ : A →+* ℝ` is
a ring homomorphism with `χ (s i) > 0` for all `i`, then the largest non-negative real
eigenvalue of left multiplication by `x` on `ℝ ⊗ A` is `χ x`.

The family `s` is not assumed to be linearly independent. This is what is needed to compute
Frobenius–Perron dimensions in a Grothendieck ring from a dimension function, knowing only that
the classes of the simple objects span.

* `ZPlusRingB.spanMap s`: the map from coefficient vectors to `ℝ ⊗ A`.
* `ZPlusRingB.perronEigenvalue_eq_of_ringHom_pos_of_span`: the theorem.
-/

open scoped TensorProduct Matrix

namespace ZPlusRingB

variable {A : Type*} [Ring A] {ι : Type*} [Fintype ι]

section Span

variable (s : ι → A)

/-- The real-linear map from coefficient vectors to `ℝ ⊗ A` sending the `i`-th basis vector
to `1 ⊗ s i`. -/
noncomputable def spanMap : (ι → ℝ) →ₗ[ℝ] ℝ ⊗[ℤ] A :=
  Fintype.linearCombination ℝ fun i => (1 : ℝ) ⊗ₜ[ℤ] s i

/-- The value of `spanMap s` on a coefficient vector. -/
theorem spanMap_apply (c : ι → ℝ) : spanMap s c = ∑ i, c i • ((1 : ℝ) ⊗ₜ[ℤ] s i) :=
  Fintype.linearCombination_apply ℝ _ c

/-- If `s` spans `A` as an abelian group then the elements `1 ⊗ s i` span `ℝ ⊗ A` over `ℝ`. -/
theorem spanMap_surjective (hs : Submodule.span ℤ (Set.range s) = ⊤) :
    Function.Surjective (spanMap s) := by
  rw [← LinearMap.range_eq_top]
  have hrange : LinearMap.range (spanMap s) =
      Submodule.span ℝ (Set.range fun i => (1 : ℝ) ⊗ₜ[ℤ] s i) :=
    Fintype.range_linearCombination ℝ _
  rw [hrange, eq_top_iff]
  have key : ∀ a : A, ∀ r : ℝ,
      r ⊗ₜ[ℤ] a ∈ Submodule.span ℝ (Set.range fun i => (1 : ℝ) ⊗ₜ[ℤ] s i) := by
    intro a
    have ha : a ∈ Submodule.span ℤ (Set.range s) := hs ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      intro r
      have h1 : r ⊗ₜ[ℤ] s i = r • ((1 : ℝ) ⊗ₜ[ℤ] s i) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    | zero => intro r; simp
    | add y z _ _ hy hz =>
      intro r
      rw [TensorProduct.tmul_add]
      exact add_mem (hy r) (hz r)
    | smul n y _ hy =>
      intro r
      rw [TensorProduct.tmul_smul]
      exact zsmul_mem (hy r) n
  rintro v -
  induction v using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul r a => exact key a r
  | add v w hv hw => exact add_mem hv hw

end Span

/-- On a finite-dimensional real vector space, `r` is an eigenvalue of `T` exactly when
`T - r • id` is not surjective. -/
theorem hasEigenvalue_iff_not_surjective {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V) (r : ℝ) :
    Module.End.HasEigenvalue T r ↔ ¬ Function.Surjective (T - r • (LinearMap.id : V →ₗ[ℝ] V)) := by
  rw [← LinearMap.injective_iff_surjective, injective_iff_map_eq_zero]
  constructor
  · intro h hinj
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    refine hv.2 (hinj v ?_)
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Module.End.mem_eigenspace_iff.mp hv.1, sub_self]
  · intro h
    by_contra hcon
    refine h fun v hv => ?_
    by_contra hv0
    refine hcon (Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv0⟩)
    rw [Module.End.mem_eigenspace_iff]
    rwa [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv

/-- **Largest eigenvalue from a positive character.** Let `s` be a finite family spanning the
ring `A` as an abelian group, and `x : A` with `x * s j = ∑ i, N i j • s i` for a matrix `N` of
natural numbers. If `χ : A →+* ℝ` is positive on every `s i`, then the largest non-negative
real eigenvalue of left multiplication by `x` on `ℝ ⊗ A` is `χ x`. -/
theorem perronEigenvalue_eq_of_ringHom_pos_of_span [DecidableEq ι] (s : ι → A)
    (hs : Submodule.span ℤ (Set.range s) = ⊤) (x : A) (N : Matrix ι ι ℕ)
    (hx : ∀ j, x * s j = ∑ i, N i j • s i) (χ : A →+* ℝ) (hχ : ∀ i, 0 < χ (s i)) :
    perronEigenvalue x = χ x := by
  set T : ℝ ⊗[ℤ] A →ₗ[ℝ] ℝ ⊗[ℤ] A := (LinearMap.mulLeft ℤ x).baseChange ℝ with hT
  set N' : Matrix ι ι ℝ := N.map (fun n : ℕ => (n : ℝ)) with hN'
  set μ : ℝ := χ x with hμ
  have hq := spanMap_surjective s hs
  -- the index type is not empty
  have hne : Nonempty ι := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h1 : (1 : A) ∈ Submodule.span ℤ (Set.range s) := hs ▸ Submodule.mem_top
    rw [Set.range_eq_empty s, Submodule.span_empty, Submodule.mem_bot] at h1
    have := map_one χ
    rw [h1, map_zero] at this
    exact zero_ne_one this
  -- the matrix `N'` intertwines `T` with the spanning map
  have hTs : ∀ j, T ((1 : ℝ) ⊗ₜ[ℤ] s j) = ∑ i, N' i j • ((1 : ℝ) ⊗ₜ[ℤ] s i) := by
    intro j
    rw [hT, LinearMap.baseChange_tmul, LinearMap.mulLeft_apply, hx j, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hN', Matrix.map_apply, TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul ℝ]
  have hinter : ∀ c : ι → ℝ, T (spanMap s c) = spanMap s (N' *ᵥ c) := by
    intro c
    rw [spanMap_apply, spanMap_apply, map_sum]
    simp_rw [map_smul, hTs, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hfin : FiniteDimensional ℝ (ℝ ⊗[ℤ] A) := Module.Finite.of_surjective (spanMap s) hq
  -- the character, extended to `ℝ ⊗ A`
  set χR : ℝ ⊗[ℤ] A →ₗ[ℝ] ℝ := χ.toAddMonoidHom.toIntLinearMap.liftBaseChange ℝ with hχR
  have hχT : ∀ v, χR (T v) = μ * χR v := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul r a =>
      rw [hT, LinearMap.baseChange_tmul, hχR, LinearMap.liftBaseChange_tmul,
        LinearMap.liftBaseChange_tmul]
      simp only [LinearMap.mulLeft_apply, AddMonoidHom.coe_toIntLinearMap,
        RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_mul, smul_eq_mul]
      exact mul_left_comm _ _ _
    | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, mul_add]
  -- the row vector of the values of `χ` is a left eigenvector of `N'`
  have hleft : (fun i => χ (s i)) ᵥ* N' = μ • fun i => χ (s i) := by
    funext j
    have h1 : χ (x * s j) = ∑ i, (N i j : ℝ) * χ (s i) := by
      rw [hx j, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_nsmul, nsmul_eq_mul]
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, hN', Matrix.map_apply]
    rw [hμ, ← map_mul, h1]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hNnn : ∀ i j, 0 ≤ N' i j := fun i j => by
    rw [hN', Matrix.map_apply]; exact Nat.cast_nonneg _
  have hNTnn : ∀ i j, 0 ≤ N'ᵀ i j := fun i j => hNnn j i
  have hright : N'ᵀ *ᵥ (fun i => χ (s i)) = μ • fun i => χ (s i) := by
    rw [Matrix.mulVec_transpose]; exact hleft
  have hμroot : μ = PerronFrobenius.perronRoot N' := by
    rw [← PerronFrobenius.perronRoot_transpose hNnn]
    exact PerronFrobenius.eq_perronRoot_of_pos_eigenvector hNTnn hχ hright
  have hμnn : 0 ≤ μ := hμroot ▸ PerronFrobenius.perronRoot_nonneg hNnn
  -- `μ` is an eigenvalue of `T`: the character kills the image of `T - μ`
  have hμeig : Module.End.HasEigenvalue T μ := by
    rw [hasEigenvalue_iff_not_surjective]
    intro hsurj
    obtain ⟨v, hv⟩ := hsurj ((1 : ℝ) ⊗ₜ[ℤ] (1 : A))
    have h1 : χR ((T - μ • (LinearMap.id : ℝ ⊗[ℤ] A →ₗ[ℝ] ℝ ⊗[ℤ] A)) v) = 0 := by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, hχT,
        smul_eq_mul, sub_self]
    rw [hv, hχR, LinearMap.liftBaseChange_tmul] at h1
    simp at h1
  -- every eigenvalue of `T` is an eigenvalue of `N'`
  have hbound : ∀ r : ℝ, Module.End.HasEigenvalue T r → r ≤ μ := by
    intro r hr
    rw [hasEigenvalue_iff_not_surjective] at hr
    have hNnotsurj : ¬ Function.Surjective
        (Matrix.toLin' N' - r • (LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))) := by
      intro hsurj
      apply hr
      intro w
      obtain ⟨c, rfl⟩ := hq w
      obtain ⟨c', rfl⟩ := hsurj c
      refine ⟨spanMap s c', ?_⟩
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hinter, ← map_smul,
        ← map_sub, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        Matrix.toLin'_apply]
    rw [← hasEigenvalue_iff_not_surjective] at hNnotsurj
    obtain ⟨z, hz⟩ := hNnotsurj.exists_hasEigenvector
    have hz1 : N' *ᵥ z = r • z := by
      rw [← Matrix.toLin'_apply]
      exact Module.End.mem_eigenspace_iff.mp hz.1
    calc r ≤ |r| := le_abs_self r
      _ ≤ PerronFrobenius.perronRoot N' := PerronFrobenius.abs_le_perronRoot hNnn hz.2 hz1
      _ = μ := hμroot.symm
  have hgreatest : IsGreatest {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue T r} μ :=
    ⟨⟨hμnn, hμeig⟩, fun r hr => hbound r hr.2⟩
  exact hgreatest.csSup_eq

end ZPlusRingB
