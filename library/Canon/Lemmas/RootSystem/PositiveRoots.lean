/-
The positive roots of a Cartan datum of finite type.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.WeylFiniteType
import Canon.Lemmas.RootSystem.SmallRank
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Positive roots in finite type

For a Cartan datum of finite type every root is a combination of the simple roots with
coefficients that are all nonnegative or all nonpositive, there are finitely many roots, a simple
reflection permutes the positive roots other than its simple root, and the sum of the positive
roots is twice the Weyl vector.

The first statement is deduced from the lowering property of the Weyl group on dominant weights
(`CartanDatum.IsFiniteType.weylLowers`), applied to the reflection in the root and to the Weyl
vector.

## Main results

* `CartanDatum.IsFiniteType.nonneg_or_nonpos_of_mem_roots`: a root is positive or negative.
* `CartanDatum.IsFiniteType.finite_roots`: there are finitely many roots.
* `CartanDatum.IsFiniteType.rootReflection_mem_positiveRoots`: the reflection `s_i` maps a
  positive root other than `α_i` to a positive root.
* `CartanDatum.IsFiniteType.toWeight_finsum_positiveRoots`,
  `CartanDatum.IsFiniteType.finsum_toWeight_positiveRoots`: the sum of the positive roots has
  all its coordinates in the fundamental weights equal to `2`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

omit [Fintype I] in
/-- The conjugate `w s_i w⁻¹` of a simple reflection is the reflection in the weight
`w α_i`: it sends `x` to `x - ⟨w⁻¹ x, α_i^∨⟩ w α_i`. -/
theorem conj_weightReflection_apply (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (i : I) (x : I → ℤ) :
    (w * C.weightReflection i * w⁻¹) x = x - (w⁻¹ x) i • w (C.simpleRoot i) := by
  rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, weightReflection_apply, simpleReflection,
    map_sub, map_smul]
  congr 1
  exact w.apply_symm_apply x

omit [Fintype I] in
/-- A simple reflection is not the identity. -/
theorem weightReflection_ne_one (i : I) : C.weightReflection i ≠ 1 := by
  intro h
  have h1 := congrFun (congrArg (fun f : (I → ℤ) ≃ₗ[ℤ] (I → ℤ) => f (C.simpleRoot i)) h) i
  simp only [weightReflection_apply, simpleReflection, simpleRoot, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, C.cartan_diag, LinearEquiv.coe_one, id] at h1
  omega

/-- The image of the root lattice in the weight lattice is stable under the Weyl group. -/
theorem exists_toWeight_eq_apply [DecidableEq I] {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ C.weylGroup) (β : I → ℤ) : ∃ γ : I → ℤ, C.toWeight γ = w (C.toWeight β) := by
  have hS : ∀ j, ∀ x ∈ Set.range C.toWeight, C.simpleReflection j x ∈ Set.range C.toWeight := by
    rintro j x ⟨γ, rfl⟩
    exact ⟨C.rootReflection j γ, C.toWeight_rootReflection j γ⟩
  exact C.weylGroup_apply_mem hS hw ⟨β, rfl⟩

/-- Every root of a Cartan datum of finite type is a combination of the simple roots with
coefficients that are all nonnegative or all nonpositive. -/
theorem IsFiniteType.nonneg_or_nonpos_of_mem_roots (hC : C.IsFiniteType) {β : I → ℤ}
    (hβ : β ∈ C.roots) : 0 ≤ β ∨ β ≤ 0 := by
  obtain ⟨w, hw, i, hi⟩ := C.exists_weylGroup_of_mem_roots hβ
  have hsW : w * C.weightReflection i * w⁻¹ ∈ C.weylGroup :=
    mul_mem (mul_mem hw (C.weightReflection_mem_weylGroup i)) (inv_mem hw)
  obtain ⟨ν, hν, hsρ⟩ := hC.weylLowers C.rho (fun _ => zero_le_one) _ hsW
  rw [conj_weightReflection_apply, ← hi, ← toWeight_smul] at hsρ
  have h3 : (w⁻¹ C.rho) i • β = ν := hC.toWeight_injective (sub_right_injective hsρ)
  rcases lt_trichotomy ((w⁻¹ C.rho) i) 0 with hk | hk | hk
  · refine Or.inr fun j => ?_
    have h4 := congrFun h3 j
    have h5 := hν j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h4 h5 ⊢
    nlinarith
  · exfalso
    have hfix : (w * C.weightReflection i * w⁻¹) C.rho = C.rho := by
      rw [conj_weightReflection_apply, hk, zero_smul, sub_zero]
    have hs1 := eq_one_of_apply_eq hC hC.weylLowers hsW (fun _ => one_pos) hfix
    refine C.weightReflection_ne_one i ?_
    have h6 : C.weightReflection i = w⁻¹ * (w * C.weightReflection i * w⁻¹) * w := by group
    rw [h6, hs1]
    group
  · refine Or.inl fun j => ?_
    have h4 := congrFun h3 j
    have h5 := hν j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h4 h5 ⊢
    nlinarith

/-- A root is not zero. -/
theorem ne_zero_of_mem_roots {β : I → ℤ} (hβ : β ∈ C.roots) : β ≠ 0 := by
  rintro rfl
  obtain ⟨w, -, i, hi⟩ := C.exists_weylGroup_of_mem_roots hβ
  rw [toWeight_zero] at hi
  have h1 : C.simpleRoot i = 0 := w.injective (by rw [← hi, map_zero])
  have h2 := congrFun h1 i
  simp only [simpleRoot, C.cartan_diag, Pi.zero_apply] at h2
  omega

/-- There are finitely many roots in finite type. -/
theorem IsFiniteType.finite_roots (hC : C.IsFiniteType) : C.roots.Finite := by
  have := hC.finite_weylGroup
  have hfin : (Set.range fun p : C.weylGroup × I =>
      (p.1 : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (C.simpleRoot p.2)).Finite := Set.finite_range _
  refine (hfin.preimage hC.toWeight_injective.injOn).subset ?_
  intro β hβ
  obtain ⟨w, hw, i, hi⟩ := C.exists_weylGroup_of_mem_roots hβ
  exact ⟨(⟨w, hw⟩, i), hi.symm⟩

/-- There are finitely many positive roots in finite type. -/
theorem IsFiniteType.finite_positiveRoots (hC : C.IsFiniteType) : C.positiveRoots.Finite :=
  hC.finite_roots.subset fun _ h => h.1

section Reflection

variable [DecidableEq I]

/-- If a multiple `c α_i` of a simple root is a root of a datum of finite type, then `c` is `1`
or `-1`. -/
theorem IsFiniteType.eq_one_or_neg_one_of_smul_single_mem_roots (hC : C.IsFiniteType) {c : ℤ}
    {i : I} (h : c • (Pi.single i 1 : I → ℤ) ∈ C.roots) : c = 1 ∨ c = -1 := by
  obtain ⟨w, hw, k, hk⟩ := C.exists_weylGroup_of_mem_roots h
  obtain ⟨γ, hγ⟩ := exists_toWeight_eq_apply (inv_mem hw) (Pi.single i (1 : ℤ))
  have h1 : C.toWeight (c • γ) = C.toWeight (Pi.single k 1) := by
    rw [toWeight_smul, hγ, ← map_smul, ← toWeight_smul, hk, toWeight_single]
    exact w.symm_apply_apply _
  have h2 := congrFun (hC.toWeight_injective h1) k
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at h2
  exact Int.eq_one_or_neg_one_of_mul_eq_one h2

variable (C) in
/-- The reflections of the root lattice are additive. -/
theorem rootReflection_add (i : I) (β γ : I → ℤ) :
    C.rootReflection i (β + γ) = C.rootReflection i β + C.rootReflection i γ := by
  simp only [rootReflection, toWeight_add, Pi.add_apply, add_smul]
  abel

variable (C) in
/-- The reflections of the root lattice commute with finite sums. -/
theorem rootReflection_sum (i : I) {ι : Type*} (s : Finset ι) (f : ι → I → ℤ) :
    C.rootReflection i (∑ a ∈ s, f a) = ∑ a ∈ s, C.rootReflection i (f a) :=
  map_sum (AddMonoidHom.mk' (C.rootReflection i) (C.rootReflection_add i)) f s

variable (C) in
/-- The reflections of the root lattice are involutions. -/
theorem rootReflection_rootReflection (i : I) (β : I → ℤ) :
    C.rootReflection i (C.rootReflection i β) = β := by
  have h : C.toWeight (C.rootReflection i β) i = -C.toWeight β i := by
    rw [toWeight_rootReflection]
    simp only [simpleReflection, simpleRoot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      C.cartan_diag]
    ring
  conv_lhs => rw [rootReflection, h]
  rw [rootReflection, neg_smul]
  abel

variable (C) in
/-- The reflection `s_i` sends the simple root `α_i` to its opposite. -/
theorem rootReflection_single (i : I) :
    C.rootReflection i (Pi.single i 1) = -Pi.single i 1 := by
  have h : C.toWeight (Pi.single i 1) i = 2 := by
    rw [toWeight_single]
    exact C.cartan_diag i
  rw [rootReflection, h, two_smul]
  abel

/-- In finite type the reflection `s_i` maps a positive root other than `α_i` to a positive
root. -/
theorem IsFiniteType.rootReflection_mem_positiveRoots (hC : C.IsFiniteType) {i : I}
    {β : I → ℤ} (hβ : β ∈ C.positiveRoots) (hne : β ≠ Pi.single i 1) :
    C.rootReflection i β ∈ C.positiveRoots := by
  have hr := C.rootReflection_mem_roots i hβ.1
  rcases hC.nonneg_or_nonpos_of_mem_roots hr with h | h
  · exact ⟨hr, h⟩
  · exfalso
    have h0 : ∀ j, j ≠ i → β j = 0 := fun j hj => by
      have h1 := h j
      have h2 := hβ.2 j
      simp only [rootReflection, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne hj, mul_zero, sub_zero, Pi.zero_apply] at h1 h2
      omega
    have hβi : β = β i • (Pi.single i 1 : I → ℤ) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [h0 j hj, Pi.single_eq_of_ne hj]
    have h3 : β i • (Pi.single i 1 : I → ℤ) ∈ C.roots := hβi ▸ hβ.1
    rcases hC.eq_one_or_neg_one_of_smul_single_mem_roots h3 with h4 | h4
    · exact hne (by rw [hβi, h4, one_smul])
    · have h5 := hβ.2 i
      simp only [Pi.zero_apply] at h5
      omega

/-- The sum of the positive roots of a Cartan datum of finite type has all its coordinates in
the fundamental weights equal to `2`: it is twice the Weyl vector. -/
theorem IsFiniteType.toWeight_finsum_positiveRoots (hC : C.IsFiniteType) :
    C.toWeight (∑ᶠ β ∈ C.positiveRoots, β) = 2 • C.rho := by
  funext i
  have hfin := hC.finite_positiveRoots
  have hi : Pi.single i 1 ∈ hfin.toFinset :=
    hfin.mem_toFinset.2 ⟨C.single_mem_roots i, fun j => by
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Pi.single_eq_of_ne hj]⟩
  have hmem : ∀ β ∈ hfin.toFinset.erase (Pi.single i 1),
      C.rootReflection i β ∈ hfin.toFinset.erase (Pi.single i 1) := by
    intro β hβ
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hβ ⊢
    refine ⟨fun h => ?_, hC.rootReflection_mem_positiveRoots hβ.2 hβ.1⟩
    have h1 : β = -Pi.single i 1 := by
      rw [← C.rootReflection_rootReflection i β, h, rootReflection_single]
    have h2 := hβ.2.2 i
    rw [h1] at h2
    simp at h2
  have hT : C.rootReflection i (∑ β ∈ hfin.toFinset.erase (Pi.single i 1), β) =
      ∑ β ∈ hfin.toFinset.erase (Pi.single i 1), β := by
    rw [rootReflection_sum]
    exact Finset.sum_nbij' (C.rootReflection i) (C.rootReflection i) hmem hmem
      (fun β _ => C.rootReflection_rootReflection i β)
      (fun β _ => C.rootReflection_rootReflection i β) fun _ _ => rfl
  have h0 : C.toWeight (∑ β ∈ hfin.toFinset.erase (Pi.single i 1), β) i = 0 := by
    have h1 := congrFun hT i
    simp only [rootReflection, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      mul_one] at h1
    omega
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.add_sum_erase _ _ hi, toWeight_add,
    Pi.add_apply, toWeight_single, h0]
  simp [simpleRoot, C.cartan_diag, rho]

/-- In finite type the sum of the weights of the positive roots is twice the Weyl vector. -/
theorem IsFiniteType.finsum_toWeight_positiveRoots (hC : C.IsFiniteType) :
    ∑ᶠ β ∈ C.positiveRoots, C.toWeight β = 2 • C.rho := by
  rw [← hC.toWeight_finsum_positiveRoots,
    finsum_mem_eq_finite_toFinset_sum _ hC.finite_positiveRoots,
    finsum_mem_eq_finite_toFinset_sum _ hC.finite_positiveRoots]
  exact (map_sum (AddMonoidHom.mk' C.toWeight C.toWeight_add) _ _).symm

end Reflection

end CartanDatum

end QuantumGroup
