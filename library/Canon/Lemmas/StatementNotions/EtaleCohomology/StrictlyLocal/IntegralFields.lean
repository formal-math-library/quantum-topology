import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Integral

/-!
# Fields which are integral over strictly local rings

Let `C` be a local ring with étale sections and `K` a field which is integral over `C`. For every
integral algebra `E` over `C`, the kernel of `E → E ⊗ K` lies in the Jacobson radical, and every
element of `E ⊗ K` has a power that comes from `E`.
-/

universe u v w

open IsLocalRing TensorProduct

namespace StatementNotions.HasEtaleSections

variable (C : Type u) [CommRing C] [IsLocalRing C] [HasEtaleSections C] (K : Type v) [Field K]
  [Algebra C K] [Algebra.IsIntegral C K]

/-- The kernel of a map from a local ring to a field which is integral over it is the maximal
ideal. -/
theorem ker_algebraMap_of_isIntegral (C : Type u) [CommRing C] [IsLocalRing C] (K : Type v)
    [Field K] [Algebra C K] [Algebra.IsIntegral C K] :
    RingHom.ker (algebraMap C K) = maximalIdeal C := by
  have : ((⊥ : Ideal K).under C).IsMaximal := inferInstance
  exact eq_maximalIdeal this

/-- A field which is integral over a local ring is an algebra over the residue field. -/
theorem exists_algebra_residueField (C : Type u) [CommRing C] [IsLocalRing C] (K : Type v)
    [Field K] [Algebra C K] [Algebra.IsIntegral C K] :
    ∃ _ : Algebra (ResidueField C) K, IsScalarTower C (ResidueField C) K := by
  have hloc : IsLocalHom (algebraMap C K) := ⟨fun a ha => by
    by_contra h
    have : a ∈ RingHom.ker (algebraMap C K) := ker_algebraMap_of_isIntegral C K ▸ h
    exact ha.ne_zero this⟩
  exact ⟨(ResidueField.lift (algebraMap C K)).toAlgebra, .of_algebraMap_eq fun _ => rfl⟩

/-- Every element of a field which is integral over a local ring with étale sections has a power,
with exponent a power of the exponential characteristic, in the image of the ring. -/
theorem exists_pow_expChar_pow_eq (q : ℕ) [ExpChar K q] (a : K) :
    ∃ (n : ℕ) (c : C), a ^ q ^ n = algebraMap C K c := by
  have := strictlyHenselianLocalRing C
  obtain ⟨_, _⟩ := exists_algebra_residueField C K
  have : Algebra.IsIntegral (ResidueField C) K := .tower_top C
  have : ExpChar (ResidueField C) q :=
    (algebraMap (ResidueField C) K).expChar (algebraMap (ResidueField C) K).injective q
  obtain ⟨n, b, hb⟩ := IsPurelyInseparable.pow_mem (ResidueField C) q a
  obtain ⟨c, rfl⟩ := residue_surjective b
  exact ⟨n, c, hb.symm.trans (IsScalarTower.algebraMap_apply C (ResidueField C) K c).symm⟩

variable (E : Type w) [CommRing E] [Algebra C E]

/-- Let `K` be a field which is integral over a local ring with étale sections. Every element of a
base change to `K` has a power, with exponent a power of the exponential characteristic of `K`,
which comes from the given algebra. -/
theorem exists_pow_expChar_pow_eq_tmul (q : ℕ) [ExpChar K q] (z : E ⊗[C] K) :
    ∃ (n : ℕ) (x : E), z ^ q ^ n = x ⊗ₜ 1 := by
  rcases subsingleton_or_nontrivial (E ⊗[C] K) with h | h
  · exact ⟨0, 0, Subsingleton.elim _ _⟩
  let j : K →+* E ⊗[C] K := (Algebra.TensorProduct.includeRight : K →ₐ[C] E ⊗[C] K)
  have : ExpChar (E ⊗[C] K) q := expChar_of_injective_ringHom j.injective q
  induction z with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul x a =>
    obtain ⟨n, c, hc⟩ := exists_pow_expChar_pow_eq C K q a
    refine ⟨n, c • x ^ q ^ n, ?_⟩
    rw [Algebra.TensorProduct.tmul_pow, hc, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  | add z w hz hw =>
    obtain ⟨m, x, hx⟩ := hz
    obtain ⟨n, y, hy⟩ := hw
    refine ⟨m + n, x ^ q ^ n + y ^ q ^ m, ?_⟩
    rw [add_pow_expChar_pow, pow_add, pow_mul, hx, mul_comm, pow_mul, hy]
    simp [TensorProduct.add_tmul, Algebra.TensorProduct.tmul_pow]

variable [Algebra.IsIntegral C E]

omit [HasEtaleSections C] in
/-- The kernel of the base change of an integral algebra to a field which is integral over the given
local ring lies in the Jacobson radical. -/
theorem ker_includeLeft_le_jacobson : RingHom.ker (Algebra.TensorProduct.includeLeft (R := C)
    (S := C) (A := E) (B := K)) ≤ Ideal.jacobson ⊥ := by
  refine le_sInf fun n hn x hx => ?_
  have hn' := hn.2
  let _ : Field (E ⧸ n) := Ideal.Quotient.field n
  obtain ⟨_, _⟩ := exists_algebra_residueField C (E ⧸ n)
  obtain ⟨_, _⟩ := exists_algebra_residueField C K
  have : Algebra.IsIntegral (ResidueField C) (E ⧸ n) := .tower_top C
  let g : E ⧸ n →ₐ[ResidueField C] AlgebraicClosure K := IsAlgClosed.lift
  let φ : E ⊗[C] K →ₐ[C] AlgebraicClosure K := Algebra.TensorProduct.lift
    ((g.restrictScalars C).comp (Ideal.Quotient.mkₐ C n)) (IsScalarTower.toAlgHom C K _)
    fun _ _ => .all _ _
  have h : φ (x ⊗ₜ 1) = 0 := by
    rw [RingHom.mem_ker] at hx
    exact (congrArg φ hx).trans (map_zero φ)
  simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using h

end StatementNotions.HasEtaleSections
