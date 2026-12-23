import Canon.Lemmas.Links3.Proofs.Subfactor.StandardForm

/-!
# The von Neumann algebras of left multiplications

Some proofs about subfactors use II₁ factors `M` without a Hilbert space, `Canon.IIOneFactor`, and
their subfactors `Canon.Subfactor M`. On `L²(M)` every subfactor `P` of `M` acts by left
multiplications. These operators form an official factor of type II₁ with the trace of `M`, for all
subfactors of `M` at once.

## Main definitions

* `Published3.Links.LeftMultiplications.onL2 P`: the von Neumann algebra on `L²(M)` of a
  subfactor `P`.
* `Published3.Links.LeftMultiplications.leftEquiv M`: `M` as a von Neumann algebra on `L²(M)`.

## Main results

* `Published3.Links.LeftMultiplications.isIIOneFactor_onL2`: it is a factor of type II₁.
* `Published3.Links.LeftMultiplications.isTrace_vectorTrace`: the vector of `1` gives the trace.
-/

open scoped InnerProductSpace

universe u

namespace Published3.Links.LeftMultiplications

open Canon Canon.FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

/-- The von Neumann algebra on `L²(M)` of the left multiplications by the elements of a
subfactor. -/
noncomputable def onL2 (P : Canon.Subfactor M) : VonNeumannAlgebra (L2 M) where
  toStarSubalgebra := P.toStarSubalgebra.map leftMul
  centralizer_centralizer' := by
    obtain ⟨N, hN⟩ := exists_vonNeumannAlgebra_leftMul P
    rw [show P.toStarSubalgebra.map leftMul = N.toStarSubalgebra from
      SetLike.ext fun T => StarSubalgebra.mem_map.trans (hN T).symm]
    exact N.centralizer_centralizer'

/-- An operator belongs to the von Neumann algebra of a subfactor `P` exactly when it is the left
multiplication by an element of `P`. -/
theorem mem_onL2_iff {P : Canon.Subfactor M} {T : L2 M →L[ℂ] L2 M} :
    T ∈ onL2 P ↔ ∃ x ∈ P, leftMul x = T :=
  Iff.rfl

/-- A left multiplication belongs to the von Neumann algebra of `P` exactly when it is the
multiplication by an element of `P`. -/
theorem leftMul_mem_onL2_iff {P : Canon.Subfactor M} {x : M} : leftMul x ∈ onL2 P ↔ x ∈ P := by
  refine ⟨fun ⟨y, hy, h⟩ => ?_, fun h => ⟨x, h, rfl⟩⟩
  rw [← leftMul_injective h]
  exact hy

/-- Subfactors contained in each other give von Neumann algebras contained in each other. -/
theorem onL2_le_onL2_iff {P Q : Canon.Subfactor M} : onL2 P ≤ onL2 Q ↔ ∀ x ∈ P, x ∈ Q := by
  refine ⟨fun h x hx => leftMul_mem_onL2_iff.1 (h (leftMul_mem_onL2_iff.2 hx)), fun h => ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, h x hx, rfl⟩

variable (M) in
/-- The trace on `L²(M)`: the functional of the vector of `1`. -/
noncomputable def vectorTrace (T : L2 M →L[ℂ] L2 M) : ℂ := ⟪toL2 1, T (toL2 1)⟫_ℂ

omit [IIOneFactor M] in
/-- On a left multiplication the functional of the vector of `1` is the trace of `M`. -/
theorem vectorTrace_leftMul (x : M) : vectorTrace M (leftMul x) = tr x := by
  rw [vectorTrace, leftMul_toL2, inner_toL2, star_one, one_mul, mul_one]

/-- The functional of the vector of `1` is a trace on the von Neumann algebra of a subfactor. -/
theorem isTrace_vectorTrace (P : Canon.Subfactor M) : (onL2 P).IsTrace (vectorTrace M) := by
  refine ⟨⟨fun n => if n = 0 then toL2 1 else 0, ?_, fun x _ => ?_⟩, ?_, ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    simp [Finset.notMem_singleton.1 hn]
  · rw [tsum_eq_single 0 fun n hn => by simp [hn]]
    rfl
  · rw [← map_one leftMul, vectorTrace_leftMul, tr_one]
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
    change vectorTrace M (leftMul x * leftMul y) = vectorTrace M (leftMul y * leftMul x)
    rw [← map_mul, ← map_mul, vectorTrace_leftMul, vectorTrace_leftMul, tr_mul_comm]
  · rintro _ ⟨x, -, rfl⟩ h
    change vectorTrace M (star (leftMul x) * leftMul x) = 0 at h
    rw [← map_star, ← map_mul, vectorTrace_leftMul] at h
    change leftMul x = 0
    rw [eq_zero_of_trace_star_mul_self_re_le_zero (a := x) (by rw [h]; rfl), map_zero]

/-- The left multiplications by the elements of a subfactor form an official
factor of type II₁. -/
theorem isIIOneFactor_onL2 (P : Canon.Subfactor M) : (onL2 P).IsIIOneFactor := by
  refine ⟨?_, fun h => P.not_finiteDimensional' ?_, _, isTrace_vectorTrace P⟩
  · rintro _ ⟨x, hx, rfl⟩ hc
    have h : (⟨x, hx⟩ : P) ∈ Set.center P := Semigroup.mem_center_iff.2 fun y =>
      Subtype.ext (leftMul_injective (by
        have := VonNeumannAlgebra.mem_commutant_iff.1 hc (leftMul (y : M)) ⟨y, y.2, rfl⟩
        change leftMul ((y : M) * x) = leftMul (x * y)
        rw [map_mul, map_mul]
        exact this))
    rw [IIOneFactor.center_eq] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨c, ?_⟩
    have h1 : (algebraMap ℂ P c : M) = x := congrArg Subtype.val hc
    change leftMul x = _
    rw [← h1, ← map_one leftMul, ← map_smul]
    exact congrArg leftMul (by rw [Algebra.algebraMap_eq_smul_one]; rfl)
  · exact Module.Finite.of_injective
      ((leftMul.comp P.toStarSubalgebra.subtype).codRestrict (onL2 P).toStarSubalgebra
        fun x => ⟨x, x.2, rfl⟩).toAlgHom.toLinearMap
      fun x y hxy => Subtype.ext (leftMul_injective (congrArg Subtype.val hxy))

variable (M) in
/-- A II₁ factor `M` is isomorphic to its von Neumann algebra on `L²(M)`. -/
noncomputable def leftEquiv : M ≃⋆ₐ[ℂ] (onL2 (Canon.Subfactor.self M)).toStarSubalgebra :=
  StarAlgEquiv.ofBijective
    (leftMul.codRestrict (onL2 (Canon.Subfactor.self M)).toStarSubalgebra
      fun x => leftMul_mem_onL2_iff.2 (Canon.Subfactor.mem_self x))
    ⟨fun _ _ h => leftMul_injective (congrArg Subtype.val h),
      fun ⟨_, x, _, h⟩ => ⟨x, Subtype.ext h⟩⟩

/-- The isomorphism sends an element to its left multiplication. -/
theorem coe_leftEquiv (x : M) : (leftEquiv M x : L2 M →L[ℂ] L2 M) = leftMul x :=
  rfl

end Published3.Links.LeftMultiplications
