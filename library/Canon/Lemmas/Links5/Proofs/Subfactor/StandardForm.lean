import Canon.Other.Proofs.Lemmas.Subfactor.StandardForm
import Canon.Subfactor.ConditionalExpectation
import Canon.Subfactor.Factor

/-!
# Space-free factors as von Neumann algebras

A II₁ factor given without a Hilbert space acts on the space `L²(M)` of its trace by left
multiplication. There its subfactors are von Neumann algebras, factors of type II₁ on `L²(M)`, and
the trace is the vector functional of the unit.

## Main definitions

* `Links5.standardForm P`: the subfactor `P` as a von Neumann algebra on `L²(M)`.
* `Links5.vacuumTrace M`: the vector functional of the unit.
-/

open scoped InnerProductSpace ComplexOrder

universe u

namespace Links5

open Canon Canon.FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

/-- An operator on `L²(M)` that commutes with everything that commutes with the left
multiplications by a subfactor is such a multiplication. -/
theorem exists_leftMul_eq_of_mem_centralizer (P : Canon.Subfactor M) {T : L2 M →L[ℂ] L2 M}
    (hT : ∀ S : L2 M →L[ℂ] L2 M, (∀ x ∈ P, leftMul x * S = S * leftMul x) → T * S = S * T) :
    ∃ x ∈ P, leftMul x = T := by
  obtain ⟨m, rfl⟩ := exists_leftMul_eq fun a => hT _ fun x _ => leftMul_comp_rightMul x a
  refine ⟨m, ?_, rfl⟩
  have h := congrArg (fun R : L2 M →L[ℂ] L2 M => R (toL2 1))
    (hT P.jonesProjection fun x hx => (P.jonesProjection_mul_leftMul ⟨x, hx⟩).symm)
  have h' : toL2 m = toL2 (P.condExp m : M) := by
    rw [mul_apply_eq_comp, mul_apply_eq_comp,
      P.jonesProjection_toL2_one, leftMul_toL2, mul_one, P.jonesProjection_toL2] at h
    exact h
  rw [toL2_injective h']
  exact (P.condExp m).2

/-- A subfactor `P` of a space-free II₁ factor `M`, acting on `L²(M)` by left multiplication, as a
von Neumann algebra. -/
noncomputable def standardForm (P : Canon.Subfactor M) : VonNeumannAlgebra (L2 M) where
  toStarSubalgebra := P.toStarSubalgebra.map leftMul
  centralizer_centralizer' := by
    refine Set.Subset.antisymm (fun T hT => ?_) Set.subset_centralizer_centralizer
    obtain ⟨x, hx, rfl⟩ := exists_leftMul_eq_of_mem_centralizer P fun S hS =>
      (hT S (by rintro _ ⟨x, hx, rfl⟩; exact hS x hx)).symm
    exact ⟨x, hx, rfl⟩

theorem mem_standardForm {P : Canon.Subfactor M} {T : L2 M →L[ℂ] L2 M} :
    T ∈ standardForm P ↔ ∃ x ∈ P, leftMul x = T :=
  Iff.rfl

/-- A left multiplication lies in the von Neumann algebra of a subfactor exactly when the element
lies in the subfactor. -/
@[simp]
theorem leftMul_mem_standardForm {P : Canon.Subfactor M} {x : M} :
    leftMul x ∈ standardForm P ↔ x ∈ P :=
  ⟨fun ⟨_, hy, h⟩ => leftMul_injective h ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

omit [IIOneFactor M] in
variable (M) in
/-- The vector functional of the unit on `L²(M)`, which is the trace on left multiplications. -/
noncomputable def vacuumTrace (T : L2 M →L[ℂ] L2 M) : ℂ := ⟪toL2 1, T (toL2 1)⟫_ℂ

omit [IIOneFactor M] in
@[simp]
theorem vacuumTrace_leftMul (x : M) : vacuumTrace M (leftMul x) = tr x := by
  rw [vacuumTrace, leftMul_toL2, inner_toL2, star_one, one_mul, mul_one]

/-- The vector functional of the unit is a normal faithful tracial state on every subfactor. -/
theorem isTrace_vacuumTrace (P : Canon.Subfactor M) :
    (standardForm P).IsTrace (vacuumTrace M) := by
  refine ⟨⟨fun n => if n = 0 then toL2 1 else 0, ?_, fun T _ => ?_⟩, ?_, ?_, ?_⟩
  · exact summable_of_ne_finset_zero (s := {0}) fun n hn => by
      simp [Finset.mem_singleton.not.1 hn]
  · rw [tsum_eq_single 0 fun n hn => by simp [hn]]
    simp [vacuumTrace]
  · rw [← map_one leftMul, vacuumTrace_leftMul, tr_one]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    show vacuumTrace M (leftMul x * leftMul y) = vacuumTrace M (leftMul y * leftMul x)
    rw [← map_mul, ← map_mul, vacuumTrace_leftMul, vacuumTrace_leftMul, tr_mul_comm]
  · rintro _ ⟨x, hx, rfl⟩ h
    by_contra hne
    have hx0 : x ≠ 0 := by rintro rfl; exact hne (map_zero leftMul)
    have h' : tr (star x * x) = 0 := by
      rw [← vacuumTrace_leftMul, map_mul, map_star]
      exact h
    exact (tr_star_mul_self_pos x hx0).ne' h'

/-- A subfactor acting on `L²(M)` is a factor of type II₁. -/
theorem isIIOneFactor_standardForm (P : Canon.Subfactor M) : (standardForm P).IsIIOneFactor := by
  refine ⟨?_, fun h => P.not_finiteDimensional' ?_, _, isTrace_vacuumTrace P⟩
  · rintro _ ⟨z, hz, rfl⟩ hc
    have hzc : (⟨z, hz⟩ : P.toStarSubalgebra) ∈ Set.center P.toStarSubalgebra := by
      refine Semigroup.mem_center_iff.2 fun g => Subtype.ext (leftMul_injective ?_)
      have := VonNeumannAlgebra.mem_commutant_iff.1 hc (leftMul (g : M)) ⟨g, g.2, rfl⟩
      show leftMul ((g : M) * z) = leftMul (z * g)
      rw [map_mul, map_mul]
      exact this
    rw [P.center_eq'] at hzc
    obtain ⟨c, hc⟩ := hzc
    refine ⟨c, ?_⟩
    have : z = c • (1 : M) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (congrArg Subtype.val hc).symm
    show leftMul z = _
    rw [this, map_smul, map_one]
  · let f : P.toStarSubalgebra →ₗ[ℂ] (standardForm P).toStarSubalgebra :=
      { toFun := fun x => ⟨leftMul (x : M), x, x.2, rfl⟩
        map_add' := fun x y => Subtype.ext (map_add leftMul (x : M) y)
        map_smul' := fun c x => Subtype.ext (map_smul leftMul c (x : M)) }
    exact FiniteDimensional.of_injective f fun x y h =>
      Subtype.ext (leftMul_injective (congrArg Subtype.val h))

variable (M) in
/-- The whole factor `M`, acting on `L²(M)` by left multiplication. -/
noncomputable def standardEquiv :
    M ≃⋆ₐ[ℂ] (standardForm (Canon.Subfactor.self M)).toStarSubalgebra :=
  StarAlgEquiv.ofBijective
    ((leftMul (M := M)).codRestrict (standardForm (Canon.Subfactor.self M)).toStarSubalgebra
      fun x => leftMul_mem_standardForm.2 (Canon.Subfactor.mem_self x))
    ⟨fun _ _ h => leftMul_injective (congrArg Subtype.val h),
      fun ⟨_, x, _, h⟩ => ⟨x, Subtype.ext h⟩⟩

@[simp]
theorem coe_standardEquiv (x : M) : (standardEquiv M x : L2 M →L[ℂ] L2 M) = leftMul x :=
  rfl

end Links5
