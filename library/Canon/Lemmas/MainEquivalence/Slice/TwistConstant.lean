import Canon.Lemmas.MainEquivalence.Slice.TwistedConnections
import Canon.MainEquivalence.WeightMatrices

/-!
# The choice of a central twist

Let `l` be a cocharacter. The derivative of the matrices for a connection under the centraliser of
`l` changes by a multiple of the weight when a multiple of `l` is added to the connection. For most
multiples no matrix of a weight other than zero is horizontal.

## Main result

* `MainEquivalence.exists_twist_constant`
-/

noncomputable section

open CurveField HopfAlgebra Matrix
open KaehlerDifferential (D)
open scoped KaehlerDifferential

variable {k H Λ : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  {T : H →ₐc[k] AddMonoidAlgebra k Λ} {n : ℕ} (V : WeightRep T n) {F : Type*} [Field F]
  [Algebra k F]

/-- The matrices of the Lie algebra are closed under commutators. -/
theorem HopfAlgebra.WeightRep.commutator_mem_lieMatrices {Y Z : Matrix (Fin n) (Fin n) F}
    (hY : Y ∈ V.lieMatrices F) (hZ : Z ∈ V.lieMatrices F) : Y * Z - Z * Y ∈ V.lieMatrices F := by
  induction hY, hZ using Submodule.span_induction₂ with
  | mem_mem Y Z hY hZ =>
    obtain ⟨ξ, rfl⟩ := hY
    obtain ⟨η, rfl⟩ := hZ
    refine Submodule.subset_span ⟨⁅ξ, η⁆, ?_⟩
    ext i j
    simp [PointDerivation.toForm_lie, LinearMap.convMul_apply, V.isComatrix.1, mul_apply]
  | zero_left Z hZ => simp
  | zero_right Y hY => simp
  | add_left Y Y' Z _ _ _ h h' => convert add_mem h h' using 1; noncomm_ring
  | add_right Y Z Z' _ _ _ h h' => convert add_mem h h' using 1; noncomm_ring
  | smul_left a Y Z _ _ h => simpa [smul_sub] using Submodule.smul_mem _ a h
  | smul_right a Y Z _ _ h => simpa [smul_sub] using Submodule.smul_mem _ a h

namespace MainEquivalence

/-- **The choice of the twist.** -/
theorem exists_twist_constant [IsAlgClosed k] [CharZero k] [IsCurveField k F] {l : Λ →+ ℤ}
    {d : Derivation k F F} {y : F} (hy : d y = 1) {C : Matrix (Fin n) (Fin n) F}
    (hC' : C ∈ V.lieMatrices F) {f : F} (hf : f ≠ 0) (hf' : ∀ x, f • D k F y ∈ regularForms x) :
    ∃ c : k, ∀ w ≠ 0, ∀ Y ∈ V.weightMatrices l F w,
      let N := matrixDerivative d (C + c • f • Matrix.diagonal fun i ↦ ((l (V.χ i) : ℤ) : F))
      (N Y = 0 → Y = 0) ∧ (N Y ∈ V.lieMatrices F → Y ∈ V.lieMatrices F) := by
  have hN (a : F) Y : matrixDerivative d C (a • Y) = d a • Y + a • matrixDerivative d C Y := by
    ext i j
    simp [matrixDerivative]
    ring
  have hS (Y) (hY : Y ∈ V.lieMatrices F) : matrixDerivative d C Y ∈ V.lieMatrices F := by
    refine sub_mem ?_ (V.commutator_mem_lieMatrices hC' hY)
    induction hY using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨ξ, rfl⟩ := hY
      convert zero_mem (V.lieMatrices F)
      ext i j
      simp
    | zero => simp
    | add Y Z _ _ h h' => convert add_mem h h' using 1; ext; simp
    | smul a Y hY h =>
      convert add_mem (Submodule.smul_mem _ a h) (Submodule.smul_mem _ (d a) hY) using 1
      ext
      simp
      ring
  have hw {c : k} {w : ℤ} {Y} (hY : Y ∈ V.weightMatrices l F w) :
      matrixDerivative d (C + c • f • Matrix.diagonal fun i ↦ ((l (V.χ i) : ℤ) : F)) Y =
        matrixDerivative d C Y + (-(w : k) * c) • f • Y := by
    have h : matrixDerivative d (C + c • f • Matrix.diagonal fun i ↦ ((l (V.χ i) : ℤ) : F)) Y =
        matrixDerivative d C Y - c • f • (Matrix.diagonal (fun i ↦ ((l (V.χ i) : ℤ) : F)) * Y -
          Y * Matrix.diagonal fun i ↦ ((l (V.χ i) : ℤ) : F)) := by
      simp only [matrixDerivative, LinearMap.coe_mk, AddHom.coe_mk, add_mul, mul_add,
        smul_mul_assoc, mul_smul_comm, smul_sub]
      abel
    rw [h, sub_eq_add_neg, neg_mul, neg_smul, mul_comm, mul_smul]
    congr 3
    ext i j
    by_cases hij : l (V.χ i) = l (V.χ j) + w
    · simp only [Matrix.smul_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, hij, smul_eq_mul,
        Int.cast_add, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
      ring
    · simp [hY i j hij]
  have h₀ := finite_setOf_exists_twist_mem hy hN (S := ⊥) (by simp) hf hf'
  have h₁ := finite_setOf_exists_twist_mem hy hN hS hf hf'
  obtain ⟨c, hc⟩ := (((Set.finite_range fun p : Fin n × Fin n ↦
    l (V.χ p.1) - l (V.χ p.2)).sdiff (t := {0})).biUnion fun w hw ↦ (h₀.union h₁).preimage
      (f := fun c : k ↦ -(w : k) * c)
      (mul_right_injective₀ (by simpa using hw.2)).injOn).exists_notMem
  refine ⟨c, fun w hw0 Y hY ↦ ?_⟩
  by_cases hY0 : Y = 0
  · simp [hY0]
  obtain ⟨i, j, hij⟩ : ∃ i j, Y i j ≠ 0 := by
    by_contra! h
    exact hY0 (Matrix.ext h)
  have hcw := fun h ↦ hc (Set.mem_biUnion (x := w) ⟨⟨(i, j),
    sub_eq_iff_eq_add'.2 (not_not.1 fun h ↦ hij (hY i j h))⟩, hw0⟩ h)
  rw [Set.mem_preimage, Set.mem_union, imp_false, not_or] at hcw
  simp only [hw hY]
  exact ⟨fun h ↦ not_not.1 fun h' ↦ hcw.1 ⟨Y, h', h⟩, fun h ↦ not_not.1 fun h' ↦ hcw.2 ⟨Y, h', h⟩⟩

end MainEquivalence
