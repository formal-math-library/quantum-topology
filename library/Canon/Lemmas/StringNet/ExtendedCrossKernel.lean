import Canon.Lemmas.StringNet.ExtendedCrossRelations

/-!
# Loops round the vertices of an extended surface

In the string-net space of an extended surface a loop round a vertex is its dimension, and this
describes the relations that fill the vertices in: a linear map with this property kills them.

## Main results

* `StringNet.mkQ_extendedLoops_loopAt`: a loop round a vertex is its dimension.
* `StringNet.extendedCrossRelations_le_ker`: linear maps for which this holds kill the relations.
-/

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

universe w v u t

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}

/-- Modulo the relations that fill the vertices in, a loop round a vertex is its dimension. -/
theorem mkQ_extendedLoops_loopAt (p : V) (A : C) (x : extendedSpace k C M o base.1 Y) :
    (extendedCrossRelations k C M o base.1 Y).mkQ (extendedLoops k M o base.1 Y (loopAt p A) x) =
      PivotalCategoryB.scalarDim k A • (extendedCrossRelations k C M o base.1 Y).mkQ x := by
  have h : ∀ y, (extendedCrossRelations k C M o base.1 Y).mkQ y =
      (extendedCrossRelations k C M o base.1 Y).mkQ (extendedPlaquette k M o base.1 Y p y) :=
    fun y => (Submodule.Quotient.eq _).2
      (sub_extendedPlaquette_apply_mem_extendedCrossRelations k M o base.1 Y base.2 p y)
  rw [h, h x, ← map_smul]
  exact congrArg _ (LinearMap.congr_fun
    (extendedPlaquette_mul_extendedLoops_loopAt k M o base.1 Y base.2 p A) x)

/-- **The relations that fill the vertices in die** under a linear map that gives every loop round
a vertex its dimension. -/
theorem extendedCrossRelations_le_ker {X : Type*} [AddCommGroup X] [Module k X]
    (T : extendedSpace k C M o base.1 Y →ₗ[k] X)
    (hT : ∀ p A x, T (extendedLoops k M o base.1 Y (loopAt p A) x) =
      PivotalCategoryB.scalarDim k A • T x) :
    extendedCrossRelations k C M o base.1 Y ≤ LinearMap.ker T := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have hD : ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2 ≠ 0 := by
    have := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
    rwa [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at this
  have h : ∀ p x, T (extendedPlaquette k M o base.1 Y p x) = T x := fun p x => by
    rw [extendedPlaquette]
    simp only [finsum_eq_sum_of_fintype, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
      map_sum, hT, smul_smul, ← sq]
    rw [← Finset.sum_smul, smul_smul, inv_mul_cancel₀ hD, one_smul]
  rw [extendedCrossRelations_eq_span, Submodule.span_le]
  rintro _ ⟨A, G, d₀, φ, -, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← h (M.vert d₀), loopContraction,
    extendedPlaquette_apply_extendedCrossRelation k o base.1 Y base.2, map_zero]

end StringNet
