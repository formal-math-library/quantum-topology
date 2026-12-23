import Canon.LinearAlgebra.CliffordAlgebra.CliffOne
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Super.BrauerClass
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Tests for `CliffordAlgebra.cliffOneSuperAlgebra`

The generator `x = ι cliffOneForm 1` of `Cliff(1)` is odd and satisfies `x * x = -1`, and the
algebra has the universal property of the presentation by `x` and this relation. The even part
is the line of scalars and the odd part the line through `x`, so the algebra has dimension `2`.
The generator is not even, the unit is not odd, and the algebra is not supercommutative. The
notion is compared with the fermionic topological order `FermionicTopologicalOrder.cliffOneOrder`
built on it and with the complex super division algebra `TenfoldWay.ComplexDivisionAlgebra 1`.
-/

namespace CliffordAlgebra.cliffOneSuperAlgebra.Sanity

open CliffordAlgebra TenfoldWay

/-- The generator squares to `-1`. -/
theorem ι_one_mul_ι_one :
    (ι cliffOneForm 1 * ι cliffOneForm 1 : cliffOneSuperAlgebra.carrier) = -1 := by
  rw [ι_sq_scalar, show cliffOneForm 1 = -1 by simp [cliffOneForm], map_neg, map_one]

/-- The generator is odd. -/
theorem ι_one_mem_odd : ι cliffOneForm 1 ∈ cliffOneSuperAlgebra.grading 1 :=
  ι_mem_evenOdd_one cliffOneForm 1

/-- The generator is odd and squares to `-1`. -/
theorem ι_one_mem_odd_and_mul_self :
    ι cliffOneForm 1 ∈ cliffOneSuperAlgebra.grading 1 ∧
      (ι cliffOneForm 1 * ι cliffOneForm 1 : cliffOneSuperAlgebra.carrier) = -1 :=
  ⟨ι_one_mem_odd, ι_one_mul_ι_one⟩

/-- The unit is even. -/
theorem one_mem_even : (1 : cliffOneSuperAlgebra.carrier) ∈ cliffOneSuperAlgebra.grading 0 :=
  Submodule.one_le.1 (one_le_evenOdd_zero cliffOneForm)

/-- The universal property of the presentation: an element `a` of a complex algebra with
`a * a = -1` is the image of the generator under exactly one algebra homomorphism. -/
theorem existsUnique_algHom {A : Type*} [Ring A] [Algebra ℂ A] (a : A) (ha : a * a = -1) :
    ∃! f : cliffOneSuperAlgebra.carrier →ₐ[ℂ] A, f (ι cliffOneForm 1) = a := by
  refine ⟨lift cliffOneForm ⟨LinearMap.toSpanSingleton ℂ A a, fun z => ?_⟩, ?_, ?_⟩
  · simp only [LinearMap.toSpanSingleton_apply, cliffOneForm, neg_apply,
      QuadraticMap.sq_apply, smul_mul_smul_comm, ha, Algebra.algebraMap_eq_smul_one]
    simp
  · simp
  · intro g hg
    apply CliffordAlgebra.hom_ext
    ext
    simp [hg]

/-- Every element is a combination of `1` and the generator. -/
theorem exists_eq_smul_one_add_smul_ι (z : cliffOneSuperAlgebra.carrier) :
    ∃ a b : ℂ, z = a • (1 : cliffOneSuperAlgebra.carrier) + b • ι cliffOneForm 1 := by
  have hx := ι_one_mul_ι_one
  induction z using CliffordAlgebra.induction with
  | algebraMap r => exact ⟨r, 0, by rw [zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]⟩
  | ι m => exact ⟨0, m, by rw [zero_smul, zero_add, ← map_smul, smul_eq_mul, mul_one]⟩
  | mul a b ha hb =>
    obtain ⟨a₁, b₁, rfl⟩ := ha
    obtain ⟨a₂, b₂, rfl⟩ := hb
    refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hx]
    module
  | add a b ha hb =>
    obtain ⟨a₁, b₁, rfl⟩ := ha
    obtain ⟨a₂, b₂, rfl⟩ := hb
    exact ⟨a₁ + a₂, b₁ + b₂, by module⟩

/-- The generator is not even. -/
theorem ι_one_notMem_even : ι cliffOneForm 1 ∉ cliffOneSuperAlgebra.grading 0 := by
  intro h
  have h0 : ι cliffOneForm 1 = 0 := by
    have := (evenOdd_isCompl cliffOneForm).disjoint.le_bot ⟨h, ι_one_mem_odd⟩
    simpa using this
  obtain ⟨f, hf, -⟩ := existsUnique_algHom Complex.I Complex.I_mul_I
  rw [h0, map_zero] at hf
  exact Complex.I_ne_zero hf.symm

/-- The unit is not odd. -/
theorem one_notMem_odd : (1 : cliffOneSuperAlgebra.carrier) ∉ cliffOneSuperAlgebra.grading 1 := by
  intro h
  have h0 := (evenOdd_isCompl cliffOneForm).disjoint.le_bot ⟨one_mem_even, h⟩
  simp at h0

/-- The even part is the line of scalars. -/
theorem grading_zero : cliffOneSuperAlgebra.grading 0 = Submodule.span ℂ {1} := by
  apply le_antisymm
  · intro z hz
    obtain ⟨a, b, rfl⟩ := exists_eq_smul_one_add_smul_ι z
    have hb : b • ι cliffOneForm 1 ∈ cliffOneSuperAlgebra.grading 0 := by
      have := Submodule.sub_mem _ hz (Submodule.smul_mem _ a one_mem_even)
      simpa using this
    have h0 : b • ι cliffOneForm 1 = 0 := by
      have := (evenOdd_isCompl cliffOneForm).disjoint.le_bot
        ⟨hb, Submodule.smul_mem _ b ι_one_mem_odd⟩
      simpa using this
    rw [h0, add_zero]
    exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self 1)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact one_mem_even

/-- The odd part is the line through the generator. -/
theorem grading_one :
    cliffOneSuperAlgebra.grading 1 = Submodule.span ℂ {ι cliffOneForm 1} := by
  apply le_antisymm
  · intro z hz
    obtain ⟨a, b, rfl⟩ := exists_eq_smul_one_add_smul_ι z
    have ha : a • (1 : cliffOneSuperAlgebra.carrier) ∈ cliffOneSuperAlgebra.grading 1 := by
      have := Submodule.sub_mem _ hz (Submodule.smul_mem _ b ι_one_mem_odd)
      simpa using this
    have h0 : a • (1 : cliffOneSuperAlgebra.carrier) = 0 := by
      have := (evenOdd_isCompl cliffOneForm).disjoint.le_bot
        ⟨Submodule.smul_mem _ a one_mem_even, ha⟩
      simpa using this
    rw [h0, zero_add]
    exact Submodule.smul_mem _ b (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ι_one_mem_odd

/-- `Cliff(1)` has dimension `2` over `ℂ`. -/
theorem finrank_eq_two : Module.finrank ℂ cliffOneSuperAlgebra.carrier = 2 := by
  have hli : LinearIndependent ℂ ![(1 : cliffOneSuperAlgebra.carrier), ι cliffOneForm 1] := by
    refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    have hχ : ∀ u : ℂ, u * u = -1 → s + t * u = 0 := fun u hu => by
      obtain ⟨f, hf, -⟩ := existsUnique_algHom u hu
      have h' := congrArg f hst
      simpa [hf] using h'
    have h₁ := hχ Complex.I Complex.I_mul_I
    have h₂ := hχ (-Complex.I) (by rw [neg_mul_neg, Complex.I_mul_I])
    have ht : t = 0 := by
      have : t * (2 * Complex.I) = 0 := by linear_combination h₁ - h₂
      simpa [Complex.I_ne_zero] using this
    exact ⟨by linear_combination h₁ - Complex.I * ht, ht⟩
  have hsp : ⊤ ≤ Submodule.span ℂ
      (Set.range ![(1 : cliffOneSuperAlgebra.carrier), ι cliffOneForm 1]) := by
    intro z _
    obtain ⟨a, b, rfl⟩ := exists_eq_smul_one_add_smul_ι z
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  simpa using Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)

/-- The even part and the odd part are lines. -/
theorem finrank_grading :
    Module.finrank ℂ (cliffOneSuperAlgebra.grading 0) = 1 ∧
      Module.finrank ℂ (cliffOneSuperAlgebra.grading 1) = 1 := by
  have h1 : (1 : cliffOneSuperAlgebra.carrier) ≠ 0 := fun h => one_notMem_odd <| by
    rw [h]
    exact Submodule.zero_mem _
  have hx : ι cliffOneForm 1 ≠ 0 := fun h => ι_one_notMem_even <| by
    rw [h]
    exact Submodule.zero_mem _
  rw [grading_zero, grading_one]
  exact ⟨finrank_span_singleton h1, finrank_span_singleton hx⟩

/-- The presentation of `Cliff(1)` as a superalgebra: there is an odd element `x` with
`x * x = -1` such that an element `a` of a complex algebra with `a * a = -1` is the image of `x`
under exactly one algebra homomorphism. -/
theorem exists_odd_generator :
    ∃ x ∈ cliffOneSuperAlgebra.grading 1, x * x = -1 ∧
      ∀ (A : Type) [Ring A] [Algebra ℂ A] (a : A), a * a = -1 →
        ∃! f : cliffOneSuperAlgebra.carrier →ₐ[ℂ] A, f x = a :=
  ⟨ι cliffOneForm 1, ι_one_mem_odd, ι_one_mul_ι_one, fun _ _ _ a ha => existsUnique_algHom a ha⟩

/-- The square of an odd element `b • x` is the scalar `-b²`; in particular it is even and it
is not zero unless the element is zero. -/
theorem mul_self_of_mem_odd {z : cliffOneSuperAlgebra.carrier}
    (hz : z ∈ cliffOneSuperAlgebra.grading 1) :
    ∃ b : ℂ, z = b • ι cliffOneForm 1 ∧ z * z = algebraMap ℂ _ (-(b * b)) := by
  rw [grading_one] at hz
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine ⟨b, rfl, ?_⟩
  rw [smul_mul_smul_comm, ι_one_mul_ι_one, Algebra.algebraMap_eq_smul_one]
  module

/-- `Cliff(1)` is not supercommutative: two odd elements need not anticommute, as the generator
does not anticommute with itself. -/
theorem not_forall_odd_anticommute :
    ¬ ∀ a ∈ cliffOneSuperAlgebra.grading 1, ∀ b ∈ cliffOneSuperAlgebra.grading 1,
      a * b = -(b * a) := by
  intro h
  have h1 := h _ ι_one_mem_odd _ ι_one_mem_odd
  rw [ι_one_mul_ι_one, neg_neg] at h1
  obtain ⟨f, -, -⟩ := existsUnique_algHom Complex.I Complex.I_mul_I
  have h2 := congrArg f h1
  rw [map_neg, map_one] at h2
  norm_num at h2

/-- The fermionic topological order `FermionicTopologicalOrder.cliffOneOrder` of the
topological order files is built on `Cliff(1)`: its algebra is the algebra of
`cliffOneSuperAlgebra` and its grading is the grading of `cliffOneSuperAlgebra`. -/
theorem cliffOneOrder_carrier_and_grading :
    FermionicTopologicalOrder.cliffOneOrder.carrier = cliffOneSuperAlgebra.carrier ∧
      (FermionicTopologicalOrder.cliffOneOrder.grading :
        ZMod 2 → Submodule ℂ cliffOneSuperAlgebra.carrier) = cliffOneSuperAlgebra.grading :=
  ⟨rfl, rfl⟩

/-- `Cliff(1)` is the complex super division algebra `D(1)` of the ten-fold way: there is an
isomorphism of algebras from `Cliff(1)` to `TenfoldWay.ComplexDivisionAlgebra 1` that carries the
even part onto the even part and the odd part onto the odd part. -/
theorem exists_algEquiv_complexDivisionAlgebra_one :
    ∃ e : cliffOneSuperAlgebra.carrier ≃ₐ[ℂ] (ComplexDivisionAlgebra 1).carrier,
      ∀ i, (cliffOneSuperAlgebra.grading i).map e.toLinearMap =
        (ComplexDivisionAlgebra 1).grading i := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  let L : ℂ ≃ₗ[ℂ] (Fin (1 : ZMod 2).val → ℂ) :=
    { toFun := fun c _ => c
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => v ⟨0, by decide⟩
      left_inv := fun _ => rfl
      right_inv := fun v => funext fun i => congrArg v (Fin.ext (by have := i.isLt; omega)) }
  let I : cliffOneForm.IsometryEquiv
      (QuadraticMap.weightedSumSquares ℂ fun _ : Fin (1 : ZMod 2).val => (-1 : ℂ)) :=
    { L with
      map_app' := fun c => by
        show QuadraticMap.weightedSumSquares ℂ (fun _ : Fin (1 : ZMod 2).val => (-1 : ℂ))
          (fun _ => c) = cliffOneForm c
        rw [QuadraticMap.weightedSumSquares_apply, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, h1, one_smul]
        simp [cliffOneForm] }
  refine ⟨equivOfIsometry I, fun i => ?_⟩
  change (evenOdd cliffOneForm i).map (map I.toIsometry).toLinearMap = evenOdd _ i
  have hr : LinearMap.range I.toIsometry.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.2 L.surjective
  simp_rw [evenOdd, Submodule.map_iSup, Submodule.map_pow, ι_range_map_map, hr,
    Submodule.map_top]

end CliffordAlgebra.cliffOneSuperAlgebra.Sanity
