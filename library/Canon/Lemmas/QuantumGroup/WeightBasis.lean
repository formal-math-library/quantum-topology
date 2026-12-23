/-
Modules over the quantum group that are spanned by weight vectors of different weights.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightSpaces
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.Sl3VectorModule

/-!
# Modules spanned by weight vectors of different weights

Let `V` be a module over `QuantumGroup.Uq k q R`, with `q` not a root of unity, spanned by
vectors `f j` of pairwise different weights `μ j`.

* `weightSpace_eq_span_singleton_of_span_range`: the weight space of weight `μ j` is the line
  through `f j`;
* `weightSpace_eq_bot_of_span_range`: the weight spaces at all other weights are zero;
* `character_eq_sum_of_span_range`: for a finite family of non-zero vectors the formal character
  is `∑ j, e^(μ j)`.

The example worked out here is the vector module `Sl3Vector.VectorModule` of quantum `𝔰𝔩₃`: its
basis vectors have the weights `ϖ_1`, `ϖ_1 - α_1`, `ϖ_1 - α_1 - α_2`, its highest weight vectors
are the non-zero multiples of `e_0`, and it is a highest weight module of type 1.
-/

namespace QuantumGroup

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]
variable {ι : Type*} {f : ι → V} {μ : ι → Λ →+ ℤ}

/-- If `q` is not a root of unity and the module is spanned by vectors `f j` of pairwise
different weights `μ j`, the weight space of weight `μ j` is the line through `f j`. -/
theorem weightSpace_eq_span_singleton_of_span_range (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hμ : Function.Injective μ) (hf : ∀ j, f j ∈ weightSpace q R V (μ j))
    (hspan : Submodule.span k (Set.range f) = ⊤) (j : ι) :
    weightSpace q R V (μ j) = Submodule.span k {f j} := by
  refine le_antisymm (fun x hx => ?_) ?_
  · have hx' : x ∈ Submodule.span k (insert (f j) (f '' {i | i ≠ j})) := by
      have h1 : insert (f j) (f '' {i | i ≠ j}) = Set.range f := by
        ext y
        simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
        constructor
        · rintro (rfl | ⟨i, -, rfl⟩)
          exacts [⟨j, rfl⟩, ⟨i, rfl⟩]
        · rintro ⟨i, rfl⟩
          by_cases hij : i = j
          · exact Or.inl (hij ▸ rfl)
          · exact Or.inr ⟨i, hij, rfl⟩
      rw [h1, hspan]
      exact Submodule.mem_top
    obtain ⟨c, y, hy, rfl⟩ := Submodule.mem_span_insert.mp hx'
    have hy1 : y ∈ weightSpace q R V (μ j) := by
      have := Submodule.sub_mem _ hx (Submodule.smul_mem _ c (hf j))
      rwa [add_sub_cancel_left] at this
    have hy2 : y ∈ ⨆ (wt : Λ →+ ℤ) (_ : wt ≠ μ j), weightSpace q R V wt := by
      refine (Submodule.span_le.mpr ?_) hy
      rintro _ ⟨i, hi, rfl⟩
      exact Submodule.mem_iSup_of_mem (μ i)
        (Submodule.mem_iSup_of_mem (fun h => hi (hμ h)) (hf i))
    have hy0 : y = 0 :=
      Submodule.disjoint_def.mp (iSupIndep_weightSpace hq (μ j)) y hy1 hy2
    rw [hy0, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_le]
    exact Set.singleton_subset_iff.mpr (hf j)

/-- If `q` is not a root of unity and the module is spanned by vectors `f j` of weights `μ j`,
the weight spaces at the weights other than the `μ j` are zero. -/
theorem weightSpace_eq_bot_of_span_range (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hf : ∀ j, f j ∈ weightSpace q R V (μ j)) (hspan : Submodule.span k (Set.range f) = ⊤)
    {wt : Λ →+ ℤ} (h : ∀ j, wt ≠ μ j) : weightSpace q R V wt = ⊥ := by
  refine weightSpace_eq_bot_of_notMem hq (S := Set.range μ) ?_ ?_
  · rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_iSup_of_mem (μ j) (Submodule.mem_iSup_of_mem ⟨j, rfl⟩ (hf j))
  · rintro ⟨j, rfl⟩
    exact h j rfl

/-- If `q` is not a root of unity and the module is spanned by finitely many non-zero vectors
`f j` of pairwise different weights `μ j`, its formal character is `∑ j, e^(μ j)`. -/
theorem character_eq_sum_of_span_range [Fintype ι] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hμ : Function.Injective μ) (hf : ∀ j, f j ∈ weightSpace q R V (μ j))
    (hspan : Submodule.span k (Set.range f) = ⊤) (hf0 : ∀ j, f j ≠ 0) :
    character q R V = ∑ j, AddMonoidAlgebra.single (μ j) (1 : ℤ) := by
  classical
  have hV : ⨆ wt ∈ Finset.univ.image μ, weightSpace q R V wt = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_iSup_of_mem (μ j)
      (Submodule.mem_iSup_of_mem (Finset.mem_image_of_mem μ (Finset.mem_univ j)) (hf j))
  rw [character_eq_sum hq (Finset.univ.image μ) hV, Finset.sum_image fun a _ b _ h => hμ h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weightSpace_eq_span_singleton_of_span_range hq hμ hf hspan j,
    finrank_span_singleton (hf0 j), Nat.cast_one]

end General

/-! ### The vector module of quantum `𝔰𝔩₃` -/

namespace Sl3Vector

variable {k : Type*} [Field k] {q : kˣ} {hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0}

/-- The basis vector `e_j` of the vector module has the weight with coordinates
`weightCoord j`: the weights `ϖ_1`, `ϖ_1 - α_1 = ϖ_2 - ϖ_1`, `ϖ_1 - α_1 - α_2 = -ϖ_2`. -/
theorem basisVec_mem_weightSpace (j : Fin 3) :
    basisVec q hq j ∈ weightSpace q (RootDatum.rootLattice (CartanDatum.typeA 2))
      (VectorModule q hq) ((CartanDatum.typeA 2).weight (weightCoord j)) := by
  rw [mem_weightSpace_rootLattice_iff]
  intro i
  rw [K_smul_basisVec, CartanDatum.weight_single, one_mul, zpow_mul, zpow_natCast]

/-- The weights of the three basis vectors are pairwise different. -/
theorem weight_weightCoord_injective :
    Function.Injective fun j : Fin 3 => (CartanDatum.typeA 2).weight (weightCoord j) := by
  intro a b h
  have h1 := (CartanDatum.typeA 2).weight_injective h
  have h2 := congrFun h1 0
  have h3 := congrFun h1 1
  revert h2 h3
  fin_cases a <;> fin_cases b <;> simp [weightCoord]

/-- The basis vectors span the vector module. -/
theorem span_range_basisVec :
    Submodule.span k (Set.range (basisVec q hq)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := (RepModule.of (columnRep (rep q hq))).surjective y
  rw [of_eq_sum]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

/-- If `q` is not a root of unity, the weight space of the weight of `e_j` is the line through
`e_j`. -/
theorem weightSpace_vectorModule (hq' : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (j : Fin 3) :
    weightSpace q (RootDatum.rootLattice (CartanDatum.typeA 2)) (VectorModule q hq)
        ((CartanDatum.typeA 2).weight (weightCoord j)) =
      Submodule.span k {basisVec q hq j} :=
  weightSpace_eq_span_singleton_of_span_range hq' weight_weightCoord_injective
    basisVec_mem_weightSpace span_range_basisVec j

/-- If `q` is not a root of unity, the weight spaces of the vector module at the weights other
than those of `e_0`, `e_1`, `e_2` are zero. -/
theorem weightSpace_vectorModule_eq_bot (hq' : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {wt : (Fin 2 →₀ ℤ) →+ ℤ} (h : ∀ j, wt ≠ (CartanDatum.typeA 2).weight (weightCoord j)) :
    weightSpace q (RootDatum.rootLattice (CartanDatum.typeA 2)) (VectorModule q hq) wt = ⊥ :=
  weightSpace_eq_bot_of_span_range hq' basisVec_mem_weightSpace span_range_basisVec h

/-- If `q` is not a root of unity, the formal character of the vector module is the sum of the
three weights of its basis vectors. -/
theorem character_vectorModule (hq' : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    character q (RootDatum.rootLattice (CartanDatum.typeA 2)) (VectorModule q hq) =
      ∑ j, AddMonoidAlgebra.single ((CartanDatum.typeA 2).weight (weightCoord j)) (1 : ℤ) :=
  character_eq_sum_of_span_range hq' weight_weightCoord_injective basisVec_mem_weightSpace
    span_range_basisVec basisVec_ne_zero

/-- The vector `e_0` is a highest weight vector of the vector module, of weight `ϖ_1`. -/
theorem isHighestWeightVector_basisVec_zero :
    IsHighestWeightVector q (RootDatum.rootLattice (CartanDatum.typeA 2)) (VectorModule q hq)
      ((CartanDatum.typeA 2).weight ![1, 0]) (basisVec q hq 0) :=
  ⟨basisVec_ne_zero 0, basisVec_mem_weightSpace 0, E_smul_basisVec_zero⟩

/-- The vector module is a highest weight module of highest weight `ϖ_1`. -/
theorem isHighestWeightModule_vectorModule :
    IsHighestWeightModule q (RootDatum.rootLattice (CartanDatum.typeA 2)) (VectorModule q hq)
      ((CartanDatum.typeA 2).weight ![1, 0]) :=
  ⟨basisVec q hq 0, isHighestWeightVector_basisVec_zero, span_basisVec_zero⟩

/-- If `q` is not a root of unity, the highest weight vectors of the vector module are the
non-zero multiples of `e_0`, and their weight is `ϖ_1`. -/
theorem isHighestWeightVector_vectorModule_iff (hq' : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (wt : (Fin 2 →₀ ℤ) →+ ℤ) (w : VectorModule q hq) :
    IsHighestWeightVector q (RootDatum.rootLattice (CartanDatum.typeA 2)) (VectorModule q hq)
        wt w ↔
      wt = (CartanDatum.typeA 2).weight ![1, 0] ∧ ∃ c : k, c ≠ 0 ∧ w = c • basisVec q hq 0 := by
  constructor
  · rintro ⟨hw0, hw, hE⟩
    obtain ⟨x, rfl⟩ := (RepModule.of (columnRep (rep q hq))).surjective w
    have h1 : x 1 = 0 := by
      have h := hE 0
      rw [E_smul_of, ← map_zero (RepModule.of (columnRep (rep q hq)))] at h
      simpa using congrFun ((RepModule.of (columnRep (rep q hq))).injective h) 0
    have h2 : x 2 = 0 := by
      have h := hE 1
      rw [E_smul_of, ← map_zero (RepModule.of (columnRep (rep q hq)))] at h
      simpa using congrFun ((RepModule.of (columnRep (rep q hq))).injective h) 1
    have hx : RepModule.of (columnRep (rep q hq)) x = x 0 • basisVec q hq 0 := by
      rw [of_eq_sum, h1, h2, zero_smul, zero_smul, add_zero, add_zero]
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hw0
      rw [hx, h0, zero_smul]
    refine ⟨?_, x 0, hx0, hx⟩
    by_contra hne
    have hmem : RepModule.of (columnRep (rep q hq)) x ∈
        weightSpace q (RootDatum.rootLattice (CartanDatum.typeA 2)) (VectorModule q hq) wt ⊓
          weightSpace q (RootDatum.rootLattice (CartanDatum.typeA 2)) (VectorModule q hq)
            ((CartanDatum.typeA 2).weight ![1, 0]) := by
      refine ⟨hw, ?_⟩
      rw [hx]
      exact Submodule.smul_mem _ _ (basisVec_mem_weightSpace 0)
    rw [weightSpace_inf_eq_bot_of_ne hq' hne] at hmem
    exact hw0 ((Submodule.mem_bot _).mp hmem)
  · rintro ⟨rfl, c, hc, rfl⟩
    obtain ⟨h0, hw, hE⟩ := isHighestWeightVector_basisVec_zero (q := q) (hq := hq)
    refine ⟨smul_ne_zero hc h0, Submodule.smul_mem _ _ hw, fun i => ?_⟩
    rw [smul_comm, hE i, smul_zero]

/-- The vector module is of type 1. -/
theorem isTypeOne_vectorModule :
    IsTypeOne q (RootDatum.rootLattice (CartanDatum.typeA 2)) (VectorModule q hq) := by
  rw [isTypeOne_rootLattice_iff, eq_top_iff, ← span_range_basisVec (q := q) (hq := hq)]
  refine Submodule.span_mono ?_
  rintro _ ⟨j, rfl⟩
  refine ⟨weightCoord j, fun i => ?_⟩
  rw [K_smul_basisVec, zpow_mul, zpow_natCast]

end Sl3Vector

end QuantumGroup
