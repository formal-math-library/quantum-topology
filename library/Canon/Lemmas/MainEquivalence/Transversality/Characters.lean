import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.PositiveSystem
import Canon.Lemmas.MainEquivalence.Reduced.FundamentalRep

/-!
# Characters of a split reductive group

A weight that is orthogonal to the simple coroots is the restriction of a character of the group:
the irreducible representation of this highest weight is a line. These weights and the roots span
all weights up to multiples.

## Main results

* `HopfAlgebra.CellDatum.exists_weightCharacter`
* `HopfAlgebra.CellDatum.exists_characters`
-/

noncomputable section

universe u v

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y} (b : P.Base)

/-- A weight on which the simple coroots vanish is orthogonal to all coroots. -/
theorem coroot'_eq_zero {x : X} (h : ∀ j ∈ b.support, P.coroot' j x = 0) (i : ι) :
    P.coroot' i x = 0 :=
  (Submodule.span_le (p := LinearMap.ker (P.toLinearMap x))).2
    (by rintro _ ⟨j, hj, rfl⟩; exact h j hj) (b.coroot_mem_span_int i)

/-- A multiple of each weight differs from a combination of weights that are orthogonal to all
simple coroots but one by a weight on which the simple coroots vanish. -/
theorem exists_nsmul_sub_sum {ω : b.support → X} (hpos : ∀ i : b.support, 0 < P.coroot' i (ω i))
    (h0 : ∀ i : b.support, ∀ j ∈ b.support, j ≠ i → P.coroot' j (ω i) = 0) (x : X) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : b.support → ℤ, (∀ i : b.support, P.coroot' i x = 0 → z i = 0) ∧
      ∀ j ∈ b.support, P.coroot' j (N • x - ∑ i, z i • ω i) = 0 := by
  classical
  let N : ℤ := ∏ i : b.support, P.coroot' i (ω i)
  have hN : 0 < N := Finset.prod_pos fun i _ ↦ hpos i
  let d (i : b.support) : ℤ := ∏ j ∈ Finset.univ.erase i, P.coroot' j (ω j)
  have hd (i : b.support) : P.coroot' i (ω i) * d i = N :=
    Finset.mul_prod_erase _ (fun i : b.support ↦ P.coroot' i (ω i)) (Finset.mem_univ i)
  refine ⟨N.toNat, by omega, fun i ↦ d i * P.coroot' i x, fun i h ↦ by simp [h], fun j hj ↦ ?_⟩
  rw [← natCast_zsmul, Int.toNat_of_nonneg hN.le, map_sub, map_zsmul, map_sum,
    Finset.sum_eq_single ⟨j, hj⟩, map_zsmul, ← hd ⟨j, hj⟩]
  · simp only [smul_eq_mul]
    ring
  · intro i _ hi
    rw [map_zsmul, h0 i j hj fun h ↦ hi (Subtype.ext h.symm), smul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

end RootPairing.Base

namespace HopfAlgebra.CellDatum

variable {k H X Y : Type u} {ι : Type v} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X]
  [AddCommGroup Y] [Finite ι] [Module.Free ℤ X] {D : CellDatum k H ι X Y}
  [D.P.IsReduced] (R : RootDecomposition D.torus D.P) {b : D.P.Base}

include R

/-- **Characters of a split reductive group** are the weights orthogonal to the simple coroots. -/
theorem exists_weightCharacter {χ : X} (h : ∀ i ∈ b.support, D.P.coroot' i χ = 0) : ∃ κ : H,
    FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ) ∧
      D.torus κ = AddMonoidAlgebra.single χ 1 := by
  have := Fintype.ofFinite ι
  obtain ⟨T, -⟩ := R.exists_triangularFrame b (fun i => R.rootVec i) (fun i l => R.lie_torus l i)
    fun i => R.rootVec_ne_zero i
  obtain ⟨M, hM, v, hv, hv0⟩ := TriangularFrame.exists_simple_of_dominant (F := T) (l := χ)
    fun j hj ↦ (h j hj).ge
  have hsimple := TriangularFrame.simple_iff_isSimple (F := T).1 hM
  obtain ⟨n, B, w, hw0, hw⟩ :=
    RootPairing.Base.WeightRep.exists_basis_lowerVec hv0 (hsimple.lowerSpan_eq_top hv hv0)
  have hf (j : b.support) : (T.weightRep M).f j v = 0 := hsimple.f_eq_zero hv hv0 (h j j.2)
  have hl (l : List b.support) (hl : l ≠ []) : (T.weightRep M).lowerVec v l = 0 := by
    induction l with
    | nil => exact absurd rfl hl
    | cons j l ih =>
      rw [RootPairing.Base.WeightRep.lowerVec]
      rcases eq_or_ne l [] with rfl | h
      · exact hf j
      · rw [ih h, map_zero]
  have hw' (p) : w p = [] := by
    by_contra h0
    exact B.ne_zero p ((hw p).trans (hl _ h0))
  obtain rfl : n = 0 := congrArg Fin.val
    (B.injective (by rw [hw, hw, hw', hw']) : Fin.last n = 0)
  have hB : (fun _ _ ↦ FDComod.coeff M B 0 0) = FDComod.coeff M B := funext₂ fun p q ↦
    congrArg₂ (FDComod.coeff M B) (Subsingleton.elim (α := Fin 1) _ _)
      (Subsingleton.elim (α := Fin 1) _ _)
  refine ⟨FDComod.coeff M B 0 0, hB ▸ FDComod.isComatrix_coeff M B, ?_⟩
  refine (torus_coeff D.torus M B (χ := fun _ ↦ χ) (fun p ↦ ?_) 0 0).trans (if_pos rfl)
  rw [hw, hw']
  exact hv.mem

/-- **Independent characters and the roots span the weights** up to multiples. -/
theorem exists_characters [Module.Finite ℤ X] : ∃ (r : ℕ) (κ : Fin r → H) (χ : Fin r → X),
    (∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a)) ∧
    (∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1) ∧
    (∀ a i, D.P.coroot' i (χ a) = 0) ∧ LinearIndependent ℤ χ ∧ ∀ x : X, ∃ N : ℕ, 0 < N ∧
      N • x ∈ AddSubgroup.closure (Set.range D.P.root ∪ Set.range χ) := by
  obtain ⟨b, -⟩ := RootPairing.exists_base_isPos_of_closed (P := D.P) (S := ∅) (by simp) (by simp)
  let K : Submodule ℤ X := ⨅ i, LinearMap.ker (D.P.coroot' i)
  let B := Module.finBasis ℤ K
  let χ a : X := B a
  have hχ : Submodule.span ℤ (Set.range χ) = K := by
    have h := congrArg (Submodule.map K.subtype) B.span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at h
  have hK (a i) : D.P.coroot' i (χ a) = 0 := (Submodule.mem_iInf _).1 (B a).2 i
  choose κ hκ hκ' using fun a ↦ exists_weightCharacter R (b := b) (χ := χ a) fun i _ ↦ hK a i
  refine ⟨_, κ, χ, hκ, hκ', hK, B.linearIndependent.map' K.subtype K.ker_subtype, fun x ↦ ?_⟩
  choose ω hω hpos h0 using fun i : b.support ↦ b.exists_fundamentalWeight i.2
  obtain ⟨N, hN, z, -, h⟩ := b.exists_nsmul_sub_sum hpos h0 x
  have h1 : N • x - ∑ i, z i • ω i ∈ K := (Submodule.mem_iInf _).2 fun i ↦ b.coroot'_eq_zero h i
  rw [← hχ, ← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure] at h1
  refine ⟨N, hN, ?_⟩
  rw [← sub_add_cancel (N • x) (∑ i, z i • ω i)]
  exact add_mem (AddSubgroup.closure_mono Set.subset_union_right h1)
    (AddSubgroup.closure_mono Set.subset_union_left (sum_mem fun i _ ↦ zsmul_mem (hω i) _))

end HopfAlgebra.CellDatum

end
