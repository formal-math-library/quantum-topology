import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.Frame
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.DominantWeight
import Canon.Lemmas.LanglandsStatement.WeightParity
import Canon.Lemmas.MainEquivalence.Regular.HighestWeightPowers

/-!
# A representation that tests regularity

The sum of a generating representation and the irreducible one whose highest weight is a large
multiple of the sum of the positive roots tests whether nilpotent tangent vectors are regular.

## Main results

* `FDComod.exists_basis_weights`, `FDComod.exists_isComatrix_weights`: bases of weight vectors.
* `HopfAlgebra.WeightRep.exists_sum`: sums of representations with weight bases.
* `HopfAlgebra.RootDecomposition.nonempty_regularityTest`
-/

noncomputable section

open Module RootPairing
open scoped TensorProduct

universe u

/-- A representation has a basis in which a torus is diagonal. -/
theorem FDComod.exists_basis_weights {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    {X : Type*} [AddCommGroup X] (T : H →ₐc[k] AddMonoidAlgebra k X) (M : FDComod k H) :
    ∃ (d : ℕ) (e : (Σ μ, Fin (finrank k (weightSpace T M μ))) ≃ Fin d) (b : Basis (Fin d) k M),
      ∀ i j, T (coeff M b i j) = if i = j then AddMonoidAlgebra.single (e.symm i).1 1 else 0 := by
  classical
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_weightSpace T M) (iSup_weightSpace T M)
  let b₀ := hint.collectedBasis fun χ ↦ finBasis k _
  have := Module.Finite.finite_basis b₀
  have := Fintype.ofFinite (Σ μ, Fin (finrank k (weightSpace T M μ)))
  let e := Fintype.equivFin (Σ μ, Fin (finrank k (weightSpace T M μ)))
  let b := b₀.reindex e
  refine ⟨_, e, b, fun i j ↦ ?_⟩
  have hmem : b j ∈ weightSpace T M (e.symm j).1 := by
    rw [Basis.reindex_apply]
    exact hint.collectedBasis_mem _ (e.symm j)
  rw [mem_weightSpace, coact_basis M b] at hmem
  have h := congrArg (coordTensor b (AddMonoidAlgebra k X) i) hmem
  simp only [map_sum, LinearMap.lTensor_tmul, coordTensor_basis_tmul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at h
  change T.toCoalgHom (coeff M b i j) = _
  split_ifs with hij
  · subst hij
    simpa using h
  · simpa [hij] using h

/-- A representation has a matrix of coefficients that is diagonal on a torus. -/
theorem FDComod.exists_isComatrix_weights {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {X : Type*} [AddCommGroup X] (T : H →ₐc[k] AddMonoidAlgebra k X) (M : FDComod k H) :
    ∃ (d : ℕ) (e : (Σ μ, Fin (finrank k (weightSpace T M μ))) ≃ Fin d) (c : Fin d → Fin d → H),
      IsComatrix (k := k) c ∧
        ∀ i j, T (c i j) = if i = j then AddMonoidAlgebra.single (e.symm i).1 1 else 0 :=
  let ⟨d, e, b, h⟩ := exists_basis_weights T M
  ⟨d, e, _, isComatrix_coeff M b, h⟩

namespace HopfAlgebra

/-- The sum of a representation whose coefficients generate with another one. -/
theorem WeightRep.exists_sum {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {X : Type*}
    [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {n d : ℕ} (V : WeightRep T n)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ V.c p.1 p.2) = ⊤)
    {c : Fin d → Fin d → H} (hc : FDComod.IsComatrix (k := k) c) {χ : Fin d → X}
    (hχ : ∀ i j, T (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0) :
    ∃ W : WeightRep T (d + n),
      Algebra.adjoin k (Set.range fun p : Fin (d + n) × Fin (d + n) ↦ W.c p.1 p.2) = ⊤ ∧
        ∀ i, W.χ (finSumFinEquiv i) = Sum.elim χ V.χ i := by
  let e : Fin d ⊕ Fin n ≃ Fin (d + n) := finSumFinEquiv
  let M : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) H :=
    Matrix.fromBlocks (Matrix.of c) 0 0 (Matrix.of V.c)
  let c' (i j : Fin (d + n)) : H := M (e.symm i) (e.symm j)
  have htop : Algebra.adjoin k (Set.range fun p : Fin (d + n) × Fin (d + n) ↦ c' p.1 p.2) = ⊤ := by
    refine eq_top_iff.2 (hV.ge.trans (Algebra.adjoin_mono ?_))
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact ⟨(e (.inr i), e (.inr j)), by simp [c', M]⟩
  refine ⟨⟨c', fun i ↦ Sum.elim χ V.χ (e.symm i), ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩,
    top_le_iff.1 (htop.ge.trans (Algebra.adjoin_mono Set.subset_union_left)), fun i j ↦ ?_⟩, htop,
    fun i ↦ congrArg (Sum.elim χ V.χ) (e.symm_apply_apply i)⟩
  · rw [← e.sum_comp, Fintype.sum_sum_type]
    simp only [c', Equiv.symm_apply_apply]
    rcases e.symm i with p | p <;> rcases e.symm j with q | q <;> simp [M, hc.1, V.isComatrix.1]
  · simp only [c', ← e.symm.injective.eq_iff (a := i) (b := j)]
    rcases e.symm i with p | p <;> rcases e.symm j with q | q <;> simp [M, hc.2, V.isComatrix.2]
  · simp only [c', ← e.symm.injective.eq_iff (a := i) (b := j)]
    rcases e.symm i with p | p <;> rcases e.symm j with q | q <;> simp [M, hχ, V.torus_c]

/-- The level is the height of weights. -/
theorem CellDatum.level_eq_height {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {ι Y : Type*} [AddCommGroup Λ] [AddCommGroup Y] [Fintype ι] (D : CellDatum k H ι Λ Y)
    [D.P.IsReduced] (b : D.P.Base) (x : Λ) : D.level b x = Base.WeightRep.height b x := by
  classical
  change D.P.toLinearMap x _ = D.P.toLinearMap x _
  congr 1
  rw [finsum_eq_sum_of_fintype, Base.twoRho, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finsum_eq_if]
  exact if_congr (b.isPos_flip_iff i).symm rfl rfl

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι : Type*} {Y : Type u}
  [AddCommGroup Λ] [AddCommGroup Y] [Fintype ι] [IsAlgClosed k] [CharZero k]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Module.Finite ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced]

/-- There is a generating representation with one highest weight, which is regular. -/
theorem RootDecomposition.exists_weightRep_level_lt [Nonempty ι] (F : RootDecomposition D.torus D.P)
    (b : D.P.Base) : ∃ (n : ℕ) (V : WeightRep D.torus n) (t : Fin n),
      Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ V.c p.1 p.2) = ⊤ ∧
        (∀ q, q ≠ t → V.level b q < V.level b t) ∧ ∀ i, b.IsPos i → 0 < D.P.coroot' i (V.χ t) := by
  classical
  have : IsReflexive ℤ Λ := .of_isPerfPair D.P.toLinearMap
  have : IsTorsionFree ℤ Λ := inferInstance
  obtain ⟨T, -⟩ := F.exists_triangularFrame b (fun i ↦ F.rootVec i) (fun i l ↦ F.lie_torus l i)
    fun i ↦ F.rootVec_ne_zero i
  have hρ (i : ι) (hi : b.IsPos i) : 0 < D.P.coroot' i b.twoRho := by
    obtain ⟨m, hm, h⟩ := b.exists_sum_toLinearMap_coroot_eq_two_mul hi
    have h1 : D.P.coroot' i b.twoRho = 2 * m := h
    omega
  have hρ' : 0 < D.level b b.twoRho := by
    rw [Base.twoRho, map_sum]
    refine Finset.sum_pos (fun i hi ↦ ?_) ?_
    · rw [D.level_root]
      have : 0 < b.height i := (Finset.mem_filter.1 hi).2
      omega
    · let := D.P.indexNeg
      obtain ⟨i⟩ := ‹Nonempty ι›
      by_cases hi : b.IsPos i
      · exact ⟨i, by simpa using hi⟩
      · exact ⟨-i, by simpa using (Base.IsPos.neg_iff_not b i).2 hi⟩
  obtain ⟨n, -, V, hV⟩ := exists_weightRep D.torus
  obtain ⟨B, hB⟩ := Finite.exists_le (V.level b)
  let l : Λ := (B.toNat + 1) • b.twoRho
  have hl : B < D.level b l := by
    rw [map_nsmul, nsmul_eq_mul]
    push_cast
    have := Int.self_le_toNat B
    nlinarith
  have hl' (i : ι) (hi : b.IsPos i) : 0 < D.P.coroot' i l := by
    rw [map_nsmul, nsmul_eq_mul]
    exact mul_pos (by positivity) (hρ i hi)
  obtain ⟨N, hN, x, hx, hx0⟩ := TriangularFrame.exists_simple_of_dominant (F := T) (l := l)
    fun i hi ↦ (hl' i (b.isPos_of_mem_support hi)).le
  replace hN := (TriangularFrame.simple_iff_isSimple (F := T)).1 hN
  have hrank : finrank k (FDComod.weightSpace D.torus N l) = 1 := by
    have h : FDComod.weightSpace D.torus N l = Submodule.span k {x} := by
      refine le_antisymm (fun y hy ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hx.mem)
      rcases Base.WeightRep.lowerSpan_component hx.mem le_rfl
        (hN.lowerSpan_eq_top hx hx0 ▸ Submodule.mem_top : y ∈ _) hy with rfl | ⟨-, h⟩
      exacts [zero_mem _, h]
    rw [h, finrank_span_singleton hx0]
  obtain ⟨d, e, c, hc, hχ⟩ := FDComod.exists_isComatrix_weights D.torus N
  obtain ⟨W, hW, hWχ⟩ := V.exists_sum hV hc hχ
  refine ⟨_, W, finSumFinEquiv (.inl (e ⟨l, 0, by omega⟩)), hW, fun q hq ↦ ?_, ?_⟩
  · obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective q
    rw [WeightRep.level, WeightRep.level, hWχ, hWχ]
    rcases q with q | q
    · obtain ⟨⟨μ, s⟩, rfl⟩ := e.surjective q
      simp only [Sum.elim_inl, Equiv.symm_apply_apply, D.level_eq_height]
      have hs := s.2
      refine hN.height_lt hx hx0 (fun h ↦ ?_) fun h ↦ hq ?_
      · have h0 : finrank k (FDComod.weightSpace D.torus N μ) = 0 := by
          rw [show FDComod.weightSpace D.torus N μ = ⊥ from h, finrank_bot]
        omega
      · subst h
        exact congrArg (fun r ↦ finSumFinEquiv (.inl (e ⟨l, r⟩))) (Fin.ext (by omega))
    · simp only [Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply]
      exact (hB q).trans_lt hl
  · simpa only [hWχ, Sum.elim_inl, Equiv.symm_apply_apply] using hl'

/-- **There is a representation that tests regularity.** -/
theorem RootDecomposition.nonempty_regularityTest [Nonempty ι] (F : RootDecomposition D.torus D.P)
    (b : D.P.Base) : Nonempty (RegularityTest D b) := by
  obtain ⟨n, V, t, hV, ht, hpos⟩ := F.exists_weightRep_level_lt b
  exact V.nonempty_regularityTest hV ht hpos

end HopfAlgebra
