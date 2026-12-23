import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.Frame
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.DominantWeight
import Canon.MainEquivalence.BorelForm
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Fundamental representations

For each simple root a combination of the roots is orthogonal to the other simple coroots and
positive on its own, because the Cartan matrix is invertible over the rational numbers. The
irreducible representation of this highest weight has a basis of weight vectors whose other weights
differ from the highest by sums of simple roots in which the given one occurs.

## Main results

* `RootPairing.Base.exists_fundamentalWeight`
* `HopfAlgebra.CellDatum.exists_fundamentalRep`
-/

noncomputable section

universe u v

open Module

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y} (b : P.Base)
  [Finite ι]

/-- A combination of roots on which the simple coroots vanish is zero. -/
theorem eq_zero_of_forall_coroot'_eq_zero {x : X} (hx : x ∈ P.rootSpan ℤ)
    (h : ∀ j ∈ b.support, P.coroot' j x = 0) : x = 0 := by
  have := Fintype.ofFinite ι
  have h1 (j : ι) : P.coroot' j x = 0 :=
    (Submodule.span_le (p := LinearMap.ker (P.toLinearMap x))).2
      (by rintro _ ⟨j, hj, rfl⟩; exact h j hj) (b.coroot_mem_span_int j)
  refine Submodule.disjoint_def.1 P.disjoint_rootSpan_ker_rootForm x hx
    (LinearMap.mem_ker.2 (LinearMap.ext fun y ↦ ?_))
  rw [P.rootForm_apply_apply, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [h1, zero_mul]

/-- **A multiple of a fundamental weight** is a combination of roots. -/
theorem exists_fundamentalWeight {i : ι} (hi : i ∈ b.support) : ∃ ω : X,
    ω ∈ AddSubgroup.closure (Set.range P.root) ∧ 0 < P.coroot' i ω ∧
      ∀ j ∈ b.support, j ≠ i → P.coroot' j ω = 0 := by
  classical
  let A : Matrix b.support b.support ℤ := .of fun j l ↦ P.coroot' l (P.root j)
  have hsum (v : b.support → ℤ) (l : b.support) :
      P.coroot' l (∑ j, v j • P.root j) = Matrix.vecMul v A l := by
    simp [A, Matrix.vecMul, dotProduct]
  have hA : A.det ≠ 0 := fun h ↦ by
    obtain ⟨v, hv, h0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
    refine hv (funext (Fintype.linearIndependent_iff.1 b.linearIndepOn_root v ?_))
    refine b.eq_zero_of_forall_coroot'_eq_zero (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) fun j hj ↦ ?_
    exact (hsum v ⟨j, hj⟩).trans (congrFun h0 _)
  let i' : b.support := ⟨i, hi⟩
  have hadj (l : b.support) : P.coroot' l (∑ j, A.adjugate i' j • P.root j) =
      A.det * (1 : Matrix b.support b.support ℤ) i' l := by
    rw [hsum, ← Matrix.mul_apply_eq_vecMul, Matrix.adjugate_mul, Matrix.smul_apply, smul_eq_mul]
  refine ⟨A.det • ∑ j, A.adjugate i' j • P.root j, zsmul_mem (sum_mem fun j _ ↦
    zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self _)) _) _, ?_, fun j hj hji ↦ ?_⟩
  · have h := hadj i'
    rw [Matrix.one_apply_eq, mul_one] at h
    rw [map_zsmul, h, smul_eq_mul]
    exact mul_self_pos.2 hA
  · have h := hadj ⟨j, hj⟩
    rw [Matrix.one_apply_ne fun h ↦ hji (congrArg Subtype.val h).symm, mul_zero] at h
    rw [map_zsmul, h, smul_zero]

end RootPairing.Base

namespace RootPairing.Base.WeightRep

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  {k : Type*} [Field k] {b : P.Base} {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : WeightRep k b V} {v : V}

/-- A lowering operator on whose coroot the weight of a singular vector vanishes kills the
vector. -/
theorem IsSimple.f_eq_zero [Fintype ι] [P.IsReduced] (hρ : ρ.IsSimple) {μ : X}
    (hv : ρ.IsSingular μ v) (hv0 : v ≠ 0) {j : b.support} (hj : P.coroot' j μ = 0) :
    ρ.f j v = 0 := by
  by_contra h
  have h1 := (hρ.exists_smul_eq hv hv0 (ν := μ - P.root j) ⟨ρ.f_mem j μ v hv.mem, fun i ↦ ?_⟩ h).1
  · exact P.ne_zero j (by simpa using h1)
  · have h2 := ρ.comm i j μ v hv.mem
    rw [hv.e_eq_zero, map_zero, sub_zero] at h2
    rw [h2]
    split_ifs with hij
    · rw [hij, hj, Int.cast_zero, zero_smul]
    · rfl

/-- If all lowering operators but one kill a vector, then this one occurs in all other words that do
not kill it. -/
theorem mem_of_lowerVec_ne_zero {i : b.support} (h : ∀ j ≠ i, ρ.f j v = 0) :
    ∀ w : List b.support, w ≠ [] → ρ.lowerVec v w ≠ 0 → i ∈ w
  | [], hw, _ => absurd rfl hw
  | [j], _, h0 => by
    by_contra hi
    exact h0 (h j fun hj ↦ hi (by simp [hj]))
  | j :: l :: w, _, h0 => List.mem_cons_of_mem _
    (mem_of_lowerVec_ne_zero h (l :: w) (List.cons_ne_nil _ _) fun h1 ↦ h0 (by
      rw [lowerVec, h1, map_zero]))

/-- A vector and words in the lowering operators that give a basis. -/
theorem exists_basis_lowerVec [FiniteDimensional k V] (hv0 : v ≠ 0) (hv : ρ.lowerSpan v = ⊤) :
    ∃ (n : ℕ) (B : Basis (Fin (n + 1)) k V) (w : Fin (n + 1) → List b.support),
      w 0 = [] ∧ ∀ p, B p = ρ.lowerVec v (w p) := by
  obtain ⟨S, -, hS, hspan, hli⟩ := exists_linearIndepOn_extension (K := k) (v := ρ.lowerVec v)
    (s := {[]}) (t := Set.univ) (by simpa [lowerVec] using hv0) (Set.subset_univ _)
  let B := Basis.mk hli (by
    rw [← hv, lowerSpan, Submodule.span_le, ← Set.image_univ]
    rwa [Set.range_comp', Subtype.range_coe])
  have := Module.Finite.finite_basis B
  have := Fintype.ofFinite S
  let x : S := ⟨[], hS rfl⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos_iff.2 ⟨x⟩)
  let e := Fintype.equivFinOfCardEq hn
  let e' := e.trans (Equiv.swap (e x) 0)
  refine ⟨n, B.reindex e', fun p ↦ e'.symm p, ?_, fun p ↦ ?_⟩
  · exact congrArg Subtype.val (e'.symm_apply_eq.2 (Equiv.swap_apply_left _ _).symm : _ = x)
  · exact (B.reindex_apply e' p).trans (Basis.mk_apply ..)

end RootPairing.Base.WeightRep

namespace HopfAlgebra.CellDatum

variable {k H X Y : Type u} {ι : Type v} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [AddCommGroup Y]

/-- The torus is diagonal in a basis of weight vectors. -/
theorem torus_coeff (τ : H →ₐc[k] AddMonoidAlgebra k X) (M : FDComod k H) {n : ℕ}
    (B : Basis (Fin n) k M) {χ : Fin n → X} (hB : ∀ p, B p ∈ FDComod.weightSpace τ M (χ p))
    (p q : Fin n) : τ (FDComod.coeff M B p q) =
      if p = q then AddMonoidAlgebra.single (χ p) 1 else 0 := by
  have h := hB q
  rw [FDComod.mem_weightSpace, FDComod.coact_basis M B] at h
  have h' := congrArg (FDComod.coordTensor B (AddMonoidAlgebra k X) p) h
  simp only [map_sum, LinearMap.lTensor_tmul, FDComod.coordTensor_basis_tmul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at h'
  refine Eq.trans h' ?_
  split_ifs with hpq
  · subst hpq
    simp
  · simp

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ X] [Finite ι]

/-- **Fundamental representations exist.** -/
theorem exists_fundamentalRep (D : CellDatum k H ι X Y) [D.P.IsReduced]
    (F : RootDecomposition D.torus D.P) (b : D.P.Base) {i : ι} (hi : i ∈ b.support) :
    ∃ n, Nonempty (D.FundamentalRep b i n) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨ω, hω, hi0, hj0⟩ := b.exists_fundamentalWeight hi
  obtain ⟨T, -⟩ := F.exists_triangularFrame b (fun i => F.rootVec i) (fun i l => F.lie_torus l i)
    fun i => F.rootVec_ne_zero i
  obtain ⟨M, hM, v, hv, hv0⟩ := TriangularFrame.exists_simple_of_dominant (F := T) (l := ω)
    fun j hj ↦ by
      rcases eq_or_ne j i with rfl | h
      · exact hi0.le
      · exact (hj0 j hj h).ge
  have hsimple := TriangularFrame.simple_iff_isSimple (F := T).1 hM
  obtain ⟨n, B, w, hw0, hw⟩ :=
    RootPairing.Base.WeightRep.exists_basis_lowerVec hv0 (hsimple.lowerSpan_eq_top hv hv0)
  have h0 : ω - b.rootSum (w 0) = ω := by rw [hw0, RootPairing.Base.rootSum_nil, sub_zero]
  refine ⟨n, ⟨⟨FDComod.coeff M B, fun p ↦ ω - b.rootSum (w p), FDComod.isComatrix_coeff M B,
    torus_coeff D.torus M B fun p ↦ ?_, ?_, fun j hj hji ↦ ?_, fun p hp ↦ ?_, ⟨1, one_pos, ?_⟩⟩⟩⟩
  · rw [hw]
    exact (T.weightRep M).lowerVec_mem hv.mem (w p)
  · rwa [h0]
  · rw [h0, hj0 j hj hji]
  · have h1 : (⟨i, hi⟩ : b.support) ∈ w p := by
      refine RootPairing.Base.WeightRep.mem_of_lowerVec_ne_zero (fun j hj ↦
        hsimple.f_eq_zero hv hv0 (hj0 j j.2 fun h ↦ hj (Subtype.ext h))) (w p) (fun h ↦ hp ?_)
        (hw p ▸ B.ne_zero p)
      exact B.injective (by rw [hw, hw, h, hw0])
    let m (j : ι) : ℕ := if h : j ∈ b.support then (w p).count ⟨j, h⟩ else 0
    have hm (j : b.support) : m j = (w p).count j := dif_pos j.2
    refine ⟨m, (List.count_pos_iff.2 h1).trans_eq (hm ⟨i, hi⟩).symm, ?_⟩
    rw [h0, sub_add_eq_add_sub, eq_sub_iff_add_eq, add_right_inj, b.rootSum_eq_sum_count,
      ← Finset.sum_coe_sort b.support]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [natCast_zsmul, hm]
  · rwa [h0, one_smul]

end HopfAlgebra.CellDatum

end
