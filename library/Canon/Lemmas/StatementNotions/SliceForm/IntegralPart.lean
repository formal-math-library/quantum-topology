/-
Integrality of the logarithmic derivative of an automorphism of a graded Lie algebra.
-/
import Canon.Lemmas.StatementNotions.SliceForm.Degree
import Canon.Lemmas.StatementNotions.SliceForm.Triangular
import Canon.Lemmas.StatementNotions.Transporter.Time

/-!
# The integral part of a logarithmic derivative

Let `M` be an automorphism of a semisimple graded Lie algebra over a field with a valuation ring,
and let a derivation keep the value of every element of the field or increase it.  Then
`M x ↦ ⁅a, M x⁆` is the derivative of `M` for some element `a`, its logarithmic derivative.  This
element is integral up to the image under `M` of an element of negative degree.

## Main results

* `StatementNotions.killingForm_mem`: values of the Killing form at the logarithmic derivative.
* `StatementNotions.exists_repr_sub_mem`: the integral part.
-/

noncomputable section

open LieAlgebra Module TensorProduct

namespace StatementNotions

/-- Some order of a finite set refines the order by degrees. -/
theorem exists_linearOrder_monotone {ι : Type*} [Finite ι] (d : ι → ℤ) :
    ∃ _ : LinearOrder ι, Monotone d := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let : LinearOrder ι := LinearOrder.lift' (fun i => toLex (d i, e i)) fun i j h =>
    e.injective (congrArg (fun p => (ofLex p).2) h)
  exact ⟨this, fun i j h => (Prod.Lex.monotone_fst_ofLex (α := ℤ) (β := Fin n) h :)⟩

variable {k K L ι : Type*} [Field k] [Field K] [Algebra k K] [LieRing L]
  [LieAlgebra k L] [Fintype ι] {b : Basis ι k L} {d : ι → ℤ} {w : ι → k} {y : L}
  (hb : IsGradedEigenbasis b d w y)

include hb

/-- Elements of degree zero act diagonally. -/
theorem IsGradedEigenbasis.repr_lie_eq_zero {i j l : ι} (hi : d i = 0) (hl : l ≠ j) :
    b.repr ⁅b i, b j⁆ l = 0 := by
  by_contra h
  have hy : ⁅y, b i⁆ = 0 := by
    rw [← b.sum_repr y, sum_lie]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [smul_lie]
    by_cases hm : b.repr y m = 0
    · rw [hm, zero_smul]
    · rw [hb.lie_eq_zero m i (hb.degree_of_repr m hm) hi, smul_zero]
  have hrepr : ∀ v, b.repr ⁅y, v⁆ l = w l * b.repr v l := fun v => by
    classical
    conv_lhs => rw [← b.sum_repr v, lie_sum]
    simp [hb.lie_eq, Finsupp.single_apply, mul_comm]
  have h' := congrArg (fun v => b.repr v l) (leibniz_lie y (b i) (b j))
  simp only [hy, zero_lie, zero_add, hb.lie_eq j, lie_smul, map_smul, Finsupp.smul_apply,
    smul_eq_mul, hrepr] at h'
  obtain hlj | ⟨-, hj⟩ := hb.eq_or l j (mul_right_cancel₀ h h')
  · exact hl hlj
  · exact h (by rw [hb.lie_eq_zero i j hi hj, map_zero, Finsupp.zero_apply])

/-- An element without terms of positive degree acts by triangular matrices. -/
theorem IsGradedEigenbasis.eq_or_lt_of_repr_lie {x : K ⊗[k] L}
    (hx : ∀ i, 0 < d i → (b.baseChange K).repr x i = 0) {i j : ι}
    (h : (b.baseChange K).repr ⁅x, b.baseChange K j⁆ i ≠ 0) : i = j ∨ d i < d j := by
  rw [repr_lie_baseChange] at h
  obtain ⟨m, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain rfl : j' = j := by
    by_contra hj
    simp [Ne.symm hj] at h
  have hm := not_lt.1 fun h0 => left_ne_zero_of_mul (left_ne_zero_of_mul h) (hx m h0)
  have hi : b.repr ⁅b m, b j'⁆ i ≠ 0 := fun h0 => right_ne_zero_of_mul h (by rw [h0, map_zero])
  have := hb.degree_eq m j' i hi
  obtain hm | hm := hm.lt_or_eq
  · exact .inr (by omega)
  · exact .inl (by_contra fun hij => hi (hb.repr_lie_eq_zero hm hij))

variable {O : ValuationSubring K} (hO : ∀ x : k, algebraMap k K x ∈ O)
  {D : Derivation k K K} (hD : ∀ x, ∃ u ∈ O, D x = u * x) {M : K ⊗[k] L ≃ₗ⁅K⁆ K ⊗[k] L}
  {a : K ⊗[k] L} (ha : ∀ x : L, derive L D (M (1 ⊗ₜ x)) = ⁅a, M (1 ⊗ₜ x)⁆)

include hO hD ha

/-- **Values of the Killing form at the logarithmic derivative** `a` of `M`: the product of `a` and
`M x` is integral if `M x` is so and `x` has no terms of positive degree. -/
theorem killingForm_mem {x : K ⊗[k] L} (hx : ∀ i, 0 < d i → (b.baseChange K).repr x i = 0)
    (hMx : ∀ i, (b.baseChange K).repr (M x) i ∈ O) : killingForm K (K ⊗[k] L) a (M x) ∈ O := by
  obtain ⟨_, hd⟩ := exists_linearOrder_monotone d
  let B := b.baseChange K
  let f : K ⊗[k] L →ₗ[K] K ⊗[k] L := M.toLinearEquiv
  let f' : K ⊗[k] L →ₗ[K] K ⊗[k] L := M.symm.toLinearEquiv
  have hf : f ∘ₗ f' = LinearMap.id := LinearMap.ext M.apply_symm_apply
  have hA : LinearMap.toMatrix B B f * LinearMap.toMatrix B B f' = 1 := by
    rw [← LinearMap.toMatrix_comp, hf, LinearMap.toMatrix_id]
  have hA' : (LinearMap.toMatrix B B f).map D =
      LinearMap.toMatrix B B (ad K _ a) * LinearMap.toMatrix B B f := by
    rw [← LinearMap.toMatrix_comp]
    ext i j
    rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      Basis.baseChange_apply]
    exact (repr_derive b D _ i).symm.trans (congrArg (fun m => B.repr m i) (ha (b j)))
  have h := trace_map_mul_mem hD hA (X := LinearMap.toMatrix B B (ad K _ (M x))) ?_ ?_
  · rwa [hA', mul_assoc (LinearMap.toMatrix B B (ad K _ a)), hA, mul_one, ← LinearMap.toMatrix_comp,
      ← LinearMap.trace_eq_matrix_trace] at h
  · intro i j
    rw [LinearMap.toMatrix_apply, ad_apply, repr_lie_baseChange]
    refine sum_mem fun m _ => sum_mem fun l _ => mul_mem (mul_mem (hMx m) ?_) (hO _)
    rw [Basis.repr_self_apply]
    split_ifs
    exacts [one_mem O, zero_mem O]
  · have hx' : f' ∘ₗ ad K _ (M x) ∘ₗ f = ad K _ x := LinearMap.ext fun v =>
      (M.symm.map_lie (M x) (M v)).trans (by simp)
    rw [mul_assoc, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, hx']
    intro i j hij
    by_contra h
    rw [LinearMap.toMatrix_apply] at h
    obtain h | h := hb.eq_or_lt_of_repr_lie hx h
    · exact hij.ne h.symm
    · exact (hd hij.le).not_gt h

/-- **The integral part of the logarithmic derivative** of `M`: the derivative is integral up to the
image under `M` of an element of negative degree. -/
theorem exists_repr_sub_mem [CharZero k] [IsKilling k L] :
    ∃ n : K ⊗[k] L, (∀ i, 0 ≤ d i → (b.baseChange K).repr n i = 0) ∧
      ∀ i, (b.baseChange K).repr (a - M n) i ∈ O := by
  obtain ⟨_, hd⟩ := exists_linearOrder_monotone d
  have := Module.Finite.of_basis b
  let B := b.baseChange K
  let κ := killingForm K (K ⊗[k] L)
  let f : K ⊗[k] L →ₗ[K] K ⊗[k] L := M.toLinearEquiv
  let f' : K ⊗[k] L →ₗ[K] K ⊗[k] L := M.symm.toLinearEquiv
  have hf : f ∘ₗ f' = LinearMap.id := LinearMap.ext M.apply_symm_apply
  have hA : LinearMap.toMatrix B B f * LinearMap.toMatrix B B f' = 1 := by
    rw [← LinearMap.toMatrix_comp, hf, LinearMap.toMatrix_id]
  obtain ⟨P, P', T, T', hP, hT', hPT, hPO, hPO', hTt, hTt'⟩ := exists_eq_mul_blockTriangular O hA
  -- a basis over the ring
  let p (i : ι) : K ⊗[k] L := ∑ j, P j i • B j
  have hrepr : ∀ (x : ι → K) j, B.repr (∑ i, x i • B i) j = x j := fun x j => by
    simp [Finsupp.single_apply]
  have hMB : ∀ j, M (B j) = ∑ l, T l j • p l := fun j => by
    have h : M (B j) = ∑ i, (P * T) i j • B i := by
      simp only [← hPT, LinearMap.toMatrix_apply]
      exact (B.sum_repr (M (B j))).symm
    rw [h]
    simp only [p, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have hMp : ∀ i, M (∑ j, T' j i • B j) = p i := fun i => by
    have h : ∀ l, (T * T') l i = if l = i then 1 else 0 := fun l => by rw [hT', Matrix.one_apply]
    simp only [Matrix.mul_apply] at h
    simp only [map_sum, map_smul, hMB, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, mul_comm, h]
  have hpO : ∀ i, d i ≤ 0 → κ a (p i) ∈ O := fun i hi => by
    rw [← hMp]
    refine killingForm_mem hb hO hD ha (fun j hj => ?_) fun j => ?_
    · rw [hrepr]
      exact hTt' (lt_of_not_ge fun h => (hj.trans_le (hd h)).not_ge hi)
    · rw [hMp, hrepr]
      exact hPO j i
  -- the integral part
  let c (i : ι) : K := if d i ≤ 0 then κ a (p i) else 0
  let b' := (killingForm k L).dualBasis (IsKilling.killingForm_nondegenerate k L) b
  let z : K ⊗[k] L := ∑ l, (∑ i, c i * P' i l) • (1 ⊗ₜ b' l)
  have hδ : ∀ l m, κ (1 ⊗ₜ b' l) (B m) = if m = l then 1 else 0 := fun l m => by
    rw [Basis.baseChange_apply, show κ = (killingForm k L).baseChange K from
      LieModule.traceForm_baseChange k L L K, LinearMap.BilinForm.baseChange_tmul,
      LinearMap.BilinForm.apply_dualBasis_left]
    split_ifs <;> simp
  have hzB : ∀ m, κ z (B m) = ∑ i, c i * P' i m := fun m => by
    simp [z, hδ]
  have hzp : ∀ i, κ z (p i) = c i := fun i => by
    have h : ∀ l, (P' * P) l i = if l = i then 1 else 0 := fun l => by
      rw [mul_eq_one_comm.1 hP, Matrix.one_apply]
    simp only [Matrix.mul_apply] at h
    simp only [p, map_sum, map_smul, hzB, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_left_comm (P _ i), ← Finset.mul_sum, mul_comm (P _ i), h]
  have hz : ∀ i, B.repr z i ∈ O := fun i => by
    simp only [z, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply]
    refine sum_mem fun l _ => mul_mem (sum_mem fun j _ => mul_mem ?_ (hPO' j l)) ?_
    · dsimp only [c]
      split_ifs with hj
      exacts [hpO j hj, zero_mem O]
    · rw [Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
      exact hO _
  let n := M.symm (a - z)
  have hn : ∀ j, d j ≤ 0 → κ n (B j) = 0 := fun j hj => by
    rw [← killingForm_of_equiv_apply M, M.apply_symm_apply, hMB, map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    obtain hl | hl := le_or_gt l j
    · rw [map_smul, map_sub, LinearMap.sub_apply, hzp]
      dsimp only [c]
      rw [if_pos ((hd hl).trans hj), sub_self, smul_zero]
    · rw [hTt hl, zero_smul, map_zero]
  refine ⟨n, fun i hi => ?_, fun i => ?_⟩
  · -- the terms of degree at least zero are orthogonal to everything
    let x (i : ι) : K := if 0 ≤ d i then B.repr n i else 0
    have hx : ∀ i, x i ≠ 0 → 0 ≤ d i := fun i h => by
      by_contra hi
      exact h (if_neg hi)
    have hx' : ∀ i, B.repr n i - x i ≠ 0 → d i < 0 := fun i h => by
      by_contra hi
      exact h (by rw [show x i = B.repr n i from if_pos (not_lt.1 hi), sub_self])
    have hB : ∀ {i j}, B.repr (B j) i ≠ 0 → i = j := fun {i j} h => by
      by_contra hij
      exact h (by rw [B.repr_self, Finsupp.single_eq_of_ne hij])
    have hn₀ : ∀ j, κ (∑ i, x i • B i) (B j) = 0 := fun j => by
      obtain hj | hj := le_or_gt (d j) 0
      · have h : κ (n - ∑ i, x i • B i) (B j) = 0 := hb.killingForm_eq_zero fun l m hl hm => by
          obtain rfl := hB hm
          have := hx' l (by rwa [map_sub, Finsupp.sub_apply, hrepr] at hl)
          omega
        rwa [map_sub, LinearMap.sub_apply, hn j hj, zero_sub, neg_eq_zero] at h
      · refine hb.killingForm_eq_zero fun l m hl hm => ?_
        obtain rfl := hB hm
        have := hx l (by rwa [← hrepr x l])
        omega
    have h : κ (1 ⊗ₜ b' i) (∑ i, x i • B i) = B.repr n i := by
      rw [map_sum]
      simp only [map_smul, hδ]
      simp [x, hi]
    rw [← h, LieModule.traceForm_comm, ← B.sum_repr (1 ⊗ₜ b' i), map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hn₀, smul_zero]
  · rw [M.apply_symm_apply, sub_sub_cancel]
    exact hz i

end StatementNotions
