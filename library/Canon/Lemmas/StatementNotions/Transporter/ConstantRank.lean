/-
Linear equations with coefficients of constant rank.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.KernelLift
import Canon.Lemmas.StatementNotions.Transporter.Value
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Linear equations of constant rank

Let `M` be a matrix of polynomial functions on a vector space over an algebraically closed field, of
one rank at all points.  If the value of a vector of functions lies at every point in the range of
`M`, this vector is the image of a vector of functions.

## Main results

* `StatementNotions.eq_top_of_forall_exists_ne_zero`: the Nullstellensatz.
* `StatementNotions.exists_mulVec_eq`: the solution.
-/

open FurtherTheory.GinzburgKazhdan Matrix Module TensorProduct

namespace StatementNotions

variable {K V m n : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype n]

/-- The value of a product is the product of the values. -/
theorem evalAt_comp_mulVec (v : V) (A : Matrix m n (FunctionRing K V)) (y : n → FunctionRing K V) :
    evalAt v ∘ (A *ᵥ y) = A.map (evalAt v) *ᵥ (evalAt v ∘ y) :=
  comp_mulVec (evalAt v).toRingHom A y

variable [FiniteDimensional K V]

/-- The points of the ring of polynomial functions are those of the space. -/
theorem exists_eq_evalAt (x : FunctionRing K V →ₐ[K] K) : ∃ v : V, x = evalAt v := by
  refine ⟨(evalEquiv K V).symm (x.toLinearMap ∘ₗ FunctionRing.linear K V),
    AlgHom.ext_of_adjoin_eq_top FunctionRing.adjoin_range_linear ?_⟩
  rintro _ ⟨l, rfl⟩
  rw [evalAt_linear, apply_evalEquiv_symm_apply]
  rfl

variable [IsAlgClosed K]

/-- An ideal of polynomial functions without a common zero contains all of them. -/
theorem eq_top_of_forall_exists_ne_zero {I : Ideal (FunctionRing K V)}
    (hI : ∀ v, ∃ p ∈ I, evalAt v p ≠ 0) : I = ⊤ := by
  by_contra h
  obtain ⟨m, hm, hIm⟩ := I.exists_le_maximal h
  have := IsAlgClosed.instInfinite (K := K)
  have : Algebra.FiniteType K (FunctionRing K V) :=
    .equiv inferInstance (FunctionRing.coordEquiv (finBasis K V))
  let _ := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (FunctionRing K V ⧸ m)
  let e := AlgEquiv.ofBijective (Algebra.ofId K (FunctionRing K V ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  obtain ⟨v, hv⟩ := exists_eq_evalAt ((e.symm : _ →ₐ[K] K).comp (Ideal.Quotient.mkₐ K m))
  obtain ⟨p, hp, hpv⟩ := hI v
  rw [← hv] at hpv
  exact hpv (by simp [Ideal.Quotient.eq_zero_iff_mem.2 (hIm hp)])

/-- **Linear equations of constant rank.**  If a matrix of polynomial functions has one rank at all
points, a vector of functions that lies in its range at every point is the image of a vector of
functions. -/
theorem exists_mulVec_eq [Fintype m] {M : Matrix m n (FunctionRing K V)}
    (hM : ∀ v w : V, (M.map (evalAt v)).rank ≤ (M.map (evalAt w)).rank) {b : m → FunctionRing K V}
    (hb : ∀ v, ∃ c, M.map (evalAt v) *ᵥ c = evalAt v ∘ b) : ∃ c, M *ᵥ c = b := by
  classical
  have := IsAlgClosed.instInfinite (K := K)
  let I : Ideal (FunctionRing K V) :=
    { carrier := {d | ∃ c, M *ᵥ c = d • b}
      add_mem' := by
        rintro d d' ⟨c, hc⟩ ⟨c', hc'⟩
        exact ⟨c + c', by rw [mulVec_add, hc, hc', add_smul]⟩
      zero_mem' := ⟨0, by rw [mulVec_zero, zero_smul]⟩
      smul_mem' := by
        rintro a d ⟨c, hc⟩
        exact ⟨a • c, by rw [mulVec_smul, hc, smul_eq_mul, mul_smul]⟩ }
  have hI : I = ⊤ := eq_top_of_forall_exists_ne_zero fun w ↦ by
    obtain ⟨P, R, hPR⟩ := exists_mul_mul_eq_one (M.map (evalAt w))
    let P' := P.map (algebraMap K (FunctionRing K V))
    let R' := R.map (algebraMap K (FunctionRing K V))
    have hP (v : V) : P'.map (evalAt v) = P := by ext; simp [P']
    have hR (v : V) : R'.map (evalAt v) = R := by ext; simp [R']
    have hN (v : V) : (P' * M * R').map (evalAt v) = P * M.map (evalAt v) * R := by
      rw [Matrix.map_mul, Matrix.map_mul, hP, hR]
    have hd (v : V) : evalAt v (P' * M * R').det = (P * M.map (evalAt v) * R).det := by
      rw [← hN, AlgHom.map_det]
      rfl
    have hd1 : evalAt w (P' * M * R').det ≠ 0 := by
      rw [hd, hPR, det_one]
      exact one_ne_zero
    refine ⟨_, ⟨R' *ᵥ ((P' * M * R').adjugate *ᵥ (P' *ᵥ b)), funext fun i ↦ ?_⟩, hd1⟩
    refine mul_left_cancel₀ (a := (P' * M * R').det) (fun h ↦ hd1 (by rw [h, map_zero]))
      (ext_evalAt fun v ↦ ?_)
    rw [map_mul, map_mul]
    rcases eq_or_ne (evalAt v (P' * M * R').det) 0 with h0 | h0
    · rw [h0, zero_mul, zero_mul]
    congr 1
    obtain ⟨z, hz⟩ := hb v
    have h := mulVec_correctedVector P (M.map (evalAt v)) R (hd v ▸ h0) (by simpa using hM v w) z
    have ha : (P' * M * R').adjugate.map (evalAt v) = (P * M.map (evalAt v) * R).adjugate := by
      rw [← hN]
      exact (evalAt v).map_adjugate _
    rw [correctedVector, hz, mulVec_sub, mulVec_smul, hz, ← hd, ← ha, sub_eq_zero, ← hR v,
      ← hP v, ← evalAt_comp_mulVec, ← evalAt_comp_mulVec, ← evalAt_comp_mulVec,
      ← evalAt_comp_mulVec] at h
    exact (congrFun h i).symm.trans (map_mul (evalAt v) _ _).symm
  obtain ⟨c, hc⟩ : 1 ∈ I := hI ▸ Submodule.mem_top
  exact ⟨c, by rw [hc, one_smul]⟩

section Operator

variable {L : Type*} [AddCommGroup L] [Module K L]
  {T : FunctionRing K V ⊗[K] L →ₗ[FunctionRing K V] FunctionRing K V ⊗[K] L}

omit [FiniteDimensional K V] [IsAlgClosed K] in
/-- The matrix of a value is the value of the matrix. -/
theorem map_evalAt_toMatrix [DecidableEq n] (b : Basis n K L) {v : V} {T' : End K L}
    (h : ∀ w, valueAt v (T w) = T' (valueAt v w)) :
    (LinearMap.toMatrix (b.baseChange _) (b.baseChange _) T).map (evalAt v) =
      LinearMap.toMatrix b b T' := by
  ext i j
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, ← repr_valueAt, h,
    Basis.baseChange_apply, valueAt_tmul, map_one, one_smul]

/-- **Linear equations of constant rank** for a linear operator on polynomial maps. -/
theorem exists_apply_eq [FiniteDimensional K L] {T' : V → End K L}
    (hT : ∀ v w, valueAt v (T w) = T' v (valueAt v w))
    (hT' : ∀ v w, finrank K (LinearMap.range (T' v)) ≤ finrank K (LinearMap.range (T' w)))
    {b : FunctionRing K V ⊗[K] L} (hb : ∀ v, valueAt v b ∈ LinearMap.range (T' v)) :
    ∃ a, T a = b := by
  classical
  let B := finBasis K L
  have h (v : V) := map_evalAt_toMatrix B (hT v)
  obtain ⟨c, hc⟩ := exists_mulVec_eq
    (M := LinearMap.toMatrix (B.baseChange (FunctionRing K V)) (B.baseChange _) T)
    (b := (B.baseChange (FunctionRing K V)).repr b)
    (fun v w ↦ by
      rw [h, h, rank_eq_finrank_range_toLin _ B B, rank_eq_finrank_range_toLin _ B B,
        toLin_toMatrix, toLin_toMatrix]
      exact hT' v w)
    fun v ↦ (hb v).imp' (fun x ↦ B.repr x) fun x hx ↦ by
      rw [h, LinearMap.toMatrix_mulVec_repr, hx]
      exact funext (repr_valueAt B v b)
  obtain ⟨a, rfl⟩ := (B.baseChange (FunctionRing K V)).equivFun.surjective c
  refine ⟨a, (B.baseChange (FunctionRing K V)).ext_elem fun i ↦ ?_⟩
  rw [← hc]
  exact (congrFun (LinearMap.toMatrix_mulVec_repr _ _ T a) i).symm

end Operator

end StatementNotions
