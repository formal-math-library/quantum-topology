import Canon.Lemmas.PerronFrobenius.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The Perron root as the largest nonnegative eigenvalue of an endomorphism

Let `f` be an endomorphism of a real vector space `V` whose matrix `M` in a finite basis `e`
has entries `≥ 0`.  The results of `Canon.Lemmas.PerronFrobenius.Basic` are restated for the set
of eigenvalues of `f` in the sense of `Module.End.HasEigenvalue`:

* `isGreatest_eigenvalues`: `perronRoot M` is the greatest element of the set of nonnegative
  eigenvalues of `f`;
* `sSup_eigenvalues_eq_perronRoot`: hence it is the supremum of that set.

For a matrix `B` with entries `> 0` the Perron root is a simple eigenvalue:

* `mulVec_eq_of_mulVec_mulVec_eq`: its generalised eigenspace is its eigenspace;
* `rootMultiplicity_charpoly_perronRoot`: it is a simple root of the characteristic polynomial.
-/

open Module Matrix

namespace PerronFrobenius

variable {n : Type*} [Fintype n] [DecidableEq n] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A real number is an eigenvalue of an endomorphism `f` if and only if the matrix of `f` in a
finite basis has a nonzero eigenvector for it. -/
theorem hasEigenvalue_iff_exists_mulVec (e : Basis n ℝ V) (f : V →ₗ[ℝ] V) (μ : ℝ) :
    Module.End.HasEigenvalue f μ ↔
      ∃ z : n → ℝ, z ≠ 0 ∧ LinearMap.toMatrix e e f *ᵥ z = μ • z := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    refine ⟨e.equivFun v, fun h0 => hv.2 (e.equivFun.map_eq_zero_iff.1 h0), ?_⟩
    have h1 : f v = μ • v := hv.apply_eq_smul
    have h2 := LinearMap.toMatrix_mulVec_repr e e f v
    rw [h1] at h2
    funext i
    have h3 := congrFun h2 i
    simpa using h3
  · rintro ⟨z, hz, h⟩
    set v : V := e.equivFun.symm z with hv
    have hz' : e.equivFun v = z := e.equivFun.apply_symm_apply z
    have hrepr : (e.repr v : n → ℝ) = z := by
      rw [← Basis.equivFun_apply]
      exact hz'
    have hv0 : v ≠ 0 := fun h0 => hz (by rw [← hz', h0, map_zero])
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv0⟩
    rw [Module.End.mem_eigenspace_iff]
    apply e.equivFun.injective
    rw [map_smul, hz']
    have h2 := LinearMap.toMatrix_mulVec_repr e e f v
    rw [hrepr, h] at h2
    rw [Basis.equivFun_apply]
    exact h2.symm

/-- **Frobenius–Perron theorem for endomorphisms.**  If the matrix `M` of an endomorphism `f` of
a real vector space in a finite nonempty basis has entries `≥ 0`, then `perronRoot M` is the
greatest nonnegative eigenvalue of `f`. -/
theorem isGreatest_eigenvalues [Nonempty n] (e : Basis n ℝ V) (f : V →ₗ[ℝ] V)
    (hf : ∀ i j, 0 ≤ LinearMap.toMatrix e e f i j) :
    IsGreatest {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue f r}
      (perronRoot (LinearMap.toMatrix e e f)) := by
  refine ⟨⟨perronRoot_nonneg hf, ?_⟩, ?_⟩
  · rw [hasEigenvalue_iff_exists_mulVec e]
    obtain ⟨x, hx, hxeq⟩ := exists_eigenvector_mem_stdSimplex hf
    obtain ⟨j₀, hj₀⟩ := exists_pos_of_mem_stdSimplex hx
    exact ⟨x, Function.ne_iff.mpr ⟨j₀, hj₀.ne'⟩, hxeq⟩
  · rintro r ⟨-, hr⟩
    rw [hasEigenvalue_iff_exists_mulVec e] at hr
    obtain ⟨z, hz, hzeq⟩ := hr
    exact (le_abs_self r).trans (abs_le_perronRoot hf hz hzeq)

/-- The supremum of the nonnegative eigenvalues of an endomorphism whose matrix `M` in a finite
nonempty basis has entries `≥ 0` is `perronRoot M`. -/
theorem sSup_eigenvalues_eq_perronRoot [Nonempty n] (e : Basis n ℝ V) (f : V →ₗ[ℝ] V)
    (hf : ∀ i j, 0 ≤ LinearMap.toMatrix e e f i j) :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue f r} = perronRoot (LinearMap.toMatrix e e f) :=
  (isGreatest_eigenvalues e f hf).csSup_eq

omit [DecidableEq n] in
/-- For a real square matrix `B` with entries `> 0`, a vector `w` such that
`B *ᵥ w - perronRoot B • w` is an eigenvector of eigenvalue `perronRoot B` or zero is itself an
eigenvector of eigenvalue `perronRoot B` or zero: the generalised eigenspace of the Perron root
is its eigenspace. -/
theorem mulVec_eq_of_mulVec_mulVec_eq [Nonempty n] {B : Matrix n n ℝ} (hB : ∀ i j, 0 < B i j)
    {w : n → ℝ}
    (h : B *ᵥ (B *ᵥ w - perronRoot B • w) = perronRoot B • (B *ᵥ w - perronRoot B • w)) :
    B *ᵥ w = perronRoot B • w := by
  obtain ⟨v, -, hv, hveq, -⟩ := exists_pos_eigenvector hB
  obtain ⟨u, -, hu, hueq, -⟩ := exists_pos_eigenvector (B := Bᵀ) fun i j => hB j i
  rw [perronRoot_transpose fun i j => (hB i j).le] at hueq
  obtain ⟨c, hc⟩ := eigenvector_unique hB hv hveq h
  have h1 : u ⬝ᵥ (B *ᵥ w - perronRoot B • w) = 0 := by
    rw [dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose, hueq, smul_dotProduct,
      dotProduct_smul, sub_self]
  have h2 : 0 < u ⬝ᵥ v :=
    Finset.sum_pos (fun i _ => mul_pos (hu i) (hv i)) Finset.univ_nonempty
  rw [hc, dotProduct_smul, smul_eq_mul] at h1
  have hc0 : c = 0 := by
    rcases mul_eq_zero.1 h1 with h3 | h3
    · exact h3
    · exact absurd h3 h2.ne'
  rw [hc0, zero_smul] at hc
  exact sub_eq_zero.1 hc

/-- **Frobenius–Perron theorem, part (2), simplicity.**  The Perron root of a real square matrix
with entries `> 0` is a simple root of its characteristic polynomial. -/
theorem rootMultiplicity_charpoly_perronRoot [Nonempty n] {B : Matrix n n ℝ}
    (hB : ∀ i j, 0 < B i j) : B.charpoly.rootMultiplicity (perronRoot B) = 1 := by
  obtain ⟨v, -, hv, hveq, -⟩ := exists_pos_eigenvector hB
  have hv0 : v ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty n›
    exact Function.ne_iff.mpr ⟨i, (hv i).ne'⟩
  rw [← Matrix.charpoly_mulVecLin B, ← LinearMap.finrank_maxGenEigenspace_eq]
  have key : ∀ k : ℕ, ∀ w : n → ℝ,
      ((B.mulVecLin - perronRoot B • (1 : Module.End ℝ (n → ℝ))) ^ (k + 1)) w = 0 →
        B *ᵥ w = perronRoot B • w := by
    intro k
    induction k with
    | zero =>
      intro w hw
      rw [zero_add, pow_one] at hw
      exact sub_eq_zero.1 hw
    | succ k ih =>
      intro w hw
      rw [pow_succ, Module.End.mul_apply] at hw
      exact mulVec_eq_of_mulVec_mulVec_eq hB (ih _ hw)
  have hspan : Module.End.maxGenEigenspace B.mulVecLin (perronRoot B) = Submodule.span ℝ {v} := by
    apply le_antisymm
    · intro w hw
      rw [Module.End.mem_maxGenEigenspace] at hw
      obtain ⟨k, hk⟩ := hw
      have hk' : ((B.mulVecLin - perronRoot B • (1 : Module.End ℝ (n → ℝ))) ^ (k + 1)) w = 0 := by
        rw [pow_succ', Module.End.mul_apply, hk, map_zero]
      obtain ⟨c, hc⟩ := eigenvector_unique hB hv hveq (key k w hk')
      rw [hc]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_maxGenEigenspace]
      refine ⟨1, ?_⟩
      rw [pow_one]
      exact sub_eq_zero.2 hveq
  rw [hspan, finrank_span_singleton hv0]

end PerronFrobenius
