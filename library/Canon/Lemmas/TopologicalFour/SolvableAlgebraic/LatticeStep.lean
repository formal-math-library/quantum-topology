/-
A rational half dimensional isotropic subspace of a Seifert form makes a knot algebraically slice.
-/
import Canon.Knot.AlgebraicallySlice
import Canon.Lemmas.AlgebraicConcordance.WitnessLattice
import Canon.Lemmas.Knot.Blanchfield.SeifertMatrix
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# From rational subspaces to integral metabolisers

A rational subspace on which a Seifert form vanishes is isotropic for the unimodular skew form
`S - Sᵀ`, so it has at most half the dimension.  If it has at least half, its lattice points form
a direct summand of half the rank.

## Main results

* `TopologicalFour.SolvableAlgebraic.two_mul_finrank_le`: isotropic subspaces are at most half.
* `TopologicalFour.SolvableAlgebraic.isAlgebraicallySlice_of_rat`: the lattice step.
-/

open Module Matrix Metric
open scoped Manifold

namespace TopologicalFour.SolvableAlgebraic

/-- A subspace on which a nonsingular matrix vanishes has at most half the dimension. -/
theorem two_mul_finrank_le {K : Type*} [Field K] {r : ℕ} {A : Matrix (Fin r) (Fin r) K}
    (hA : A.det ≠ 0) {P : Submodule K (Fin r → K)} (h : ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ A *ᵥ y = 0) :
    2 * finrank K P ≤ r := by
  set B : LinearMap.BilinForm K (Fin r → K) := Matrix.toBilin' A
  have hle : P ≤ B.orthogonal P := fun x hx y hy =>
    (Matrix.toBilin'_apply' A y x).trans (h y hy x hx)
  have h1 := Submodule.finrank_mono hle
  rw [LinearMap.BilinForm.finrank_orthogonal
    ((LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero).2 hA) P,
    finrank_fin_fun] at h1
  have h2 := Submodule.finrank_le P
  rw [finrank_fin_fun] at h2
  omega

/-- A saturated submodule of a lattice is a direct summand. -/
theorem exists_isCompl_of_saturated {ι : Type*} [Fintype ι] (M : Submodule ℤ (ι → ℤ))
    (hsat : ∀ (c : ℤ) (x : ι → ℤ), c ≠ 0 → c • x ∈ M → x ∈ M) :
    ∃ N, IsCompl M N := by
  have : NoZeroSMulDivisors ℤ ((ι → ℤ) ⧸ M) := ⟨fun {c x} h => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective M x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
    exact or_iff_not_imp_left.2 fun hc => (Submodule.Quotient.mk_eq_zero M).2 (hsat c x hc h)⟩
  have : Module.Free ℤ ((ι → ℤ) ⧸ M) := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := Module.projective_lifting_property M.mkQ LinearMap.id M.mkQ_surjective
  have hs' : ∀ q, M.mkQ (s q) = q := fun q => LinearMap.congr_fun hs q
  refine ⟨LinearMap.range s, ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (Submodule.eq_top_iff'.2 ?_)⟩⟩
  · rintro _ hx ⟨q, rfl⟩
    rw [← hs' q, show M.mkQ (s q) = 0 from (Submodule.Quotient.mk_eq_zero M).2 hx, map_zero]
  · intro x
    refine Submodule.mem_sup.2 ⟨x - s (M.mkQ x), ?_, s (M.mkQ x), ⟨_, rfl⟩, sub_add_cancel _ _⟩
    exact (Submodule.Quotient.mk_eq_zero M).1 (show M.mkQ (x - s (M.mkQ x)) = 0 by
      rw [map_sub, hs', sub_self])

/-- **The lattice step.**  A knot is algebraically slice if the form of one of its Seifert
matrices vanishes on a rational subspace of at least half the dimension. -/
theorem isAlgebraicallySlice_of_rat
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : Knot.IsSphereSeifertMatrix K S)
    {P : Submodule ℚ (Fin r → ℚ)} (hP : r ≤ 2 * finrank ℚ P)
    (h : ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ S.map (Int.cast : ℤ → ℚ) *ᵥ y = 0) :
    Knot.IsAlgebraicallySlice K := by
  set Q := S.map (Int.cast : ℤ → ℚ)
  have hdet : (Q - Qᵀ).det ≠ 0 := by
    have e : Q - Qᵀ = (S - Sᵀ).map (Int.castRingHom ℚ) := by ext i j; simp [Q]
    rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast, Int.cast_ne_zero]
    exact hS.isUnit_det_sub_transpose.ne_zero
  have hskew : ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ (Q - Qᵀ) *ᵥ y = 0 := fun x hx y hy => by
    rw [sub_mulVec, dotProduct_sub, mulVec_transpose, dotProduct_comm x (y ᵥ* Q),
      ← dotProduct_mulVec, h x hx y hy, h y hy x hx, sub_zero]
  have hle := two_mul_finrank_le hdet hskew
  obtain ⟨g, rfl⟩ : ∃ g, r = 2 * g := ⟨finrank ℚ P, by omega⟩
  obtain ⟨M, hM, hMP, hsat⟩ := AlgConc.Witness.exists_saturated_submodule P
  obtain ⟨N, hMN⟩ := exists_isCompl_of_saturated M hsat
  refine ⟨g, S, hS, M, N, hMN, by omega, fun x hx y hy => ?_⟩
  have h0 := h _ (hMP x hx) _ (hMP y hy)
  rw [← Matrix.toBilin'_apply', AlgConc.Witness.toBilin'_castVec] at h0
  exact_mod_cast h0

end TopologicalFour.SolvableAlgebraic
