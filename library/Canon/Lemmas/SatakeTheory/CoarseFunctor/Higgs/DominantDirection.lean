import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Coweight
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.WeightMatrix
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.NilpotentVector
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Residue
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Codirection
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.CoweightHensel
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.JordanParts

/-!
# Dominant directions of tangent vectors

A tangent vector of a reductive group over an algebraically closed field, whose matrix is not
nilpotent, is conjugate to the sum of a vector of the torus and of a nilpotent one that commutes
with it; an additive map to the rational numbers makes a coweight of the first, dominant after a
conjugation.

## Main results

* `HopfAlgebra.exists_dominant_direction`
-/

noncomputable section

open Matrix
open AlgebraicGeometry (LoopGroup ArcGroup)
open scoped PowerSeries LaurentSeries

universe u

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι : Type*} {X : Type u}
  {Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ}
  (V : WeightRep D.torus n)
  [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] {K : Type u} [Field K] [Algebra k K]

/-- A nilpotent matrix that commutes with a diagonal one has no trace against it. -/
theorem _root_.Matrix.trace_mul_diagonal_eq_zero {K m : Type*} [Field K] [Fintype m] [DecidableEq m]
    {N : Matrix m m K} (hN : IsNilpotent N) {d : m → K} (hd : ∀ i j, d i ≠ d j → N i j = 0) :
    (N * diagonal d).trace = 0 := by
  exact (isNilpotent_trace_of_isNilpotent
    ((commute_diagonal_iff.2 hd).isNilpotent_mul_right hN)).eq_zero

/-- Conjugates of nilpotent elements are nilpotent. -/
theorem _root_.IsNilpotent.conj {R : Type*} [Ring R] {a a' x : R} (hx : IsNilpotent x)
    (h : a * a' = 1) (h' : a' * a = 1) : IsNilpotent (a * x * a') := by
  obtain ⟨r, hr⟩ := hx
  have h1 : SemiconjBy a x (a * x * a') := by
    rw [SemiconjBy, mul_assoc, h', mul_one]
  have h2 := (h1.pow_right r).eq
  rw [hr, mul_zero] at h2
  exact ⟨r, by rw [← mul_one ((a * x * a') ^ r), ← h, ← mul_assoc, ← h2, zero_mul]⟩

/-- **A dominant direction of a tangent vector.** -/
theorem exists_dominant_direction [IsAlgClosed K] (b : D.P.Base) (hG : IsReductive k H)
    (hD : Function.Surjective D.torus) {v : tangentSpace k H K}
    (hv : ¬ IsNilpotent (V.tangentMat v))
    (hcent : ∀ z : Y, (∀ i, D.P.root' i z = 0) →
      (V.tangentMat v * diagonal fun i ↦ (V.exps z i : K)).trace = 0) :
    ∃ (g : Points k H K) (s : X →+ K) (N : Matrix (Fin n) (Fin n) K) (f : K →+ ℚ) (y : Y),
      V.tangentMat (tangentAdjoint g v) = diagonal (fun i ↦ s (V.χ i)) + N ∧ IsNilpotent N ∧
        (∀ i j, s (V.χ i) ≠ s (V.χ j) → N i j = 0) ∧ b.IsDominantCoweight y ∧ y ≠ 0 ∧
          y ∈ b.corootLattice ∧ ∀ x, f (s x) = D.P.toLinearMap x y := by
  obtain ⟨g, s, N, hg, hN, hsN⟩ := exists_tangentAdjoint_eq_add V hG hD v
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hs : s ≠ 0 := by
    rintro rfl
    refine hv ?_
    have h := hN.conj (V.mat_inv_mul g) (V.mat_mul_inv g)
    rw [show N = V.mat g * V.tangentMat v * V.mat g⁻¹ by
      rw [← V.tangentMat_tangentAdjoint, hg]; simp] at h
    rwa [mul_assoc, mul_assoc (_ * _), V.mat_inv_mul, mul_one, ← mul_assoc, V.mat_inv_mul,
      one_mul] at h
  obtain ⟨f, y, hy0, hy, hfy⟩ := V.exists_coweight b hD hs fun z hz ↦ by
    have hz' {R : Type u} [CommRing R] [Algebra k R] (i j) (f : H →ₗ[k] R)
        (hij : V.exps z i ≠ V.exps z j) : f (V.c i j) = 0 := by
      rw [V.c_eq_zero_of_exps_ne hz hij, map_zero]
    have hinv : Commute (V.mat g⁻¹) (diagonal fun i ↦ (V.exps z i : K)) :=
      commute_diagonal_iff.2 fun i j hij ↦
        hz' i j g⁻¹.toAlgHom.toLinearMap fun h ↦ hij (congrArg _ h)
    have h : ((diagonal (fun i ↦ s (V.χ i)) + N) *
        diagonal fun i ↦ (V.exps z i : K)).trace = 0 := by
      rw [← hg, V.tangentMat_tangentAdjoint, mul_assoc, hinv.eq, ← mul_assoc, trace_mul_comm,
        ← mul_assoc, ← mul_assoc, V.mat_inv_mul, one_mul]
      exact hcent z hz
    rw [add_mul, trace_add, trace_mul_diagonal_eq_zero hN, add_zero, diagonal_mul_diagonal,
      trace_diagonal] at h
    · rw [← h]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · intro i j hij
      have h1 := congrFun (congrFun hg i) j
      rw [Matrix.add_apply, diagonal_apply_ne _ fun h ↦ hij (by rw [h]), zero_add] at h1
      exact h1.symm.trans (hz' i j _ fun h ↦ hij (congrArg _ h))
  obtain ⟨w, hw, hdom⟩ := b.exists_isDominantCoweight_apply y
  obtain ⟨p, w', hw', hp⟩ := V.exists_forall_apply_eq hw
  set A := V.mat (pointsMap k H (Algebra.ofId k K) p) with hA
  set A' := V.mat (pointsMap k H (Algebra.ofId k K) p)⁻¹ with hA'
  have h1 : A * A' = 1 := V.mat_mul_inv _
  have h2 : A' * A = 1 := V.mat_inv_mul _
  have hdiag : A * diagonal (fun i ↦ s (V.χ i)) * A' = diagonal fun i ↦ s (w' (V.χ i)) := by
    have h : A * diagonal (fun i ↦ s (V.χ i)) = diagonal (fun i ↦ s (w' (V.χ i))) * A := by
      ext i j : 1
      rw [mul_diagonal, diagonal_mul]
      by_cases hij : V.mat p i j = 0
      · rw [show A i j = 0 from (congrArg (algebraMap k K) hij).trans (map_zero _), zero_mul,
          mul_zero]
      · rw [hp i j hij, mul_comm]
    rw [h, mul_assoc, h1, mul_one]
  refine ⟨pointsMap k H (Algebra.ofId k K) p * g, s.comp w'.toAddEquiv.toAddMonoidHom,
    A * N * A', f,
    w y, ?_, hN.conj h1 h2, ?_, hdom, ?_, ?_, ?_⟩
  · rw [V.tangentMat_tangentAdjoint, _root_.mul_inv_rev, V.mat_mul, V.mat_mul]
    have h := congrArg (A * · * A') hg
    simp only [V.tangentMat_tangentAdjoint, mul_add, add_mul, hdiag] at h
    refine Eq.trans ?_ h
    simp only [mul_assoc]
    rfl
  · refine commute_diagonal_iff.1 ?_
    change Commute _ (diagonal fun i ↦ s (w' (V.χ i)))
    rw [← hdiag]
    have hc (x y : Matrix (Fin n) (Fin n) K) : A * x * A' * (A * y * A') = A * (x * y) * A' := by
      rw [mul_assoc _ A', mul_assoc A y, ← mul_assoc A', h2, one_mul]
      simp only [mul_assoc]
    rw [Commute, SemiconjBy, hc, hc, (commute_diagonal_iff.2 hsN).eq]
  · exact fun h ↦ hy0 (w.map_eq_zero_iff.1 h)
  · obtain ⟨σ, hσ⟩ := b.exists_perm_of_mem_coweightWeyl hw
    have h : b.corootLattice ≤ b.corootLattice.comap w.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨σ i, (hσ i).1⟩
    exact h hy
  · exact fun x ↦ (hfy _).trans (congrArg _ (hw' _ _))

end HopfAlgebra
