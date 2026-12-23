/-
The affine map of a reordering of the vertices of a simplex.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.ShortProofs.TuraevViro.ClosedValues.FundamentalCycle
import Canon.Lemmas.Triangulation.StdSimplexMap

/-!
# Reordering the vertices of a simplex

A permutation of the vertices of the standard simplex acts on the affine coordinates by an affine
map whose linear part has the sign of the permutation as determinant.

## Main results

* `ShortProofs.TuraevViroExtended.exists_affine_reordering`
-/

open Set Module TopologicalSpace TriangulationB ShortProofs.TVClosedValues
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- A permutation of the vertices acts on affine coordinates affinely, with the sign of the
permutation as determinant. -/
theorem exists_affine_reordering {d : ℕ} (τ : Equiv.Perm (Fin (d + 1))) :
    ∃ (σ : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
      (v : EuclideanSpace ℝ (Fin d)),
      LinearMap.det (σ.toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) =
          ((Equiv.Perm.sign τ : ℤˣ) : ℤ) ∧
        ∀ t : openSimplex d, ∃ h : σ t.1 + v ∈ openSimplex d,
          barycentric ⟨_, h⟩ = stdSimplex.map τ (barycentric t) := by
  classical
  let π := τ.symm
  let A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun u => WithLp.toLp 2 fun i =>
        (Fin.cons (-∑ k, u k) fun k => u k : Fin (d + 1) → ℝ) (π i.succ)
      map_add' := fun u u' => PiLp.ext fun i => by
        simp only [PiLp.add_apply, Finset.sum_add_distrib]
        generalize π i.succ = m
        refine Fin.cases ?_ (fun k => ?_) m <;> simp
        ring
      map_smul' := fun c u => PiLp.ext fun i => by
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, ← Finset.mul_sum]
        generalize π i.succ = m
        refine Fin.cases ?_ (fun k => ?_) m <;> simp }
  have hA : ∀ j, A (EuclideanSpace.single j 1) = permVertex π j.succ - permVertex π 0 := fun j =>
    PiLp.ext fun i => by
      show (Fin.cons (-∑ k, EuclideanSpace.single j (1 : ℝ) k)
        fun k => EuclideanSpace.single j (1 : ℝ) k : Fin (d + 1) → ℝ) (π i.succ) = _
      rw [PiLp.sub_apply]
      show _ = (if π i.succ = j.succ then (1 : ℝ) else 0) - (if π i.succ = 0 then 1 else 0)
      generalize π i.succ = m
      refine Fin.cases ?_ (fun k => ?_) m
      · simp [PiLp.single_apply, (Fin.succ_ne_zero j).symm]
      · simp [PiLp.single_apply, Fin.succ_ne_zero]
  have hdet : LinearMap.det A = ((Equiv.Perm.sign τ : ℤˣ) : ℤ) := by
    rw [← Manifold.Orientation.basisFun_det_apply_single, funext hA, det_permVertex_sub,
      Equiv.Perm.sign_symm]
  have hne : LinearMap.det A ≠ 0 := by
    rw [hdet]
    exact_mod_cast (Equiv.Perm.sign τ).ne_zero
  let σ : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearEquiv.ofBijective A ⟨?_, ?_⟩).toContinuousLinearEquiv
  · refine ⟨σ, permVertex π 0, hdet, fun t => ?_⟩
    have hval : ∀ i, (σ t.1 + permVertex π 0) i =
        (barycentric t : stdSimplex ℝ (Fin (d + 1))) (π i.succ) := fun i => by
      show (Fin.cons (-∑ k, t.1 k) fun k => t.1 k : Fin (d + 1) → ℝ) (π i.succ) +
        (if π i.succ = 0 then (1 : ℝ) else 0) =
        (Fin.cons (1 - ∑ k, t.1 k) fun k => t.1 k : Fin (d + 1) → ℝ) (π i.succ)
      generalize π i.succ = m
      refine Fin.cases ?_ (fun k => ?_) m
      · simp
        ring
      · simp [Fin.succ_ne_zero]
    have hsum : (barycentric t : stdSimplex ℝ (Fin (d + 1))) (π 0) +
        ∑ i, (σ t.1 + permVertex π 0) i = 1 := by
      rw [Finset.sum_congr rfl fun i _ => hval i,
        ← Fin.sum_univ_succ (fun j => (barycentric t : stdSimplex ℝ (Fin (d + 1))) (π j)),
        Equiv.sum_comp π fun j => (barycentric t : stdSimplex ℝ (Fin (d + 1))) j]
      exact stdSimplex.sum_eq_one _
    have hpos := barycentric_pos t
    have hmem : σ t.1 + permVertex π 0 ∈ openSimplex d :=
      ⟨fun i => (hval i).symm ▸ hpos _, by linarith [hpos (π 0)]⟩
    refine ⟨hmem, stdSimplex.ext (funext fun k => ?_)⟩
    show (Fin.cons (1 - ∑ i, (σ t.1 + permVertex π 0) i)
      fun i => (σ t.1 + permVertex π 0) i : Fin (d + 1) → ℝ) k = stdSimplex.map τ (barycentric t) k
    rw [map_perm_apply]
    refine Fin.cases ?_ (fun i => ?_) k
    · rw [Fin.cons_zero]
      linarith
    · rw [Fin.cons_succ]
      exact hval i
  · exact LinearMap.ker_eq_bot.1 (LinearMap.equivOfDetNeZero A hne).ker
  · exact LinearMap.range_eq_top.1 (LinearMap.equivOfDetNeZero A hne).range

end ShortProofs.TuraevViroExtended

end
