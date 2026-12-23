import Canon.Lemmas.MainEquivalence.Nilpotency.LeviReduction
import Canon.Lemmas.MainEquivalence.Regular.BorelTangent
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Centralizers of tangent vectors

The tangent vectors of the centralizer of a vector form a space of dimension at least the rank: the
commutators with a vector span a space of dimension at most the number of roots. This is clear for
regular vectors of the torus, and a vector is a limit of conjugates of those.

## Main results

* `LinearIndependent.add_smul_map`: independent vectors stay independent after a perturbation.
* `HopfAlgebra.WeightRep.finrank_range_commutator_le`
-/

noncomputable section

open Matrix
open scoped PowerSeries

universe u

/-- Independent vectors over a field stay independent after a perturbation that is small at
infinity. -/
theorem LinearIndependent.add_smul_map {K F p : Type*} [Field K] [CommRing F] [IsDomain F]
    [Algebra K F] [Finite p] {m : ℕ} {a b : Fin m → p → K} (hb : LinearIndependent K b) {x : F}
    (hx : Transcendental K x) :
    LinearIndependent F fun i ↦ algebraMap K F ∘ a i + x • (algebraMap K F ∘ b i) := by
  classical
  have := Fintype.ofFinite p
  obtain ⟨ψ, hψ⟩ := (Fintype.linearCombination K b).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hb))
  let Q := LinearMap.toMatrix' ψ
  have hQ (i : Fin m) : Q *ᵥ b i = Pi.single i 1 := by
    rw [LinearMap.toMatrix'_mulVec]
    simpa using LinearMap.congr_fun hψ (Pi.single i 1)
  let A : Matrix (Fin m) (Fin m) K := of fun i j ↦ -(Q *ᵥ a i) j
  have hdet : (scalar (Fin m) x - A.map (algebraMap K F)).det ≠ 0 := by
    rw [← eval_charpoly, charpoly_map, Polynomial.eval_map_algebraMap]
    exact fun h ↦ A.charpoly_monic.ne_zero ((transcendental_iff.1 hx) _ h)
  refine LinearIndependent.of_comp (Q.map (algebraMap K F)).mulVecLin ?_
  convert linearIndependent_rows_of_det_ne_zero hdet using 1
  funext i j
  have h1 := (algebraMap K F).map_mulVec Q (a i) j
  have h2 := (algebraMap K F).map_mulVec Q (b i) j
  rw [hQ] at h2
  rw [Function.comp_apply, mulVecLin_apply, mulVec_add, mulVec_smul, Pi.add_apply, ← h1,
    Pi.smul_apply, ← h2]
  by_cases h : i = j
  · subst h
    simp [A, add_comm]
  · simp [A, h]

/-- The variable of power series is transcendental. -/
theorem PowerSeries.transcendental_X (K : Type*) [CommRing K] [Nontrivial K] :
    Transcendental K (PowerSeries.X : K⟦X⟧) := by
  refine transcendental_iff_injective.2 ?_
  have h : (Polynomial.aeval (PowerSeries.X : K⟦X⟧) : Polynomial K →ₐ[K] K⟦X⟧) =
      Polynomial.coeToPowerSeries.algHom K := Polynomial.algHom_ext (by simp)
  rw [h]
  exact fun p q hpq ↦ Polynomial.coe_injective K (by simpa using hpq)

namespace HopfAlgebra.WeightRep

variable {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)

/-- The commutator with a tangent vector. -/
def commutator {R : Type*} [CommRing R] [Algebra k R] (v : tangentSpace k H R) :
    tangentSpace k H R →ₗ[R] Matrix (Fin n) (Fin n) R :=
  (LinearMap.mulRight R (V.tangentMat v) - LinearMap.mulLeft R (V.tangentMat v)) ∘ₗ V.tangentMat

theorem commutator_apply {R : Type*} [CommRing R] [Algebra k R] (v u : tangentSpace k H R) :
    V.commutator v u = V.tangentMat u * V.tangentMat v - V.tangentMat v * V.tangentMat u :=
  rfl

variable [Field K] [Algebra k K] [CharZero k] [Finite ι]

/-- The orbits of the adjoint action have dimension at most the number of roots. -/
theorem finrank_range_commutator_le (b : D.P.Base) (v : tangentSpace k H K) :
    Module.finrank K (LinearMap.range (V.commutator v)) ≤ Nat.card ι := by
  classical
  have := Fintype.ofFinite ι
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let l : Y := ∑ᶠ (i) (_ : b.IsPos i), D.P.coroot i
  have hl (i : ι) : D.P.root' i l ≠ 0 := by
    have h := D.level_root b i
    have h' : D.P.root' i l = 2 * b.height i := h
    have := b.height_ne_zero i
    omega
  let s : X →+ K := (Int.castAddHom K).comp (D.level b)
  have hs (i : ι) : s (D.P.root i) ≠ 0 := by
    change ((D.level b (D.P.root i) : ℤ) : K) ≠ 0
    rw [Int.cast_ne_zero]
    exact hl i
  -- a regular vector of the torus, perturbed
  let J : K →ₐ[k] K⟦X⟧ := IsScalarTower.toAlgHom k K K⟦X⟧
  let w : tangentSpace k H K⟦X⟧ := tangentBaseChange J (torusTangent D.torus s) +
    (PowerSeries.X : K⟦X⟧) • tangentBaseChange J v
  have hw : V.tangentMat w = (V.tangentMat (torusTangent D.torus s)).map J +
      (PowerSeries.X : K⟦X⟧) • (V.tangentMat v).map J := by
    rw [map_add, map_smul, V.map_tangentMat, V.map_tangentMat]
  obtain ⟨c, -, hc⟩ := exists_tangentAdjoint_commute V (v := w) (s := s) (N := 0) (l := l)
    (by
      rw [V.map_tangentMat, hw, add_zero, tangentMat_torusTangent]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [constantAlgHom, J]
      · simp [constantAlgHom, J, hij])
    IsNilpotent.zero (fun _ _ _ ↦ rfl) fun i _ ↦ hs i
  -- it is conjugate to a vector of the torus
  obtain ⟨s', a, ha⟩ := V.exists_tangentMat_eq (tangentAdjoint c w)
  have hc' : V.tangentMat (tangentAdjoint c w) = diagonal fun i ↦ s' (V.χ i) := by
    ext i j
    by_cases hij : V.exps l i = V.exps l j
    · rw [ha, Matrix.add_apply, Matrix.sum_apply, Finset.sum_eq_zero, add_zero]
      intro p _
      have h0 : V.rootMat p i j = 0 := by
        by_contra h
        exact hl p (by rw [V.root'_eq_sub_of_rootMat_ne_zero h, hij, sub_self])
      simp [h0]
    · rw [hc i j hij, diagonal_apply_ne _ fun h ↦ hij (by rw [h])]
  let L : (ι → K⟦X⟧) →ₗ[K⟦X⟧] Matrix (Fin n) (Fin n) K⟦X⟧ :=
    { toFun := fun a ↦ V.mat c⁻¹ * ((∑ p, a p • (V.rootMat p).map (algebraMap k K⟦X⟧)) *
        V.tangentMat (tangentAdjoint c w) - V.tangentMat (tangentAdjoint c w) *
          ∑ p, a p • (V.rootMat p).map (algebraMap k K⟦X⟧)) * V.mat c
      map_add' := fun a a' ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_mul, mul_add]
        noncomm_ring
      map_smul' := fun r a ↦ by
        simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, smul_mul_assoc, mul_smul_comm,
          ← smul_sub, RingHom.id_apply] }
  have hL (u : tangentSpace k H K⟦X⟧) : ∃ a, L a = V.commutator w u := by
    obtain ⟨t, a, ha⟩ := V.exists_tangentMat_eq (tangentAdjoint c u)
    refine ⟨a, ?_⟩
    have h1 : (∑ p, a p • (V.rootMat p).map (algebraMap k K⟦X⟧)) *
        V.tangentMat (tangentAdjoint c w) - V.tangentMat (tangentAdjoint c w) *
          ∑ p, a p • (V.rootMat p).map (algebraMap k K⟦X⟧) =
        V.tangentMat (tangentAdjoint c u) * V.tangentMat (tangentAdjoint c w) -
          V.tangentMat (tangentAdjoint c w) * V.tangentMat (tangentAdjoint c u) := by
      rw [ha, hc', add_mul, mul_add, diagonal_mul_diagonal, diagonal_mul_diagonal]
      simp only [mul_comm (s' _)]
      abel
    change V.mat c⁻¹ * _ * V.mat c = _
    rw [h1, tangentMat_tangentAdjoint, tangentMat_tangentAdjoint, commutator_apply]
    have h2 := V.mat_inv_mul c
    generalize V.mat c⁻¹ = A' at h2 ⊢
    have h3 (P : Matrix (Fin n) (Fin n) K⟦X⟧) : A' * (V.mat c * P) = P := by
      rw [← mul_assoc, h2, one_mul]
    simp only [mul_sub, sub_mul, mul_assoc, h2, h3, mul_one]
  let e : Matrix (Fin n) (Fin n) K ≃ₗ[K] (Fin n × Fin n → K) :=
    (LinearEquiv.curry K K (Fin n) (Fin n)).symm
  let e' : Matrix (Fin n) (Fin n) K⟦X⟧ ≃ₗ[K⟦X⟧] (Fin n × Fin n → K⟦X⟧) :=
    (LinearEquiv.curry K⟦X⟧ K⟦X⟧ (Fin n) (Fin n)).symm
  let B := Module.finBasis K (LinearMap.range (V.commutator v))
  choose y hy using fun j ↦ (B j).2
  choose a ha using fun j ↦ hL (tangentBaseChange J (y j))
  have hB : LinearIndependent K fun j ↦ e (V.commutator v (y j)) := by
    simp only [hy]
    exact (B.linearIndependent.map' _ (Submodule.ker_subtype _)).map' e.toLinearMap e.ker
  have h1 := hB.add_smul_map (a := fun j ↦ e (V.commutator (torusTangent D.torus s) (y j)))
    (PowerSeries.transcendental_X K)
  have h2 (j) : algebraMap K K⟦X⟧ ∘ e (V.commutator (torusTangent D.torus s) (y j)) +
      (PowerSeries.X : K⟦X⟧) • (algebraMap K K⟦X⟧ ∘ e (V.commutator v (y j))) =
        (e'.toLinearMap ∘ₗ L) (a j) := by
    have hJ (A B : Matrix (Fin n) (Fin n) K) : A.map J * B.map J = (A * B).map J :=
      (Matrix.map_mul ..).symm
    rw [LinearMap.comp_apply, ha, commutator_apply, commutator_apply, commutator_apply, hw,
      V.map_tangentMat, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hJ, hJ, hJ, hJ]
    funext q
    change J (_ - _) + (PowerSeries.X : K⟦X⟧) * J (_ - _) =
      J _ + (PowerSeries.X : K⟦X⟧) * J _ - (J _ + (PowerSeries.X : K⟦X⟧) * J _)
    rw [map_sub, map_sub]
    ring
  simp only [h2] at h1
  simpa using (LinearIndependent.of_comp _ h1).fintype_card_le_finrank

end HopfAlgebra.WeightRep

end
