import Canon.Other.Proofs.Lemmas.Manifold.Torsion.QuotientCover
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.FiniteType

/-!
# Counting the cells of a space with vanishing Euler characteristic

The alternating number of basis vectors of a based complex over a domain is that of the ranks of
its homology. Hence a finite CW complex of dimension three with vanishing Euler characteristic
has as many cells of even as of odd dimension.

## Main results

* `Canon.BasedChainComplex.alternatingRankSum_rank`
* `Canon.CellularChainComplex.rank_add_rank_of_hasEulerChar`
-/

noncomputable section

open Module Topology Set

namespace Canon

namespace BasedChainComplex

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] (C : BasedChainComplex R)

/-- The alternating sum of the ranks of the chains is that of the ranks of the homology. -/
theorem alternatingRankSum_rank {n : ℕ} (hn : C.rank (n + 1) = 0) :
    alternatingRankSum C.rank (n + 1) =
      alternatingRankSum (fun i => finrank R (C.Homology i)) (n + 1) := by
  have hb : ∀ i, finrank R (C.Homology i) + finrank R (C.boundaries i) = finrank R (C.cycles i) :=
    fun i => by
      rw [← (Submodule.comapSubtypeEquivOfLe (C.boundaries_le_cycles i)).finrank_eq]
      exact Submodule.finrank_quotient_add_finrank _
  have hc : ∀ i, finrank R (C.boundaries i) + finrank R (C.cycles (i + 1)) = C.rank (i + 1) :=
    fun i => by
      have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker (C.d i))
      rw [(LinearMap.quotKerEquivRange (C.d i)).finrank_eq] at h
      exact h.trans (finrank_fin_fun R)
  have key : ∀ m, alternatingRankSum C.rank (m + 1) =
      alternatingRankSum (fun i => finrank R (C.Homology i)) (m + 1) +
        (-1) ^ m * (finrank R (C.boundaries m) : ℤ) := by
    intro m
    induction m with
    | zero =>
      have h0 : C.rank 0 = finrank R (C.cycles 0) :=
        ((finrank_top R _).trans (finrank_fin_fun R)).symm
      have := hb 0
      simp [alternatingRankSum]
      omega
    | succ m ih =>
      have h1 := hb (m + 1)
      have h2 := hc m
      unfold alternatingRankSum at ih ⊢
      rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1), ih, pow_succ]
      push_cast [show C.rank (m + 1) = finrank R (C.boundaries m) +
        (finrank R (C.Homology (m + 1)) + finrank R (C.boundaries (m + 1))) by omega]
      ring
  have htop : finrank R (C.boundaries n) = 0 := by
    have := hc n
    omega
  rw [key, htop, Nat.cast_zero, mul_zero, add_zero]

end BasedChainComplex

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {x : X}

/-- A complex with no cells above dimension three whose Euler characteristic vanishes has as many
cells of even as of odd dimension. -/
theorem CellularChainComplex.rank_add_rank_of_hasEulerChar
    {P : MaximalAbelianCover X x} (K : CellularChainComplex P)
    (h4 : ∀ i, 3 < i → K.complex.rank i = 0) (hX : HasEulerChar X 0) :
    K.complex.rank 0 + K.complex.rank 2 = K.complex.rank 1 + K.complex.rank 3 := by
  let π : Abelianization (FundamentalGroup X x) →* Unit := 1
  obtain ⟨E, _, _, p, q, _, hquot, _, hq⟩ :=
    P.exists_isIntermediateCover (π := π) (fun _ => ⟨1, rfl⟩)
  let e : E ≃ₜ X := (Equiv.ofBijective p ⟨fun a b hab => by
      obtain ⟨g, hg⟩ := hquot.apply_eq_iff_mem_orbit.1 hab
      rw [← hg, show g = 1 from rfl]
      exact one_smul _ b, hquot.surjective⟩).toHomeomorphOfContinuousOpen
    hquot.continuous hquot.isCoveringMap.isOpenMap
  obtain ⟨r, N, hr, hN, hsum⟩ := hX.of_homeomorph e.symm
  let S := MonoidAlgebra ℤ Unit
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  let D := K.complex.baseChange (MonoidAlgebra.mapDomainRingHom ℤ π)
  have hbij : Function.Bijective (Int.castRingHom S) := by
    let ε : S →+* ℤ := (MonoidAlgebra.lift ℤ ℤ Unit 1).toRingHom
    refine ⟨fun m n h => by simpa using congrArg ε h, fun a => ⟨ε a, ?_⟩⟩
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single u m =>
      show ((MonoidAlgebra.lift ℤ ℤ Unit 1 (MonoidAlgebra.single u m) : ℤ) : S) = _
      rw [MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one,
        MonoidAlgebra.intCast_def, show u = 1 from rfl]
      rfl
  have : IsDomain S := MulEquiv.isDomain ℤ (RingEquiv.ofBijective _ hbij).symm.toMulEquiv
  have hrank : ∀ i, finrank S (D.Homology i) = r i := fun i => by
    obtain ⟨f, -⟩ := K.exists_homologyEquiv_intermediateCover hq i
    have h2 : Module.rank ℤ (singularHomology i E) = r i := by
      rcases i with _ | i
      · rw [show Module.rank ℤ (singularHomology 0 E) = Cardinal.mk (ZerothHomotopy E) from
          rank_singularHomology_zero (X := E) ℤ, ← rank_reducedHomology_addPoint, hr]
      · rw [← rank_reducedHomology_addPoint_succ, hr]
    have h3 : Module.rank ℤ (singularHomology i E) = Module.rank S (D.Homology i) :=
      rank_eq_of_equiv_equiv (Int.castRingHom S) f.symm hbij fun n m => by
        rw [Int.coe_castRingHom, Int.cast_smul_eq_zsmul, ← map_zsmul]
        congr 1
        exact int_smul_eq_zsmul inferInstance n m
    rw [Module.finrank, ← h3, h2, Cardinal.toNat_natCast]
  have hD := D.alternatingRankSum_rank (n := N + 3) (h4 _ (by omega))
  rw [show (fun i => finrank S (D.Homology i)) = r from funext hrank,
    alternatingRankSum_eq hN (by omega), hsum, show D.rank = K.complex.rank from rfl,
    alternatingRankSum_eq (N := 4) (fun i hi => h4 i (by omega)) (by omega)] at hD
  simp [alternatingRankSum, Finset.sum_range_succ] at hD
  omega

end Canon

end
