/-
The Euler characteristic of the good chains at the last index.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.LastBackward
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.LastForward
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.LastRegular
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.Value
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.Invariance
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Orbit.Pieces

/-!
# The endpoint of the twist

The good chains at the last index are the chains of the flags by the contents over the ideals of
one colength.  On each orbit piece of these ideals their Euler characteristic is a product, and
that of the flags is a coefficient of `omega`; so the sum is a coefficient of the series of `f`.

## Main results

* `SkeinStructure.PlaneCurve.subspaceChi_goodChains_last`
-/

open Set Module Polynomial Matrix
open SkeinStructure.Constructible
open SymmetricFunction (schurBasis)

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {f : Polynomial (PowerSeries ℂ)} {μ : YoungDiagram}

/-- **The endpoint.** The Euler characteristic of the good chains at the last index is the signed
coefficient of the Schur function in the series of `f`, at the colength shifted by the contents. -/
theorem subspaceChi_goodChains_last (hf : f.Monic) (hn : 0 < f.natDegree)
    (hμ : μ.cells.card = f.natDegree) (D l : ℕ)
    (hD : 2 * f.natDegree + 2 ≤ D) :
    subspaceChi (goodChains f μ D (D - 1) l) =
      if ((f.natDegree.choose 2 : ℕ) : ℤ) - μ.contentSum ≤ l then
        schurSign μ * PowerSeries.coeff
          (((l : ℤ) - ((f.natDegree.choose 2 : ℕ) - μ.contentSum)).toNat)
          (schurSeries μ (symSeries f))
      else 0 := by
  classical
  have : Nonempty (Fin f.natDegree) := ⟨⟨0, hn⟩⟩
  by_cases hl : ((f.natDegree.choose 2 : ℕ) : ℤ) - μ.contentSum ≤ l
  swap
  · rw [if_neg hl, show goodChains f μ D (D - 1) l = ∅ from eq_empty_iff_forall_notMem.2
      fun C hC => by
        obtain ⟨l', -, hl', -⟩ := exists_eq_lastChain hf hn hμ hD hC
        omega, subspaceChi, image_empty, chi_empty]
  rw [if_pos hl]
  set l' := ((l : ℤ) - ((f.natDegree.choose 2 : ℕ) - μ.contentSum)).toNat with hl'
  have hidx : (l' : ℤ) + (f.natDegree.choose 2 : ℕ) = l + μ.contentSum := by omega
  have hL : l' + 1 + f.natDegree ≤ chainBound f.natDegree l := by
    have h1 := contentSum_le μ
    have h2 : f.natDegree ≤ 3 * f.natDegree * f.natDegree := Nat.le_mul_of_pos_left _ (by omega)
    rw [hμ] at h1
    simp only [chainBound]
    omega
  have h : l' + 1 ≤ chainBound f.natDegree l := by omega
  obtain ⟨N, P, a, η, g, φ, hU, hd, hP, hg, hφ, hframe⟩ := exists_orbitPieces f hf l'
  have hmem : ∀ {k W}, W ∈ P k → W ∈ idealSubspaces f l' := fun hW =>
    hU ▸ mem_iUnion.2 ⟨_, hW⟩
  -- the chains over one piece
  set S := fun k => {C | ∃ W ∈ P k, ∃ Q ∈ levelFlags μ 1 (fun _ => ⊤) (a k) (η k),
    C = lastChain h D W (φ k (subspaceCoord W)) Q}
  have hS : ∀ k, IsConstructible (subspaceCoord '' S k) ∧ subspaceChi (S k) =
      subspaceChi (P k) * subspaceChi (levelFlags μ 1 (fun _ => ⊤) (a k) (η k)) := fun k =>
    isConstructible_and_chi_lastChain h hL hμ hD (hP k)
      (g k) (φ k) (hg k) (hφ k) (fun W hW => (hframe k W hW).mem)
      (fun W hW => (hframe k W hW).leftInverse) (a k) (η k)
  have hgood : goodChains f μ D (D - 1) l = ⋃ k, S k := by
    refine Subset.antisymm (fun C hC => ?_) (iUnion_subset fun k C hC => ?_)
    · obtain ⟨m, hm, hidx', W, hW, hC'⟩ := exists_eq_lastChain hf hn hμ hD hC
      obtain rfl : m = l' := by omega
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hU ▸ hW)
      obtain ⟨Q, hQ, rfl⟩ := hC' _ _ _ _ (hframe k W hk)
      exact mem_iUnion.2 ⟨k, W, hk, Q, hQ, rfl⟩
    · obtain ⟨W, hW, Q, hQ, rfl⟩ := hC
      exact lastChain_mem_goodChains hf hn hμ hD hidx h (hmem hW) (hframe k W hW) hQ
  have hdisj : ∀ k k', k ≠ k' → Disjoint (S k) (S k') := fun k k' hk =>
    Set.disjoint_left.2 fun C hC hC' => by
      obtain ⟨W, hW, Q, ⟨b, -, -, -, rfl⟩, rfl⟩ := hC
      obtain ⟨W', hW', Q', ⟨b', -, -, -, rfl⟩, he⟩ := hC'
      have he' := congrArg (lastIdeal D (l' + 1)) he
      rw [lastIdeal_lastChain h hL (by omega) hμ.le hD,
        lastIdeal_lastChain h hL (by omega) hμ.le hD] at he'
      exact Set.disjoint_left.1 (hd hk) hW (he' ▸ hW')
  rw [schurSeries, PowerSeries.coeff_mk, symSeries, orbitSeries, PowerSeries.coeff_mk,
    subspaceSum_eq_sum P (fun k => omega (a k) (η k)) hP hd hU fun k W hW =>
      (hframe k W hW).idealValue_eq hf (hmem hW) fun _ e a η => omega_conj e a η,
    subspaceChi, hgood, image_iUnion,
    show (⋃ k, subspaceCoord '' S k) = ⋃ k ∈ Finset.univ, subspaceCoord '' S k by simp,
    chi_iUnion_finset Finset.univ (fun k _ => (hS k).1) fun k _ k' _ hk =>
      (disjoint_image_iff subspaceCoord_injective).2 (hdisj k k' hk),
    map_sum, Finset.sum_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change subspaceChi (S k) = _
  rw [(hS k).2, subspaceChi_levelFlags_eq_repr_omega (hμ.trans (Fintype.card_fin _).symm),
    map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  ring

end SkeinStructure.PlaneCurve

end
