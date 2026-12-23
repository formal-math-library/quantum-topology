import Canon.Lemmas.SharedLemmas.Switch.LaurentPhenomenon.Geometric
import Canon.Lemmas.Cluster.Bipartite.SeedBridge
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The Laurent phenomenon with principal coefficients

The exchange matrix of a pair with principal coefficients is a skew-symmetrizable square matrix
above the identity. It has full rank, so the pair has a compatible matrix and the variables that
mutations reach are Laurent polynomials.

## Main definitions

* `SharedLemmas.principalPair`: the pair with principal coefficients of a square matrix.

## Main results

* `SharedLemmas.exists_algebraMap_eq`: the Laurent phenomenon for this pair.
-/

noncomputable section

namespace SharedLemmas

open Cluster SkewSymmetrizableSeed ClusterAlgebra Matrix

/-- The Laurent polynomials with integer coefficients in `m` variables. -/
abbrev LaurentRing (m : ℕ) : Type := AddMonoidAlgebra ℤ (Fin m → ℤ)

variable {n : ℕ} (K : Type*) [Field K] [Algebra (LaurentRing (n + n)) K]

/-- The pair with principal coefficients of a square matrix: the variables of the Laurent ring, and
the matrix above the identity. -/
def principalPair (B : Matrix (Fin n) (Fin n) ℤ) :
    (Fin (n + n) → K) × Matrix (Fin (n + n)) (mutableLabels n) ℤ :=
  (fun u => algebraMap (LaurentRing (n + n)) K (.single (Pi.single u 1) 1),
    fun u j => Fin.append (B · (mutableVertex j)) (Pi.single (mutableVertex j) 1) u)

variable [IsFractionRing (LaurentRing (n + n)) K]

/-- A pair with principal coefficients has seeds of its columns. -/
theorem exists_isColumnFamily {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.IsSkewSymmetrizable) :
    ∃ S, IsColumnFamily (principalPair K B) S ∧
      ∀ j, (S j).M = fun α => algebraMap (LaurentRing (n + n)) K (.single α 1) := by
  obtain ⟨d, hd, hskew⟩ := hB
  let Λ : Matrix (Fin (n + n)) (Fin (n + n)) ℤ := fun u v =>
    Fin.append (fun i => Fin.append 0 (Pi.single i (d i)) v)
      (fun s => Fin.append (Pi.single s (-d s)) (fun t => d s * B s t) v) u
  have hinj := IsFractionRing.injective (LaurentRing (n + n)) K
  have hspan : ∀ r : LaurentRing (n + n), algebraMap _ K r ∈ Submodule.span ℤ
      (Set.range fun α => algebraMap (LaurentRing (n + n)) K (.single α 1)) := fun r => by
    induction r using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add r s hr hs => rw [map_add]; exact add_mem hr hs
    | single α z =>
      rw [← mul_one z, ← smul_eq_mul, ← AddMonoidAlgebra.smul_single, map_zsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  have hindep : LinearIndependent ℤ
      fun α => algebraMap (LaurentRing (n + n)) K (.single α 1) := by
    have h := (AddMonoidAlgebra.basis (Fin (n + n) → ℤ) ℤ).linearIndependent.map'
      (algebraMap (LaurentRing (n + n)) K).toAddMonoidHom.toIntLinearMap
      (LinearMap.ker_eq_bot.2 hinj)
    simpa [Function.comp_def] using h
  have hmul : ∀ j : mutableLabels n, Λ *ᵥ (fun u => (principalPair K B).2 u j) =
      Pi.single (j : Fin (n + n)) (d (mutableVertex j)) := fun j => by
    obtain ⟨i, rfl⟩ := (mutableEquiv n).surjective j
    funext u
    rw [mulVec, dotProduct, Fin.sum_univ_add]
    induction u using Fin.addCases with
    | left l =>
      simp only [Λ, principalPair, Fin.append_left, Fin.append_right, mutableVertex_mutableEquiv]
      rcases eq_or_ne l i with rfl | hl
      · simp [Pi.single_apply]
      · simp [Pi.single_apply, hl, hl.symm]
    | right s =>
      simp only [Λ, principalPair, Fin.append_left, Fin.append_right, mutableVertex_mutableEquiv,
        coe_mutableEquiv, Pi.single_eq_of_ne (natAdd_ne_castAdd s i)]
      simp [Pi.single_apply]
  let S : ∀ j : mutableLabels n,
      QuantumSeed (1 : ℤˣ) K ({(j : Fin (n + n))} : Finset (Fin (n + n))) := fun j =>
    { B := fun l _ => (principalPair K B).2 l j
      Λ := Λ
      M := fun α => algebraMap (LaurentRing (n + n)) K (.single α 1)
      principal_skew := fun a b => by
        obtain ⟨i, rfl⟩ := (mutableEquiv n).surjective j
        rw [Finset.mem_singleton.1 a.2, Finset.mem_singleton.1 b.2]
        simp only [principalPair, coe_mutableEquiv, Fin.append_left, mutableVertex_mutableEquiv]
        nlinarith [hskew i i, hd i]
      Λ_skew := fun u v => by
        induction u using Fin.addCases <;> induction v using Fin.addCases <;>
          simp only [Λ, Fin.append_left, Fin.append_right]
        · simp
        · rename_i i s
          rcases eq_or_ne i s with rfl | hi <;> simp [*]
        · rename_i s i
          rcases eq_or_ne s i with rfl | hi <;> simp [*]
        · exact hskew _ _
      compatible := by
        refine ⟨fun _ => d (mutableVertex j), fun _ => hd _,
          (QuantumSeed.compatible_iff_form _ _ _).2 fun α l => ?_⟩
        rw [Finset.mem_singleton.1 l.2, hmul, dotProduct_single]
      M_mul := fun α β => by
        rw [one_zpow, one_smul, ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]
      M_linearIndependent := hindep
      M_fractions := fun x => by
        obtain ⟨b, a, ha, rfl⟩ := IsFractionRing.div_surjective (LaurentRing (n + n)) x
        exact ⟨_, hspan a, _, hspan b, (map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero ha),
          div_eq_inv_mul _ _⟩ }
  exact ⟨S, ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl⟩

variable {K} in
/-- The variables reached from a pair with principal coefficients are Laurent polynomials in its
variables. -/
theorem exists_algebraMap_eq {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.IsSkewSymmetrizable)
    {U : (Fin (n + n) → K) × Matrix (Fin (n + n)) (mutableLabels n) ℤ}
    (hU : LabelledReachable (principalPair K B) U) (u : Fin (n + n)) :
    ∃ r, algebraMap (LaurentRing (n + n)) K r = U.1 u := by
  obtain ⟨S, hS, hM⟩ := exists_isColumnFamily K hB
  have hu := hS.mem_torus hU (mutableEquiv n (Fin.addCases id id u)) u
  refine Submodule.span_le (p := LinearMap.range
    (algebraMap (LaurentRing (n + n)) K).toAddMonoidHom.toIntLinearMap).2 ?_ hu
  rw [hM]
  rintro _ ⟨α, rfl⟩
  exact ⟨_, rfl⟩

end SharedLemmas
