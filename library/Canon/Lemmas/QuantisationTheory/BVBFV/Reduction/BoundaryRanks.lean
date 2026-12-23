/-
Smaller spaces of residual fields and the ranks of the differentials.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.ComplexRetract
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.MendedClasses
import Canon.Lemmas.FieldTheoryResults.BVBFV.ShortLoop.EulerCharacteristic

/-!
# The order on the spaces of residual fields in terms of ranks

A space of residual fields is a smaller one than another exactly if its differential has at most the
same rank in every degree.

## Main results

* `QuantisationTheory.BVBFV.exists_isResidualReduction_iff_boundaryRank_le`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)

/-- The differential of homogeneous coefficients. -/
def homogeneousDifferential (p : ℕ) :
    W.homogeneousCoefficients p →ₗ[ℝ] W.homogeneousCoefficients (p + 1) :=
  (differentialA W).restrict fun _ h => isHomogeneous_differentialA W h

/-- The boundaries among the homogeneous coefficients. -/
def boundaryPart : ∀ p, Submodule ℝ (W.homogeneousCoefficients p)
  | 0 => ⊥
  | p + 1 => LinearMap.range (homogeneousDifferential W p)

theorem boundaryPart_le_ker (p : ℕ) :
    boundaryPart W p ≤ LinearMap.ker (homogeneousDifferential W p) := by
  cases p with
  | zero => exact bot_le
  | succ p =>
    rintro _ ⟨a, rfl⟩
    exact Subtype.ext (differentialA_differentialA W a.1)

theorem finrank_boundaryPart (p : ℕ) : finrank ℝ (boundaryPart W p) = W.boundaryRank p := by
  cases p with
  | zero => exact finrank_bot ℝ _
  | succ p =>
    rw [ResidualSpace.boundaryRank, ← Submodule.finrank_map_subtype_eq]
    refine congrArg (fun K : Submodule ℝ (W.Res → ℝ) => finrank ℝ K)
      (Submodule.ext fun a => ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨b.1, b.2, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨_, ⟨⟨b, hb⟩, rfl⟩, rfl⟩

theorem finrank_ker_homogeneousDifferential (p : ℕ) :
    finrank ℝ (LinearMap.ker (homogeneousDifferential W p)) =
      finrank ℝ (P.cohomologyA p) + W.boundaryRank p := by
  rw [← W.finrank_cycles, ← Submodule.finrank_map_subtype_eq]
  refine congrArg (fun K : Submodule ℝ (W.Res → ℝ) => finrank ℝ K)
    (Submodule.ext fun a => ⟨?_, ?_⟩)
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b.2, congrArg Subtype.val hb⟩
  · intro ha
    exact ⟨⟨a, ha.1⟩, Subtype.ext ha.2, rfl⟩

/-- The unit vector of a coordinate. -/
def unitCoefficient (r : W.Res) : W.homogeneousCoefficients (W.deg r) :=
  ⟨Pi.single r 1, fun _ hs => Pi.single_eq_of_ne (fun e => hs (congrArg W.deg e)) _⟩

variable {W} {W' : ResidualSpace P}

/-- Maps of homogeneous coefficients are given by a matrix. -/
theorem apply_eq_sum_unitCoefficient
    (E : ∀ p, W'.homogeneousCoefficients p →ₗ[ℝ] W.homogeneousCoefficients p) {p : ℕ}
    (a : W'.homogeneousCoefficients p) (r : W.Res) :
    (E p a).1 r = ∑ t, a.1 t * (E (W'.deg t) (unitCoefficient W' t)).1 r := by
  have hterm (t : W'.Res) : a.1 t • (Pi.single t 1 : W'.Res → ℝ) ∈ W'.homogeneousCoefficients p :=
    fun s hs => by
      obtain rfl | h := eq_or_ne s t
      · rw [Pi.smul_apply, a.2 s hs, zero_smul]
      · rw [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero]
  have ha : a = ∑ t, (⟨_, hterm t⟩ : W'.homogeneousCoefficients p) := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    exact pi_eq_sum_univ' a.1
  conv_lhs => rw [ha]
  rw [map_sum, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : W'.deg t = p
  · subst ht
    exact congrArg (fun v => v.1 r) (map_smul (E _) (a.1 t) (unitCoefficient W' t))
  · have h0 : (⟨_, hterm t⟩ : W'.homogeneousCoefficients p) = 0 :=
      Subtype.ext ((congrArg (· • _) (a.2 t ht)).trans (zero_smul ℝ _))
    rw [h0, map_zero, a.2 t ht, zero_mul]
    rfl

/-- **The order in terms of ranks**: a space of residual fields is a smaller one than another if and
only if its differential has at most the same rank in every degree. -/
theorem exists_isResidualReduction_iff_boundaryRank_le :
    (∃ M, IsResidualReduction W W' M) ↔ ∀ p, W'.boundaryRank p ≤ W.boundaryRank p := by
  constructor
  · rintro ⟨M, hM⟩ p
    cases p with
    | zero => exact le_rfl
    | succ p =>
      have hinj : Function.Injective (embedding M) :=
        Function.LeftInverse.injective (projection_embedding hM)
      have hle : (W'.boundaries p).map (embedding M) ≤ W.boundaries p := by
        rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨_, isHomogeneous_embedding hM ha, differentialA_embedding hM a⟩
      exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.trans_le
        (Submodule.finrank_mono hle)
  · intro h
    obtain ⟨E, F, hFE, hE, hF⟩ := LinearMap.exists_retraction_of_finrank_le
      (d := homogeneousDifferential W) (d' := homogeneousDifferential W') (B := boundaryPart W)
      (B' := boundaryPart W') (fun _ => rfl) (boundaryPart_le_ker W) (fun _ => rfl)
      (boundaryPart_le_ker W') (fun p => by simpa only [finrank_boundaryPart] using h p)
      fun p => by
        simp only [finrank_boundaryPart, finrank_ker_homogeneousDifferential]
        omega
    let N : Bool → W'.Res → W.Res → ℝ
      | true, t, r => (E _ (unitCoefficient W' t)).1 r
      | false, t, r => (F _ (unitCoefficient W r)).1 t
    have hdeg : ∀ k t r, W.deg r ≠ W'.deg t → N k t r = 0
      | true, t, r, h => (E _ (unitCoefficient W' t)).2 r h
      | false, t, r, h => (F _ (unitCoefficient W r)).2 t h.symm
    refine (exists_isResidualReduction_mul hdeg (fun t t' => ?_) (fun t s => ?_) fun u s => ?_).elim
      fun T hT => hT.elim fun S hS => ⟨_, hS.2⟩
    · have h1 := apply_eq_sum_unitCoefficient F (E _ (unitCoefficient W' t)) t'
      rw [hFE] at h1
      exact h1.symm.trans (by simp [unitCoefficient, Pi.single_apply, eq_comm])
    · have h1 := congrArg (fun v => v.1 s) (hE _ (unitCoefficient W' t))
      rw [apply_eq_sum_unitCoefficient E] at h1
      refine (differentialA_apply W _ s).symm.trans (h1.trans (Finset.sum_congr rfl fun u _ =>
        congrArg (· * _) ?_))
      exact (differentialA_apply W' _ u).trans (by simp [unitCoefficient, Pi.single_apply])
    · have h1 := congrArg (fun v => v.1 u) (hF _ (unitCoefficient W s))
      rw [apply_eq_sum_unitCoefficient F] at h1
      refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (h1.symm.trans
        ((differentialA_apply W' _ u).trans (Finset.sum_congr rfl fun t _ => mul_comm _ _)))
      rw [mul_comm]
      exact congrArg (· * _) ((differentialA_apply W _ r).trans
        (by simp [unitCoefficient, Pi.single_apply])).symm

end QuantisationTheory.BVBFV
