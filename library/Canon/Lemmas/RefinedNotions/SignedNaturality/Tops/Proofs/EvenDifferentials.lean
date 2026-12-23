/-
Differentials of signed discs that vanish modulo two.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.EvenCounts
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.MoveModels
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.ReducedTops

/-!
# Differentials that vanish modulo two

When the differential over the field with two elements vanishes and the homology over the integers
has no torsion, the signed differential vanishes, too.

## Main results

* `RefinedNotions.SignedNaturality.discs_eq_zero_of_hasFreeHomology`: the statement.
-/

open Set HeegaardFloer FloerAnalysis Module
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- A differential with even entries vanishes when the homology has no torsion. -/
theorem eq_zero_of_isTorsionFree {A : Type*} [Finite A] {c : A → A → ℤ}
    (h : IsTorsionFree ℤ ((A →₀ ℤ) ⧸ LinearMap.range (matrixMap c)))
    (h2 : ∀ x y, (c x y : ZMod 2) = 0) (x y : A) : c x y = 0 := by
  obtain ⟨r, hr, hr'⟩ := exists_smul_mem_of_two_smul (Z := LinearMap.range (matrixMap c)) (B := ⊥)
    fun s hs => by
      obtain ⟨s', rfl⟩ := exists_eq_two_smul (s := s) (by
        obtain ⟨u, rfl⟩ := hs
        rw [reduction_matrixMap, show (fun x y => (c x y : ZMod 2)) = 0 from funext₂ h2]
        exact Finsupp.ext fun y => by simp [matrixMap_apply])
      exact ⟨s', isTorsionFree_quotient_iff.1 h 2 two_ne_zero s' hs, by simp⟩
  have := (smul_eq_zero_iff_right hr).1 (hr' _ ⟨Finsupp.single x 1, rfl⟩)
  simpa [matrixMap_single_apply] using DFunLike.congr_fun this y

/-- **A differential that vanishes modulo two vanishes** when the homology has no torsion. -/
theorem discs_eq_zero_of_hasFreeHomology [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {D : MultiDiagram N}
    (hk : D.k = 1) {Δ : MultiAnalyticData D} {i j : Fin N} {hij : i ≠ j}
    (hA : (D.pair i j hij).IsAdmissible) {m : Fin D.k} {P : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) (h : (absoluteRule D.Surface D.d).HasFreeHomology m i j P)
    (h0 : (D.pair i j hij).hatDifferential P = 0) {x : D.Generator i j}
    (hx : x ∈ torsionGenerators D m i j) (y : D.Generator i j) :
    (absoluteRule D.Surface D.d).discs m P x y = 0 := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  by_contra hne
  have hy := (SignRule.mem_iff_of_discs_ne_zero (isClassClosed_torsionGenerators m hij) hne).1 hx
  refine hne (eq_zero_of_isTorsionFree h (fun x y => ?_) ⟨x, hx⟩ ⟨y, hy⟩)
  have := intCast_discs hk 1 hP (FlavourLevels.hasDomainAntichain_of_isAdmissible hA _) x.2 y.2
    (m := m)
  rwa [SignRule.twist_one, h0] at this

end RefinedNotions.SignedNaturality
