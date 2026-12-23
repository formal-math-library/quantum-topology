/-
Signed numbers of discs and triangles modulo two.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteUnits

/-!
# Signed numbers of discs and triangles modulo two

The absolute signs of discs and triangles are units, so modulo two their signed numbers are the
entries of the differential and of the triangle map over the field with two elements.

## Main results

* `RefinedNotions.SignedNaturality.intCast_discs`: discs.
* `RefinedNotions.SignedNaturality.intCast_triangles`: triangles.
-/

open Set HeegaardFloer FloerAnalysis
open scoped ENNReal TensorProduct

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- A sum of units is modulo two the number of its terms. -/
theorem intCast_finsum_of_isUnit {ι : Type*} {w : ι → ℤ} (hw : ∀ t, IsUnit (w t)) :
    ((∑ᶠ t, w t : ℤ) : ZMod 2) = Nat.card ι := by
  rcases finite_or_infinite ι with h | h
  · have := Fintype.ofFinite ι
    rw [finsum_eq_sum_of_fintype, Int.cast_sum, Finset.sum_congr rfl (g := fun _ => (1 : ZMod 2))
      fun t _ => ?_, Finset.sum_const, nsmul_one, Finset.card_univ, Nat.card_eq_fintype_card]
    rcases Int.isUnit_iff.1 (hw t) with e | e <;> rw [e] <;> decide
  · rw [finsum_of_infinite_support, Nat.card_eq_zero_of_infinite, Int.cast_zero, Nat.cast_zero]
    rw [Function.support_eq_univ fun t => (hw t).ne_zero]
    exact infinite_univ

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {D : MultiDiagram N} (hk : D.k = 1)
  {Δ : MultiAnalyticData D} {m : Fin D.k} {i j l : Fin N} (χ : ClassCharacter D.Surface D.d)
include hk

/-- **The signed numbers of discs modulo two** are the entries of the differential over the field
with two elements. -/
theorem intCast_discs {hij : i ≠ j} {P : D.PathOn} (hP : Δ.IsRegularPath 3 i j hij P)
    {S : Set (D.Generator i j)} (hS : FlavourLevels.HasDomainAntichain (D.pair i j hij) S)
    {x y : D.Generator i j} (hx : x ∈ S) (hy : y ∈ S) :
    (((absoluteRule D.Surface D.d).twist χ).discs m P x y : ZMod 2) =
      (D.pair i j hij).hatDifferential P (Finsupp.single x 1) y := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  obtain ⟨L, w, hw⟩ := (Δ.pairData i j hij).exists_range_eq_marked
  have hfin := (Δ.pairData i j hij).finite_levelDisc (by norm_num) ENNReal.ofNat_ne_top hP.path
    hP.isMinusRegular hk m hw hS hx hy 0
  refine (intCast_finsum_of_isUnit fun t : DiscLevels.LevelDisc (D.curve i) (D.curve j) (D.w m) P x
    y 0 => (χ.disc t.1.1.1).isUnit.mul (isUnit_absoluteRule_disc hP t.1)).trans ?_
  exact (DiscLevels.levelCount_eq_natCard (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.pair i j hij).crosses ((D.pair i j hij).w_notMem m) le_rfl hfin).symm.trans
      (MinusTriangle.levelCount_zero (D.pair i j hij).w m P x y).symm

/-- **The signed numbers of triangles modulo two** are the entries of the triangle map over the
field with two elements. -/
theorem intCast_triangles {J : Fin N → Fin N → D.PathOn} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
    (h₁ : Δ.IsRegularPath 3 i j hij (J i j)) (h₂ : Δ.IsRegularPath 3 j l hjl (J j l))
    (h₃ : Δ.IsRegularPath 3 i l hil (J i l)) {K : D.FamilyOn} (hK : Δ.IsRegularFamily 3 J i j l K)
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) :
    (((absoluteRule D.Surface D.d).twist χ).triangles m K x y v : ZMod 2) =
      triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K
        (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  refine (intCast_finsum_of_isUnit fun t : MinusTriangle.LevelTriangle (D.curve i) (D.curve j)
    (D.curve l) (D.w m) K x y v 0 => (χ.triangle t.1.1.1).isUnit.mul
      (isUnit_absoluteRule_triangle h₁ h₂ h₃ hK t.1)).trans ?_
  exact (MinusTriangle.triangleLevelCount_eq_natCard (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) (fun k => ⟨D.w_notMem_circle' m i k,
      D.w_notMem_circle' m j k, D.w_notMem_circle' m l k⟩) x y v 0).symm.trans
        (MinusTriangle.triangleLevelCount_zero D.w m K x y v).symm

end RefinedNotions.SignedNaturality
