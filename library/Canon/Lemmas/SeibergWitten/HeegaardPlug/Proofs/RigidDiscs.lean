/-
The rigid holomorphic discs of a generic Heegaard diagram are finite in number and have signs.
-/
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.WeightedCount
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidDiscs

/-!
# The rigid discs of a generic diagram

For two generators of a generic Heegaard diagram there are finitely many rigid holomorphic discs
with a given multiplicity at the basepoint.  Each of them has a sign, and the signed number of discs
is the sum of the signs.

## Main results

* `SeibergWitten.HeegaardPlug.IsGenericDiagram.finite_rigidDisc`
* `SeibergWitten.HeegaardPlug.IsGenericDiagram.isUnit_sign`
* `SeibergWitten.HeegaardPlug.IsGenericDiagram.discCount_eq_finsum`
* `SeibergWitten.HeegaardPlug.IsGenericDiagram.discCount_eq_natCard`
-/

open FloerAnalysis HeegaardFloer Manifold Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.IsGenericDiagram

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}
  {E : AnalyticDiagram o} {s : Manifold.VectorFieldClass (𝓡 3) Y} (hE : IsGenericDiagram E)
  (or : E.Orientations) (x y : E.spinGenerators s) (n : ℤ)
include hE

/-- There are **finitely many rigid discs** with a given multiplicity. -/
theorem finite_rigidDisc : Finite (RigidDisc x y n) := by
  have hd : 0 < E.genus + 1 - 1 := hE.genus_pos
  have hJ := FloerTheory.GenericPaths.isRegular_of_mem hd hE.mem_genericPaths
  have : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  obtain ⟨l, w, hw⟩ := (AnalyticBridge.data E hd).exists_range_eq_marked
  exact (AnalyticBridge.data E hd).finite_levelDisc (by norm_num) ENNReal.ofNat_ne_top hJ.1 hJ.2 rfl
    (0 : Fin 1) hw (FlavourLevels.hasDomainAntichain_of_isAdmissible
      (AnalyticBridge.isAdmissible_pointed E hd hE.isAdmissible) (E.spinGenerators s)) x.2 y.2 n

/-- Rigid discs have **signs**. -/
theorem isUnit_sign {x y : E.spinGenerators s} {n : ℤ} (q : RigidDisc x y n) :
    IsUnit (q.sign or) := by
  have hd : 0 < E.genus + 1 - 1 := hE.genus_pos
  have hJ := FloerTheory.GenericPaths.isRegular_of_mem hd hE.mem_genericPaths
  have : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  have hcurves := DiagramClasses.isCurveFamily_and_crosses E.isDiagram (a := E.lower) (b := E.upper)
    fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨⟨⟨φ, hφ⟩, O⟩, hn⟩ := q
  refine Int.isUnit_iff.2 (FarFloer.Signs.diskSign_eq_one_or_of_isRegularDisc
    (AnalyticBridge.data E hd) (p := 3) (by norm_num) ENNReal.ofNat_ne_top (fun _ h => h) or hJ.1 hφ
    (fun u hu => hJ.2 x.1 y.1 φ u hu ?_) O.2)
  obtain ⟨z, z', hz⟩ := GLUA.exists_ne_of_isMaslovIndex hcurves.1 hcurves.2.1 hcurves.2.2 x.1.2 hφ
    one_ne_zero hu.2.1 hu.2.2.1
  by_contra! hall
  exact hz ((hall z).trans (hall z').symm)

/-- **The signed number of rigid discs** is the sum of their signs. -/
theorem discCount_eq_finsum : discCount or s x y n = ∑ᶠ q : RigidDisc x y n, q.sign or := by
  have hd : 0 < E.genus + 1 - 1 := hE.genus_pos
  have hJ := FloerTheory.GenericPaths.isRegular_of_mem hd hE.mem_genericPaths
  refine integralHomology_count_eq_weightCount or _ ?_
    ((AnalyticBridge.pointed E hd).w_notMem (0 : Fin 1)) (hE.finite_rigidDisc x y n)
  rintro x y ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ n hn
  exact GLUA.isClassMultiplicity_nonneg (AnalyticBridge.data E hd).toNearlySymmetricData hJ.1 hu
    ((AnalyticBridge.pointed E hd).w_notMem (0 : Fin 1)) hn

/-- **Modulo two** it is their number. -/
theorem discCount_eq_natCard {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    (discCount or s x y n : R) = Nat.card (RigidDisc x y n) := by
  have := hE.finite_rigidDisc x y n
  have := Fintype.ofFinite (RigidDisc x y n)
  have h1 : (-1 : R) = 1 := neg_eq_of_add_eq_zero_left (one_add_one_eq_two.trans h2)
  rw [hE.discCount_eq_finsum, finsum_eq_sum_of_fintype, Int.cast_sum, Nat.card_eq_fintype_card,
    Finset.sum_congr rfl fun q _ => show ((q.sign or : ℤ) : R) = 1 from ?_]
  · simp
  · obtain h | h := Int.isUnit_iff.1 (hE.isUnit_sign or q) <;> rw [h] <;> simp [h1]

end SeibergWitten.HeegaardPlug.IsGenericDiagram
