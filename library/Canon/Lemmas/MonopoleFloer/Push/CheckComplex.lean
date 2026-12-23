/-
The “to” complex of a torsion class and small hills.
-/
import Canon.Lemmas.MonopoleFloer.Push.Existence
import Canon.Lemmas.MonopoleFloer.Push.Graded
import Canon.Lemmas.MonopoleFloer.Push.HillRanges
import Canon.Lemmas.MonopoleFloer.Push.LiftRates
import Canon.Lemmas.MonopoleFloer.Push.SuitableHill
import Canon.Lemmas.MonopoleFloer.Push.Table

/-!
# The “to” complex of a torsion class

In low degrees, the “to” complex of a datum for a torsion class is equivalent to the complexes of
the data with small hills, which have no reducible generators.  So it is a complex, and the action
commutes with the differential.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isEquivalenceBelow_check`: the equivalences.
* `FurtherProofs.MonopoleKnot.SliceDatum.isGradedComplex_of_hasFlatConnection`: the “to” complex.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open LevelComplex (mapEntries)

variable {D : SliceDatum} (hf : HasFlatConnection D.isLocalFrameOn D.field)
  (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) (d : D.OrientationData)
  {p : D.Slice} (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ})

include hf ha

/-- **The “to” complex** of a torsion class is equivalent, in low degrees, to the complexes of data
with small hills, over all rings. -/
theorem exists_isEquivalenceBelow_check {R : Type*} [CommRing R] (φ : ℤ →+* R) :
    ∃ deg : D.BlownUpClass → ℤ,
    MonopoleFloer.IsDegree D.isLocalFrameOn D.field D.perturbation deg ∧
    (∀ a, (a ∈ irreducibleClasses _ _ _ → deg a = D.degree a) ∧
      (a ∈ stableClasses _ _ _ → D.degree a ≤ deg a)) ∧ ∃ N₀, ∀ N ≥ N₀, ∃ R₀,
      ∀ k, D.IsHillFor R₀ k → ∀ P : D.Push p σ k, ∃ d' : ∀ n, (P.datum n).OrientationData,
        ∀ᶠ n in atTop, ∀ {L} {A : Set (P.datum n).BlownUpClass}, P.IsClosedRange R₀ L A →
          let degK := fun x : A => (P.datum n).degree x
          let δ := mapEntries φ (D.checkDifferential d)
          let V := mapEntries φ (D.checkAction d σ)
          let δ' := mapEntries φ (P.differential (d' n) A)
          let V' := mapEntries φ (P.action (d' n) A)
          (∃ f, IsEquivalenceBelow N (fun x : D.CheckClass => deg x) δ V degK δ' V' f) ∧
          (∃ f, IsEquivalenceBelow N degK δ' V' (fun x : D.CheckClass => deg x) δ V f) ∧
          ∀ x ∈ Finsupp.supported ℤ ℤ {x : D.CheckClass | deg x ≤ N},
            D.checkDifferential d (D.checkDifferential d x) = 0 ∧
            D.checkAction d σ (D.checkDifferential d x) =
              D.checkDifferential d (D.checkAction d σ x) := by
  obtain ⟨deg, hdeg, hdeg', N₀, hT⟩ := exists_isUnfolding hf ha d σ
  refine ⟨deg, hdeg, hdeg', N₀, fun N hN => ?_⟩
  obtain ⟨R, hR⟩ := hT N hN
  refine ⟨R, fun k hk P => ?_⟩
  obtain ⟨d', hd'⟩ := hR k hk P
  refine ⟨d', hd'.mono fun n hn L A hA => ?_⟩
  obtain ⟨Q, i, j, hu⟩ := hn A hA.isRange
  have := hA.finite.to_subtype
  obtain ⟨hOS, hOU, hSU⟩ := disjoint_classes D
  obtain ⟨hn, hm⟩ := isGradedCount hdeg d σ
  have hfin (M : ℤ) : {x ∈ irreducibleClasses D.isLocalFrameOn D.field D.perturbation ∪
      stableClasses _ _ _ | deg x ≤ M}.Finite := (hdeg.finite M).subset fun x hx =>
    ⟨fun h => hx.1.elim (hOU.le_bot ⟨·, h⟩) (hSU.le_bot ⟨·, h⟩), hx.2⟩
  have hK := hA.isGradedComplex hf (d' n)
  have hφ := hK.map φ
  rw [Push.differential, Push.action, mapEntries_matrixEndomorphism φ fun _ => Set.toFinite _,
    mapEntries_matrixEndomorphism φ fun _ => Set.toFinite _] at hφ ⊢
  rw [mapEntries_checkDifferential hdeg d σ, mapEntries_checkAction hdeg d σ]
  obtain ⟨h1, h2, -⟩ := (hu.map φ).exists_isEquivalenceBelow hOS hOU hSU hfin (hn.map φ) (hm.map φ)
    (fun _ => Set.toFinite _) (fun _ => Set.toFinite _) hφ
  exact ⟨h1, h2, (hu.exists_isEquivalenceBelow hOS hOU hSU hfin hn hm (fun _ => Set.toFinite _)
    (fun _ => Set.toFinite _) hK).2.2⟩

/-- **The “to” complex of a torsion class** is a complex, and the action commutes with the
differential. -/
theorem isGradedComplex_of_hasFlatConnection {deg : D.BlownUpClass → ℤ}
    (hdeg : MonopoleFloer.IsDegree D.isLocalFrameOn D.field D.perturbation deg) :
    IsGradedComplex (fun x : D.CheckClass => deg x) (D.checkDifferential d)
      (D.checkAction d σ) := by
  obtain ⟨deg', -, -, N₀, hN⟩ := exists_isEquivalenceBelow_check hf ha d σ (.id ℤ)
  have hc (x) : D.checkDifferential d (D.checkDifferential d x) = 0 ∧
      D.checkAction d σ (D.checkDifferential d x) =
        D.checkDifferential d (D.checkAction d σ x) := by
    obtain ⟨N₁, hN₁⟩ := (x.support.image fun x : D.CheckClass => deg' x).bddAbove
    obtain ⟨R, hR⟩ := hN (max N₁ N₀) (le_max_right _ _)
    obtain ⟨R', hR'⟩ := Push.exists_isClosedRange hf ha R
    obtain ⟨k, hk, -⟩ := exists_isHillFor ha ha (max R R')
    obtain ⟨P⟩ := nonempty_push hf ha σ.2 hk
    obtain ⟨_, h⟩ := hR k (hk.mono (le_max_left _ _)) P
    obtain ⟨n, h, A, hA⟩ := (h.and (hR' k (hk.mono (le_max_right _ _)) P)).exists
    exact (h hA).2.2 x fun y hy =>
      (hN₁ (Finset.mem_image_of_mem _ hy)).trans (le_max_left _ _)
  exact isGradedComplex_check hdeg d σ (fun x => (hc x).1) fun x => (hc x).2

end FurtherProofs.MonopoleKnot.SliceDatum
