import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.InitialPoint
import Canon.Models.FurtherNotions.PerfectStack

/-!
# Affine schemes are perfect

`Spec k` is a perfect stack over every commutative ring `k`.  Unless `k` is zero, some of its
quasi-coherent sheaves are not perfect.

## Main results

* `DerivedGeometry.FurtherTheory.isPerfectQC_point`.
* `DerivedGeometry.FurtherTheory.compactlyGenerated_qc_point`: the sheaves on `Spec k`.
* `DerivedGeometry.FurtherTheory.exists_not_isDualisable_point`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat FurtherTheory.SimplicialModules

namespace DerivedGeometry.FurtherTheory

variable (k : Type u) [CommRing k]

/-- The sheaves on `Spec k` are compactly generated, and the compact ones are the dualisable
ones. -/
theorem compactlyGenerated_qc_point :
    InfinityCat.IsCompactlyGenerated.{u} (Prestack.QC (Prestack.point k) : SSet.{u + 1}) ∧
      ∀ x : (Prestack.QC (Prestack.point k) : SSet.{u + 1}) _⦋0⦌,
        SSet.IsCardinalCompact.{u} Cardinal.aleph0 x ↔
          IsDualisable (Prestack.qcProj (Prestack.point k)) x :=
  (compactlyGenerated_qc_point_iff k).2
    (compactlyGenerated_algebraModules (Prestack.point.groundRing k))

/-- **`Spec k` is perfect, over every commutative ring.** -/
theorem isPerfectQC_point : Prestack.IsPerfectQC (Prestack.point k) :=
  FurtherNotions.isPerfectQC_of_isCompactlyGenerated (Prestack.point.hasAffineDiagonal k)
    (compactlyGenerated_qc_point k).1 (compactlyGenerated_qc_point k).2

/-- **Over a nonzero ring some sheaf on the point is not perfect**, though it is compact for the
first uncountable cardinal. -/
theorem exists_not_isDualisable_point [Nontrivial k] :
    ∃ x : (Prestack.QC (Prestack.point k) : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} (Cardinal.aleph 1) x ∧
        ¬ IsDualisable (Prestack.qcProj (Prestack.point k)) x := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  obtain ⟨v, hv, hv'⟩ := exists_isStronglyInitial_point k
  obtain ⟨e, he, hp⟩ := exists_isEquivalence_qc_of_isStronglyInitial (Prestack.point k) hv
  have : Nontrivial (CommAlgCat.of k k) := inferInstanceAs (Nontrivial k)
  have h : ∃ z : (underlying (familyFibreProj (simplicialModuleFamilyProj k)
      (nerveEquiv.symm (Prestack.point.groundRing k))) : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} (Cardinal.aleph 1) z ∧ ¬ IsDualisable (familyFibreProj
        (simplicialModuleFamilyProj k) (nerveEquiv.symm (Prestack.point.groundRing k))) z :=
    exists_not_isDualisable_algebraModules (CommAlgCat.of k k)
  rw [← hv'] at h
  obtain ⟨z, hz, hz'⟩ := h
  obtain ⟨x, hx, hd⟩ := exists_counterpart_of_isEquivalence (C := Prestack.qcMonoidal hq _)
    (D := ⟨_, familyFibreProj (simplicialModuleFamilyProj k) _, hq.2 _⟩) he hp z
  exact ⟨x, (hx _).2 hz, fun h => hz' (hd.1 h)⟩

end DerivedGeometry.FurtherTheory
