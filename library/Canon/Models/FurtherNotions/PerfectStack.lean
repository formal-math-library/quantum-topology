import Canon.DerivedGeometry.SimplicialPerfectStack
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.PointwisePerfect
import Canon.Lemmas.FurtherTheory.InfinityCat.IndOfCompactObjects
import Canon.Lemmas.InfinityCat.IndCompletionRetract
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.Objects
import Canon.Models.FurtherTheory.SimplicialModules.PerfectModules
import Canon.Models.FurtherTheory.SimplicialModules.SheavesStable

/-!
# Perfect stacks and compact sheaves

On a perfect stack the compact sheaves are the dualisable ones.  Conversely a stack with affine
diagonal is perfect if its sheaves are compactly generated and the compact ones are the dualisable
ones: these are the perfect complexes.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms*, Propositions 3.6 and 3.9.

## Main results

* `FurtherNotions.isDualisable_iff_isPerfectModule`: the dualisable modules are the perfect ones.
* `FurtherNotions.isDualisable_iff_mem_perfectComplexes`: the dualisable sheaves are the perfect
  complexes.
* `FurtherNotions.isCardinalCompact_iff_isDualisable`: the compact sheaves on a perfect stack.
* `FurtherNotions.isPerfectQC_of_isCompactlyGenerated`, `FurtherNotions.isCompactlyGenerated_of_isPerfectQC`:
  the criterion and its converse.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat DerivedGeometry DerivedGeometry.Prestack
  FurtherTheory.SimplicialModules

namespace FurtherNotions

variable {k : Type u} [CommRing k]

/-- The dualisable modules are the perfect ones. -/
theorem isDualisable_iff_isPerfectModule
    (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
    (M : (underlying (familyFibreProj (simplicialModuleFamilyProj k) A) : SSet.{u + 1}) _⦋0⦌) :
    IsDualisable (familyFibreProj (simplicialModuleFamilyProj k) A) M ↔ IsPerfectModule A M := by
  obtain ⟨B, rfl⟩ := nerveEquiv.symm.surjective A
  exact (isDualisable_algebraModules_iff_forall_mem B).trans
    ⟨fun h Q hQ h₁ => h Q (fun {_} => h₁ _) hQ.2.1 hQ.1 hQ.2.2,
      fun h Q h₁ h₂ h₃ h₄ => h Q ⟨h₃, h₂, h₄⟩ fun _ => h₁⟩

variable {Y : Prestack k}

/-- The dualisable sheaves are the perfect complexes. -/
theorem isDualisable_iff_mem_perfectComplexes (x : (QC Y : SSet.{u + 1}) _⦋0⦌) :
    IsDualisable (qcProj Y) x ↔ x ∈ (perfectComplexes Y).obj _ := by
  rw [perfectComplexes, vertex_mem_fullSubcomplex_iff]
  exact (FurtherTheory.isDualisable_iff_forall_isDualisable_qcValue Y x).trans
    (forall_congr' fun _ => isDualisable_iff_isPerfectModule _ _)

/-- A retract of a perfect complex is a perfect complex. -/
theorem mem_perfectComplexes_of_retract {x z : (QC Y : SSet.{u + 1}) _⦋0⦌}
    (r : Retract (hoObj x) (hoObj z)) (hz : z ∈ (perfectComplexes Y).obj _) :
    x ∈ (perfectComplexes Y).obj _ := by
  rw [perfectComplexes, vertex_mem_fullSubcomplex_iff] at hz ⊢
  exact fun y Q hQ hU => hQ.2.2 (r.map (Truncated.mapHomotopyCategory
    ((truncation 2).map (FurtherTheory.qcValue Y y)))) (hz y Q hQ hU)

/-- On a perfect stack the compact sheaves are the dualisable ones. -/
theorem isCardinalCompact_iff_isDualisable (hY : IsPerfectQC Y)
    (x : (QC Y : SSet.{u + 1}) _⦋0⦌) :
    SSet.IsCardinalCompact Cardinal.aleph0.{u} x ↔ IsDualisable (qcProj Y) x := by
  rw [isDualisable_iff_mem_perfectComplexes]
  refine ⟨fun hx => ?_, fun hx => hY.2.2.2.2.2.2.1 ⟨x, hx⟩⟩
  obtain ⟨a, ⟨r⟩⟩ := hY.2.2.exists_retract hx
  exact mem_perfectComplexes_of_retract r a.2

/-- **A stack with affine diagonal is perfect** if its sheaves are compactly generated and the
compact ones are the dualisable ones. -/
theorem isPerfectQC_of_isCompactlyGenerated (hd : HasAffineDiagonal Y.proj)
    (hC : InfinityCat.IsCompactlyGenerated.{u} (QC Y : SSet.{u + 1}))
    (hc : ∀ x : (QC Y : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact Cardinal.aleph0.{u} x ↔ IsDualisable (qcProj Y) x) :
    IsPerfectQC Y := by
  have h x := (hc x).trans ((isDualisable_iff_mem_perfectComplexes x).trans
    (vertex_mem_fullSubcomplex_iff _))
  refine ⟨hd, ?_, hC.isIndCompletion h⟩
  rw [perfectComplexes, ← Set.ext h]
  exact (FurtherTheorems.PerfectStacks.isSmallStable_compactObjects (isStableCategory_qc Y) hC).2.2

/-- The sheaves on a perfect stack are compactly generated, if they have small mapping spaces. -/
theorem isCompactlyGenerated_of_isPerfectQC (hY : IsPerfectQC Y)
    (hloc : ∀ a b : (QC Y : SSet.{u + 1}) _⦋0⦌, ∃ (H : SSet.{u + 1})
      (_ : ∀ n, Small.{u} (H.obj n)) (f : H ⟶ SSet.homSpace (QC Y : SSet.{u + 1}) a b),
        SSet.IsWeakEquivalence f) :
    InfinityCat.IsCompactlyGenerated.{u} (QC Y : SSet.{u + 1}) := by
  obtain ⟨-, ⟨A, hA, F, hF⟩, hI⟩ := hY
  obtain ⟨_, _, G, -, hG⟩ := hF
  have : Quasicategory (QC Y : SSet.{u + 1}) := hI.2.1
  have : Small.{u} (A _⦋0⦌) := hA _
  have : Small.{u} (Set.range fun a => (F.app (Opposite.op ⦋0⦌) a).1) := small_range _
  refine isCompactlyGenerated_of_isIndCompletion hI (hasSmallColimits_qc Y) hloc
    (S := Set.range fun a => (F.app (Opposite.op ⦋0⦌) a).1) ?_ fun x hx => ?_
  · rintro _ ⟨a, rfl⟩
    exact (vertex_mem_fullSubcomplex_iff _).1 (F.app _ a).2
  · obtain ⟨i⟩ := nonempty_hoIso_map (perfectComplexes Y).ι (vertexIso_app_of_areNaturallyEquivalent
      hG ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩)
    exact ⟨_, ⟨_, rfl⟩, exists_isInvertibleEdge_of_iso i⟩

end FurtherNotions
