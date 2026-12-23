import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.QuasiSmoothClauses
import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentQuasiSmooth
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ChartHomology
import Canon.Lemmas.SatakeTheory.Existence.Strata.FullStable
import Canon.Lemmas.SatakeTheory.Unique.Cobar.Proofs.AbsoluteLimits

/-!
# Coherent sheaves with prescribed singular support

## Main results

* `SatakeTheory.isTriangulated_supportedCoherent`: they form a triangulated subcategory.
* `SatakeTheory.mem_supportedCoherent_of_factorsFiniteSums`: compact sheaves are among them.
* `SatakeTheory.isCoherent_valueTuple_of_mem_supportedCoherent`: their values are coherent.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- **Coherent sheaves with prescribed singular support** on a quasi-smooth stack form a
triangulated subcategory. -/
theorem isTriangulated_supportedCoherent (hY : IsQuasiSmoothStack Y) (N : SupportCondition Y)
    {Q : ObjectProperty (StableHomotopy (isStableCategory_qcoh Y))}
    (hQ : ∀ M, Q M ↔ M.as.as ∈ (supportedCoherent Y N).obj (op ⦋0⦌)) :
    Q.IsTriangulated ∧ Q.IsClosedUnderIsomorphisms := by
  have := quasicategory_dgAlgebra k
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1
  obtain ⟨hS, -, hdet⟩ := qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange Y
  obtain ⟨hV, hr, -⟩ := isStableCategory_isExact_supportedCoherent (N := N) hS hdet
    fun y => have := hft y; Algebra.FiniteType.isNoetherianRing k _
  have := hS.quasicategory
  have := hV.quasicategory
  let F := StableHomotopy.map hV (isStableCategory_qcoh Y) (supportedCoherent Y N).ι
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_of_isRightExact hV
    (isStableCategory_qcoh Y) hr
  have : F.Full := ⟨fun {A B} φ => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective A
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective B
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
    obtain ⟨e', rfl⟩ := exists_map_ι_eq e
    exact ⟨Truncated.HomotopyCategory.homMk e'.toTruncated, rfl⟩⟩
  have e : F.essImage = Q := by
    ext A
    rw [hQ]
    exact ⟨fun ⟨B, ⟨h⟩⟩ => mem_supportedCoherent_of_iso h.symm B.as.as.2,
      fun h => ⟨SSet.hoObj ⟨A.as.as, h⟩, ⟨Iso.refl _⟩⟩⟩
  exact ⟨e ▸ inferInstanceAs F.essImage.IsTriangulated, e ▸ inferInstance⟩

/-- Compact sheaves on a perfect quasi-smooth stack are coherent with prescribed singular support,
if the support condition contains the zero sections. -/
theorem mem_supportedCoherent_of_factorsFiniteSums (hY : IsQuasiSmoothStack Y)
    (hP : IsPerfectArtinStack Y) {N : SupportCondition Y}
    (hN : ∀ y, DG.zeroSectionLocus (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⊆ N y)
    {M : StableHomotopy (isStableCategory_qcoh Y)} (hM : factorsFiniteSums.{u} _ M) :
    M.as.as ∈ (supportedCoherent Y N).obj (op ⦋0⦌) := by
  have h := CoarseFunctor.Vanishing.factorsFiniteSums_iff_isCardinalCompact
    (hC := isStableCategory_qcoh Y) (isCocomplete_qcoh Y) M
  have hp := isPerfectObject_of_isDualisable Y ((hP.2.2 M.as.as).1 (h.1 hM))
  exact mem_supportedCoherent_of_isPerfectObject (noetherian_isCoherent_smoothPoints hY) hN hp

/-- Coherent sheaves with prescribed singular support have coherent values. -/
theorem isCoherent_valueTuple_of_mem_supportedCoherent {N : SupportCondition Y}
    {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hM : M ∈ (supportedCoherent Y N).obj (op ⦋0⦌))
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (a) :
    ((valueTuple Y M y.1).obj a).toDGModule.IsCoherent := by
  have h := (InfinityCat.vertex_mem_fullSubcomplex_iff M).1 hM y
  rw [sectionValue_eq_underlyingEvaluation] at h
  exact (h.2 a).1

end SatakeTheory

end
