import Canon.Lemmas.MainEquivalence.Centre.Proofs.PinnedCentre
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.Projectors
import Canon.Lemmas.MainEquivalence.VacuumFibre.Proofs.VacuumPart

/-!
# The faithful characters of the centre

Let `G` be simply connected of type `A`, and the genus positive.  The part of the vacuum object on
which the centre acts by a faithful character is not zero, so the projector to it is not.

## Main results

* `SatakeTheory.MainEquivalence.projector_ne_zero`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits
open HopfAlgebra (Pinning)
open _root_.MainEquivalence (IsTypeA)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}

/-- The part of the vacuum object of a character is zero if the projector to it is. -/
theorem LanglandsDatum.isZero_vacuumPart (D : LanglandsDatum X P Pd)
    (hZ : SchemeTorsor.IsCentralPoint (centreMap P)) [Finite (CentrePoints P)]
    {χ : CentrePoints P →* kˣ} (h : D.projector hZ χ = 0) : IsZero (D.vacuumPart hZ χ) := by
  let ρ := twistAction (D.centreAction hZ) χ
  have h₁ : (fixedPartι k ρ).app D.vacuum ≫ (fixedPartπ k ρ).app D.vacuum = 𝟙 _ :=
    fixedPartι_π_app k ρ D.vacuum
  have h₂ : (fixedPartπ k ρ).app D.vacuum ≫ (fixedPartι k ρ).app D.vacuum = 0 :=
    (congrArg (fun β : CatCenter _ => β.app D.vacuum) (fixedPartπ_ι k ρ)).trans h
  have h₃ := congrArg (fun z => (fixedPartι k ρ).app D.vacuum ≫ z ≫
    (fixedPartπ k ρ).app D.vacuum) h₂
  refine (IsZero.iff_id_eq_zero _).2 ?_
  simpa only [Category.assoc, h₁, Category.comp_id, zero_comp, comp_zero] using h₃

variable [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum Hd)]

/-- **The faithful characters of the centre occur in the vacuum object.** -/
theorem projector_ne_zero (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
    (D : LanglandsDatum X P Pd) (hZ : SchemeTorsor.IsCentralPoint (centreMap P))
    (hX : 1 ≤ curveGenus X) {m : ℕ} {ν : Fin m → Λ} (hν : IsTypeA P ν)
    (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤) {χ : CentrePoints P →* kˣ}
    (hχ : Function.Injective χ) : D.projector hZ χ ≠ 0 := by
  have := finite_centre hG hP
  exact fun h => (hom_vacuumPart hG hGd D hZ hν hP hX hχ).2.2 (D.isZero_vacuumPart hZ h)

end SatakeTheory.MainEquivalence

end
