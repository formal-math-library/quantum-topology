import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SatakeSupport
import Canon.Lemmas.MainEquivalence.HighestParts.SchubertPoles

/-!
# The poles of the crystals of intersection cohomology

Let `V` be an irreducible representation of highest weight `χ` and let `μ` be a dominant coweight.
The crystal of the intersection cohomology object of `μ` on pairs of bundles is supported where the
loop from the second bundle to the first has poles of order at most `μ χ` in `V`.

## Main results

* `SatakeTheory.OneLabel.zeroOver_satakeCrystal`: the support.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry LanglandsStatement
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.Prestack (QCoh)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LanglandsTheory.Kashiwara (avoiding)

namespace SatakeTheory.OneLabel

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] {ρ : MatrixRealisation k H}
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H)
  {B : BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule B N M →
      ρ.IsSatakeModule B (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule B)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ B E) {V : FDComod.{u, u} k H} {χ : X}

include hH hE hLE

/-- **The crystals of intersection cohomology have small poles.** -/
theorem zeroOver_satakeCrystal [Simple V] (hV : B.IsHighestWeight V χ) {μ : X →+ ℤ}
    (hμ : B.IsDominant μ) {A : ρ.SatakeCategory B} (hA : ρ.IsIntersectionCohomologySystem B μ A) :
    ZeroOver (avoiding _ {P | LoopChain.hasPoles V (μ χ) (1 : Fin 2) 0 P})
      ((satakeCrystal L).obj A) := by
  obtain ⟨m, hm⟩ := id hA
  exact fun y hy => MainEquivalence.zeroOver_satakeCrystal hE hLE hA y ⟨m, fun N hN h =>
    range_windowPoint_subset_of_avoiding hH hV hμ (hm N hN).1 hy h⟩

end SatakeTheory.OneLabel

end
