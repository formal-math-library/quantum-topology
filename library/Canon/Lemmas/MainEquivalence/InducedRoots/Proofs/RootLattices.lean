import Canon.Lemmas.SatakeTheory.Existence.Spinor.Proofs.SpinorRoot

/-!
# The lattices of the canonical root of a run

## Main results

* `SatakeTheory.IsSpinorChart.isLagrangian`: the sections of a bundle are Lagrangian.
* `SatakeTheory.IsSpinorChart.exists_spinor_before_after`: spinors move the first lattice of a run to
  the second.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral SatakeTheory QuadraticMap
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsTheory.Hecke (topNode le_topNode)

set_option linter.unusedSectionVars false -- slow on relative determinants

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} 

theorem range_outerMap [IsSmoothProjectiveCurve X.hom] {A : ChainPoint.{u, w} X (hopfGroup k H)}
    (hA : (colour A.operation).isHecke = true) {L : Set (Label A.operation)} (hL : L = Set.univ)
    (n : ChainNode A.operation) : LinearMap.range (outerMap hA hL n) = outerRange hA n := by
  subst hL
  rfl

variable [CharZero k] [IsAlgClosed k]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {A : ChainPoint.{u, w} X (hopfGroup k H)} {i : 𝒜.Chart} (hA : IsSpinorChart 𝒜 F A i)
  (D : RootSet A.operation) [Subsingleton (Label A.operation)]

theorem IsSpinorChart.before_eq :
    (hA.toSpinorSpace hH).before D = outerRange hA.isHecke D.before := 
  range_outerMap hA.isHecke D.labels_eq_univ D.before

theorem IsSpinorChart.after_eq :
    (hA.toSpinorSpace hH).after D = outerRange hA.isHecke D.after :=
  range_outerMap hA.isHecke D.labels_eq_univ D.after

theorem IsSpinorChart.isLagrangian (n : ChainNode A.operation) :
    IsLagrangian (hA.toSpinorSpace hH).form (outerRange hA.isHecke n) :=
  isLagrangian_range_nodeRestrict F.basis F.invariant hH F.isSymm F.isUnit_det hA.card_points hA.mem
    rfl (le_topNode hA.isHecke n ∅) (hA.exists_frame n)

theorem IsSpinorChart.isLagrangian_before :
    IsLagrangian (hA.toSpinorSpace hH).form ((hA.toSpinorSpace hH).before D) :=
  (hA.before_eq hH D) ▸ hA.isLagrangian hH D.before

theorem IsSpinorChart.exists_spinor_before_after :
    ∃ c ∈ vectorGroup (hA.toSpinorSpace hH).form, ∃ ρ ν ε,
      IsSpinor (hA.toSpinorSpace hH).form ρ ν ε c ∧
        ((hA.toSpinorSpace hH).before D).map (ρ : _ →ₗ[A.algebra] _) =
          (hA.toSpinorSpace hH).after D :=
  (hA.toSpinorSpace hH).exists_spinor_res D.labels_eq_univ D.labels_eq_univ D.before D.after

end SatakeTheory
