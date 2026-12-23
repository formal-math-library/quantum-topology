import Canon.Lemmas.LanglandsSpectral.HK.DiscStages
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.ChartedChain
import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscPolarised
import Canon.Lemmas.SatakeTheory.Existence.Spinor.NodeSections

/-!
# The quadratic form of a chain of modifications at one point

The adjoint sections of a chain off its point carry half the residue of the invariant form.  The
sections of a bundle of the chain with a frame are a Lagrangian lattice, and with those of any other
bundle they satisfy the hypotheses under which spinors have relative determinants.

## Main definitions

* `SatakeTheory.outerForm`: the quadratic form.

## Main results

* `SatakeTheory.polar_outerForm`
* `SatakeTheory.isPolarised_outerForm`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral QuadraticMap
open LanglandsTheory.ChainMoves (Disc)
open LanglandsTheory.Hecke (topNode)
open LanglandsStatement.FactorisationOperation (colour Label)
open SatakeTheory.OneLabel (wholeDisc wholeDisc_punctured)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (A : ChainPoint.{u, w} X (hopfGroup k H))
  (hA : (colour A.operation).isHecke = true) (i : 𝒜.Chart) {d : ℕ}
  (b : Module.Basis (Fin d) k (adjointComodule k H)) {β : Matrix (Fin d) (Fin d) k}
  (hβ : (Matrix.of (FDComod.coeff (adjointComodule k H) b)).transpose * β.map (algebraMap k H) *
    Matrix.of (FDComod.coeff (adjointComodule k H) b) = β.map (algebraMap k H))

/-- The quadratic form of a chart on the sections off the point: half the residue of the invariant
form. -/
def outerForm : QuadraticForm A.algebra (OuterSections A hA) :=
  residueForm (D := wholeDisc A) 𝒜 i (A.torsor (topNode hA)) b hβ

/-- Its polar form is the residue of the invariant form. -/
theorem polar_outerForm (hsymm : β.IsSymm) (s t : OuterSections A hA) :
    polar (outerForm 𝒜 A hA i b hβ) s t =
      residue 𝒜 i (wholeDisc A) (discForm (A.torsor (topNode hA)) b hβ s t) :=
  polar_residueForm (D := wholeDisc A) 𝒜 i (A.torsor (topNode hA)) b hβ hsymm s t

variable {𝒜 A hA i} [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
include hH

/-- The lattices of a chain at one point are polarised when the first has a frame, and the first has
vectors orthogonal to given ones and dual to another. -/
theorem isPolarised_outerForm_and_exists_polar (hsymm : β.IsSymm) (hdet : IsUnit β.det)
    (hone : (wholeDisc A).points.card = 1) (hi : 𝒜.mem i (wholeDisc A))
    {L : Set (Label A.operation)} (hL : L = Set.univ) {n n' : ChainNode A.operation}
    (h : ChainNode.AgreesOff n n' L) (hn : n.around L ≤ topNode hA) (hn' : n'.around L ≤ topNode hA)
    (hs : ∃ s : Disc A (n.around L) ⟶ (A.torsor (n.around L)).tot,
      s ≫ (A.torsor (n.around L)).proj = 𝟙 _) :
    IsPolarised (outerForm 𝒜 A hA i b hβ) (nodeRestrict hn) (nodeRestrict hn')
        (A.graphsSumIdeal L) (A.agreeing h) ∧
      ∀ (_ : Fin d) (F : Finset (OuterSections A hA)), ∃ x,
        (∀ v ∈ F, polar (outerForm 𝒜 A hA i b hβ) (nodeRestrict hn x) v = 0) ∧
          ∃ y, polar (outerForm 𝒜 A hA i b hβ) (nodeRestrict hn x) y = 1 := by
  subst hL
  obtain ⟨s, hs⟩ := hs
  refine isPolarised_and_exists_polar (D := wholeDisc A) (I := A.graphsSumIdeal Set.univ) b hβ
    hsymm hdet (wholeDisc_punctured A) hone hi (A.restrict hn) hs (fun _ => rfl) ?_ rfl
    (mem_agreeing_iff h hn hn' rfl) ?_ (powerStage_le_of_isStage hH A h)
  · let f := ChainNode.discHom A.disjoint hn'
    let := (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.toAlgebra
    exact (isLatticeMap_pullback _ b (hH.det_coeff_adjointComodule b) (f := f)
      (A.restrict hn')).injective
        (isBandIdeal_graphs (D := A.discOn Set.univ) (discOn_punctured A) f rfl).injective
  · refine (exists_isStage_agreeing hH A h).imp fun _ he e he' => ?_
    have h' := he e he'
    rwa [Module.finrank_eq_card_basis b, Fintype.card_fin,
      show (A.discOn Set.univ).points.card = 1 from hone, mul_one, mul_comm] at h'

/-- **The lattices of a chain at one point are polarised** when the first has a frame. -/
theorem isPolarised_outerForm (hsymm : β.IsSymm) (hdet : IsUnit β.det)
    (hone : (wholeDisc A).points.card = 1) (hi : 𝒜.mem i (wholeDisc A))
    {L : Set (Label A.operation)} (hL : L = Set.univ) {n n' : ChainNode A.operation}
    (h : ChainNode.AgreesOff n n' L) (hn : n.around L ≤ topNode hA) (hn' : n'.around L ≤ topNode hA)
    (hs : ∃ s : Disc A (n.around L) ⟶ (A.torsor (n.around L)).tot,
      s ≫ (A.torsor (n.around L)).proj = 𝟙 _) :
    IsPolarised (outerForm 𝒜 A hA i b hβ) (nodeRestrict hn) (nodeRestrict hn')
      (A.graphsSumIdeal L) (A.agreeing h) :=
  (isPolarised_outerForm_and_exists_polar b hβ hH hsymm hdet hone hi hL h hn hn' hs).1

end SatakeTheory
