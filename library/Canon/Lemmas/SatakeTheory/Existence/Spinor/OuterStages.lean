import Canon.Lemmas.SatakeTheory.Existence.Spinor.OuterForm
import Canon.Lemmas.SatakeTheory.Existence.Spinor.StageSystems

/-!
# Maps of adjoint sections keep small stages

For a chain of modifications at one point, a map of the sections off the point that is linear over
the functions on the sections of two bundles keeps arbitrarily small stages of their relative
determinant: the agreeing pairs over powers of the ideal of the point.

## Main results

* `SatakeTheory.keepsStages_outerForm`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral
open LanglandsTheory.ChainMoves (Disc)
open LanglandsTheory.Hecke (topNode)
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.OneLabel (wholeDisc wholeDisc_punctured)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {𝒜 : HalfFormAtlas X} {A : ChainPoint.{u, w} X (hopfGroup k H)}
  {hA : (colour A.operation).isHecke = true} {i : 𝒜.Chart} {d : ℕ}
  (b : Module.Basis (Fin d) k (adjointComodule k H)) {β : Matrix (Fin d) (Fin d) k}
  (hβ : (Matrix.of (FDComod.coeff (adjointComodule k H) b)).transpose * β.map (algebraMap k H) *
    Matrix.of (FDComod.coeff (adjointComodule k H) b) = β.map (algebraMap k H))
  [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
include hH

/-- **Maps of adjoint sections keep small stages**, if they are linear over the functions around the
point. -/
theorem keepsStages_outerForm (hsymm : β.IsSymm) (hdet : IsUnit β.det)
    (hone : (wholeDisc A).points.card = 1) (hi : 𝒜.mem i (wholeDisc A))
    {L : Set (Label A.operation)} (hL : L = Set.univ) {n n' : ChainNode A.operation}
    (h : ChainNode.AgreesOff n n' L) (hn : n.around L ≤ topNode hA) (hn' : n'.around L ≤ topNode hA)
    (hs : ∃ s : Disc A (n.around L) ⟶ (A.torsor (n.around L)).tot,
      s ≫ (A.torsor (n.around L)).proj = 𝟙 _)
    {a : A.SectionsOn L n →ₗ[functionsFunctor.obj (A.discOn L)] A.SectionsOn L n}
    {a' : A.SectionsOn L n' →ₗ[functionsFunctor.obj (A.discOn L)] A.SectionsOn L n'}
    {v : OuterSections A hA →ₗ[A.algebra] OuterSections A hA}
    (ha : ∀ x, nodeRestrict hn (a x) = v (nodeRestrict hn x))
    (ha' : ∀ x, nodeRestrict hn' (a' x) = v (nodeRestrict hn' x)) :
    KeepsStages (outerForm 𝒜 A hA i b hβ) (nodeRestrict hn) (A.graphsSumIdeal L) (A.agreeing h)
      v := by
  have H := isPolarised_outerForm b hβ hH hsymm hdet hone hi hL h hn hn' hs
  subst hL
  obtain ⟨s, hs⟩ := hs
  obtain ⟨γ, hγ⟩ := exists_map_of_section _ hs
  have hT := 𝒜.span_coordinate hi (wholeDisc_punctured A) hone
  obtain ⟨E, hE⟩ := DiscExpansion.exists_series_eq_X (wholeDisc_punctured A) hone hT
  let := (isUnit_two (wholeDisc A)).invertible
  refine H.keepsStages_of_linear hT (E.exists_eq_baseHom_add hE)
    (LanglandsTheory.DiscSections.frameBasis γ hγ b) ?_ (powerStage_le_of_isStage hH A h) ha ha'
  refine (exists_isStage_agreeing hH A h).imp fun _ he e he' => ?_
  have h' := he e he'
  rwa [Module.finrank_eq_card_basis b, Fintype.card_fin,
    show (A.discOn Set.univ).points.card = 1 from hone, mul_one, mul_comm] at h'

end SatakeTheory
