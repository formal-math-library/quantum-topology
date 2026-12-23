import Canon.Lemmas.LanglandsTheory.RelativeDet.PushedPowerStage
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap

/-!
# Images of small stages along a morphism of chains

## Main results

* `SatakeTheory.exists_imageStage_le`: every stage over the part contains the image of a stage of the
  whole below a given one.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral LanglandsTheory
open LanglandsStatement.ChainPoint LanglandsStatement.RankedDet

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A B : ChainPoint.{u, w} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
  {L : Set (FactorisationOperation.Label A.operation)}
  {L' : Set (FactorisationOperation.Label B.operation)}
  (hL : L = FactorisationOperation.labelMap g.operation '' L')
  {m m' : ChainNode A.operation} {n n' : ChainNode B.operation}
  (h : ChainNode.AgreesOff m m' L) (h' : ChainNode.AgreesOff n n' L')
  (hb : m.around L ≤ (n.around L').lift g.operation)
  (ha : m'.around L ≤ (n'.around L').lift g.operation)

include hH hL in
/-- **Images of small stages are small.** -/
theorem exists_imageStage_le (s : Stage A.algebra (A.graphsSumIdeal L) (A.agreeing h))
    (t : Stage B.algebra (B.graphsSumIdeal L') (B.agreeing h')) :
    letI := g.map.hom.toRingHom.toAlgebra
    ∃ u : Stage A.algebra (A.graphsSumIdeal L) (A.agreeing h), u.1.1 ≤ s.1.1 ∧
      imageStage (pushSections g hb) (pushSections g ha) u.1.1 ≤ t.1.1 := by
  let _ := g.map.hom.toRingHom.toAlgebra
  obtain ⟨e₀, h₀⟩ := exists_isStage_agreeing hH A h
  obtain ⟨e₁, h₁⟩ := powerStage_le_of_isStage hH A h s
  obtain ⟨e₂, h₂⟩ := powerStage_le_of_isStage hH B h' t
  let e := max e₀ (max e₁ e₂)
  have he₀ := h₀ e (le_max_left _ _)
  refine ⟨⟨(_, _), he₀.1⟩, h₁ e ((le_max_left _ _).trans (le_max_right _ _)),
    le_trans ?_ (h₂ e ((le_max_right _ _).trans (le_max_right _ _)))⟩
  have hc := isParamChange_pushSections hH g hL h h' hb ha
  refine (hc.imageStage_powerStage_eq he₀.2).le.trans ?_
  exact inf_le_inf_left _ (Submodule.comap_mono (Submodule.smul_mono_left
    (Ideal.pow_right_mono (map_graphsFunctionsIdeal_le _) e)))

end SatakeTheory
