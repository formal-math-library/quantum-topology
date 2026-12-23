import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CommonCharts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.FrameProducts

/-!
# Chains with frames along their steps

## Main definitions

* `MainEquivalence.hasStepFrames`: the chains over an operation with charts with spinors and with
  frames of the unipotent radical along their steps.

## Main results

* `MainEquivalence.hasStepFrames_of_hom`: morphisms of chains keep the property.
* `MainEquivalence.nonempty_rootProduct_hasStepFrames`: these chains have products of canonical
  roots with ratios of a line.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement SatakeTheory
open LanglandsStatement.FactorisationOperation (colour Label)

set_option linter.unusedSectionVars false -- slow on relative determinants

namespace MainEquivalence

/-- The sections that vanish to order zero are all. -/
theorem deepRange_zero {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {A : ChainPoint.{u, w} X (hopfGroup k H)}
    (W : FDComod.{u, u} k H) (hA : (colour A.operation).isHecke = true)
    (m : ChainNode A.operation) : deepRange W hA m 0 = bundleRange W hA m := by
  rw [deepRange, pow_zero, Ideal.one_eq_top, Submodule.top_smul]
  exact Submodule.map_top _

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] (hH : IsReductive k H)
  (hH' : IsReductive k H') {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {F' : AdjointForm k H'} (S : LieSplitting π F' F) {ρ : FactorisationOperation.{w}}

variable (𝒜 ρ) in
/-- The chains over an operation with charts with spinors and with bases of the unipotent radical
after their steps modulo multiples of the sections before. -/
def hasStepFrames : ObjectProperty (ChainPoint.{u, w} X (hopfGroup k H')) := fun B =>
  B.operation = ρ ∧ hasSpinorCharts π 𝒜 F F' B ∧
    ∀ (hB : (colour B.operation).isHecke = true) (D : RootSet B.operation),
      ∃ (e q : ℕ) (u : Fin q → OuterBundle B S.pos hB),
        IsBasisModulo (deepRange S.pos hB D.before e) (bundleRange S.pos hB D.after) u

include hH hH' in
/-- **Morphisms of chains** keep the property. -/
theorem hasStepFrames_of_hom {B B' : ChainPoint.{u, w} X (hopfGroup k H')} (f : B ⟶ B')
    (h : B'.operation = ρ) (hB : hasStepFrames 𝒜 S ρ B) : hasStepFrames 𝒜 S ρ B' := by
  obtain ⟨h₀, ⟨⟨i, hi⟩, j, hj⟩, h₁⟩ := hB
  have : Subsingleton (Label B.operation) := hi.subsingleton
  have : Subsingleton (Label B'.operation) := by
    rw [h, ← h₀]
    infer_instance
  have hh : (colour B'.operation).isHecke = true := by
    rw [h, ← h₀]
    exact hi.isHecke
  have hi' := hi.map hH' f hh
  have hj' : IsSpinorChart 𝒜 F (induced π B').chain j := hj.map hH ((chainFunctor π X).map f) hh
  refine ⟨h, ⟨⟨i, hi'⟩, j, hj'⟩, fun _ D' => ?_⟩
  let D := RootSet.comap (ChainPoint.Hom.operation f) D'
  have hD : RootSet.IsComap (ChainPoint.Hom.operation f) D D' := RootSet.isComap_comap _ D'
  have h₂ : D.before.around D.labels ≤ (D'.before.around D'.labels).lift _ := hD.before_le_lift
  have h₃ : D.after.around D.labels ≤ (D'.after.around D'.labels).lift _ := hD.after_le_lift
  obtain ⟨e, q, u, hu⟩ := h₁ hi.isHecke D
  rw [RootSet.labels_eq_univ, RootSet.labels_eq_univ] at h₂ h₃
  exact ⟨e, q, _, S.isBasisModulo_posPush hH (induced π B) (induced π B') hi (hj.of_mem hi.mem) hi'
    (hj'.of_mem hi'.mem) f h₃ h₂ hu⟩

include hH hH' in
/-- **These chains have products of canonical roots with ratios of a line.** -/
theorem nonempty_rootProduct_hasStepFrames {R : StackLine (bunStack X (hopfGroup k H'))}
    (M : StepScalars.{u, w} 𝒜 S.pos R) :
    Nonempty (RootProduct hH hH' R (P := hasStepFrames 𝒜 S ρ) fun _ h => h.2.1) := by
  refine nonempty_rootProduct hH hH' S M _ fun B hB D => ?_
  obtain ⟨e, q, u, hu⟩ := hB.2.2 (isSpinorChart_chosen hB.2.1).isHecke D
  obtain ⟨p, v, hv⟩ := exists_isBasisModulo_deepRange (isSpinorChart_chosen hB.2.1) S.pos D.before
    (Nat.zero_le e)
  rw [deepRange_zero] at hv
  exact ⟨e, p, q, v, u, hv, hu⟩

end MainEquivalence
