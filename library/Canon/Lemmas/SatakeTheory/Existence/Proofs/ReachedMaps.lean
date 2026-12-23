import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.BackLift
import Canon.Lemmas.SatakeTheory.Existence.Proofs.StratumLift

/-!
# Maps of chains over a part whose labels reach those of the whole

Let the labels of a part of an operation go onto those of the whole, and let the Hecke inputs be
those of the part.  Maps of chains with roots over the whole are then those of their restrictions to
the part: restriction is fully faithful.

## Main results

* `SatakeTheory.LocalHecke.existsUnique_hom_of_reachesSteps`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke HopfAlgebra

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)

include hH

/-- **Maps of chains over the part lift uniquely**: let `m : a ⟶ b` be a restriction to the part.
Every map from a chain over the whole to `b` over the map of operations factors through `m` by
exactly one map over the whole. -/
theorem existsUnique_hom_of_reachesSteps {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}
    (h : ReachesSteps f) {a a' b : RootedChainPoint.{u, u + 1} k H X} {m : a ⟶ b} {g : a' ⟶ b}
    (hm : IsMapOver (RootedChainPoint.toBase k H X) f m)
    (hg : IsMapOver (RootedChainPoint.toBase k H X) f g) :
    ∃! χ : a' ⟶ a, IsMapOver (RootedChainPoint.toBase k H X) (𝟙 ρ) χ ∧ χ ≫ m = g := by
  obtain ⟨-, hb, aa, -⟩ := id hm
  change b.chain.operation = σ at hb
  subst hb
  have hid : (RootedChainPoint.toBase k H X).IsHomLift
      (Prod.mkHom (𝟙 b.chain.operation) (𝟙 b.chain.algebra)) (𝟙 b) :=
    KeepsSteps.isHomLift_of_isMapOver ⟨rfl, rfl, rfl, Prod.ext (by
      simp only [CategoryTheory.Functor.map_id, prod_id_fst, eqToHom_refl, Category.id_comp]
      exact (Category.comp_id (𝟙 b.chain.operation)).symm) rfl⟩ rfl
  have hmR := KeepsSteps.isHomLift_of_isMapOver hm rfl
  have hgR := KeepsSteps.isHomLift_of_isMapOver hg rfl
  obtain ⟨χ, ⟨h₁, h₂, -⟩, hu⟩ := existsUnique_hom_of_square (invertible_runDet_chainPoint hH)
    (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
    (fun P {_ _ _} h => (RunMul.exists_bijective_runCompositeMap hH P h).imp fun _ h => h.2)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h') h.isGluingSquare m m (𝟙 b) (𝟙 b) g g
    hmR hmR hid hid rfl hgR hgR rfl
  exact ⟨χ, ⟨KeepsSteps.isMapOver_of_isHomLift h₁, h₂⟩, fun χ' ⟨h₁', h₂'⟩ =>
    hu χ' ⟨KeepsSteps.isHomLift_of_isMapOver h₁' aa, h₂', h₂'⟩⟩

end SatakeTheory.LocalHecke

end
