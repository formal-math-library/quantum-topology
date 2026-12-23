import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.ApartGenerators
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.SignDiagram

/-!
# Two steps and their joins as chains with roots

Generators of relative determinants for two steps, their joins and their output that the maps keep
make these chains ones with trivial roots.  Maps of algebras that keep the generators for the steps
keep all of them.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main definitions

* `SatakeTheory.SpacedSteps.JoinedGenerators`: the generators.
* `SatakeTheory.SpacedSteps.JoinedGenerators.joined`: the chains with roots.
* `SatakeTheory.SpacedSteps.JoinedGenerators.hom`: their maps.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral FactorisationOperation FactorisationOperad
open SatakeTheory.RunGenerators

namespace SatakeTheory

namespace RunGenerators

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C C' : ChainPoint.{u, u + 1} X (hopfGroup k H)} {g : RunGenerators C} {g' : RunGenerators C'}
  (hH : HopfAlgebra.IsReductive k H)

theorem isMapOverParts_hom {f : ChainPoint.Hom C C'} (s : Scalars g g' f) :
    IsMapOverParts f.operation f.map (hom hH s) :=
  inferInstanceAs ((RootedChainPoint.toBase k H X).IsHomLift
    ((RootedChainPoint.toBase k H X).map (hom hH s)) (hom hH s))

/-- Squares of maps that keep generators commute as those of the chains do. -/
theorem hom_comp_of_isKept {C₁ C₂ : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    {g₁ : RunGenerators C₁} {g₂ : RunGenerators C₂} {f₁ : ChainPoint.Hom C C₁}
    {f₁' : ChainPoint.Hom C₁ C'} {f₂ : ChainPoint.Hom C C₂} {f₂' : ChainPoint.Hom C₂ C'}
    (h₁ : IsKept g g₁ f₁) (h₁' : IsKept g₁ g' f₁') (h₂ : IsKept g g₂ f₂) (h₂' : IsKept g₂ g' f₂')
    (e : ChainPoint.Hom.comp f₁ f₁' = ChainPoint.Hom.comp f₂ f₂') :
    hom hH h₁.scalars ≫ hom hH h₁'.scalars = hom hH h₂.scalars ≫ hom hH h₂'.scalars :=
  hom_comp_eq hH _ _ _ _ e fun D => by
    simp only [Scalars.comp_scalar, scalarsOf_scalar, map_one]

/-- Maps that keep generators are inverse on one side when those of the chains are. -/
theorem hom_comp_eq_id {f : ChainPoint.Hom C C'} {f' : ChainPoint.Hom C' C} (h : IsKept g g' f)
    (h' : IsKept g' g f') (e : ChainPoint.Hom.comp f f' = ChainPoint.Hom.id C) :
    hom hH h.scalars ≫ hom hH h'.scalars = 𝟙 (g.rooted hH) := by
  rw [hom_comp_hom]
  refine (hom_congr hH e _ (isKept_id hH g).scalars fun D => ?_).trans (hom_eq_id hH _ fun _ => rfl)
  simp only [Scalars.comp_scalar, scalarsOf_scalar, map_one, mul_one]

end RunGenerators

namespace SpacedSteps

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {K R R' : CommAlgCat.{u} k}
  (p : ChartedPoint K X) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ) (hH : HopfAlgebra.IsReductive k H)

section Squares

variable {τ : Fin 2 → (K ⟶ R)} {hτ : IsPair p.value τ} {τ' : Fin 2 → (K ⟶ R')}
  {hτ' : IsPair p.value τ'} {φ : R ⟶ R'} {h : ∀ j, τ j ≫ φ = τ' j} {i : Fin 2}
  {gj : RunGenerators ((joinAt.{u, w} hτ i).chain p T l)}
  {gj' : RunGenerators ((joinAt hτ' i).chain p T l)}

include hH

/-- Maps of algebras keep generators for joins when they keep those for the steps. -/
theorem isKept_joinMap {gs : ∀ a, RunGenerators ((stepAt a (τ a)).chain p T l)}
    {gs' : ∀ a, RunGenerators ((stepAt a (τ' a)).chain p T l)}
    (hj : ∀ a, IsKept gj (gs a) ((joinToStepAt hτ i a).chain p T l))
    (hj' : ∀ a, IsKept gj' (gs' a) ((joinToStepAt hτ' i a).chain p T l))
    (hs : ∀ a, IsKept (gs a) (gs' a) ((stepMap φ a (h a)).chain p T l)) :
    IsKept gj gj' ((joinMap φ hτ hτ' h i).chain p T l) :=
  isKept_of_joinToStepAt p T l hH hj' _ fun a => by
    rw [← joinToStepAt_comp_stepMap]
    exact ((hj a).comp_iff hH).2 (hs a)

variable {gt : RunGenerators ((twoAt hτ).chain p T l)}
  {gt' : RunGenerators ((twoAt hτ').chain p T l)}
  (hJ : IsKept gj gj' ((joinMap φ hτ hτ' h i).chain p T l))

include hJ

/-- Maps of algebras keep the generator for the output when they keep those for a join. -/
theorem isKept_twoMap (ht : IsKept gj gt ((joinToTwoAt hτ i).chain p T l))
    (ht' : IsKept gj' gt' ((joinToTwoAt hτ' i).chain p T l)) :
    IsKept gt gt' ((twoMap φ hτ hτ' h).chain p T l) :=
  (ht.comp_iff hH).1 (by
    rw [joinToTwoAt_comp_twoMap]
    exact (hJ.comp_iff hH).2 ht')

variable (hT : IsKept gt gt' ((twoMap φ hτ hτ' h).chain p T l))

include hT

/-- A join keeps generators after a map of algebras when it does before. -/
theorem isKept_joinToTwoAt_map (ht : IsKept gj gt ((joinToTwoAt hτ i).chain p T l)) :
    IsKept gj' gt' ((joinToTwoAt hτ' i).chain p T l) :=
  (hJ.comp_iff hH).1 (by
    rw [← joinToTwoAt_comp_twoMap]
    exact (ht.comp_iff hH).2 hT)

/-- A join keeps generators before an injective map of algebras when it does after. -/
theorem isKept_joinToTwoAt_of_injective (hφ : Function.Injective φ.hom)
    (ht' : IsKept gj' gt' ((joinToTwoAt hτ' i).chain p T l)) :
    IsKept gj gt ((joinToTwoAt hτ i).chain p T l) :=
  hT.of_comp hH hφ (fun D => ⟨D, (RootSet.isComap_id_iff.2 rfl).eq_comap.symm⟩) (by
    rw [joinToTwoAt_comp_twoMap]
    exact (hJ.comp_iff hH).2 ht')

end Squares

/-- Generators for two steps, their joins and their output that the maps keep. -/
structure JoinedGenerators {τ : Fin 2 → (K ⟶ R)} (hτ : IsPair p.value τ) where
  /-- The generators for the steps. -/
  step (a : Fin 2) : RunGenerators ((stepAt.{u, w} a (τ a)).chain p T l)
  /-- The generators for the joins. -/
  join (i : Fin 2) : RunGenerators ((joinAt hτ i).chain p T l)
  /-- The generator for the output. -/
  two : RunGenerators ((twoAt hτ).chain p T l)
  isKept_toStep (i a : Fin 2) : IsKept (join i) (step a) ((joinToStepAt hτ i a).chain p T l)
  isKept_toTwo (i : Fin 2) : IsKept (join i) two ((joinToTwoAt hτ i).chain p T l)

namespace JoinedGenerators

variable {p T l} {τ : Fin 2 → (K ⟶ R)} {hτ : IsPair p.value τ}

/-- **The chains with roots of two steps and their joins.** -/
def joined (G : JoinedGenerators.{u, u + 1} p T l hτ) : JoinedChains k H X R where
  step a := (G.step a).rooted hH
  join i := (G.join i).rooted hH
  two := G.two.rooted hH
  toStep i a := RunGenerators.hom hH (G.isKept_toStep i a).scalars
  toTwo i := RunGenerators.hom hH (G.isKept_toTwo i).scalars
  isMapOver_toStep i a := isMapOverParts_hom hH (G.isKept_toStep i a).scalars
  isMapOver_toTwo i := isMapOverParts_hom hH (G.isKept_toTwo i).scalars

variable {τ' : Fin 2 → (K ⟶ R')} {hτ' : IsPair p.value τ'} {φ : R ⟶ R'} {h : ∀ j, τ j ≫ φ = τ' j}
  {G : JoinedGenerators.{u, u + 1} p T l hτ} {G' : JoinedGenerators.{u, u + 1} p T l hτ'}
  (hs : ∀ a, IsKept (G.step a) (G'.step a) ((stepMap φ a (h a)).chain p T l))

/-- **The map of the chains with roots under a map of algebras.** -/
def hom : (G.joined hH).Hom (G'.joined hH) φ :=
  have hJ i := isKept_joinMap p T l hH (G.isKept_toStep i) (G'.isKept_toStep i) hs
  have hT := isKept_twoMap p T l hH (hJ 0) (G.isKept_toTwo 0) (G'.isKept_toTwo 0)
  { step := fun a => RunGenerators.hom hH (hs a).scalars
    join := fun i => RunGenerators.hom hH (hJ i).scalars
    two := RunGenerators.hom hH hT.scalars
    isMapOver_step := fun a => isMapOverParts_hom hH (hs a).scalars
    isMapOver_join := fun i => isMapOverParts_hom hH (hJ i).scalars
    isMapOver_two := isMapOverParts_hom hH hT.scalars
    toStep_comm := fun i a =>
      hom_comp_of_isKept hH _ _ _ _ (joinToStepAt_comp_stepMap p T l φ hτ hτ' h i a)
    toTwo_comm := fun i =>
      hom_comp_of_isKept hH _ _ _ _ (joinToTwoAt_comp_twoMap p T l φ hτ hτ' h i) }

end JoinedGenerators

end SpacedSteps

end SatakeTheory
