import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.JoinGenerators
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.SignSquares
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.TurnValues

/-!
# Generators of relative determinants for joins with labels apart

Where two steps do not meet, generators for the joins in both orders come from generators for the
joins with labels apart.  The second order changes those of the steps by squares with product one,
so both orders have one generator for the output.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main results

* `SatakeTheory.SpacedSteps.isScaledAt_apartToJoinAt`: the factors of the second order.
* `SatakeTheory.SpacedSteps.exists_isKept_separatedAt`: generators for the output with labels apart.
* `SatakeTheory.SpacedSteps.isKept_joinToTwoAt_of_apart`: both orders have one generator there.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral FactorisationOperation FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.RunGenerators

namespace SatakeTheory.RunGenerators

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C C' C'' : ChainPoint.{u, w} X (hopfGroup k H)} {g : RunGenerators C} {g' : RunGenerators C'}
  {g'' : RunGenerators C''} {f : ChainPoint.Hom C C'} {f' : ChainPoint.Hom C' C''}
  (hH : HopfAlgebra.IsReductive k H)

include hH

/-- After a map that keeps generators, a map does so when the composite does. -/
theorem IsKept.comp_iff (h : IsKept g g' f) :
    IsKept g g'' (ChainPoint.Hom.comp f f') ↔ IsKept g' g'' f' :=
  forall_congr' fun _ => isScaledAt_comp_iff hH (h _)

/-- Before a map that keeps generators and is injective on functions and onto runs, a map keeps
generators when the composite does. -/
theorem IsKept.of_comp (h' : IsKept g' g'' f') (hf' : Function.Injective f'.map.hom)
    (hs : Function.Surjective (RootSet.comap f'.operation))
    (h : IsKept g g'' (ChainPoint.Hom.comp f f')) : IsKept g g' f := fun D' => by
  obtain ⟨D'', rfl⟩ := hs D'
  refine isScaledAt_of_comp hH (h' D'') hf' ?_
  rw [map_one]
  exact h D''

end SatakeTheory.RunGenerators

namespace SatakeTheory.SpacedSteps

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {K R : CommAlgCat.{u} k}
  (p : ChartedPoint K X) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ) (hH : HopfAlgebra.IsReductive k H)

variable {τ : Fin 2 → (K ⟶ R)} {hτ : IsPair p.value τ}
  {hu : ∀ i j, i ≠ j → IsUnit ((τ i).hom p.value - (τ j).hom p.value)}
  {gs : ∀ a, RunGenerators ((stepAt.{u, w} a (τ a)).chain p T l)}
  {gj : ∀ i, RunGenerators ((joinAt hτ i).chain p T l)}
  (hj : ∀ i a, IsKept (gj i) (gs a) ((joinToStepAt hτ i a).chain p T l))
  {m : ℤ} (hm : ∀ a D, IsScaledAt (gs a) (gs a) (turn p T l (turnUnits p hu a)) D
    ((turnValue hu a ^ m : Rˣ).val ^ 2))
  {ga : RunGenerators ((apartAt hτ hu).chain p T l)}
  (ha : IsKept ga (gj 0) ((apartToJoinAt hτ hu 0).chain p T l))

include hH hj hm ha in
/-- The units of the runs of the second join seen from the joins with labels apart. -/
theorem isScaledAt_apartToJoinAt (D : RootSet (partAt (join.{w} 1) (0 : Fin 1))) :
    IsScaledAt ga (gj 1) ((apartToJoinAt hτ hu 1).chain p T l) D
      ((turnProduct hu m D.carrier : Rˣ).val ^ 2) := by
  refine isScaledAt_of_subsingleton (g := ga) (g' := gj 1)
    (f := (apartToJoinAt hτ hu 1).chain p T l) hH
    (c := fun D => show R from (turnProduct hu m D.carrier : Rˣ).val ^ 2) (fun {D₁ D₂ D₃} h => ?_)
    (fun D' hD' => ?_) D
  · exact sq_turnProduct_of_union_eq hu m h.union_eq h.disjoint
  · obtain ⟨a, rfl⟩ := exists_eq_comap_stepRun hD'
    refine isScaledAt_comap_stepRun p T l hH (hj 1) _ ?_
    rw [apartToJoinAt_turn]
    refine (isScaledAt_comp_iff hH (ha _)).2 ((isScaledAt_comp_iff hH (hj 0 a _)).2 ?_)
    have h := hm a (stepRun a)
    rw [← turnProduct_singleton, ← carrier_comap_joinToStep 1 a (stepRun a)] at h
    exact h

variable {gt : RunGenerators ((twoAt hτ).chain p T l)}
  (ht : IsKept (gj 0) gt ((joinToTwoAt hτ 0).chain p T l))

/-- The output of the joins with labels apart has one run. -/
theorem surjective_comap_separateToApart :
    Function.Surjective (RootSet.comap separateToApart.{w}) := fun _ =>
  have : Subsingleton (RootSet (partAt (separateLabels.{w} 1) (0 : Fin 1))) :=
    subsingleton_rootSet rfl
  ⟨LanglandsTheory.inputRun (x := (0 : Fin 1)) ⟨rfl, rfl⟩, Subsingleton.elim _ _⟩

include hH ha ht in
/-- **Generators of the output with labels apart.** -/
theorem exists_isKept_separatedAt : ∃ (g : RunGenerators ((separatedAt hτ hu).chain p T l))
    (g' : RunGenerators ((outputAt hτ hu).chain p T l)),
      (∀ i, IsKept ga g ((apartToSeparatedAt hτ hu i).chain p T l)) ∧
        IsKept g gt ((separatedToTwoAt hτ hu).chain p T l) ∧
          IsKept g g' ((separatedToOutputAt hτ hu).chain p T l) := by
  obtain ⟨g, hg⟩ := exists_isKept hH ga ((apartToSeparatedAt hτ hu 0).chain p T l)
  obtain ⟨g', hg'⟩ := exists_isKept hH g ((separatedToOutputAt hτ hu).chain p T l)
  refine ⟨g, g', fun i => ?_, (hg.comp_iff hH).1 ?_, hg'⟩
  · match i with
    | 0 => exact hg
    | 1 =>
      refine hg'.of_comp hH Function.injective_id surjective_comap_separateToApart ?_
      rw [apartToSeparatedAt_comp_separatedToOutputAt]
      exact (hg.comp_iff hH).2 hg'
  · rw [← apartToJoinAt_comp_joinToTwoAt]
    exact (ha.comp_iff hH).2 ht

/-- The run of the output of a join has both steps. -/
theorem carrier_comap_joinToTwo (i : Fin 2)
    (D : RootSet (partAt (𝟙 (single twoLabels.{w})) (0 : Fin 1))) :
    (RootSet.comap (joinToTwo i) D).carrier = Set.univ := by
  obtain ⟨b, hb⟩ := D.nonempty
  exact Set.eq_univ_of_forall fun a => ⟨rfl, b, hb,
    (index_join i a).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _)),
    (D.subset_heckeInputs hb).2⟩

include hH hj hm ha ht in
/-- **Both orders of the joins have one generator of the output** where labels are apart. -/
theorem isKept_joinToTwoAt_of_apart : IsKept (gj 1) gt ((joinToTwoAt hτ 1).chain p T l) := by
  obtain ⟨g, g', hg, hg', -⟩ := exists_isKept_separatedAt p T l hH ha ht
  intro D
  have h := isScaledAt_apartToJoinAt p T l hH hj hm ha (RootSet.comap (joinToTwo 1) D)
  have e : (turnProduct hu m (RootSet.comap (joinToTwo 1) D).carrier : R) ^ 2 = 1 :=
    (congrArg (fun u : Rˣ => (u : R) ^ 2) ((congrArg (turnProduct hu m)
      (carrier_comap_joinToTwo 1 D)).trans (turnProduct_univ hu m))).trans (sq_neg_one_zpow R m)
  refine (isScaledAt_comp_iff hH (e ▸ h)).1 ?_
  rw [apartToJoinAt_comp_joinToTwoAt]
  exact ((hg 1).comp_iff hH).2 hg' D

end SatakeTheory.SpacedSteps
