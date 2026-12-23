import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.MovingGenerators

/-!
# Generators of relative determinants for two steps that do not agree

Let two steps be at points whose difference is no zero divisor.  Then generators for the steps give
ones for their joins in both orders and for the output: both orders have one generator of the output
where the difference is invertible.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main results

* `SatakeTheory.SpacedSteps.exists_isScaledAt_turn`: automorphisms of steps by units.
* `SatakeTheory.SpacedSteps.exists_joinedGenerators_of_mem_nonZeroDivisors`: the generators.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsSpectral FactorisationOperation
open SatakeTheory.RunGenerators

namespace SatakeTheory.SpacedSteps

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {K R : CommAlgCat.{u} k}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hH : HopfAlgebra.IsReductive k H) (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)
  (p : ChartedPoint K X) {τ : Fin 2 → (K ⟶ R)}

include hH

/-- **Automorphisms of steps by units** act on generators by squares of powers of their values. -/
theorem exists_isScaledAt_turn : ∃ m : ℤ, ∀ (A : SpacedSteps.{u, w} p.value) (j : Label A.operation)
    (_ : ∀ i, i = j) (_ : ∀ D : RootSet A.operation, setMultiplicity A.multiplicity D.carrier j = 1)
    {w : DiscUnits (A.disjoint_points p)} {c : A.algebraˣ} (_ : A.HasValue p w c)
    (g : RunGenerators (A.chain p T l)) (D : RootSet A.operation),
      IsScaledAt g g (turn p T l w) D ((c ^ m : A.algebraˣ).val ^ 2) := by
  obtain ⟨m, -, hm⟩ := exists_isRunPushed_turn.{u, w} (X := X) hH T l
  refine ⟨m, fun A j hj hA w c hc g D => ?_⟩
  have h : RootSet.IsComap (𝟙 A.operation) D D := RootSet.isComap_id_iff.2 rfl
  have e : (c ^ (2 * m) : A.algebraˣ).val = (c ^ m : A.algebraˣ).val ^ 2 := by
    rw [mul_comm, zpow_mul]
    rfl
  have key := hm p A w hc h j hj (hA D) (g.gen D)
  rw [e] at key
  exact (isScaledAt_iff hH h _).2 ((isRunPushed_iff_push hH h _ _).1 key)

/-- **Generators for two steps at points that do not agree** extend to their joins and the
output. -/
theorem exists_joinedGenerators_of_mem_nonZeroDivisors (hτ : IsPair p.value τ)
    (h : (τ 0).hom p.value - (τ 1).hom p.value ∈ nonZeroDivisors R)
    (gs : ∀ a, RunGenerators ((stepAt.{u, w} a (τ a)).chain p T l)) :
    ∃ G : JoinedGenerators.{u, w} p T l hτ, G.step = gs := by
  let d := (τ 0).hom p.value - (τ 1).hom p.value
  let φ : R ⟶ CommAlgCat.of k (Localization.Away d) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away d))
  have hφ : Function.Injective φ.hom :=
    IsLocalization.injective (Localization.Away d) (Submonoid.powers_le.2 h)
  have hd : IsUnit ((τ 0 ≫ φ).hom p.value - (τ 1 ≫ φ).hom p.value) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d
    rwa [map_sub] at this
  have hu : ∀ i j, i ≠ j → IsUnit ((τ i ≫ φ).hom p.value - (τ j ≫ φ).hom p.value) :=
    Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => (h rfl).elim, fun _ => hd⟩,
      Fin.forall_fin_two.2 ⟨fun _ => by rw [← neg_sub]; exact hd.neg, fun h => (h rfl).elim⟩⟩
  obtain ⟨m, hm⟩ := exists_isScaledAt_turn.{u, w} hH T l p
  choose j hj using exists_isKept_joinToStepAt p T l hH hτ gs
  obtain ⟨t, ht⟩ := exists_isKept hH (j 0) ((joinToTwoAt hτ 0).chain p T l)
  choose g₂ hg₂ using fun a => exists_isKept hH (gs a) ((stepMap φ a rfl).chain p T l)
  choose j₂ hj₂ using exists_isKept_joinToStepAt p T l hH (hτ.comp φ) g₂
  obtain ⟨t₂, ht₂⟩ := exists_isKept hH (j₂ 0) ((joinToTwoAt (hτ.comp φ) 0).chain p T l)
  have hJ₂ i := isKept_joinMap p T l hH (h := fun _ => rfl) (hj i) (hj₂ i) hg₂
  have hT₂ := isKept_twoMap p T l hH (hJ₂ 0) ht ht₂
  obtain ⟨ga, ha⟩ := exists_isKept_of_equiv hH (j₂ 0)
    ((apartToJoinAt (hτ.comp φ) hu 0).chain p T l) (inferInstanceAs (IsIso (𝟙 _)))
    (Equiv.refl (Fin 2)) fun U b => mem_inputsOver_apartToJoin_iff 0
  have k₂ := isKept_joinToTwoAt_of_apart p T l hH hj₂ (fun a => hm _ (0 : Fin 1)
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) setMultiplicity_step (hasValue_turnUnits p hu a)
      (g₂ a)) ha ht₂
  exact ⟨⟨gs, j, t, hj, Fin.forall_fin_two.2
    ⟨ht, isKept_joinToTwoAt_of_injective p T l hH (hJ₂ 1) hT₂ hφ k₂⟩⟩, rfl⟩

end SatakeTheory.SpacedSteps

end
