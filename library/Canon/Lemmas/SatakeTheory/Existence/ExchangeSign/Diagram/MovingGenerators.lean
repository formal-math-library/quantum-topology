import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.ApartGenerators
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.JoinedGenerators

/-!
# Generators of relative determinants for two steps moving apart

Generators for two steps at a point give ones on a disc on which the steps move apart, and on its
punctured disc.  Those for the joins and their output come with them: both orders of the joins have
one generator of the output on the punctured disc, so on the disc, and so at the point.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main results

* `SatakeTheory.RunGenerators.nonempty_of_isLocalRing`: generators over local algebras.
* `SatakeTheory.SpacedSteps.exists_joinedGenerators`: generators for the steps moving apart.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral FactorisationOperation FactorisationOperad
open SatakeTheory.RunGenerators

namespace SatakeTheory

/-- Pairs of maps go to pairs. -/
theorem SpacedSteps.IsPair.comp {k : Type u} [Field k] {K R R' : CommAlgCat.{u} k} {c : K}
    {τ : Fin 2 → (K ⟶ R)} (hτ : IsPair c τ) (φ : R ⟶ R') : IsPair c fun a => τ a ≫ φ := by
  intro i j a
  have h := Ideal.mem_map_of_mem φ.hom (hτ i j a)
  rw [Ideal.map_span, Set.image_singleton, map_sub, map_sub] at h
  exact h

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Chains over local algebras have generators.** -/
theorem RunGenerators.nonempty_of_isLocalRing (hH : HopfAlgebra.IsReductive k H)
    (C : ChainPoint.{u, w} X (hopfGroup k H)) [IsLocalRing C.algebra] :
    Nonempty (RunGenerators C) := by
  have key : ∀ D, Nonempty (C.algebra ≃ₗ[C.algebra] C.RunDet D) := fun D =>
    have := invertible_runDet_chainPoint hH C D
    (Module.Invertible.free_iff_linearEquiv.1 inferInstance).map LinearEquiv.symm
  refine (exists_runGenerators hH C (fun D _ => (key D).some 1) fun D _ => ?_).nonempty
  convert (key D).some.bijective using 2 with r
  rw [← map_smul, smul_eq_mul, mul_one]

namespace SpacedSteps

variable {K R R' : CommAlgCat.{u} k} (p : ChartedPoint K X) {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)
  (hH : HopfAlgebra.IsReductive k H) {τ : Fin 2 → (K ⟶ R)} (hτ : IsPair p.value τ) {ev : R ⟶ K}
  (hev : ∀ a, τ a ≫ ev = 𝟙 K) (φ : R ⟶ R') (hφ : Function.Injective φ.hom)
  (hu : ∀ i j, i ≠ j → IsUnit ((τ i ≫ φ).hom p.value - (τ j ≫ φ).hom p.value)) {m : ℤ}
  (hm : ∀ a (g : RunGenerators ((stepAt.{u, w} a (τ a ≫ φ)).chain p T l)) D,
    IsScaledAt g g (turn p T l (turnUnits p hu a)) D ((turnValue hu a ^ m : R'ˣ).val ^ 2))
  (gs : ∀ a, RunGenerators ((stepAt.{u, w} a (𝟙 K)).chain p T l))

include hH hev hφ hm in
/-- **Generators for two steps moving apart** that all maps keep. -/
theorem exists_joinedGenerators :
    ∃ (G : JoinedGenerators.{u, w} p T l (isPair_const p.value (𝟙 K)))
      (G₁ : JoinedGenerators.{u, w} p T l hτ)
      (G₂ : JoinedGenerators.{u, w} p T l (hτ.comp φ)), G.step = gs ∧
        (∀ a, IsKept (G.step a) (G₁.step a)
          ((stepMap (τ a) a (Category.id_comp (τ a))).chain p T l)) ∧
        (∀ a, IsKept (G₁.step a) (G.step a) ((stepMap ev a (hev a)).chain p T l)) ∧
        ∀ a, IsKept (G₁.step a) (G₂.step a) ((stepMap φ a rfl).chain p T l) := by
  choose g₁ hg₁ using fun a => exists_isKept hH (gs a)
    ((stepMap (τ a) a (Category.id_comp (τ a))).chain p T l)
  choose g₂ hg₂ using fun a => exists_isKept hH (g₁ a) ((stepMap φ a rfl).chain p T l)
  have hg : ∀ a, IsKept (g₁ a) (gs a) ((stepMap ev a (hev a)).chain p T l) := fun a =>
    ((hg₁ a).comp_iff hH).1 (by
      rw [stepMap_comp_stepMap p T l (τ a) ev a _ _ (hev a)]
      exact isKept_id hH (gs a))
  choose j hj using exists_isKept_joinToStepAt p T l hH (isPair_const p.value (𝟙 K)) gs
  choose j₁ hj₁ using exists_isKept_joinToStepAt p T l hH hτ g₁
  choose j₂ hj₂ using exists_isKept_joinToStepAt p T l hH (hτ.comp φ) g₂
  obtain ⟨t, ht⟩ := exists_isKept hH (j 0)
    ((joinToTwoAt (isPair_const p.value (𝟙 K)) 0).chain p T l)
  obtain ⟨t₁, ht₁⟩ := exists_isKept hH (j₁ 0) ((joinToTwoAt hτ 0).chain p T l)
  obtain ⟨t₂, ht₂⟩ := exists_isKept hH (j₂ 0) ((joinToTwoAt (hτ.comp φ) 0).chain p T l)
  have hJ i := isKept_joinMap p T l hH (h := hev) (hj₁ i) (hj i) hg
  have hJ₂ i := isKept_joinMap p T l hH (h := fun _ => rfl) (hj₁ i) (hj₂ i) hg₂
  have hT := isKept_twoMap p T l hH (hJ 0) ht₁ ht
  have hT₂ := isKept_twoMap p T l hH (hJ₂ 0) ht₁ ht₂
  obtain ⟨ga, ha⟩ := exists_isKept_of_equiv hH (j₂ 0)
    ((apartToJoinAt (hτ.comp φ) hu 0).chain p T l) (inferInstanceAs (IsIso (𝟙 R')))
    (Equiv.refl (Fin 2)) fun U b => mem_inputsOver_apartToJoin_iff 0
  have k₂ := isKept_joinToTwoAt_of_apart p T l hH hj₂ (fun a => hm a (g₂ a)) ha ht₂
  have k₁ := isKept_joinToTwoAt_of_injective p T l hH (hJ₂ 1) hT₂ hφ k₂
  have k := isKept_joinToTwoAt_map p T l hH (hJ 1) hT k₁
  exact ⟨⟨gs, j, t, hj, Fin.forall_fin_two.2 ⟨ht, k⟩⟩,
    ⟨g₁, j₁, t₁, hj₁, Fin.forall_fin_two.2 ⟨ht₁, k₁⟩⟩,
    ⟨g₂, j₂, t₂, hj₂, Fin.forall_fin_two.2 ⟨ht₂, k₂⟩⟩, rfl, hg₁, hg, hg₂⟩

end SpacedSteps

end SatakeTheory
