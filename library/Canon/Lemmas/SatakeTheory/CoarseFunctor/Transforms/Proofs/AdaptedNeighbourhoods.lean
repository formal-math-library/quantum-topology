import Canon.Lemmas.AlgebraicGeometry.ReducedPointLocus
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.AffineNeighbourhoods
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemeCharts

/-!
# Neighbourhoods of points of a closed subscheme with a map

Let a closed subscheme `S` of a smooth scheme `T` map to a scheme.  A point of `T` on `S` with
values in a field has a smooth affine neighbourhood whose intersection with `S` maps to a given open
set.

## Main results

* `SatakeTheory.Transforms.exists_adapted_neighbourhood`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] {Γ Q S T : Over (Spec (.of k))}

/-- Maps that land in an open set. -/
theorem exists_comp_eq_of_range_subset {X : Over (Spec (.of k))} (j : Q ⟶ Γ)
    [IsOpenImmersion j.left] (f : X ⟶ Γ) (h : Set.range f.left ⊆ Set.range j.left) :
    ∃ g : X ⟶ Q, g ≫ j = f :=
  ⟨Over.homMk (IsOpenImmersion.lift j.left f.left h) (by
    rw [← Over.w j, IsOpenImmersion.lift_fac_assoc, Over.w f]),
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac j.left f.left h)⟩

/-- **Neighbourhoods of points of a closed subscheme** adapted to a map. -/
theorem exists_adapted_neighbourhood (i : S ⟶ T) [IsClosedImmersion i.left] [Smooth T.hom]
    (g : S ⟶ Γ) (j : Q ⟶ Γ) [IsOpenImmersion j.left] {F : CommAlgCat.{u} k} (hF : IsField F)
    (q : (algSpec (.of k)).obj (op F) ⟶ T) {σ : S.left} (hq : Set.range q.left = {i.left σ})
    (hσ : g.left σ ∈ Set.range j.left) :
    ∃ (R : CommAlgCat.{u} k) (r : (algSpec (.of k)).obj (op R) ⟶ T) (I : Ideal R)
      (r' : (algSpec (.of k)).obj (op (.of k (R ⧸ I))) ⟶ S)
      (u : (algSpec (.of k)).obj (op (.of k (R ⧸ I))) ⟶ Q) (ρ : CommAlgCat.of k (R ⧸ I) ⟶ F),
      Algebra.Smooth k R ∧ IsOpenImmersion r.left ∧ IsPullback r'
        ((algSpec (.of k)).map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)).op) i r ∧
          u ≫ j = r' ≫ g ∧ (algSpec (.of k)).map ρ.op ≫ r' ≫ i = q ∧
            Set.range ((algSpec (.of k)).map ρ.op ≫ r').left = {σ} := by
  have hi : Function.Injective i.left := i.left.isClosedEmbedding.injective
  obtain ⟨R, r, I, r', hR, hr, hq', hr', hI⟩ := exists_affine_neighbourhood i
    (g.left ⁻¹ᵁ j.left.opensRange) (i.left σ) (by
      intro σ' h
      obtain rfl := hi h
      exact hσ)
  obtain ⟨u, hu⟩ := exists_comp_eq_of_range_subset j (r' ≫ g) (by
    rintro _ ⟨x, rfl⟩
    exact hr' ⟨x, rfl⟩)
  have : IsReduced ((algSpec (.of k)).obj (op F)).left :=
    have := hF.isDomain
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of F)))
  obtain ⟨q', hq''⟩ := exists_lift_over_of_range_subset i q (by
    rw [hq]
    rintro _ rfl
    exact ⟨σ, rfl⟩)
  obtain ⟨a, ha⟩ := exists_hom_of_range_subset r q (by
    rw [hq]
    rintro _ rfl
    exact hq')
  obtain ⟨ρ, hρ⟩ := exists_hom_algSpec
    (hI.lift q' ((algSpec (.of k)).map a.op) (hq''.trans ha.symm))
  refine ⟨R, r, I, r', u, ρ, hR, hr, hI, hu, ?_, ?_⟩
  · rw [hρ, hI.lift_fst_assoc, hq'']
  · have h₁ : i.left '' Set.range q'.left = {i.left σ} := by
      rw [← Set.range_comp, ← hq, ← hq'']
      rfl
    rw [hρ, hI.lift_fst]
    exact hi.image_injective (h₁.trans Set.image_singleton.symm)

end SatakeTheory.Transforms
