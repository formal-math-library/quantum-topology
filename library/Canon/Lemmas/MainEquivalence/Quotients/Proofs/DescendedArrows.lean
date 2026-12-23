import Canon.Lemmas.MainEquivalence.Quotients.Proofs.FiniteQuotient

/-!
# Invariant arrows from an object that descends

Let `X` be finite over `Y` with a finite group acting, such that the geometric points of `X` over
one of `Y` are an orbit.  Let `c` be a crystal on `X` with an action, isomorphic to the inverse
image of `M`, compatibly with the actions.  Invariant maps from `c` to the inverse image of `N` are
the maps `M ⟶ N`.

## Main results

* `SatakeTheory.MainEquivalence.existsUnique_comp_schemeInverse_map_eq`.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry Opposite LanglandsTheory

namespace SatakeTheory.MainEquivalence

/-- An arrow is invariant if its composite with an invariant isomorphism is. -/
theorem ActedObject.isInvariant_of_comp {A C H : Type*} [Category* A] [Category* C] [Group H]
    {P : H → C ⥤ C} {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} {s : A ⥤ C} (hs : ∀ σ, s ⋙ P σ = s)
    {c : ActedObject P hP} {M N : A} {e : c.obj ⟶ s.obj M} [IsIso e] {φ : s.obj M ⟶ s.obj N}
    (he : (c.onArrows hs).IsInvariant e) (hφ : (c.onArrows hs).IsInvariant (e ≫ φ)) :
    ((ActedObject.ofFixed (hP := hP) hs M).onArrows hs).IsInvariant φ := fun σ => by
  refine (cancel_epi e).1 (Eq.trans ?_ (hφ σ))
  nth_rw 1 [← he σ]
  simp [ActedObject.onArrows, ActedObject.ofFixed, restrictArrow]

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}

/-- **Invariant arrows from an object that descends** along a quotient by a finite group. -/
theorem existsUnique_comp_schemeInverse_map_eq {p : X ⟶ Y} [IsFinite p.left]
    (hY : IsSeparatedFiniteType Y) {W : Type*} [Group W] [Finite W] {a : W → (X ⟶ X)}
    (ha : ∀ v w, a v ≫ a w = a (v * w)) (hap : ∀ w, a w ≫ p = p)
    (hp : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ Y),
        ∃ x, x ≫ p = y ∧ ∀ x', x' ≫ p = y → ∃ w, x ≫ a w = x')
    {c : ActedObject (fun w => schemeInverse (a w)) fun v w => schemeInverse_of_comp (ha v w)}
    {M N : SchemeCrystals Y} {e : c.obj ⟶ (schemeInverse p).obj M} [IsIso e]
    (he : (c.onArrows fun w => schemeInverse_of_comp (hap w)).IsInvariant e)
    {φ : c.obj ⟶ (schemeInverse p).obj N}
    (hφ : (c.onArrows fun w => schemeInverse_of_comp (hap w)).IsInvariant φ) :
    ∃! ψ : M ⟶ N, e ≫ (schemeInverse p).map ψ = φ := by
  simpa only [← IsIso.eq_inv_comp e] using existsUnique_schemeInverse_map_eq hY ha hap hp
    (ActedObject.isInvariant_of_comp _ he (φ := inv e ≫ φ) (by rwa [IsIso.hom_inv_id_assoc]))

end SatakeTheory.MainEquivalence
