import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.LiftedHom

/-!
# Values killed by an object

Let internal homomorphisms from `K` lift along a functor `N`.  If there are no maps from the values
of the left adjoint of the lift to `X`, then there are no internal homomorphisms from `K` to `N X`.

## Main results

* `SatakeTheory.CoarseFunctor.HomLift.isZero_ihom`
-/

universe v v' u u'

open CategoryTheory Limits MonoidalCategory

namespace SatakeTheory.CoarseFunctor

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [HasShift D ℤ]
  [MonoidalCategory D] [MonoidalClosed D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  {J : Type*} {P : J → D} {N : C ⥤ D} [N.PreservesZeroMorphisms] {K : D}

/-- **No maps from the values of the left adjoint**: then internal homomorphisms vanish. -/
theorem HomLift.isZero_ihom (H : HomLift P N K) {κ : Type*} {E : κ → D}
    (hE : ∀ Y : D, (∀ i (n : ℤ) (f : (E i)⟦n⟧ ⟶ Y), f = 0) → IsZero Y)
    (hP : ∀ i (n : ℤ), ∃ j, Nonempty (P j ≅ (E i)⟦n⟧)) {X : C}
    (h : ∀ Y, ∀ f : H.left.obj Y ⟶ X, f = 0) : IsZero ((ihom K).obj (N.obj X)) := by
  have h₁ : IsZero (H.right.obj X) := (IsZero.iff_id_eq_zero _).2
    ((H.adj.homEquiv _ _).symm.injective ((h _ _).trans (h _ _).symm))
  have h₂ := N.map_isZero h₁
  refine hE _ fun i n f => MonoidalClosed.uncurry_injective ?_
  obtain ⟨j, ⟨e⟩⟩ := hP i n
  exact (cancel_epi (K ◁ e.hom)).1
    ((H.homEquiv j X).symm.injective (h₂.eq_of_tgt _ _))

end SatakeTheory.CoarseFunctor
