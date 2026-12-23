import Mathlib.CategoryTheory.NatIso

/-!
# Restrictions along a functor

Let `r : 𝟭 ⟶ G` and `r' : 𝟭 ⟶ G'` be restrictions, and let `r'` be invertible on the images under
`F` of the restricted objects. Then the restriction of an image maps to the image of the
restriction, naturally and compatibly with further restrictions.

## Main results

* `SatakeTheory.CupTransfer.comparison`: the comparison.
* `SatakeTheory.CupTransfer.map_restriction`: the image of a restriction.
* `SatakeTheory.CupTransfer.comparison_comp`: further restrictions.
-/

noncomputable section

open CategoryTheory

namespace SatakeTheory.CupTransfer

variable {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {G H : C ⥤ C} {G' H' : D ⥤ D}
  (r : 𝟭 C ⟶ G) (r' : 𝟭 D ⟶ G') (h : ∀ M, IsIso (r'.app (F.obj (G.obj M))))

/-- The comparison of the restriction of an image with the image of a restriction. -/
def comparison : F ⋙ G' ⟶ G ⋙ F where
  app M :=
    have := h M
    G'.map (F.map (r.app M)) ≫ inv (r'.app (F.obj (G.obj M)))
  naturality M N f := by
    have := h M
    have := h N
    have h₁ := r.naturality f
    have h₂ := r'.naturality (F.map (G.map f))
    simp only [Functor.id_map] at h₁ h₂
    rw [← Category.assoc, IsIso.comp_inv_eq, Category.assoc, Category.assoc, Functor.comp_map,
      Functor.comp_map, h₂, IsIso.inv_hom_id_assoc, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp, ← Functor.map_comp, h₁]

/-- The comparison after a restriction is the image of the restriction. -/
theorem map_restriction (M : C) :
    F.map (r.app M) = r'.app (F.obj M) ≫ (comparison F r r' h).app M := by
  have := h M
  simp only [comparison]
  rw [← Category.assoc, IsIso.eq_comp_inv]
  exact r'.naturality (F.map (r.app M))

/-- The comparisons commute with further restrictions. -/
theorem comparison_comp {s : 𝟭 C ⟶ H} {s' : 𝟭 D ⟶ H'} (h' : ∀ M, IsIso (s'.app (F.obj (H.obj M))))
    {ρ : G ⟶ H} {ρ' : G' ⟶ H'} (hρ : r ≫ ρ = s) (hρ' : r' ≫ ρ' = s') (M : C) :
    (comparison F r r' h).app M ≫ F.map (ρ.app M) =
      ρ'.app (F.obj M) ≫ (comparison F s s' h').app M := by
  subst hρ hρ'
  have := h M
  have := h' M
  have h₁ : F.map (ρ.app M) ≫ r'.app (F.obj (H.obj M)) =
      r'.app (F.obj (G.obj M)) ≫ G'.map (F.map (ρ.app M)) := r'.naturality (F.map (ρ.app M))
  have h₂ : G'.map (F.map ((r ≫ ρ).app M)) ≫ ρ'.app (F.obj (H.obj M)) =
      ρ'.app (F.obj M) ≫ H'.map (F.map ((r ≫ ρ).app M)) := ρ'.naturality _
  simp only [comparison]
  rw [← Category.assoc (ρ'.app _), IsIso.eq_comp_inv, ← h₂]
  simp only [NatTrans.comp_app, Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₁, IsIso.inv_hom_id_assoc]

end SatakeTheory.CupTransfer

end
