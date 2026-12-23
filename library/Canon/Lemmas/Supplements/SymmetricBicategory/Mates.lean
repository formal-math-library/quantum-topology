import Canon.CategoryTheory.Bicategory.Transformation
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Mates of naturality squares

An equivalence of pseudofunctors and its inverse determine each other's naturality squares: they are
mates under the adjunctions of the components.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Supplements

/-- Let the adjunctions `adj`, `adj'` between the components of an equivalence of pseudofunctors
have the unit of the equivalence. Then the mate of its naturality square is the inverse of the
square of the inverse equivalence. -/
theorem mateEquiv_naturality {B M : Type*} [Bicategory B] [Bicategory M] {F G : B ⥤ᵖ M} (e : F ≌ G)
    {x y : B} (f : x ⟶ y) (adj : e.hom.app x ⊣ e.inv.app x) (adj' : e.hom.app y ⊣ e.inv.app y)
    (h : adj.unit = e.unit.hom.as.app x) (h' : adj'.unit = e.unit.hom.as.app y) :
    mateEquiv adj adj' (e.hom.naturality f).hom = (e.inv.naturality f).inv := by
  rw [mateEquiv_eq_iff, Adjunction.homEquiv₁_symm_apply, Adjunction.homEquiv₂_apply, h, h',
    ← cancel_epi (ρ_ (F.map f)).hom, ← cancel_mono (e.hom.app x ◁ (e.inv.naturality f).hom),
    ← cancel_mono (α_ _ _ _).inv]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id, Iso.hom_inv_id,
    Iso.hom_inv_id_assoc]
  exact ((e.unit.hom.as.naturality f).trans (Category.assoc _ _ _)).symm

end Supplements
