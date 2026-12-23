import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Maps of images under right adjoints

Let `F ⊣ S` and `F' ⊣ S'` be adjunctions with one source. A functor `H` between their targets and a
transformation from `F'` to `F ⋙ H` carry a map `H.obj X ⟶ X'` to a map of the images of `X` and
`X'`. For monoidal functors the images of the unit objects are compared in this way.

## Main definitions and results

* `CategoryTheory.Adjunction.imageMap`, with `imageMap_comp` and `isIso_imageMap`.
* `CategoryTheory.Adjunction.unitImageMap`, with `unitImageMap_comp`.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Adjunction

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {B' : Type u₃}
  [Category.{v₃} B'] {B'' : Type u₄} [Category.{v₄} B''] {F : A ⥤ B} {F' : A ⥤ B'} {F'' : A ⥤ B''}
  {S : B ⥤ A} {S' : B' ⥤ A} {S'' : B'' ⥤ A} (adj : F ⊣ S) (adj' : F' ⊣ S') (adj'' : F'' ⊣ S'')
  {H : B ⥤ B'} {H' : B' ⥤ B''} {K : B ⥤ B''} (α : F' ⟶ F ⋙ H) (α' : F'' ⟶ F' ⋙ H')
  (α'' : F'' ⟶ F ⋙ K) {X : B} {X' : B'} {X'' : B''} (x : H.obj X ⟶ X') (x' : H'.obj X' ⟶ X'')
  (x'' : K.obj X ⟶ X'')

/-- A map between the images under two right adjoints, from a transformation of the left adjoints
and a map of objects. -/
def imageMap : S.obj X ⟶ S'.obj X' :=
  adj'.homEquiv _ _ (α.app _ ≫ H.map (adj.counit.app X) ≫ x)

/-- The adjunct of a map followed by the map of images. -/
theorem homEquiv_symm_comp_imageMap {M : A} (m : M ⟶ S.obj X) :
    (adj'.homEquiv _ _).symm (m ≫ adj.imageMap adj' α x) =
      α.app M ≫ H.map ((adj.homEquiv _ _).symm m) ≫ x := by
  rw [adj'.homEquiv_naturality_left_symm, imageMap, Equiv.symm_apply_apply, adj.homEquiv_counit,
    Functor.map_comp, Category.assoc]
  exact α.naturality_assoc m _

/-- Composites of maps of images. -/
theorem imageMap_comp (c : H ⋙ H' ⟶ K)
    (h : α''.app (S.obj X) = α'.app _ ≫ H'.map (α.app _) ≫ c.app _)
    (hx : c.app X ≫ x'' = H'.map x ≫ x') :
    adj.imageMap adj'' α'' x'' = adj.imageMap adj' α x ≫ adj'.imageMap adj'' α' x' := by
  refine (adj''.homEquiv _ _).symm.injective ?_
  rw [homEquiv_symm_comp_imageMap, imageMap, imageMap, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, h]
  simp only [Functor.map_comp, Category.assoc]
  refine congrArg (fun g => α'.app _ ≫ H'.map (α.app _) ≫ g) ?_
  exact (c.naturality_assoc (adj.counit.app X) x'').symm.trans (congrArg (_ ≫ ·) hx)

/-- Fully faithful functors give isomorphisms of images. -/
theorem isIso_imageMap [IsIso α] [H.Full] [H.Faithful] [IsIso x] :
    IsIso (adj.imageMap adj' α x) := by
  refine (isIso_iff_yoneda_map_bijective _).2 fun M => ?_
  rw [← Function.Bijective.of_comp_iff' (adj'.homEquiv M X').symm.bijective]
  have h : ((adj'.homEquiv M X').symm ∘ fun m => m ≫ adj.imageMap adj' α x) =
      (fun g => α.app M ≫ g ≫ x) ∘ H.map ∘ (adj.homEquiv M X).symm :=
    funext fun m => homEquiv_symm_comp_imageMap adj adj' α x m
  rw [h]
  refine Function.Bijective.comp ?_ ((Functor.FullyFaithful.ofFullyFaithful H).map_bijective _ _
    |>.comp (Equiv.bijective _))
  exact ⟨fun g g' hg => (cancel_mono x).1 ((cancel_epi (α.app M)).1 hg),
    fun g => ⟨inv (α.app M) ≫ g ≫ inv x, by simp⟩⟩

variable [MonoidalCategory B] [MonoidalCategory B'] [MonoidalCategory B''] [H.Monoidal]
  [H'.Monoidal] [K.Monoidal]

/-- The map of the images of the unit objects under the right adjoints of two functors. -/
def unitImageMap : S.obj (𝟙_ B) ⟶ S'.obj (𝟙_ B') :=
  adj.imageMap adj' α (η H)

/-- Composites of maps of the images of the unit objects, for functors that agree up to
identifications of objects. -/
theorem unitImageMap_comp (c : H ⋙ H' ⟶ K) [NatTrans.IsMonoidal c]
    (h : ∃ p, α.app (S.obj (𝟙_ B)) = eqToHom p) (h' : ∃ p, α'.app (S.obj (𝟙_ B)) = eqToHom p)
    (h'' : ∃ p, α''.app (S.obj (𝟙_ B)) = eqToHom p)
    (hc : ∃ p, c.app (F.obj (S.obj (𝟙_ B))) = eqToHom p) :
    adj.unitImageMap adj'' α'' = adj.unitImageMap adj' α ≫ adj'.unitImageMap adj'' α' := by
  refine imageMap_comp _ _ _ _ _ _ _ _ _ c ?_ ?_
  · obtain ⟨p, hp⟩ := h
    obtain ⟨p', hp'⟩ := h'
    obtain ⟨p'', hp''⟩ := h''
    obtain ⟨q, hq⟩ := hc
    rw [hp, hp', hp'', hq, eqToHom_map, eqToHom_trans, eqToHom_trans]
  · have h₁ : (ε H' ≫ H'.map (ε H)) ≫ c.app (𝟙_ B) = ε K := by
      simpa using NatTrans.IsMonoidal.unit (τ := c)
    rw [← cancel_epi (ε H' ≫ H'.map (ε H)), ← Category.assoc, h₁, Functor.Monoidal.ε_η]
    simp [← Functor.map_comp_assoc]

/-- Equivalences give isomorphisms of the images of the unit objects. -/
theorem isIso_unitImageMap [IsIso α] [H.Full] [H.Faithful] : IsIso (adj.unitImageMap adj' α) :=
  isIso_imageMap adj adj' α (η H)

end CategoryTheory.Adjunction
