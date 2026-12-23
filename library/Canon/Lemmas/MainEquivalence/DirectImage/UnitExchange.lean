import Canon.Lemmas.CategoryTheory.Monoidal.BaseChange
import Canon.Lemmas.MainEquivalence.DirectImage.ImageMaps

/-!
# Exchange maps of images of the unit

In a square of monoidal functors with right adjoints, as for sheaves and a cartesian square, the
exchange map at the unit is compatible with the endomorphisms of the images of the unit that
endomorphisms of the square give.

## Main definitions and results

* `CategoryTheory.Adjunction.unitExchangeMap`
* `CategoryTheory.Adjunction.map_unitImageMap_comp_unitExchangeMap`
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace CategoryTheory.Adjunction

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  [MonoidalCategory B] [MonoidalCategory B'] {P : A ⥤ B} {Q : A ⥤ A'} {P' : A' ⥤ B'} {Q' : B ⥤ B'}
  [Q'.Monoidal] {R : B ⥤ A} {R' : B' ⥤ A'} (adj : P ⊣ R) (adj' : P' ⊣ R') (e : Q ⋙ P' ⟶ P ⋙ Q')

/-- The exchange map of the image of the unit. -/
def unitExchangeMap : Q.obj (R.obj (𝟙_ B)) ⟶ R'.obj (𝟙_ B') :=
  exchangeMap adj adj' e (𝟙_ B) ≫ R'.map (η Q')

theorem homEquiv_symm_unitExchangeMap : (adj'.homEquiv _ _).symm (unitExchangeMap adj adj' e) =
    e.app _ ≫ Q'.map (adj.counit.app _) ≫ η Q' := by
  rw [unitExchangeMap, exchangeMap, adj'.homEquiv_naturality_right_symm, Equiv.symm_apply_apply,
    Category.assoc]

variable {H : B ⥤ B} [H.Monoidal] {H' : B' ⥤ B'} [H'.Monoidal] {α : P ⟶ P ⋙ H} {α' : P' ⟶ P' ⋙ H'}

/-- **Exchange maps are compatible with maps of images of the unit**, for functors that agree up to
identifications of objects. -/
theorem map_unitImageMap_comp_unitExchangeMap (β : Q' ⋙ H' ⟶ H ⋙ Q') [NatTrans.IsMonoidal β]
    (he : ∃ p, e.app (R.obj (𝟙_ B)) = eqToHom p) (hα : ∃ p, α.app (R.obj (𝟙_ B)) = eqToHom p)
    (hα' : ∃ p, α'.app (Q.obj (R.obj (𝟙_ B))) = eqToHom p)
    (hβ' : ∃ p, β.app (P.obj (R.obj (𝟙_ B))) = eqToHom p) :
    Q.map (adj.unitImageMap adj α) ≫ unitExchangeMap adj adj' e =
      unitExchangeMap adj adj' e ≫ adj'.unitImageMap adj' α' := by
  have h : α'.app (Q.obj (R.obj (𝟙_ B))) ≫ H'.map (e.app _) ≫ β.app _ =
      e.app _ ≫ Q'.map (α.app _) := by
    obtain ⟨_, h₁⟩ := he
    obtain ⟨_, h₂⟩ := hα
    obtain ⟨_, h₃⟩ := hα'
    obtain ⟨_, h₄⟩ := hβ'
    rw [h₁, h₂, h₃, h₄, eqToHom_map, eqToHom_map, eqToHom_trans, eqToHom_trans, eqToHom_trans]
  have hβ : β.app (𝟙_ B) ≫ Q'.map (η H) ≫ η Q' = H'.map (η Q') ≫ η H' := by
    have h₁ : ε (Q' ⋙ H') ≫ β.app _ = ε (H ⋙ Q') := NatTrans.IsMonoidal.unit
    rw [← cancel_epi (ε (Q' ⋙ H')), reassoc_of% h₁]
    simp [← Functor.map_comp_assoc]
  have h₂ : P.map (adj.unitImageMap adj α) ≫ adj.counit.app (𝟙_ B) =
      α.app _ ≫ H.map (adj.counit.app (𝟙_ B)) ≫ η H :=
    (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  refine (adj'.homEquiv _ _).symm.injective ?_
  refine Eq.trans ?_ (adj'.homEquiv_symm_comp_imageMap adj' α' (η H') _).symm
  rw [adj'.homEquiv_naturality_left_symm, homEquiv_symm_unitExchangeMap]
  refine (e.naturality_assoc (adj.unitImageMap adj α) _).trans ?_
  have h₃ := β.naturality (adj.counit.app (𝟙_ B))
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at h₃ ⊢
  rw [← Functor.map_comp_assoc Q', h₂, ← hβ, reassoc_of% h₃, reassoc_of% h]
  simp

end CategoryTheory.Adjunction

end
