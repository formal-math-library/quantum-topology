import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Morphisms inverted by twisted right adjoints

Let `p` have a right adjoint `R` and let `τ` be an equivalence of its target.  If `τ` fixes `p Q`
then maps from `Q` to `R (τ F)` are those to `R F`, so a morphism that `R` inverts is seen as
bijective by maps from `Q` after `τ` and `R`.  The values of `p` on a left adjoint `Λ` are fixed
by `τ` as soon as the composite right adjoint does not see `τ`.

## Main results

* `SatakeTheory.Tori.nonempty_comp_iso_of_rightAdjoint`: the values of `Λ ⋙ p` are fixed.
* `SatakeTheory.Tori.isIso_map_twist_of_isIso`: morphisms inverted by `τ ⋙ R`.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory

namespace SatakeTheory.Tori

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {E : Type u₃}
  [Category.{v₃} E]

/-- A morphism between isomorphic objects that is bijective on maps from them is invertible. -/
theorem isIso_of_bijective_comp {X Y : C} (f : X ⟶ Y) (i : Y ≅ X)
    (h : Function.Bijective fun g : X ⟶ X => g ≫ f) : IsIso f := by
  obtain ⟨g, hg : g ≫ f = i.inv⟩ := h.2 i.inv
  have h₁ : (i.hom ≫ g) ≫ f = 𝟙 Y := by rw [Category.assoc, hg, i.hom_inv_id]
  exact ⟨i.hom ≫ g, h.1 (by simp [h₁]), h₁⟩

/-- **Values fixed by an equivalence** that the composite right adjoint does not see. -/
theorem nonempty_comp_iso_of_rightAdjoint {Λ : E ⥤ C} {e : C ⥤ E} (a : Λ ⊣ e) {p : C ⥤ D}
    {R : D ⥤ C} (adj : p ⊣ R) (τ : D ⥤ D) [τ.IsEquivalence] (i : τ ⋙ R ⋙ e ≅ R ⋙ e) :
    Nonempty ((Λ ⋙ p) ⋙ τ ≅ Λ ⋙ p) := by
  let T := τ.asEquivalence
  exact ⟨(((a.comp adj).comp T.toAdjunction).ofNatIsoRight
    (Functor.isoWhiskerLeft T.inverse i.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight T.counitIso _ ≪≫ Functor.leftUnitor _)).leftAdjointUniq
        (a.comp adj)⟩

/-- **Morphisms inverted by a twisted right adjoint**: a morphism between objects with isomorphic
values under `τ ⋙ R`, fixed by `τ` after `p`, is inverted by `τ ⋙ R` if it is by `R`. -/
theorem isIso_map_twist_of_isIso {p : C ⥤ D} {R : D ⥤ C} (adj : p ⊣ R) (τ : D ⥤ D) [τ.Full]
    [τ.Faithful] {F F' : D} (f : F ⟶ F') [IsIso (R.map f)]
    (i : R.obj (τ.obj F') ≅ R.obj (τ.obj F))
    (j : τ.obj (p.obj (R.obj (τ.obj F))) ≅ p.obj (R.obj (τ.obj F))) :
    IsIso (R.map (τ.map f)) := by
  refine isIso_of_bijective_comp _ i ?_
  let Q := R.obj (τ.obj F)
  let φ : ∀ G : D, (Q ⟶ R.obj G) ≃ (Q ⟶ R.obj (τ.obj G)) := fun G =>
    (adj.homEquiv Q G).symm.trans ((Functor.FullyFaithful.ofFullyFaithful τ).homEquiv.trans
      (j.homFromEquiv.trans (adj.homEquiv Q (τ.obj G))))
  have h : ∀ g : Q ⟶ R.obj F, φ F g ≫ R.map (τ.map f) = φ F' (g ≫ R.map f) := fun g => by
    simp [φ, Adjunction.homEquiv_unit, Adjunction.homEquiv_counit, Functor.FullyFaithful.homEquiv]
  have h' : (fun g : Q ⟶ Q => g ≫ R.map (τ.map f)) =
      φ F' ∘ (fun g => g ≫ R.map f) ∘ (φ F).symm :=
    funext fun g => by simpa using h ((φ F).symm g)
  rw [h']
  exact (φ F').bijective.comp (((asIso (R.map f)).homToEquiv).bijective.comp (φ F).symm.bijective)

end SatakeTheory.Tori
