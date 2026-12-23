import Canon.Lemmas.InfinityCat.PresheafElements
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Elements of restricted presheaves

The nerve of the category of elements of a presheaf `F` restricted along a functor `G` is the
pullback of the nerve of that of `F` along the nerve of `G`.

## Main definitions and results

* `SatakeTheory.nerveChange`: nerves of functors between categories in different universes.
* `SatakeTheory.isPullback_restrictElements`: the pullback.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat InfinityCat.PresheafElements

namespace SatakeTheory

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{0} D] (G : C ⥤ D)

/-- The map of nerves of a functor to a category with smaller sets of morphisms. -/
def nerveChange : nerve C ⟶ nerve D where
  app d := ↾fun x : ComposableArrows C d.unop.len => (x ⋙ G : ComposableArrows D d.unop.len)

variable (F : Dᵒᵖ ⥤ Type (u + 1))

/-- Elements of a restricted presheaf are elements of the presheaf. -/
def restrictElements : PresheafElements (G.op ⋙ F) ⥤ PresheafElements F where
  obj e := ⟨G.obj e.base, e.elt⟩
  map f := ⟨G.map f.1, f.2⟩
  map_id e := hom_ext (G.map_id e.base)
  map_comp f g := hom_ext (G.map_comp f.1 g.1)

/-- **The nerve of the elements of a restricted presheaf** is a pullback. -/
theorem isPullback_restrictElements : IsPullback (nerveChange (restrictElements G F))
    (nerveMap (proj (G.op ⋙ F))) (nerveMap (proj F)) (nerveChange G) := by
  have key : ∀ {e e' : PresheafElements (G.op ⋙ F)}, e.base = e'.base →
      (restrictElements G F).obj e = (restrictElements G F).obj e' → e = e' := by
    rintro ⟨b, x⟩ ⟨_, x'⟩ rfl h
    exact congrArg (mk b) (eq_of_heq (mk.inj h).2)
  have key' : ∀ (e : PresheafElements F) {b : C}, e.base = G.obj b →
      ∃ x, (restrictElements G F).obj ⟨b, x⟩ = e := by
    rintro ⟨_, x⟩ b rfl
    exact ⟨x, rfl⟩
  refine IsPullback.of_forall_isPullback_app fun Δ => ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, fun s t ⟨h₁, h₂⟩ => ?_, fun σ τ h => ?_⟩
  · exact chain_ext _ s t h₂ (key
      (congrArg (fun x : ComposableArrows C Δ.unop.len => x.obj (Fin.last _)) h₂)
      (congrArg (fun x : ComposableArrows (PresheafElements F) Δ.unop.len =>
        x.obj (Fin.last _)) h₁))
  · change ComposableArrows (PresheafElements F) Δ.unop.len at σ
    change ComposableArrows C Δ.unop.len at τ
    obtain ⟨x, hx⟩ := key' (σ.obj (Fin.last _)) (b := τ.obj (Fin.last _))
      (congrArg (fun x : ComposableArrows D Δ.unop.len => x.obj (Fin.last _)) h)
    refine ⟨liftLast _ τ x, chain_ext _ _ _ h.symm ?_, rfl⟩
    exact (congrArg (restrictElements G F).obj (liftLast_obj_last _ τ x)).trans hx

end SatakeTheory
