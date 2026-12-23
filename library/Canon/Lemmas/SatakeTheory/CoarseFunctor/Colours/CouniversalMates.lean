import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.KeptCouniversal
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Couniversal arrows and mates

A square of left adjoints keeps the couniversal arrows to an object exactly when its mate is
invertible there.  So squares that keep the couniversal arrows to an object keep those to its
retracts.

## Main results

* `SatakeTheory.CoarseFunctor.keepsCouniversal_iff_isIso_mate`: mates.
* `SatakeTheory.CoarseFunctor.KeepsCounits.of_retract`: retracts.
-/

open CategoryTheory

namespace SatakeTheory.CoarseFunctor

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D'] {F : C ⥤ D}
  {G : D ⥤ C} (adj : F ⊣ G) {F' : C' ⥤ D'} {G' : D' ⥤ C'} (adj' : F' ⊣ G') {s : C ⥤ C'}
  {t : D ⥤ D'}

/-- **A square keeps couniversal arrows where its mate is invertible.** -/
theorem keepsCouniversal_iff_isIso_mate (θ : F ⋙ t ≅ s ⋙ F') (V : D) :
    KeepsCounits θ V ↔ IsIso ((mateEquiv adj adj' (.mk _ _ _ _ θ.inv)).natTrans.app V) := by
  let β : s.obj (G.obj V) ⟶ G'.obj (t.obj V) :=
    (mateEquiv adj adj' (.mk _ _ _ _ θ.inv)).natTrans.app V
  have key : β = adj'.homEquiv _ _ (θ.inv.app (G.obj V) ≫ t.map (adj.counit.app V)) := by
    simp [β, mateEquiv, Adjunction.homEquiv_unit]
  have hε : ∀ N, Function.Bijective fun f : N ⟶ G.obj V => F.map f ≫ adj.counit.app V :=
    fun N => (adj.homEquiv N V).symm.bijective
  have hf (N) : (fun f : N ⟶ s.obj (G.obj V) => F'.map f ≫ θ.inv.app _ ≫ t.map (adj.counit.app V)) =
      (adj'.homEquiv _ _).symm ∘ fun f => f ≫ β := funext fun f => by
    rw [key, Function.comp_apply, adj'.homEquiv_naturality_left_symm]
    exact congrArg _ (Equiv.symm_apply_apply _ _).symm
  refine ⟨fun h => isIso_of_yoneda_map_bijective _ fun N => ?_, fun h =>
    keepsCouniversal_of_one hε fun N => ?_⟩
  · have := h _ hε N
    rw [hf] at this
    exact (Function.Bijective.of_comp_iff' (adj'.homEquiv _ _).symm.bijective _).1 this
  · rw [hf]
    exact (adj'.homEquiv _ _).symm.bijective.comp (@asIso _ _ _ _ β h).homToEquiv.bijective

include adj adj' in
/-- **Squares that keep couniversal arrows** to an object keep those to its retracts. -/
theorem KeepsCounits.of_retract {θ : F ⋙ t ≅ s ⋙ F'} {V V' : D} (r : Retract V V')
    (h : KeepsCounits θ V') : KeepsCounits θ V := by
  rw [keepsCouniversal_iff_isIso_mate adj adj'] at h ⊢
  exact MorphismProperty.of_retract (P := MorphismProperty.isomorphisms C')
    ((mateEquiv adj adj' (.mk _ _ _ _ θ.inv)).natTrans.retractArrowApp r) h

end SatakeTheory.CoarseFunctor
