import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.Types.Basic

open CategoryTheory

namespace Canon.Models.TypeInjSurjLifting

/-- Morphisms in `Type` are determined by their values. -/
lemma typeHom_ext {X Y : Type} {g h : X ⟶ Y} (H : ∀ a, g a = h a) : g = h :=
  TypeCat.homEquiv.injective (funext H)

/-- In `Type`, injections have the lifting property against surjections: a lift is `u` on the
image of `j` and a chosen preimage of `v` elsewhere. -/
theorem hasLiftingProperty_of_injective_surjective {A B X Y : Type} (j : A ⟶ B) (f : X ⟶ Y)
    (hj : Function.Injective j) (hf : Function.Surjective f) : HasLiftingProperty j f := by
  classical
  refine ⟨fun {u v} sq ↦ ?_⟩
  let l : B → X := fun b ↦
    if h : ∃ a, j a = b then u h.choose else Function.surjInv hf (v b)
  refine ⟨⟨⟨TypeCat.ofHom l, ?_, ?_⟩⟩⟩
  · ext a
    show l (j a) = u a
    have h : ∃ a', j a' = j a := ⟨a, rfl⟩
    simp only [l, dif_pos h]
    rw [hj h.choose_spec]
  · ext b
    show f (l b) = v b
    simp only [l]
    split_ifs with h
    · calc f (u h.choose) = v (j h.choose) := congrArg (fun g ↦ g.hom h.choose) sq.w
        _ = v b := by rw [h.choose_spec]
    · exact Function.surjInv_eq hf _

/-- In `Type`, the maps with the right lifting property with respect to all injections are
exactly the surjections. -/
theorem rlp_monomorphisms_type :
    (MorphismProperty.monomorphisms Type).rlp = MorphismProperty.epimorphisms Type := by
  ext X Y f
  rw [MorphismProperty.epimorphisms.iff, epi_iff_surjective]
  refine ⟨fun h ↦ ?_, fun hf A B j hj ↦ ?_⟩
  · let i : X ⟶ (X ⊕ Y : Type) := TypeCat.ofHom Sum.inl
    have := h i ((MorphismProperty.monomorphisms.iff _).2 <|
      (mono_iff_injective _).2 Sum.inl_injective)
    have sq : CommSq (𝟙 X) i f (TypeCat.ofHom (Sum.elim f id)) := ⟨by ext a; rfl⟩
    exact fun y ↦ ⟨sq.lift (Sum.inr y), congrArg (fun g ↦ g (Sum.inr y)) sq.fac_right⟩
  · rw [MorphismProperty.monomorphisms.iff, mono_iff_injective] at hj
    exact hasLiftingProperty_of_injective_surjective j f hj hf

/-- In `Type`, the maps with the left lifting property with respect to all surjections are
exactly the injections. -/
theorem llp_epimorphisms_type :
    (MorphismProperty.epimorphisms Type).llp = MorphismProperty.monomorphisms Type := by
  ext A B j
  rw [MorphismProperty.monomorphisms.iff, mono_iff_injective]
  refine ⟨fun h ↦ ?_, fun hj X Y f hf ↦ ?_⟩
  · let p : (A ⊕ B : Type) ⟶ B := TypeCat.ofHom (Sum.elim j id)
    have := h p ((MorphismProperty.epimorphisms.iff _).2 <|
      (epi_iff_surjective _).2 fun b ↦ ⟨Sum.inr b, rfl⟩)
    have sq : CommSq (TypeCat.ofHom Sum.inl : A ⟶ (A ⊕ B : Type)) j p (𝟙 B) :=
      ⟨by ext a; rfl⟩
    intro a a' haa
    have := congrArg sq.lift.hom haa
    simpa using
      (congrArg (fun g ↦ g a) sq.fac_left).symm.trans (this.trans (congrArg (· a') sq.fac_left))
  · rw [MorphismProperty.epimorphisms.iff, epi_iff_surjective] at hf
    exact hasLiftingProperty_of_injective_surjective j f hj hf

end Canon.Models.TypeInjSurjLifting
