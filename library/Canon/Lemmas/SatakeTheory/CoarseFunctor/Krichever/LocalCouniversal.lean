import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Couniversal objects at a point of an open part

Let `F` be a functor with a fully faithful right adjoint, like restriction to an open part, and let
`G` be a further functor, like the value at a point there.  An object that is couniversal for the
value at the point has the same maps into it before and after the restriction.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_map_of_couniversal`
* `SatakeTheory.CoarseFunctor.bijective_of_couniversal`
-/

open CategoryTheory

namespace SatakeTheory.CoarseFunctor

variable {T S D : Type*} [Category* T] [Category* S] [Category* D] {F : T ⥤ S} {R : S ⥤ T}
  (adj : F ⊣ R) [R.Full] [R.Faithful] (G : S ⥤ D) {I : T} {Q : D} {κ : G.obj (F.obj I) ⟶ Q}
  (hκ : ∀ K, Function.Bijective fun f : K ⟶ I => G.map (F.map f) ≫ κ)

include adj hκ

/-- **Maps to a couniversal object** are the maps after the restriction. -/
theorem bijective_map_of_couniversal (P : T) : Function.Bijective fun f : P ⟶ I => F.map f := by
  let η : I ⟶ R.obj (F.obj I) := adj.unit.app I
  obtain ⟨ρ, hρ : G.map (F.map ρ) ≫ κ = G.map (adj.counit.app (F.obj I)) ≫ κ⟩ := (hκ _).2 _
  have h : F.map η ≫ adj.counit.app (F.obj I) = 𝟙 (F.obj I) := adj.left_triangle_components I
  have h₁ : η ≫ ρ = 𝟙 I := (hκ I).1 <|
    calc G.map (F.map (η ≫ ρ)) ≫ κ
      _ = G.map (F.map η) ≫ G.map (F.map ρ) ≫ κ := by rw [F.map_comp, G.map_comp, Category.assoc]
      _ = G.map (F.map η ≫ adj.counit.app (F.obj I)) ≫ κ := by rw [hρ, G.map_comp, Category.assoc]
      _ = G.map (F.map (𝟙 I)) ≫ κ := by rw [h, F.map_id]
  have h₂ : F.map ρ = adj.counit.app (F.obj I) := by
    have h₃ : F.map η ≫ F.map ρ = 𝟙 _ := by rw [← F.map_comp, h₁, F.map_id]
    rw [← IsIso.eq_comp_inv] at h
    rwa [h, Category.id_comp, IsIso.inv_comp_eq, Category.comp_id] at h₃
  refine ⟨fun f f' h' => (hκ P).1 (congrArg (fun g => G.map g ≫ κ) h'), fun v =>
    ⟨adj.homEquiv _ _ v ≫ ρ, ?_⟩⟩
  change F.map _ = v
  rw [F.map_comp, h₂, ← adj.homEquiv_counit, Equiv.symm_apply_apply]

/-- **Maps after the restriction to a couniversal object** are determined at the point. -/
theorem bijective_of_couniversal (P : T) :
    Function.Bijective fun v : F.obj P ⟶ F.obj I => G.map v ≫ κ :=
  (Function.Bijective.of_comp_iff _ (bijective_map_of_couniversal adj G hκ P)).1 (hκ P)

end SatakeTheory.CoarseFunctor
