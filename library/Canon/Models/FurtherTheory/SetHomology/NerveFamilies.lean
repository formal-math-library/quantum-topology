import Canon.Models.FurtherTheory.SetHomology.Family

/-!
# Maps that come from functors

A simplicial set whose vertices and edges are those of a category has the same families of types as
the category.

## Main results

* `FurtherTheory.SetHomology.exists_isTransformation`: transformations of functors.
-/

open CategoryTheory SSet Simplicial Opposite
open InfinityCat

noncomputable section

namespace FurtherTheory.SetHomology

variable {X : SSet.{1}} {C : Type 1} [Category.{0} C] {j : nerve C ⟶ X}
  {a b : X ⟶ nerve TypeProd} {F G : C ⥤ TypeProd}

/-- The vertex of an object. -/
abbrev vertexOf (j : nerve C ⟶ X) (c : C) : X _⦋0⦌ := j.app _ (nerveEquiv.symm c)

/-- The edge of a morphism. -/
abbrev edgeOf (j : nerve C ⟶ X) {c d : C} (f : c ⟶ d) : Edge (vertexOf j c) (vertexOf j d) :=
  (nerve.edgeMk f).map j

theorem obj_eq_value (ha : j ≫ a = nerveMap F) (c : C) : F.obj c = value a (vertexOf j c) := by
  have h : a.app _ (vertexOf j c) = nerveEquiv.symm (F.obj c) := by
    refine (congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm c)) ha).trans ?_
    exact ComposableArrows.ext₀ rfl
  exact (nerveEquiv.apply_symm_apply _).symm.trans (congrArg nerveEquiv h.symm)

theorem map_comp_eqToHom_value (ha : j ≫ a = nerveMap F) {c d : C} (f : c ⟶ d) :
    F.map f ≫ eqToHom (obj_eq_value ha d) = eqToHom (obj_eq_value ha c) ≫ along a (edgeOf j f) :=
  map_comp_eqToHom _ _ _ _ ((congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) ha).trans
    (nerveMap_app_mk₁ F f))

/-- **Transformations of functors.**  If all vertices and edges come from a category, natural
transformations of functors on it give transformations of the maps. -/
theorem exists_isTransformation (hinj : Function.Injective (vertexOf j))
    (hedge : ∀ e : X _⦋1⦌, ∃ (c d : C) (f : c ⟶ d), e = (edgeOf j f).edge)
    (ha : j ≫ a = nerveMap F) (hb : j ≫ b = nerveMap G) (τ : F ⟶ G)
    (hτ : ∀ c, KeepsIndex (τ.app c)) : ∃ θ, IsTransformation a b θ ∧ ∀ c,
      eqToHom (obj_eq_value ha c) ≫ θ (vertexOf j c) = τ.app c ≫ eqToHom (obj_eq_value hb c) := by
  have hsurj : ∀ x, ∃ c, vertexOf j c = x := fun x => by
    obtain ⟨c, d, f, h⟩ := hedge (Edge.id x).edge
    exact ⟨c, (edgeOf j f).src_eq.symm.trans ((congrArg (X.δ 1) h.symm).trans (Edge.id x).src_eq)⟩
  choose c hc using hsurj
  have key : ∀ x, ∃ θ : value a x ⟶ value b x, ∀ (d : C) (h : vertexOf j d = x),
      eqToHom ((obj_eq_value ha d).trans (congrArg (value a) h)) ≫ θ =
        τ.app d ≫ eqToHom ((obj_eq_value hb d).trans (congrArg (value b) h)) := fun x => by
    obtain ⟨c, rfl⟩ : ∃ c, vertexOf j c = x := ⟨_, hc x⟩
    refine ⟨eqToHom (obj_eq_value ha c).symm ≫ τ.app c ≫ eqToHom (obj_eq_value hb c), ?_⟩
    intro d h
    obtain rfl := hinj h
    simp
  choose θ hθ using key
  refine ⟨θ, ⟨fun {x y} u => ?_, fun x => ?_⟩, fun c => hθ _ c rfl⟩
  · obtain ⟨c, d, f, h⟩ := hedge u.edge
    obtain rfl : vertexOf j c = x :=
      (edgeOf j f).src_eq.symm.trans ((congrArg (X.δ 1) h.symm).trans u.src_eq)
    obtain rfl : vertexOf j d = y :=
      (edgeOf j f).tgt_eq.symm.trans ((congrArg (X.δ 0) h.symm).trans u.tgt_eq)
    obtain rfl : u = edgeOf j f := Edge.ext h
    have h₁ := hθ _ c rfl
    have h₂ := hθ _ d rfl
    rw [← cancel_epi (eqToHom (obj_eq_value ha c)), ← reassoc_of% map_comp_eqToHom_value ha f, h₂,
      reassoc_of% h₁, ← map_comp_eqToHom_value hb f, ← reassoc_of% τ.naturality f]
  · obtain ⟨c, rfl⟩ : ∃ c, vertexOf j c = x := ⟨_, hc x⟩
    have h₁ : θ (vertexOf j c) = eqToHom (obj_eq_value ha c).symm ≫ τ.app c ≫
        eqToHom (obj_eq_value hb c) := by
      rw [← hθ _ c rfl, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact h₁ ▸ .comp (keepsIndex_eqToHom _) (.comp (hτ c) (keepsIndex_eqToHom _))

end FurtherTheory.SetHomology
