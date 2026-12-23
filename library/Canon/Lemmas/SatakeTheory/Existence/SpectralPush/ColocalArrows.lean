import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionFormula
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Yoneda

/-!
# Colocal arrows for a functor

An arrow is colocal for a functor when every arrow from a value of the functor to its target lifts
to exactly one arrow to its source.  For a left adjoint these are the arrows that its right adjoint
inverts; they pass along equivalences, and they may be multiplied by values of the functor if the
projection formula holds.

## Main definitions and results

* `SatakeTheory.IsColocal`: colocal arrows.
* `SatakeTheory.isColocal_iff_isIso`: the description by a right adjoint.
* `SatakeTheory.isColocal_of_universal`: universal arrows of a fully faithful functor are colocal.
* `SatakeTheory.IsColocal.whiskerRight`: products with values of the functor.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Functor MonoidalCategory

namespace SatakeTheory

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D] (Φ : C ⥤ D)

/-- An arrow is *colocal* for a functor when every arrow from a value of the functor to its target
lifts to exactly one arrow to its source. -/
def IsColocal {w w' : D} (e : w ⟶ w') : Prop :=
  ∀ b : C, Function.Bijective fun d : Φ.obj b ⟶ w => d ≫ e

variable {Φ} {w w' : D} {e : w ⟶ w'}

/-- Isomorphisms are colocal. -/
theorem isColocal_of_isIso [IsIso e] : IsColocal Φ e := fun _ =>
  (asIso e).homToEquiv.bijective

/-- Arrows isomorphic to colocal ones are colocal. -/
theorem IsColocal.of_iso (h : IsColocal Φ e) {v v' : D} {e₁ : v ⟶ v'} (i : v ≅ w) (j : v' ≅ w')
    (hij : i.hom ≫ e = e₁ ≫ j.hom) : IsColocal Φ e₁ := fun b => by
  have key : (fun d : Φ.obj b ⟶ v => d ≫ e₁) = j.symm.homToEquiv ∘
      (fun d : Φ.obj b ⟶ w => d ≫ e) ∘ i.homToEquiv := funext fun d => by
    simp [Iso.homToEquiv, hij]
  rw [key]
  exact j.symm.homToEquiv.bijective.comp ((h b).comp i.homToEquiv.bijective)

/-- For a left adjoint an arrow is colocal when its image under the right adjoint is invertible. -/
theorem isColocal_iff_isIso {R : D ⥤ C} (adj : Φ ⊣ R) : IsColocal Φ e ↔ IsIso (R.map e) := by
  have key : ∀ b, (fun d : Φ.obj b ⟶ w => d ≫ e) =
      (adj.homEquiv b w').symm ∘ (fun d => d ≫ R.map e) ∘ adj.homEquiv b w := fun b =>
    funext fun d => by
      rw [Function.comp_apply, Function.comp_apply, ← adj.homEquiv_naturality_right,
        Equiv.symm_apply_apply]
  refine ⟨fun h => isIso_of_yoneda_map_bijective _ fun b => ?_, fun h b => ?_⟩
  · have := h b
    rw [key, (adj.homEquiv b w').symm.bijective.of_comp_iff'] at this
    exact (Function.Bijective.of_comp_iff _ (adj.homEquiv b w).bijective).1 this
  · rw [key]
    exact (adj.homEquiv b w').symm.bijective.comp ((asIso (R.map e)).homToEquiv.bijective.comp
      (adj.homEquiv b w).bijective)

/-- Colocal arrows correspond along equivalences. -/
theorem isColocal_map_iff {C' : Type u₃} {D' : Type u₄} [Category.{v₃} C'] [Category.{v₄} D']
    {Φ' : C' ⥤ D'} {E : C ⥤ C'} {E' : D ⥤ D'} [E.EssSurj] [E'.Full] [E'.Faithful]
    (α : Φ ⋙ E' ≅ E ⋙ Φ') : IsColocal Φ' (E'.map e) ↔ IsColocal Φ e := by
  have hm : ∀ b (v : D), Function.Bijective
      fun d : Φ.obj b ⟶ v => α.inv.app b ≫ E'.map d := fun b v =>
    (α.app b).homFromEquiv.bijective.comp
      (FullyFaithful.ofFullyFaithful E').homEquiv.bijective
  have key : ∀ b, (Function.Bijective fun d : Φ'.obj (E.obj b) ⟶ E'.obj w => d ≫ E'.map e) ↔
      Function.Bijective fun d : Φ.obj b ⟶ w => d ≫ e := fun b => by
    rw [← Function.Bijective.of_comp_iff _ (hm b w), ← (hm b w').of_comp_iff']
    exact Iff.of_eq (congrArg _ (funext fun d => by simp))
  refine ⟨fun h b => (key b).1 (h _), fun h b => ?_⟩
  have hb := (key (E.objPreimage b)).2 (h _)
  let i := Φ'.mapIso (E.objObjPreimageIso b)
  have e₁ : (fun d : Φ'.obj b ⟶ E'.obj w => d ≫ E'.map e) = i.homFromEquiv ∘
      (fun d : Φ'.obj (E.obj (E.objPreimage b)) ⟶ E'.obj w => d ≫ E'.map e) ∘
        i.symm.homFromEquiv := funext fun d => by simp [Iso.homFromEquiv]
  rw [e₁]
  exact i.homFromEquiv.bijective.comp (hb.comp i.symm.homFromEquiv.bijective)

/-- Universal arrows out of values of a fully faithful functor are colocal. -/
theorem isColocal_of_universal [Φ.Full] [Φ.Faithful] {a : C} {c : Φ.obj a ⟶ w}
    (h : ∀ b, Function.Bijective fun ψ : b ⟶ a => Φ.map ψ ≫ c) : IsColocal Φ c := fun b =>
  (Function.Bijective.of_comp_iff _ (FullyFaithful.ofFullyFaithful Φ).homEquiv.bijective).1 (h b)

/-- Colocal arrows out of values of a fully faithful functor are universal. -/
theorem IsColocal.bijective_map_comp [Φ.Full] [Φ.Faithful] {a : C} {c : Φ.obj a ⟶ w}
    (h : IsColocal Φ c) (b : C) : Function.Bijective fun ψ : b ⟶ a => Φ.map ψ ≫ c :=
  (h b).comp (FullyFaithful.ofFullyFaithful Φ).homEquiv.bijective

/-- **Colocal arrows times values of the functor** are colocal if the projection formula holds. -/
theorem IsColocal.whiskerRight [MonoidalCategory C] [MonoidalCategory D] [Φ.Monoidal] {R : D ⥤ C}
    (adj : Φ ⊣ R) (h : IsColocal Φ e) (b : C) [IsIso (adj.projectionMapRight w b)]
    [IsIso (adj.projectionMapRight w' b)] : IsColocal Φ (e ▷ Φ.obj b) := by
  rw [isColocal_iff_isIso adj] at h ⊢
  have key : adj.projectionMapRight w b ≫ R.map (e ▷ Φ.obj b) =
      R.map e ▷ b ≫ adj.projectionMapRight w' b := by
    rw [Adjunction.projectionMapRight, Adjunction.projectionMapRight,
      ← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_left, Category.assoc,
      ← comp_whiskerRight, ← OplaxMonoidal.δ_natural_left_assoc, ← comp_whiskerRight]
    simp
  have := (Iso.eq_inv_comp (asIso (adj.projectionMapRight w b))).2 key
  rw [this]
  infer_instance

end SatakeTheory
