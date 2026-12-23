import Canon.Lemmas.SSet.ConeSpaceInitial

/-!
# Cones and cocones along an isomorphism of shapes

A map of shapes `f : K' ⟶ K` restricts the cocones under a diagram `p : K ⟶ X` to cocones under
`f ≫ p`, with the same apex, and likewise for cones.  When `f` is an isomorphism these
restrictions are isomorphisms of the cocone and cone spaces, so colimit cocones correspond to
colimit cocones and limit cones to limit cones.

## Main results

* `SSet.ShapeIso.coconeSpaceMap`, `SSet.ShapeIso.coneSpaceMap`: restriction along a map of shapes.
* `SSet.ShapeIso.exists_cocone_iso_comp`, `SSet.ShapeIso.exists_cone_iso_comp`: a cocone (cone)
  on `p` gives one on `e.hom ≫ p` with the same apex, which is a colimit cocone (limit cone)
  exactly when the given one is.
-/

universe u

open CategoryTheory Limits Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed

namespace SSet

namespace ShapeIso

variable {K' K X : SSet.{u}}

/-- Restriction along `f` sends the vertex of a diagram `g` to the vertex of `f ≫ g`. -/
theorem pre_app_diagramVertex (f : K' ⟶ K) {Z : SSet.{u}} (g : K ⟶ Z) :
    ((pre f).app Z).app _ (diagramVertex g) = diagramVertex (f ≫ g) := by
  unfold diagramVertex
  rw [← yonedaEquiv_comp, curry_pre_app, ← Category.assoc, whiskerRight_fst, Category.assoc]

/-- Restriction along `f` sends the constant diagrams on `K` to the constant diagrams on `K'`. -/
theorem curry_snd_pre (f : K' ⟶ K) {Z : SSet.{u}} (t : X ⟶ Z) :
    curry (snd K X ≫ t) ≫ (pre f).app Z = curry (snd K' X ≫ t) := by
  rw [curry_pre_app, ← Category.assoc, whiskerRight_snd]

/-- Restriction along an isomorphism of shapes is an isomorphism. -/
theorem isIso_pre_app (e : K' ≅ K) (Z : SSet.{u}) : IsIso ((pre e.hom).app Z) :=
  ⟨⟨(pre e.inv).app Z, by
    rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id, NatTrans.id_app], by
    rw [← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id, NatTrans.id_app]⟩⟩

/-- The restriction of the cocones under `p : K ⟶ X` to cocones under `f ≫ p`. -/
noncomputable def coconeSpaceMap (f : K' ⟶ K) (p : K ⟶ X) :
    coconeSpace p ⟶ coconeSpace (f ≫ p) :=
  pullback.map _ _ _ _ ((pre f).app _) (𝟙 X) ((pre f).app _ ⊗ₘ (pre f).app _)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, NatTrans.naturality])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst, tensorHom_fst, lift_fst_assoc, Category.id_comp,
          const_comp, pre_app_diagramVertex]
      · simp only [Category.assoc, lift_snd, tensorHom_snd, lift_snd_assoc, Category.id_comp,
          curry_snd_pre])

/-- The restriction of the cones over `p : K ⟶ X` to cones over `f ≫ p`. -/
noncomputable def coneSpaceMap (f : K' ⟶ K) (p : K ⟶ X) :
    coneSpace p ⟶ coneSpace (f ≫ p) :=
  pullback.map _ _ _ _ ((pre f).app _) (𝟙 X) ((pre f).app _ ⊗ₘ (pre f).app _)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, NatTrans.naturality])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst, tensorHom_fst, lift_fst_assoc, Category.id_comp,
          curry_snd_pre]
      · simp only [Category.assoc, lift_snd, tensorHom_snd, lift_snd_assoc, Category.id_comp,
          const_comp, pre_app_diagramVertex])

/-- A cocone under `p` gives a cocone under `e.hom ≫ p` with the same apex, for an isomorphism
of shapes `e`; it is a colimit cocone exactly when the given one is. -/
theorem exists_cocone_iso_comp (e : K' ≅ K) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌) :
    ∃ c' : (coconeSpace (e.hom ≫ p)) _⦋0⦌, coconeApex c' = coconeApex c ∧
      (IsColimitCocone c' ↔ IsColimitCocone c) := by
  have h₁ := isIso_pre_app e (sHom Δ[1] X)
  have h₀ := isIso_pre_app e (sHom Δ[0] X)
  have h₂ : IsIso (𝟙 X) := inferInstance
  have : IsIso (coconeSpaceMap e.hom p) := by
    unfold coconeSpaceMap
    apply pullback.map_isIso
  have hs : coconeSpaceMap e.hom p ≫ (pullback.snd _ _ : coconeSpace (e.hom ≫ p) ⟶ X) =
      (pullback.snd _ _ : coconeSpace p ⟶ X) :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  exact ⟨(coconeSpaceMap e.hom p).app _ c,
    congrArg (fun φ : coconeSpace p ⟶ X => φ.app _ c) hs,
    isHomInitial_iff_of_iso (asIso (coconeSpaceMap e.hom p)) c⟩

/-- A cone over `p` gives a cone over `e.hom ≫ p` with the same apex, for an isomorphism of
shapes `e`; it is a limit cone exactly when the given one is. -/
theorem exists_cone_iso_comp (e : K' ≅ K) (p : K ⟶ X) (c : (coneSpace p) _⦋0⦌) :
    ∃ c' : (coneSpace (e.hom ≫ p)) _⦋0⦌, coneApex c' = coneApex c ∧
      (IsLimitCone c' ↔ IsLimitCone c) := by
  have h₁ := isIso_pre_app e (sHom Δ[1] X)
  have h₀ := isIso_pre_app e (sHom Δ[0] X)
  have h₂ : IsIso (𝟙 X) := inferInstance
  have : IsIso (coneSpaceMap e.hom p) := by
    unfold coneSpaceMap
    apply pullback.map_isIso
  have hs : coneSpaceMap e.hom p ≫ (pullback.snd _ _ : coneSpace (e.hom ≫ p) ⟶ X) =
      (pullback.snd _ _ : coneSpace p ⟶ X) :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  exact ⟨(coneSpaceMap e.hom p).app _ c,
    congrArg (fun φ : coneSpace p ⟶ X => φ.app _ c) hs,
    isHomTerminal_iff_of_iso (asIso (coneSpaceMap e.hom p)) c⟩

end ShapeIso

end SSet
