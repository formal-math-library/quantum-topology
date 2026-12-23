import Canon.Lemmas.Supplements.PresentableMorita.Duals.FamilyPseudofunctor
import Canon.Lemmas.Supplements.PresentableMorita.Duals.NamedSides

/-!
# Images of triangles

The homotopy bicategory of a simplicial infinity-category depends functorially on it.  The functor
carries the comparison of a triangle to that of its image.

## Main results

* `Supplements.FamilyBicat.map₂_sideIso`
-/

universe u

open CategoryTheory CategoryTheory.Prod Simplicial Opposite CobordismLurie LabelledSimplex
open StatementNotions

noncomputable section

namespace Supplements

variable {Ψ Φ : SimplicialObject SSet.{u}} (π : Ψ ⟶ Φ) {a b c : Ψ _⦋0⦌ _⦋0⦌} {t : Ψ _⦋2⦌ _⦋0⦌}
  {p : (arrowsBetween Ψ a b : SSet.{u}) _⦋0⦌} {q : (arrowsBetween Ψ b c : SSet.{u}) _⦋0⦌}
  {r : (arrowsBetween Ψ a c : SSet.{u}) _⦋0⦌}

/-- The sides of the image of a triangle. -/
theorem HasSides.map (h : HasSides t p q r) : HasSides ((π.app (op ⦋2⦌)).app _ t)
    ((arrowsMap π a b).app _ p) ((arrowsMap π b c).app _ q) ((arrowsMap π a c).app _ r) := by
  have key (i : Fin 3) {e : Ψ _⦋1⦌ _⦋0⦌} (he : (Ψ.δ i).app _ t = e) :
      (Φ.δ i).app _ ((π.app (op ⦋2⦌)).app _ t) = (π.app (op ⦋1⦌)).app _ e := by
    subst he
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (π.naturality (SimplexCategory.δ i).op) (op ⦋0⦌)) t).symm
  exact ⟨key 2 h.first, key 0 h.second, key 1 h.long⟩

namespace FamilyBicat

/-- **The image of the comparison** that a triangle gives. -/
theorem map₂_sideIso (hΨ : IsSegalFamily Ψ) (hΦ : IsSegalFamily Φ) (h : HasSides t p q r) :
    (map π hΨ hΦ).map₂ (sideIso hΨ h).hom =
      ((map π hΨ hΦ).mapComp (arrow hΨ p) (arrow hΨ q)).hom ≫ (sideIso hΦ (h.map π)).hom := by
  let θ := diagramMap π
  let ω : (simplicesWith Ψ (triple a b c).len (triple a b c).vert : SSet.{u}) _⦋0⦌ := ofSides h
  let hv := DiagramMap.image_triple ((π.app (op ⦋0⦌)).app _) a b c
  let ω' : (simplicesWith Φ 2 ![(π.app (op ⦋0⦌)).app _ a, (π.app (op ⦋0⦌)).app _ b,
    (π.app (op ⦋0⦌)).app _ c] : SSet.{u}) _⦋0⦌ := (simplicesMap π hv).app _ ω
  have id₀ {X : SimplicialObject SSet.{u}} (x : X _⦋2⦌ _⦋0⦌) :
      (X.map (𝟙 (⦋2⦌ : SimplexCategory)).op).app _ x = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id (op ⦋2⦌)) (op ⦋0⦌)) x
  have hp : arrow hΨ p = (pr (familyDiagram Ψ) (edge₀₁ a b c)).obj (simplexObj ω) :=
    congrArg (arrow hΨ) (firstSide_ofSides h).symm
  have hq : arrow hΨ q = (pr (familyDiagram Ψ) (edge₁₂ a b c)).obj (simplexObj ω) :=
    congrArg (arrow hΨ) (secondSide_ofSides h).symm
  have hr : arrow hΨ r = (pr (familyDiagram Ψ) (edge₀₂ a b c)).obj (simplexObj ω) :=
    congrArg (arrow hΨ) (longSide_ofSides h).symm
  have e := fold_eqToHom (hΦ := hΨ) (DiagramMap.selfTriangle a b c) ω (id₀ _) h hp hq hr
  have hω : ω' = ofSides (h.map π) := Subtype.ext rfl
  have hp' : arrow hΦ ((arrowsMap π a b).app _ p) =
      (pr (familyDiagram Φ) (edge₀₁ _ _ _)).obj (simplexObj ω') :=
    congrArg (arrow hΦ) ((congrArg _ hω).trans (firstSide_ofSides (h.map π))).symm
  have hq' : arrow hΦ ((arrowsMap π b c).app _ q) =
      (pr (familyDiagram Φ) (edge₁₂ _ _ _)).obj (simplexObj ω') :=
    congrArg (arrow hΦ) ((congrArg _ hω).trans (secondSide_ofSides (h.map π))).symm
  have hr' : arrow hΦ ((arrowsMap π a c).app _ r) =
      (pr (familyDiagram Φ) (edge₀₂ _ _ _)).obj (simplexObj ω') :=
    congrArg (arrow hΦ) ((congrArg _ hω).trans (longSide_ofSides (h.map π))).symm
  have e' := fold_eqToHom (hΦ := hΦ) (DiagramMap.selfTriangle _ _ _) ω' (id₀ _) (h.map π) hp' hq'
    hr'
  have k := θ.compIso_fold hv hΨ.isSegalDiagram hΦ.isSegalDiagram (DiagramMap.selfTriangle a b c)
    (DiagramMap.selfTriangle _ _ _) rfl rfl rfl (W := simplexObj ω) (eqToHom hp) (eqToHom hq)
  have l {a' b' : Ψ _⦋0⦌ _⦋0⦌} {f : pair a' b' ⟶ triple a b c}
      {f' : pair ((π.app (op ⦋0⦌)).app _ a') ((π.app (op ⦋0⦌)).app _ b') ⟶ ⟨2, _⟩} (hf : f.1 = f'.1)
      {X : level (familyDiagram Ψ) (pair a' b')}
      (e : X = (pr (familyDiagram Ψ) f).obj (simplexObj ω))
      (e' : (θ.edge a' b').obj X = (pr (familyDiagram Φ) f').obj (simplexObj ω')) :
      (θ.edge a' b').map (eqToHom e) ≫ (θ.edgeIso hv f f' hf (simplexObj ω)).hom = eqToHom e' := by
    have h₁ : (θ.edgeIso hv f f' hf (simplexObj ω)).hom = eqToHom (Functor.congr_obj
        (θ.2 (DiagramMap.image_pair _ a' b') hv f f' hf) (simplexObj ω)) := eqToHom_app _ _
    exact (congrArg₂ (· ≫ ·) (eqToHom_map (θ.edge a' b') e) h₁).trans (eqToHom_trans _ _)
  have k' := ((congrArg₂ _ (l rfl hp hp').symm (l rfl hq hq').symm).trans k.symm).symm.trans e'
  refine (Iso.eq_inv_comp _).2 ((cancel_mono (eqToHom hr')).1 (Eq.trans ?_ k'))
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (congrArg (_ ≫ ·) (l rfl hr hr').symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact congrArg (· ≫ _) (((θ.edge a c).map_comp _ _).symm.trans (congrArg (θ.edge a c).map e.symm))

end FamilyBicat

end Supplements

end
