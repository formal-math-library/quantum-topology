import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.LiftEnds
import Canon.Lemmas.PrTensor.Proofs.GridCells.PlaneDiagrams
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.Boundary

/-!
# Morphisms of planes with prescribed restrictions

A transformation between the diagrams of two planes whose restrictions to some parts of the shape
are those of compatible morphisms of planes is isomorphic to that of a morphism of planes with these
restrictions.

## Main definitions and results

* `PrTensor.IsCompatible`: compatible morphisms of planes on parts of a product of ordinals.
* `PrTensor.PlaneDiagrams.exists_planeHom_of_parts`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Published2.DuskinNerve
open BraidedDualizability.BrTensModel
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Diagrams
open PrTensor.AlgebraPoints (shapeMap)

namespace PrTensor

section Images

universe v₀ v₁ v₂ v₃ v₄ u₀ u₁ u₂ u₃ u₄

variable {C : Type u₀} [Category.{v₀} C] {C' : Type u₁} [Category.{v₁} C'] {D : Type u₂}
  [Category.{v₂} D] {D' : Type u₃} [Category.{v₃} D'] {D'' : Type u₄} [Category.{v₄} D'']
  {F : C ⥤ D'} {P : C ⥤ C'} {F' : C' ⥤ D''} {r : D ⥤ D'} {r' : D' ⥤ D''} {R : D ⥤ D''}

/-- If a morphism has the image of a second one as its image, up to identities, then so does its
restriction. -/
theorem exists_map_eq_of_comp (hF : F ⋙ r' = P ⋙ F') (hr : r ⋙ r' = R) {a b : C} {v : a ⟶ b}
    {σ τ : D} {α : σ ⟶ τ} (h : ∃ x y, F.map v = eqToHom x ≫ r.map α ≫ eqToHom y) :
    ∃ x y, F'.map (P.map v) = eqToHom x ≫ R.map α ≫ eqToHom y := by
  obtain ⟨x, y, hv⟩ := h
  subst hr
  have h₁ := Functor.congr_hom hF.symm v
  rw [Functor.comp_map, Functor.comp_map, hv, Functor.map_comp, Functor.map_comp, eqToHom_map,
    eqToHom_map] at h₁
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at h₁
  exact ⟨_, _, h₁⟩

end Images

section Restriction

universe v w w'

variable {K K' K₁ K'' : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B] {m : K' ⟶ K} {q : K'' ⟶ K'}
  {m' : K₁ ⟶ K} {q' : K'' ⟶ K₁} (h : q ≫ m = q' ≫ m')

include h

/-- The restrictions of a diagram to a common part of two parts of the shape. -/
theorem restrictObj_eq_of_comp (X : Diagrams K B) :
    restrictObj q (restrictObj m X) = restrictObj q' (restrictObj m' X) :=
  congrArg (fun g => restrictObj g X) h

/-- The restrictions of a transformation to a common part of two parts of the shape. -/
theorem restrictMap_heq_of_comp {X Y : Diagrams K B} (σ : X ⟶ Y) :
    restrictMap q (restrictMap m σ) ≍ restrictMap q' (restrictMap m' σ) :=
  congr_arg_heq (fun g => restrictMap g σ) h

/-- The restrictions of modifications to a common part of two parts of the shape. -/
theorem restrictFunctor_heq_of_comp (X Y : Diagrams K B) :
    restrictFunctor m X Y ⋙ restrictFunctor q _ _ ≍
      restrictFunctor m' X Y ⋙ restrictFunctor q' _ _ :=
  congr_arg_heq (fun g => restrictFunctor g X Y) h

end Restriction

/-- A family of morphisms of planes on parts of a product of ordinals is compatible. -/
def IsCompatible {k : Type u} [Field k] {I : Fin 2 → SimplexCategory} {τ : Type}
    {I' : τ → Fin 2 → SimplexCategory} (f : ∀ t, I' t ⟶ I)
    {A B : ∀ t, PlaneData k (I' t 0) (I' t 1)} (K : ∀ t, PlaneHom (A t) (B t)) : Prop :=
  ∀ ⦃t t' : τ⦄ ⦃J : Fin 2 → SimplexCategory⦄ (r : J ⟶ I' t) (r' : J ⟶ I' t'),
    r ≫ f t = r' ≫ f t' → homOn (K t) r ≍ homOn (K t') r'

/-- Morphisms of planes on disjoint parts are compatible. -/
theorem isCompatible_of_areDisjoint {k : Type u} [Field k] {I : Fin 2 → SimplexCategory} {τ : Type}
    {I' : τ → Fin 2 → SimplexCategory} {f : ∀ t, I' t ⟶ I}
    (hf : ∀ t i, Function.Injective (f t i).toOrderHom)
    (hf' : ∀ t t', t ≠ t' → AreDisjoint (f t) (f t')) {A B : ∀ t, PlaneData k (I' t 0) (I' t 1)}
    (K : ∀ t, PlaneHom (A t) (B t)) : IsCompatible f K := by
  intro t t' J r r' h
  obtain rfl : t = t' := by
    by_contra ht
    obtain ⟨i, hi⟩ := hf' t t' ht
    exact hi _ _ (congrArg (fun g => (g i).toOrderHom 0) h)
  obtain rfl : r = r' := funext fun i => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun a => hf t i (congrArg (fun g => (g i).toOrderHom a) h)))
  exact HEq.rfl

namespace PlaneDiagrams

variable {k : Type u} [Field k] (W : PlaneDiagrams k) {I J : Fin 2 → SimplexCategory}
  {A B : PlaneData k (I 0) (I 1)} {X Y : Diagrams (NDelta.over.{u + 2} I) (PrOp2.{u} k)}
  (hX : X = W.obj A) (hY : Y = W.obj B)

/-- Isomorphisms of morphisms of planes are equal if they are the restrictions of one modification
to the same part of the shape. -/
theorem heq_of_map_eq {X' Y' X'' Y'' : Diagrams (NDelta.over.{u + 2} J) (PrOp2.{u} k)}
    (eX : X' = X'') (eY : Y' = Y'') {R : (X ⟶ Y) ⥤ (X' ⟶ Y')} {R' : (X ⟶ Y) ⥤ (X'' ⟶ Y'')}
    (hR : R ≍ R') {A A' B B' : PlaneData k (J 0) (J 1)} (eA : A = A') (eB : B = B')
    (hA : X' = W.obj A) (hB : Y' = W.obj B) (hA' : X'' = W.obj A') (hB' : Y'' = W.obj B')
    {G K : PlaneHom A B} {G' K' : PlaneHom A' B'} (hG : G ≍ G') (hK : K ≍ K') {v : G ≅ K}
    {v' : G' ≅ K'} {σ τ : X ⟶ Y} {α : σ ⟶ τ}
    (hv : ∃ x y, (W.between hA hB).map v.hom = eqToHom x ≫ R.map α ≫ eqToHom y)
    (hv' : ∃ x y, (W.between hA' hB').map v'.hom = eqToHom x ≫ R'.map α ≫ eqToHom y) :
    v ≍ v' := by
  subst eX eY eA eB
  cases hR
  cases hG
  cases hK
  obtain ⟨_, _, hv⟩ := hv
  obtain ⟨_, _, hv'⟩ := hv'
  exact heq_of_eq (Iso.ext ((W.between hA hB).map_injective (hv.trans hv'.symm)))

variable {τ : Type} {I' : τ → Fin 2 → SimplexCategory} (f : ∀ t, I' t ⟶ I) {σ : X ⟶ Y}
  {G₀ : PlaneHom A B} (α₀ : (W.between hX hY).obj G₀ ≅ σ)

include α₀

/-- A transformation between the diagrams of two planes that is isomorphic to that of a morphism of
planes, and whose restrictions to some parts are those of compatible morphisms, is isomorphic to
that of a morphism of planes with these restrictions, by an isomorphism that is an identity
there. -/
theorem exists_planeHom_of_parts (hf : AreParts f)
    {K : ∀ t, PlaneHom (planeOn A (f t)) (planeOn B (f t))} (hK : IsCompatible f K)
    (hσ : ∀ t, restrictMap (shapeMap (f t)) σ =
      (W.between (restrict_eq hX (f t)) (restrict_eq hY (f t))).obj (K t)) :
    ∃ (G : PlaneHom A B) (α : (W.between hX hY).obj G ≅ σ), ∀ t, homOn G (f t) = K t ∧
      ∃ h, (restrictFunctor (shapeMap (f t)) X Y).map α.hom = eqToHom h := by
  refine exists_iso_of_lift (F := W.between hX hY)
    (P := fun t => PlaneHom.restrictFunctor (f t 0).toOrderHom (f t 1).toOrderHom)
    (r := fun t => restrictFunctor (shapeMap (f t)) X Y)
    (F₀ := fun t => W.between (restrict_eq hX (f t)) (restrict_eq hY (f t)))
    (fun t => W.between_comp_restrictFunctor hX hY rfl _ _) α₀ K hσ fun v hv => ?_
  refine G₀.exists_lift_boxes (fun t => (f t 0).toOrderHom) (fun t => (f t 1).toOrderHom) K v ?_
  intro t t' a b h p q g a' b' h' p' q' g' e₁ e₂ e₃ e₄
  obtain ⟨i, hi⟩ | ⟨J, r, r', hr⟩ := hf t t'
  · fin_cases i
    exacts [absurd e₁ (hi _ _), absurd e₃ (hi _ _)]
  · obtain ⟨a, rfl, rfl⟩ := hr.exists_eq 0 e₁
    obtain ⟨b, rfl, rfl⟩ := hr.exists_eq 0 e₂
    obtain ⟨p, rfl, rfl⟩ := hr.exists_eq 1 e₃
    obtain ⟨q, rfl, rfl⟩ := hr.exists_eq 1 e₄
    have hm : shapeMap.{u + 2} r ≫ shapeMap (f t) = shapeMap r' ≫ shapeMap (f t') := by
      rw [shapeMap_comp, hr.comp_eq, shapeMap_comp]
    have hv' (t) (r : J ⟶ I' t) := exists_map_eq_of_comp
      (W.between_comp_restrictFunctor (restrict_eq hX (f t)) (restrict_eq hY (f t)) rfl
        (restrict_eq (restrict_eq hX (f t)) r) (restrict_eq (restrict_eq hY (f t)) r)) rfl (hv t)
    have hA := planeOn_eq_of_comp (k := k) hr.comp_eq
    have hG := homOn_heq_of_comp hr.comp_eq G₀
    let u (t) (r : J ⟶ I' t) : homOn (homOn G₀ (f t)) r ≅ homOn (K t) r :=
      (PlaneHom.restrictFunctor (r 0).toOrderHom (r 1).toOrderHom).mapIso (v t)
    have key : u t r ≍ u t' r' :=
      W.heq_of_map_eq (restrictObj_eq_of_comp hm X) (restrictObj_eq_of_comp hm Y)
        (restrictFunctor_heq_of_comp hm X Y) (hA A) (hA B) _ _ _ _ hG (hK r r' hr.comp_eq) (hv' t r)
          (hv' t' r')
    exact PlaneHom.heq_boxIso_of_heq (hA A) (hA B) hG (hK r r' hr.comp_eq) key (hr.le_of_le 1 g)
      (hr.le_of_le 0 h)

end PlaneDiagrams

end PrTensor
