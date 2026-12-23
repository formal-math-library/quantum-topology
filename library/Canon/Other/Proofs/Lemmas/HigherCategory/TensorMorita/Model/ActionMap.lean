import Canon.Other.Proofs.Category.RestrictedAction
import Canon.Other.Proofs.Lemmas.Category.Action.Prod
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Functors compatible with two-sided actions along monoidal functors

Deligne products of tensor and bimodule categories are functors from pairs that carry componentwise
actions to actions through monoidal functors of pairs. Such functors compose, change along
monoidal isomorphisms and restrict, and so do the squares between two of them.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace Canon

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ v₁₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {X : Type u₃} [Category.{v₃} X] [MonoidalLeftAction C X] [MonoidalRightAction D X]
  {P : Type u₄} [Category.{v₄} P] [MonoidalCategory P]
  {Q : Type u₅} [Category.{v₅} Q] [MonoidalCategory Q]
  {R : Type u₆} [Category.{v₆} R] [MonoidalLeftAction P R] [MonoidalRightAction Q R]

/-- A functor with invertible coherent comparisons between two-sided actions on its source and
target along monoidal functors, commuting past given exchanges of the two sides. -/
structure ActionMap (J : C ⥤ P) [J.Monoidal] (K : D ⥤ Q) [K.Monoidal]
    (β : ∀ (c : C) (x : X) (d : D), (c ⊙ₗ x) ⊙ᵣ d ≅ c ⊙ₗ (x ⊙ᵣ d))
    (γ : ∀ (p : P) (r : R) (q : Q), (p ⊙ₗ r) ⊙ᵣ q ≅ p ⊙ₗ (r ⊙ᵣ q)) (G : X ⥤ R) where
  /-- The comparison of the left actions. -/
  left (c : C) (x : X) : J.obj c ⊙ₗ G.obj x ≅ G.obj (c ⊙ₗ x)
  /-- It is natural. -/
  left_naturality {c c' : C} (f : c ⟶ c') {x x' : X} (g : x ⟶ x') :
    (J.map f ⊙ₗₘ G.map g) ≫ (left c' x').hom = (left c x).hom ≫ G.map (f ⊙ₗₘ g)
  /-- It is associative. -/
  left_assoc (c c' : C) (x : X) :
    μ J c c' ⊵ₗ G.obj x ≫ (left (c ⊗ c') x).hom ≫ G.map (αₗ c c' x).hom =
      (αₗ (J.obj c) (J.obj c') (G.obj x)).hom ≫
        J.obj c ⊴ₗ (left c' x).hom ≫ (left c (c' ⊙ₗ x)).hom
  /-- It is unital. -/
  left_unit (x : X) :
    ε J ⊵ₗ G.obj x ≫ (left (𝟙_ C) x).hom ≫ G.map (λₗ x).hom = (λₗ (G.obj x)).hom
  /-- The comparison of the right actions. -/
  right (x : X) (d : D) : G.obj x ⊙ᵣ K.obj d ≅ G.obj (x ⊙ᵣ d)
  /-- It is natural. -/
  right_naturality {x x' : X} (g : x ⟶ x') {d d' : D} (f : d ⟶ d') :
    (G.map g ⊙ᵣₘ K.map f) ≫ (right x' d').hom = (right x d).hom ≫ G.map (g ⊙ᵣₘ f)
  /-- It is associative. -/
  right_assoc (x : X) (d d' : D) :
    G.obj x ⊴ᵣ μ K d d' ≫ (right x (d ⊗ d')).hom ≫ G.map (αᵣ x d d').hom =
      (αᵣ (G.obj x) (K.obj d) (K.obj d')).hom ≫
        (right x d).hom ⊵ᵣ K.obj d' ≫ (right (x ⊙ᵣ d) d').hom
  /-- It is unital. -/
  right_unit (x : X) :
    G.obj x ⊴ᵣ ε K ≫ (right x (𝟙_ D)).hom ≫ G.map (ρᵣ x).hom = (ρᵣ (G.obj x)).hom
  /-- The two comparisons commute past the exchanges. -/
  middle (c : C) (x : X) (d : D) :
    (left c x).hom ⊵ᵣ K.obj d ≫ (right (c ⊙ₗ x) d).hom ≫ G.map (β c x d).hom =
      (γ (J.obj c) (G.obj x) (K.obj d)).hom ≫
        J.obj c ⊴ₗ (right x d).hom ≫ (left c (x ⊙ᵣ d)).hom

variable {J : C ⥤ P} [J.Monoidal] {K : D ⥤ Q} [K.Monoidal]
  {β : ∀ (c : C) (x : X) (d : D), (c ⊙ₗ x) ⊙ᵣ d ≅ c ⊙ₗ (x ⊙ᵣ d)}
  {γ : ∀ (p : P) (r : R) (q : Q), (p ⊙ₗ r) ⊙ᵣ q ≅ p ⊙ₗ (r ⊙ᵣ q)} {G : X ⥤ R}

namespace ActionMap

variable (A : ActionMap J K β γ G)

@[reassoc]
theorem left_naturality_left {c c' : C} (f : c ⟶ c') (x : X) :
    J.map f ⊵ₗ G.obj x ≫ (A.left c' x).hom = (A.left c x).hom ≫ G.map (f ⊵ₗ x) := by
  simpa using A.left_naturality f (𝟙 x)

@[reassoc]
theorem left_naturality_right (c : C) {x x' : X} (g : x ⟶ x') :
    J.obj c ⊴ₗ G.map g ≫ (A.left c x').hom = (A.left c x).hom ≫ G.map (c ⊴ₗ g) := by
  simpa using A.left_naturality (𝟙 c) g

@[reassoc]
theorem right_naturality_left {x x' : X} (g : x ⟶ x') (d : D) :
    G.map g ⊵ᵣ K.obj d ≫ (A.right x' d).hom = (A.right x d).hom ≫ G.map (g ⊵ᵣ d) := by
  simpa using A.right_naturality g (𝟙 d)

@[reassoc]
theorem right_naturality_right (x : X) {d d' : D} (f : d ⟶ d') :
    G.obj x ⊴ᵣ K.map f ≫ (A.right x d').hom = (A.right x d).hom ≫ G.map (x ⊴ᵣ f) := by
  simpa using A.right_naturality (𝟙 x) f

section Comp

variable {P' : Type u₇} [Category.{v₇} P'] [MonoidalCategory P']
  {Q' : Type u₈} [Category.{v₈} Q'] [MonoidalCategory Q']
  {R' : Type u₉} [Category.{v₉} R'] [MonoidalLeftAction P' R'] [MonoidalRightAction Q' R']
  {J' : P ⥤ P'} [J'.Monoidal] {K' : Q ⥤ Q'} [K'.Monoidal]
  {γ' : ∀ (p : P') (r : R') (q : Q'), (p ⊙ₗ r) ⊙ᵣ q ≅ p ⊙ₗ (r ⊙ᵣ q)} {G' : R ⥤ R'}

/-- Compatible functors compose. -/
def comp (A' : ActionMap J' K' γ γ' G') : ActionMap (J ⋙ J') (K ⋙ K') β γ' (G ⋙ G') where
  left c x := A'.left (J.obj c) (G.obj x) ≪≫ G'.mapIso (A.left c x)
  left_naturality {c c'} f {x x'} g := by
    dsimp
    rw [reassoc_of% (A'.left_naturality (J.map f) (G.map g)), ← G'.map_comp, A.left_naturality,
      Category.assoc, G'.map_comp]
  left_assoc c c' x := by
    dsimp
    simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
      MonoidalLeftAction.actionHomRight_comp]
    rw [A'.left_naturality_left_assoc, A'.left_naturality_right_assoc, ← reassoc_of% A'.left_assoc]
    simp only [← G'.map_comp]
    rw [← A.left_assoc]
  left_unit x := by
    dsimp
    simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
    rw [A'.left_naturality_left_assoc, ← A'.left_unit]
    simp only [← G'.map_comp, A.left_unit]
  right x d := A'.right (G.obj x) (K.obj d) ≪≫ G'.mapIso (A.right x d)
  right_naturality {x x'} g {d d'} f := by
    dsimp
    rw [reassoc_of% (A'.right_naturality (G.map g) (K.map f)), ← G'.map_comp, A.right_naturality,
      Category.assoc, G'.map_comp]
  right_assoc x d d' := by
    dsimp
    simp only [MonoidalRightAction.actionHomRight_comp, Category.assoc,
      MonoidalRightAction.comp_actionHomLeft]
    rw [A'.right_naturality_right_assoc, A'.right_naturality_left_assoc,
      ← reassoc_of% A'.right_assoc]
    simp only [← G'.map_comp]
    rw [← A.right_assoc]
  right_unit x := by
    dsimp
    simp only [MonoidalRightAction.actionHomRight_comp, Category.assoc]
    rw [A'.right_naturality_right_assoc, ← A'.right_unit]
    simp only [← G'.map_comp, A.right_unit]
  middle c x d := by
    dsimp
    simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
    rw [A'.right_naturality_left_assoc, A'.left_naturality_right_assoc,
      ← reassoc_of% A'.middle]
    simp only [← G'.map_comp]
    rw [← A.middle]

end Comp

section Change

variable {J' : C ⥤ P} [J'.Monoidal] {K' : D ⥤ Q} [K'.Monoidal] (θ : J' ≅ J) (ψ : K' ≅ K)
  [NatTrans.IsMonoidal θ.hom] [NatTrans.IsMonoidal ψ.hom]
  (hγl : ∀ {p p' : P} (f : p ⟶ p') (r : R) (q : Q),
    (f ⊵ₗ r) ⊵ᵣ q ≫ (γ p' r q).hom = (γ p r q).hom ≫ f ⊵ₗ (r ⊙ᵣ q))
  (hγr : ∀ (p : P) (r : R) {q q' : Q} (g : q ⟶ q'),
    (p ⊙ₗ r) ⊴ᵣ g ≫ (γ p r q').hom = (γ p r q).hom ≫ p ⊴ₗ (r ⊴ᵣ g))

/-- Change along monoidal isomorphisms of the functors of acting categories. -/
def change : ActionMap J' K' β γ G where
  left c x :=
    { hom := θ.hom.app c ⊵ₗ G.obj x ≫ (A.left c x).hom
      inv := (A.left c x).inv ≫ θ.inv.app c ⊵ₗ G.obj x
      hom_inv_id := by simp [← MonoidalLeftAction.comp_actionHomLeft]
      inv_hom_id := by simp [← MonoidalLeftAction.comp_actionHomLeft_assoc] }
  left_naturality {c c'} f {x x'} g := by
    dsimp
    rw [MonoidalLeftAction.actionHom_def, Category.assoc, Category.assoc, ← A.left_naturality,
      MonoidalLeftAction.actionHom_def, Category.assoc,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc, ← θ.hom.naturality,
      MonoidalLeftAction.comp_actionHomLeft_assoc, MonoidalLeftAction.action_exchange_assoc]
  left_assoc c c' x := by
    dsimp
    rw [Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      NatTrans.IsMonoidal.tensor, MonoidalLeftAction.comp_actionHomLeft_assoc, A.left_assoc,
      ← MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionAssocIso_hom_naturality_assoc]
    simp [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.action_exchange_assoc]
    rw [MonoidalLeftAction.whiskerRight_actionHomLeft,
      MonoidalLeftAction.whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [MonoidalLeftAction.action_exchange_assoc]
  left_unit x := by
    dsimp
    rw [Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc, NatTrans.IsMonoidal.unit,
      A.left_unit]
  right x d :=
    { hom := G.obj x ⊴ᵣ ψ.hom.app d ≫ (A.right x d).hom
      inv := (A.right x d).inv ≫ G.obj x ⊴ᵣ ψ.inv.app d
      hom_inv_id := by simp [← MonoidalRightAction.actionHomRight_comp]
      inv_hom_id := by simp [← MonoidalRightAction.actionHomRight_comp_assoc] }
  right_naturality {x x'} g {d d'} f := by
    dsimp
    rw [MonoidalRightAction.actionHom_def, Category.assoc, Category.assoc, ← A.right_naturality,
      MonoidalRightAction.actionHom_def, Category.assoc,
      ← MonoidalRightAction.actionHomRight_comp_assoc, ψ.hom.naturality,
      MonoidalRightAction.actionHomRight_comp_assoc, MonoidalRightAction.action_exchange_assoc]
  right_assoc x d d' := by
    dsimp
    rw [Category.assoc, ← MonoidalRightAction.actionHomRight_comp_assoc,
      NatTrans.IsMonoidal.tensor, MonoidalRightAction.actionHomRight_comp_assoc, A.right_assoc,
      ← MonoidalRightAction.id_actionHom, MonoidalRightAction.actionAssocIso_hom_naturality_assoc]
    simp [MonoidalRightAction.actionHom_def]
    rw [MonoidalRightAction.whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [MonoidalRightAction.action_exchange_assoc]
  right_unit x := by
    dsimp
    rw [Category.assoc, ← MonoidalRightAction.actionHomRight_comp_assoc,
      NatTrans.IsMonoidal.unit, A.right_unit]
  middle c x d := by
    dsimp
    simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
    rw [← MonoidalRightAction.action_exchange_assoc (A.left c x).hom, A.middle,
      reassoc_of% hγr, reassoc_of% hγl, MonoidalLeftAction.action_exchange_assoc,
      MonoidalLeftAction.action_exchange_assoc]

end Change

section Restrict

variable {P₀ : Type u₇} [Category.{v₇} P₀] [MonoidalCategory P₀]
  {Q₀ : Type u₈} [Category.{v₈} Q₀] [MonoidalCategory Q₀]
  {J₀ : C ⥤ P₀} [J₀.Monoidal] {K₀ : D ⥤ Q₀} [K₀.Monoidal]
  {L : P₀ ⥤ P} [L.Monoidal] {L' : Q₀ ⥤ Q} [L'.Monoidal]

/-- A functor compatible along a composite is compatible along the first functor with the actions
restricted along the second. -/
def restrictTarget (A : ActionMap (J₀ ⋙ L) (K₀ ⋙ L') β γ G) :
    letI := restrictLeftAction L R
    letI := restrictRightAction L' R
    ActionMap J₀ K₀ β (fun p r q ↦ γ (L.obj p) r (L'.obj q)) G :=
  letI := restrictLeftAction L R
  letI := restrictRightAction L' R
  { left := A.left
    left_naturality := A.left_naturality
    left_assoc := fun c c' x ↦ by
      change L.map (μ J₀ c c') ⊵ₗ G.obj x ≫ (A.left (c ⊗ c') x).hom ≫ G.map (αₗ c c' x).hom =
        (δ L (J₀.obj c) (J₀.obj c') ⊵ₗ G.obj x ≫
            (αₗ (L.obj (J₀.obj c)) (L.obj (J₀.obj c')) (G.obj x)).hom) ≫
          L.obj (J₀.obj c) ⊴ₗ (A.left c' x).hom ≫ (A.left c (c' ⊙ₗ x)).hom
      have h := A.left_assoc c c' x
      rw [Functor.LaxMonoidal.comp_μ, MonoidalLeftAction.comp_actionHomLeft,
        Category.assoc] at h
      erw [Category.assoc, ← h]
      erw [← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.δ_μ]
      simp
    left_unit := fun x ↦ by
      change L.map (ε J₀) ⊵ₗ G.obj x ≫ (A.left (𝟙_ C) x).hom ≫ G.map (λₗ x).hom =
        η L ⊵ₗ G.obj x ≫ (λₗ (G.obj x)).hom
      have h := A.left_unit x
      rw [Functor.LaxMonoidal.comp_ε, MonoidalLeftAction.comp_actionHomLeft,
        Category.assoc] at h
      erw [← h]
      erw [← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.η_ε]
      simp
    right := A.right
    right_naturality := A.right_naturality
    right_assoc := fun x d d' ↦ by
      change G.obj x ⊴ᵣ L'.map (μ K₀ d d') ≫ (A.right x (d ⊗ d')).hom ≫
          G.map (αᵣ x d d').hom =
        (G.obj x ⊴ᵣ δ L' (K₀.obj d) (K₀.obj d') ≫
            (αᵣ (G.obj x) (L'.obj (K₀.obj d)) (L'.obj (K₀.obj d'))).hom) ≫
          (A.right x d).hom ⊵ᵣ L'.obj (K₀.obj d') ≫ (A.right (x ⊙ᵣ d) d').hom
      have h := A.right_assoc x d d'
      rw [Functor.LaxMonoidal.comp_μ, MonoidalRightAction.actionHomRight_comp,
        Category.assoc] at h
      erw [Category.assoc, ← h]
      erw [← MonoidalRightAction.actionHomRight_comp_assoc, Functor.Monoidal.δ_μ]
      simp
    right_unit := fun x ↦ by
      change G.obj x ⊴ᵣ L'.map (ε K₀) ≫ (A.right x (𝟙_ D)).hom ≫ G.map (ρᵣ x).hom =
        G.obj x ⊴ᵣ η L' ≫ (ρᵣ (G.obj x)).hom
      have h := A.right_unit x
      rw [Functor.LaxMonoidal.comp_ε, MonoidalRightAction.actionHomRight_comp,
        Category.assoc] at h
      erw [← h]
      erw [← MonoidalRightAction.actionHomRight_comp_assoc, Functor.Monoidal.η_ε]
      simp
    middle := A.middle }

end Restrict

section Postcomp

variable {R' : Type u₉} [Category.{v₉} R'] [MonoidalLeftAction P R'] [MonoidalRightAction Q R']
  {γ' : ∀ (p : P) (r : R') (q : Q), (p ⊙ₗ r) ⊙ᵣ q ≅ p ⊙ₗ (r ⊙ᵣ q)}
  (E : R ⥤ R') [E.LeftLinear P] [E.RightLinear Q]
  (hE : ∀ p r q, μₗ E p r ⊵ᵣ q ≫ μᵣ E (p ⊙ₗ r) q ≫ E.map (γ p r q).hom =
    (γ' p (E.obj r) q).hom ≫ p ⊴ₗ μᵣ E r q ≫ μₗ E p (r ⊙ᵣ q))

/-- A functor linear over the acting categories of the target may follow a compatible one. -/
def postcomp : ActionMap J K β γ' (G ⋙ E) where
  left c x := Functor.LeftLinear.μₗIso E (J.obj c) (G.obj x) ≪≫ E.mapIso (A.left c x)
  left_naturality {c c'} f {x x'} g := by
    dsimp
    rw [MonoidalLeftAction.actionHom_def, Category.assoc, Category.assoc,
      μₗ_naturality_right_assoc, μₗ_naturality_left_assoc, ← E.map_comp, ← E.map_comp,
      ← E.map_comp, ← Category.assoc (J.map f ⊵ₗ _), ← MonoidalLeftAction.actionHom_def,
      A.left_naturality]
  left_assoc c c' x := by
    dsimp
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
    rw [μₗ_naturality_left_assoc, μₗ_naturality_right_assoc]
    simp only [← E.map_comp]
    rw [A.left_assoc]
    simp
  left_unit x := by
    dsimp
    simp only [Category.assoc]
    rw [μₗ_naturality_left_assoc]
    simp only [← E.map_comp]
    rw [A.left_unit, ← μₗ_unitality]
  right x d := Functor.RightLinear.μᵣIso E (G.obj x) (K.obj d) ≪≫ E.mapIso (A.right x d)
  right_naturality {x x'} g {d d'} f := by
    dsimp
    rw [MonoidalRightAction.actionHom_def, Category.assoc, Category.assoc,
      μᵣ_naturality_right_assoc, μᵣ_naturality_left_assoc, ← E.map_comp, ← E.map_comp,
      ← E.map_comp, ← Category.assoc (G.map g ⊵ᵣ _), ← MonoidalRightAction.actionHom_def,
      A.right_naturality]
  right_assoc x d d' := by
    dsimp
    simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
    rw [μᵣ_naturality_right_assoc, μᵣ_naturality_left_assoc]
    simp only [← E.map_comp]
    rw [A.right_assoc]
    simp
  right_unit x := by
    dsimp
    simp only [Category.assoc]
    rw [μᵣ_naturality_right_assoc]
    simp only [← E.map_comp]
    rw [A.right_unit, ← μᵣ_unitality]
  middle c x d := by
    dsimp
    simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft,
      MonoidalLeftAction.actionHomRight_comp]
    rw [μᵣ_naturality_left_assoc, μₗ_naturality_right_assoc, ← reassoc_of% hE]
    simp only [← E.map_comp]
    rw [A.middle]

end Postcomp

section Prod

variable {C₂ : Type u₇} [Category.{v₇} C₂] [MonoidalCategory C₂]
  {D₂ : Type u₈} [Category.{v₈} D₂] [MonoidalCategory D₂]
  {X₂ : Type u₃} [Category.{v₃} X₂] [MonoidalLeftAction C₂ X₂] [MonoidalRightAction D₂ X₂]
  {P₂ : Type u₉} [Category.{v₉} P₂] [MonoidalCategory P₂]
  {Q₂ : Type u₁₀} [Category.{v₁₀} Q₂] [MonoidalCategory Q₂]
  {R₂ : Type u₆} [Category.{v₆} R₂] [MonoidalLeftAction P₂ R₂] [MonoidalRightAction Q₂ R₂]
  {J₂ : C₂ ⥤ P₂} [J₂.Monoidal] {K₂ : D₂ ⥤ Q₂} [K₂.Monoidal]
  {β₂ : ∀ (c : C₂) (x : X₂) (d : D₂), (c ⊙ₗ x) ⊙ᵣ d ≅ c ⊙ₗ (x ⊙ᵣ d)}
  {γ₂ : ∀ (p : P₂) (r : R₂) (q : Q₂), (p ⊙ₗ r) ⊙ᵣ q ≅ p ⊙ₗ (r ⊙ᵣ q)} {G₂ : X₂ ⥤ R₂}

attribute [local instance] prodLeftAction prodRightAction

/-- The product of two compatible functors. -/
def prod (A₂ : ActionMap J₂ K₂ β₂ γ₂ G₂) :
    ActionMap (J.prod J₂) (K.prod K₂) (fun c x d ↦ Iso.prod (β c.1 x.1 d.1) (β₂ c.2 x.2 d.2))
      (fun p r q ↦ Iso.prod (γ p.1 r.1 q.1) (γ₂ p.2 r.2 q.2)) (G.prod G₂) where
  left c x := Iso.prod (A.left c.1 x.1) (A₂.left c.2 x.2)
  left_naturality f _ _ g := Prod.ext (A.left_naturality f.1 g.1) (A₂.left_naturality f.2 g.2)
  left_assoc c c' x := Prod.ext (A.left_assoc c.1 c'.1 x.1) (A₂.left_assoc c.2 c'.2 x.2)
  left_unit x := Prod.ext (A.left_unit x.1) (A₂.left_unit x.2)
  right x d := Iso.prod (A.right x.1 d.1) (A₂.right x.2 d.2)
  right_naturality g _ _ f := Prod.ext (A.right_naturality g.1 f.1) (A₂.right_naturality g.2 f.2)
  right_assoc x d d' := Prod.ext (A.right_assoc x.1 d.1 d'.1) (A₂.right_assoc x.2 d.2 d'.2)
  right_unit x := Prod.ext (A.right_unit x.1) (A₂.right_unit x.2)
  middle c x d := Prod.ext (A.middle c.1 x.1 d.1) (A₂.middle c.2 x.2 d.2)

end Prod

end ActionMap

end Canon
