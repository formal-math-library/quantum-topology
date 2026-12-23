import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.ActionMap

/-!
# Squares of functors compatible with two-sided actions

A square between two functors compatible with actions along the same monoidal functors is an
isomorphism of the two composites that commutes with all comparisons. Deligne products of bimodule
functors are such squares, and squares follow every operation on compatible functors.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace Canon.ActionMap

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ v₁₀ v₁₁ v₁₂ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ u₁₁ u₁₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {X : Type u₃} [Category.{v₃} X] [MonoidalLeftAction C X] [MonoidalRightAction D X]
  {Y : Type u₃} [Category.{v₃} Y] [MonoidalLeftAction C Y] [MonoidalRightAction D Y]
  {P : Type u₄} [Category.{v₄} P] [MonoidalCategory P]
  {Q : Type u₅} [Category.{v₅} Q] [MonoidalCategory Q]
  {R : Type u₆} [Category.{v₆} R] [MonoidalLeftAction P R] [MonoidalRightAction Q R]
  {S : Type u₆} [Category.{v₆} S] [MonoidalLeftAction P S] [MonoidalRightAction Q S]
  {J : C ⥤ P} [J.Monoidal] {K : D ⥤ Q} [K.Monoidal]
  {β : ∀ (c : C) (x : X) (d : D), (c ⊙ₗ x) ⊙ᵣ d ≅ c ⊙ₗ (x ⊙ᵣ d)}
  {β' : ∀ (c : C) (y : Y) (d : D), (c ⊙ₗ y) ⊙ᵣ d ≅ c ⊙ₗ (y ⊙ᵣ d)}
  {γ : ∀ (p : P) (r : R) (q : Q), (p ⊙ₗ r) ⊙ᵣ q ≅ p ⊙ₗ (r ⊙ᵣ q)}
  {γ' : ∀ (p : P) (s : S) (q : Q), (p ⊙ₗ s) ⊙ᵣ q ≅ p ⊙ₗ (s ⊙ᵣ q)}
  {G : X ⥤ R} {G' : Y ⥤ S}

/-- An isomorphism of `G ⋙ V` with `U ⋙ G'` commuting with the comparisons of `G` and `G'` and
given ones of `U` and `V`. -/
structure Square (A : ActionMap J K β γ G) (A' : ActionMap J K β' γ' G') (U : X ⥤ Y)
    (uₗ : ∀ (c : C) (x : X), c ⊙ₗ U.obj x ⟶ U.obj (c ⊙ₗ x))
    (uᵣ : ∀ (x : X) (d : D), U.obj x ⊙ᵣ d ⟶ U.obj (x ⊙ᵣ d))
    (V : R ⥤ S) (vₗ : ∀ (p : P) (r : R), p ⊙ₗ V.obj r ⟶ V.obj (p ⊙ₗ r))
    (vᵣ : ∀ (r : R) (q : Q), V.obj r ⊙ᵣ q ⟶ V.obj (r ⊙ᵣ q)) where
  /-- The isomorphism. -/
  iso : G ⋙ V ≅ U ⋙ G'
  /-- It commutes with the comparisons of left actions. -/
  left (c : C) (x : X) : vₗ (J.obj c) (G.obj x) ≫ V.map (A.left c x).hom ≫ iso.hom.app (c ⊙ₗ x) =
    J.obj c ⊴ₗ iso.hom.app x ≫ (A'.left c (U.obj x)).hom ≫ G'.map (uₗ c x)
  /-- It commutes with the comparisons of right actions. -/
  right (x : X) (d : D) : vᵣ (G.obj x) (K.obj d) ≫ V.map (A.right x d).hom ≫
      iso.hom.app (x ⊙ᵣ d) =
    iso.hom.app x ⊵ᵣ K.obj d ≫ (A'.right (U.obj x) d).hom ≫ G'.map (uᵣ x d)

namespace Square

variable {A : ActionMap J K β γ G} {A' : ActionMap J K β' γ' G'} {U : X ⥤ Y}
  {uₗ : ∀ (c : C) (x : X), c ⊙ₗ U.obj x ⟶ U.obj (c ⊙ₗ x)}
  {uᵣ : ∀ (x : X) (d : D), U.obj x ⊙ᵣ d ⟶ U.obj (x ⊙ᵣ d)}
  {V : R ⥤ S} {vₗ : ∀ (p : P) (r : R), p ⊙ₗ V.obj r ⟶ V.obj (p ⊙ₗ r)}
  {vᵣ : ∀ (r : R) (q : Q), V.obj r ⊙ᵣ q ⟶ V.obj (r ⊙ᵣ q)} (S₁ : Square A A' U uₗ uᵣ V vₗ vᵣ)

/-- The inverse of a square commutes with the comparisons of left actions. -/
theorem left_inv (c : C) (x : X) :
    (A'.left c (U.obj x)).hom ≫ G'.map (uₗ c x) ≫ S₁.iso.inv.app (c ⊙ₗ x) =
      J.obj c ⊴ₗ S₁.iso.inv.app x ≫ vₗ (J.obj c) (G.obj x) ≫ V.map (A.left c x).hom := by
  have h := congrArg (J.obj c ⊴ₗ S₁.iso.inv.app x ≫ · ≫ S₁.iso.inv.app (c ⊙ₗ x)) (S₁.left c x)
  simp only [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc,
    Iso.inv_hom_id_app] at h
  simpa using h.symm

/-- The inverse of a square commutes with the comparisons of right actions. -/
theorem right_inv (x : X) (d : D) :
    (A'.right (U.obj x) d).hom ≫ G'.map (uᵣ x d) ≫ S₁.iso.inv.app (x ⊙ᵣ d) =
      S₁.iso.inv.app x ⊵ᵣ K.obj d ≫ vᵣ (G.obj x) (K.obj d) ≫ V.map (A.right x d).hom := by
  have h := congrArg (S₁.iso.inv.app x ⊵ᵣ K.obj d ≫ · ≫ S₁.iso.inv.app (x ⊙ᵣ d)) (S₁.right x d)
  simp only [Category.assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    Iso.inv_hom_id_app] at h
  simpa using h.symm

section Comp

variable {P' : Type u₇} [Category.{v₇} P'] [MonoidalCategory P']
  {Q' : Type u₈} [Category.{v₈} Q'] [MonoidalCategory Q']
  {R' : Type u₉} [Category.{v₉} R'] [MonoidalLeftAction P' R'] [MonoidalRightAction Q' R']
  {S' : Type u₉} [Category.{v₉} S'] [MonoidalLeftAction P' S'] [MonoidalRightAction Q' S']
  {J' : P ⥤ P'} [J'.Monoidal] {K' : Q ⥤ Q'} [K'.Monoidal]
  {δ : ∀ (p : P') (r : R') (q : Q'), (p ⊙ₗ r) ⊙ᵣ q ≅ p ⊙ₗ (r ⊙ᵣ q)}
  {δ' : ∀ (p : P') (s : S') (q : Q'), (p ⊙ₗ s) ⊙ᵣ q ≅ p ⊙ₗ (s ⊙ᵣ q)}
  {H : R ⥤ R'} {H' : S ⥤ S'} {B : ActionMap J' K' γ δ H} {B' : ActionMap J' K' γ' δ' H'}
  {W : R' ⥤ S'} {wₗ : ∀ (p : P') (r : R'), p ⊙ₗ W.obj r ⟶ W.obj (p ⊙ₗ r)}
  {wᵣ : ∀ (r : R') (q : Q'), W.obj r ⊙ᵣ q ⟶ W.obj (r ⊙ᵣ q)}

/-- Squares compose. -/
def comp (S₂ : Square B B' V vₗ vᵣ W wₗ wᵣ) :
    Square (A.comp B) (A'.comp B') U uₗ uᵣ W wₗ wᵣ where
  iso := Functor.associator G H W ≪≫ Functor.isoWhiskerLeft G S₂.iso ≪≫
    (Functor.associator G V H').symm ≪≫ Functor.isoWhiskerRight S₁.iso H' ≪≫
      Functor.associator U G' H'
  left c x := by
    have n := S₂.iso.hom.naturality (A.left c x).hom
    dsimp [ActionMap.comp] at n ⊢
    simp only [Functor.map_comp, Category.assoc, Category.id_comp, Category.comp_id,
      MonoidalLeftAction.actionHomRight_comp]
    rw [reassoc_of% n, reassoc_of% (S₂.left (J.obj c) (G.obj x)), ← H'.map_comp, ← H'.map_comp,
      ← H'.map_comp, S₁.left, H'.map_comp (J.obj c ⊴ₗ _),
      ← B'.left_naturality_right_assoc]
    rfl
  right x d := by
    have n := S₂.iso.hom.naturality (A.right x d).hom
    dsimp [ActionMap.comp] at n ⊢
    simp only [Functor.map_comp, Category.assoc, Category.id_comp, Category.comp_id,
      MonoidalRightAction.comp_actionHomLeft]
    rw [reassoc_of% n, reassoc_of% (S₂.right (G.obj x) (K.obj d)), ← H'.map_comp, ← H'.map_comp,
      ← H'.map_comp, S₁.right, H'.map_comp (_ ⊵ᵣ K.obj d),
      ← B'.right_naturality_left_assoc]
    rfl

end Comp

section Change

variable {J' : C ⥤ P} [J'.Monoidal] {K' : D ⥤ Q} [K'.Monoidal] (θ : J' ≅ J) (ψ : K' ≅ K)
  [NatTrans.IsMonoidal θ.hom] [NatTrans.IsMonoidal ψ.hom]
  (hγl : ∀ {p p' : P} (f : p ⟶ p') (r : R) (q : Q),
    (f ⊵ₗ r) ⊵ᵣ q ≫ (γ p' r q).hom = (γ p r q).hom ≫ f ⊵ₗ (r ⊙ᵣ q))
  (hγr : ∀ (p : P) (r : R) {q q' : Q} (g : q ⟶ q'),
    (p ⊙ₗ r) ⊴ᵣ g ≫ (γ p r q').hom = (γ p r q).hom ≫ p ⊴ₗ (r ⊴ᵣ g))
  (hγl' : ∀ {p p' : P} (f : p ⟶ p') (r : S) (q : Q),
    (f ⊵ₗ r) ⊵ᵣ q ≫ (γ' p' r q).hom = (γ' p r q).hom ≫ f ⊵ₗ (r ⊙ᵣ q))
  (hγr' : ∀ (p : P) (r : S) {q q' : Q} (g : q ⟶ q'),
    (p ⊙ₗ r) ⊴ᵣ g ≫ (γ' p r q').hom = (γ' p r q).hom ≫ p ⊴ₗ (r ⊴ᵣ g))
  (hvl : ∀ {p p' : P} (f : p ⟶ p') (r : R),
    f ⊵ₗ V.obj r ≫ vₗ p' r = vₗ p r ≫ V.map (f ⊵ₗ r))
  (hvr : ∀ (r : R) {q q' : Q} (g : q ⟶ q'),
    V.obj r ⊴ᵣ g ≫ vᵣ r q' = vᵣ r q ≫ V.map (r ⊴ᵣ g))

include hvl hvr in
/-- Squares follow changes along monoidal isomorphisms. -/
def change : Square (A.change θ ψ hγl hγr) (A'.change θ ψ hγl' hγr') U uₗ uᵣ V vₗ vᵣ where
  iso := S₁.iso
  left c x := by
    dsimp [ActionMap.change]
    simp only [Functor.map_comp, Category.assoc]
    rw [← reassoc_of% hvl, S₁.left, MonoidalLeftAction.action_exchange_assoc]
  right x d := by
    dsimp [ActionMap.change]
    simp only [Functor.map_comp, Category.assoc]
    rw [← reassoc_of% hvr, S₁.right, ← MonoidalRightAction.action_exchange_assoc]

end Change

section Postcomp

variable {R' : Type u₉} [Category.{v₉} R'] [MonoidalLeftAction P R'] [MonoidalRightAction Q R']
  {S' : Type u₉} [Category.{v₉} S'] [MonoidalLeftAction P S'] [MonoidalRightAction Q S']
  {δ : ∀ (p : P) (r : R') (q : Q), (p ⊙ₗ r) ⊙ᵣ q ≅ p ⊙ₗ (r ⊙ᵣ q)}
  {δ' : ∀ (p : P) (s : S') (q : Q), (p ⊙ₗ s) ⊙ᵣ q ≅ p ⊙ₗ (s ⊙ᵣ q)}
  {E : R ⥤ R'} [E.LeftLinear P] [E.RightLinear Q] {E' : S ⥤ S'} [E'.LeftLinear P]
  [E'.RightLinear Q]
  {hE : ∀ p r q, μₗ E p r ⊵ᵣ q ≫ μᵣ E (p ⊙ₗ r) q ≫ E.map (γ p r q).hom =
    (δ p (E.obj r) q).hom ≫ p ⊴ₗ μᵣ E r q ≫ μₗ E p (r ⊙ᵣ q)}
  {hE' : ∀ p r q, μₗ E' p r ⊵ᵣ q ≫ μᵣ E' (p ⊙ₗ r) q ≫ E'.map (γ' p r q).hom =
    (δ' p (E'.obj r) q).hom ≫ p ⊴ₗ μᵣ E' r q ≫ μₗ E' p (r ⊙ᵣ q)}
  {W : R' ⥤ S'} {wₗ : ∀ (p : P) (r : R'), p ⊙ₗ W.obj r ⟶ W.obj (p ⊙ₗ r)}
  {wᵣ : ∀ (r : R') (q : Q), W.obj r ⊙ᵣ q ⟶ W.obj (r ⊙ᵣ q)} (e : E ⋙ W ≅ V ⋙ E')
  (hel : ∀ p r, wₗ p (E.obj r) ≫ W.map (μₗ E p r) ≫ e.hom.app (p ⊙ₗ r) =
    p ⊴ₗ e.hom.app r ≫ μₗ E' p (V.obj r) ≫ E'.map (vₗ p r))
  (her : ∀ r q, wᵣ (E.obj r) q ≫ W.map (μᵣ E r q) ≫ e.hom.app (r ⊙ᵣ q) =
    e.hom.app r ⊵ᵣ q ≫ μᵣ E' (V.obj r) q ≫ E'.map (vᵣ r q))

include hel her in
/-- Squares follow composition with linear functors. -/
def postcomp : Square (A.postcomp E hE) (A'.postcomp E' hE') U uₗ uᵣ W wₗ wᵣ where
  iso := Functor.associator G E W ≪≫ Functor.isoWhiskerLeft G e ≪≫
    (Functor.associator G V E').symm ≪≫ Functor.isoWhiskerRight S₁.iso E' ≪≫
      Functor.associator U G' E'
  left c x := by
    have n := e.hom.naturality (A.left c x).hom
    dsimp [ActionMap.postcomp] at n ⊢
    simp only [Functor.map_comp, Category.assoc, Category.id_comp, Category.comp_id,
      MonoidalLeftAction.actionHomRight_comp]
    rw [reassoc_of% n, reassoc_of% (hel (J.obj c) (G.obj x)), ← E'.map_comp, ← E'.map_comp,
      ← E'.map_comp, S₁.left, E'.map_comp (J.obj c ⊴ₗ _),
      ← μₗ_naturality_right_assoc]
    rfl
  right x d := by
    have n := e.hom.naturality (A.right x d).hom
    dsimp [ActionMap.postcomp] at n ⊢
    simp only [Functor.map_comp, Category.assoc, Category.id_comp, Category.comp_id,
      MonoidalRightAction.comp_actionHomLeft]
    rw [reassoc_of% n, reassoc_of% (her (G.obj x) (K.obj d)), ← E'.map_comp, ← E'.map_comp,
      ← E'.map_comp, S₁.right, E'.map_comp (_ ⊵ᵣ K.obj d),
      ← μᵣ_naturality_left_assoc]
    rfl

end Postcomp

end Square

section Restrict

variable {P₀ : Type u₇} [Category.{v₇} P₀] [MonoidalCategory P₀]
  {Q₀ : Type u₈} [Category.{v₈} Q₀] [MonoidalCategory Q₀]
  {J₀ : C ⥤ P₀} [J₀.Monoidal] {K₀ : D ⥤ Q₀} [K₀.Monoidal]
  {L : P₀ ⥤ P} [L.Monoidal] {L' : Q₀ ⥤ Q} [L'.Monoidal]
  {A : ActionMap (J₀ ⋙ L) (K₀ ⋙ L') β γ G} {A' : ActionMap (J₀ ⋙ L) (K₀ ⋙ L') β' γ' G'}
  {U : X ⥤ Y} {uₗ : ∀ (c : C) (x : X), c ⊙ₗ U.obj x ⟶ U.obj (c ⊙ₗ x)}
  {uᵣ : ∀ (x : X) (d : D), U.obj x ⊙ᵣ d ⟶ U.obj (x ⊙ᵣ d)}
  {V : R ⥤ S} {vₗ : ∀ (p : P) (r : R), p ⊙ₗ V.obj r ⟶ V.obj (p ⊙ₗ r)}
  {vᵣ : ∀ (r : R) (q : Q), V.obj r ⊙ᵣ q ⟶ V.obj (r ⊙ᵣ q)}

/-- Squares follow restriction of the target. -/
def Square.restrictTarget (S₁ : Square A A' U uₗ uᵣ V vₗ vᵣ) :
    letI := restrictLeftAction L R
    letI := restrictRightAction L' R
    letI := restrictLeftAction L S
    letI := restrictRightAction L' S
    Square A.restrictTarget A'.restrictTarget U uₗ uᵣ V (fun p r ↦ vₗ (L.obj p) r)
      (fun r q ↦ vᵣ r (L'.obj q)) :=
  letI := restrictLeftAction L R
  letI := restrictRightAction L' R
  letI := restrictLeftAction L S
  letI := restrictRightAction L' S
  { iso := S₁.iso, left := S₁.left, right := S₁.right }

end Restrict

section Prod

variable {C₂ : Type u₇} [Category.{v₇} C₂] [MonoidalCategory C₂]
  {D₂ : Type u₈} [Category.{v₈} D₂] [MonoidalCategory D₂]
  {X₂ : Type u₃} [Category.{v₃} X₂] [MonoidalLeftAction C₂ X₂] [MonoidalRightAction D₂ X₂]
  {Y₂ : Type u₃} [Category.{v₃} Y₂] [MonoidalLeftAction C₂ Y₂] [MonoidalRightAction D₂ Y₂]
  {P₂ : Type u₉} [Category.{v₉} P₂] [MonoidalCategory P₂]
  {Q₂ : Type u₁₀} [Category.{v₁₀} Q₂] [MonoidalCategory Q₂]
  {R₂ : Type u₆} [Category.{v₆} R₂] [MonoidalLeftAction P₂ R₂] [MonoidalRightAction Q₂ R₂]
  {S₂ : Type u₆} [Category.{v₆} S₂] [MonoidalLeftAction P₂ S₂] [MonoidalRightAction Q₂ S₂]
  {J₂ : C₂ ⥤ P₂} [J₂.Monoidal] {K₂ : D₂ ⥤ Q₂} [K₂.Monoidal]
  {β₂ : ∀ (c : C₂) (x : X₂) (d : D₂), (c ⊙ₗ x) ⊙ᵣ d ≅ c ⊙ₗ (x ⊙ᵣ d)}
  {β₂' : ∀ (c : C₂) (y : Y₂) (d : D₂), (c ⊙ₗ y) ⊙ᵣ d ≅ c ⊙ₗ (y ⊙ᵣ d)}
  {γ₂ : ∀ (p : P₂) (r : R₂) (q : Q₂), (p ⊙ₗ r) ⊙ᵣ q ≅ p ⊙ₗ (r ⊙ᵣ q)}
  {γ₂' : ∀ (p : P₂) (s : S₂) (q : Q₂), (p ⊙ₗ s) ⊙ᵣ q ≅ p ⊙ₗ (s ⊙ᵣ q)}
  {G₂ : X₂ ⥤ R₂} {G₂' : Y₂ ⥤ S₂}
  {A : ActionMap J K β γ G} {A' : ActionMap J K β' γ' G'} {U : X ⥤ Y}
  {uₗ : ∀ (c : C) (x : X), c ⊙ₗ U.obj x ⟶ U.obj (c ⊙ₗ x)}
  {uᵣ : ∀ (x : X) (d : D), U.obj x ⊙ᵣ d ⟶ U.obj (x ⊙ᵣ d)}
  {V : R ⥤ S} {vₗ : ∀ (p : P) (r : R), p ⊙ₗ V.obj r ⟶ V.obj (p ⊙ₗ r)}
  {vᵣ : ∀ (r : R) (q : Q), V.obj r ⊙ᵣ q ⟶ V.obj (r ⊙ᵣ q)}
  {A₂ : ActionMap J₂ K₂ β₂ γ₂ G₂} {A₂' : ActionMap J₂ K₂ β₂' γ₂' G₂'} {U₂ : X₂ ⥤ Y₂}
  {uₗ₂ : ∀ (c : C₂) (x : X₂), c ⊙ₗ U₂.obj x ⟶ U₂.obj (c ⊙ₗ x)}
  {uᵣ₂ : ∀ (x : X₂) (d : D₂), U₂.obj x ⊙ᵣ d ⟶ U₂.obj (x ⊙ᵣ d)}
  {V₂ : R₂ ⥤ S₂} {vₗ₂ : ∀ (p : P₂) (r : R₂), p ⊙ₗ V₂.obj r ⟶ V₂.obj (p ⊙ₗ r)}
  {vᵣ₂ : ∀ (r : R₂) (q : Q₂), V₂.obj r ⊙ᵣ q ⟶ V₂.obj (r ⊙ᵣ q)}

attribute [local instance] prodLeftAction prodRightAction

/-- The product of two squares. -/
def Square.prod (T : Square A A' U uₗ uᵣ V vₗ vᵣ) (T₂ : Square A₂ A₂' U₂ uₗ₂ uᵣ₂ V₂ vₗ₂ vᵣ₂) :
    Square (A.prod A₂) (A'.prod A₂') (U.prod U₂)
      (fun c x ↦ (uₗ c.1 x.1, uₗ₂ c.2 x.2)) (fun x d ↦ (uᵣ x.1 d.1, uᵣ₂ x.2 d.2))
      (V.prod V₂) (fun p r ↦ (vₗ p.1 r.1, vₗ₂ p.2 r.2)) (fun r q ↦ (vᵣ r.1 q.1, vᵣ₂ r.2 q.2)) where
  iso := NatIso.ofComponents (fun x ↦ Iso.prod (T.iso.app x.1) (T₂.iso.app x.2)) fun f ↦
    Prod.ext (T.iso.hom.naturality f.1) (T₂.iso.hom.naturality f.2)
  left c x := Prod.ext (T.left c.1 x.1) (T₂.left c.2 x.2)
  right x d := Prod.ext (T.right x.1 d.1) (T₂.right x.2 d.2)

end Prod

end Canon.ActionMap
