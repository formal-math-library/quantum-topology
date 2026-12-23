import Canon.Other.Proofs.HigherCategory.TensorMorita.RelativeTensor
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Extension
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear

/-!
# Balanced functors and bases

A balancing of a bifunctor on categories acted on by `E` needs no linear structure. A balanced
functor over `Q` restricts to one along functors that carry actions of `E` to actions of `Q`.
Along extension bases this loses nothing: a balancing of a bifunctor whose slices extend comes
from a balanced functor, and transformations of bifunctors are balanced as soon as they are so on
the bases.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Definition 2.2.16.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

section Defs

variable (E : Type u₁) [Category.{v₁} E] [MonoidalCategory E]
  {U : Type u₂} [Category.{v₂} U] [MonoidalRightAction E U]
  {V : Type u₃} [Category.{v₃} V] [MonoidalLeftAction E V] {L : Type u} [Category.{v} L]

/-- A coherent balancing over `E` of a bifunctor, without linearity. -/
structure Balancing (F : U ⥤ V ⥤ L) where
  /-- The balancing. -/
  balance (x : U) (c : E) (y : V) : (F.obj (x ⊙ᵣ c)).obj y ≅ (F.obj x).obj (c ⊙ₗ y)
  naturality_left {x x' : U} (f : x ⟶ x') (c : E) (y : V) :
    (F.map (f ⊵ᵣ c)).app y ≫ (balance x' c y).hom = (balance x c y).hom ≫ (F.map f).app (c ⊙ₗ y)
  naturality_middle (x : U) {c c' : E} (g : c ⟶ c') (y : V) :
    (F.map (x ⊴ᵣ g)).app y ≫ (balance x c' y).hom = (balance x c y).hom ≫ (F.obj x).map (g ⊵ₗ y)
  naturality_right (x : U) (c : E) {y y' : V} (h : y ⟶ y') :
    (F.obj (x ⊙ᵣ c)).map h ≫ (balance x c y').hom = (balance x c y).hom ≫ (F.obj x).map (c ⊴ₗ h)
  pentagon (x : U) (c c' : E) (y : V) :
    (balance x (c ⊗ c') y).hom ≫ (F.obj x).map (αₗ c c' y).hom =
      (F.map (αᵣ x c c').hom).app y ≫ (balance (x ⊙ᵣ c) c' y).hom ≫ (balance x c (c' ⊙ₗ y)).hom
  triangle (x : U) (y : V) :
    (balance x (𝟙_ E) y).hom ≫ (F.obj x).map (λₗ y).hom = (F.map (ρᵣ x).hom).app y

variable {E}

/-- A family between two bifunctors commutes with balancings of them. -/
def Balancing.Commutes {F F' : U ⥤ V ⥤ L} (β : Balancing E F) (β' : Balancing E F')
    (φ : ∀ x y, (F.obj x).obj y ⟶ (F'.obj x).obj y) : Prop :=
  ∀ x c y, (β.balance x c y).hom ≫ φ x (c ⊙ₗ y) = φ (x ⊙ᵣ c) y ≫ (β'.balance x c y).hom

end Defs

variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {Q : Type u} [Category.{v} Q] [MonoidalCategory Q]
  {U : Type u₂} [Category.{v₂} U] [MonoidalRightAction E U]
  {V : Type u₃} [Category.{v₃} V] [MonoidalLeftAction E V]
  {X : Type u} [Category.{v} X] [MonoidalRightAction Q X]
  {Y : Type u} [Category.{v} Y] [MonoidalLeftAction Q Y]
  {L : Type u} [Category.{v} L]

/-- Comparisons saying that functors carry actions of `E` to actions of `Q`. -/
structure BaseActions (b : E ⥤ Q) [b.Monoidal] (p : U ⥤ X) (p' : V ⥤ Y) where
  /-- The comparison on the right. -/
  right (x : U) (c : E) : p.obj x ⊙ᵣ b.obj c ≅ p.obj (x ⊙ᵣ c)
  /-- The comparison on the left. -/
  left (c : E) (y : V) : b.obj c ⊙ₗ p'.obj y ≅ p'.obj (c ⊙ₗ y)
  right_naturality {x x' : U} (f : x ⟶ x') {c c' : E} (g : c ⟶ c') :
    (p.map f ⊙ᵣₘ b.map g) ≫ (right x' c').hom = (right x c).hom ≫ p.map (f ⊙ᵣₘ g)
  right_assoc (x : U) (c c' : E) :
    p.obj x ⊴ᵣ Functor.LaxMonoidal.μ b c c' ≫ (right x (c ⊗ c')).hom ≫ p.map (αᵣ x c c').hom =
      (αᵣ (p.obj x) (b.obj c) (b.obj c')).hom ≫ (right x c).hom ⊵ᵣ b.obj c' ≫
        (right (x ⊙ᵣ c) c').hom
  right_unit (x : U) :
    p.obj x ⊴ᵣ Functor.LaxMonoidal.ε b ≫ (right x (𝟙_ E)).hom ≫ p.map (ρᵣ x).hom =
      (ρᵣ (p.obj x)).hom
  left_naturality {c c' : E} (g : c ⟶ c') {y y' : V} (h : y ⟶ y') :
    (b.map g ⊙ₗₘ p'.map h) ≫ (left c' y').hom = (left c y).hom ≫ p'.map (g ⊙ₗₘ h)
  left_assoc (c c' : E) (y : V) :
    Functor.LaxMonoidal.μ b c c' ⊵ₗ p'.obj y ≫ (left (c ⊗ c') y).hom ≫ p'.map (αₗ c c' y).hom =
      (αₗ (b.obj c) (b.obj c') (p'.obj y)).hom ≫ b.obj c ⊴ₗ (left c' y).hom ≫
        (left c (c' ⊙ₗ y)).hom
  left_unit (y : V) :
    Functor.LaxMonoidal.ε b ⊵ₗ p'.obj y ≫ (left (𝟙_ E) y).hom ≫ p'.map (λₗ y).hom =
      (λₗ (p'.obj y)).hom

/-- Composition on the two sides of a bifunctor. -/
abbrev restrictBoth (G : X ⥤ Y ⥤ L) (p : U ⥤ X) (p' : V ⥤ Y) : U ⥤ V ⥤ L :=
  p ⋙ G ⋙ (Functor.whiskeringLeft V Y L).obj p'

namespace BaseActions

variable {b : E ⥤ Q} [b.Monoidal] {p : U ⥤ X} {p' : V ⥤ Y} (a : BaseActions b p p')
include a

theorem right_left {x x' : U} (f : x ⟶ x') (c : E) :
    p.map f ⊵ᵣ b.obj c ≫ (a.right x' c).hom = (a.right x c).hom ≫ p.map (f ⊵ᵣ c) := by
  simpa [MonoidalRightAction.actionHom_def] using a.right_naturality f (𝟙 c)

theorem right_right (x : U) {c c' : E} (g : c ⟶ c') :
    p.obj x ⊴ᵣ b.map g ≫ (a.right x c').hom = (a.right x c).hom ≫ p.map (x ⊴ᵣ g) := by
  simpa [MonoidalRightAction.actionHom_def] using a.right_naturality (𝟙 x) g

theorem left_left {c c' : E} (g : c ⟶ c') (y : V) :
    b.map g ⊵ₗ p'.obj y ≫ (a.left c' y).hom = (a.left c y).hom ≫ p'.map (g ⊵ₗ y) := by
  simpa [MonoidalLeftAction.actionHom_def] using a.left_naturality g (𝟙 y)

theorem left_right (c : E) {y y' : V} (h : y ⟶ y') :
    b.obj c ⊴ₗ p'.map h ≫ (a.left c y').hom = (a.left c y).hom ≫ p'.map (c ⊴ₗ h) := by
  simpa [MonoidalLeftAction.actionHom_def] using a.left_naturality (𝟙 c) h

variable {k : Type w} [Field k] [Abelian Q] [Linear k Q] [Abelian X] [Linear k X]
  [Abelian Y] [Linear k Y] [Abelian L] [Linear k L]

omit [Abelian Q] [Linear k Q] in
/-- A balanced functor restricts to a balancing. -/
def balancing (G : BalancedFunctor k Q X Y L) :
    Balancing E (restrictBoth G.toFunctor p p') where
  balance x c y := ((G.toFunctor.mapIso (a.right x c)).app (p'.obj y)).symm ≪≫
    G.balance (p.obj x) (b.obj c) (p'.obj y) ≪≫ (G.toFunctor.obj (p.obj x)).mapIso (a.left c y)
  naturality_left {x x'} f c y := by
    change (G.toFunctor.map (p.map (f ⊵ᵣ c))).app (p'.obj y) ≫
        (G.toFunctor.map (a.right x' c).inv).app _ ≫ (G.balance _ _ _).hom ≫
          (G.toFunctor.obj (p.obj x')).map (a.left c y).hom =
      ((G.toFunctor.map (a.right x c).inv).app _ ≫ (G.balance _ _ _).hom ≫
          (G.toFunctor.obj (p.obj x)).map (a.left c y).hom) ≫ (G.toFunctor.map (p.map f)).app _
    have e : p.map (f ⊵ᵣ c) ≫ (a.right x' c).inv = (a.right x c).inv ≫ p.map f ⊵ᵣ b.obj c := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← a.right_left, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, e, Functor.map_comp,
      NatTrans.comp_app_assoc, reassoc_of% G.balance_naturality_left]
    simp only [Category.assoc, NatTrans.naturality]
  naturality_middle x {c c'} g y := by
    change (G.toFunctor.map (p.map (x ⊴ᵣ g))).app (p'.obj y) ≫
        (G.toFunctor.map (a.right x c').inv).app _ ≫ (G.balance _ _ _).hom ≫
          (G.toFunctor.obj (p.obj x)).map (a.left c' y).hom =
      ((G.toFunctor.map (a.right x c).inv).app _ ≫ (G.balance _ _ _).hom ≫
          (G.toFunctor.obj (p.obj x)).map (a.left c y).hom) ≫
        (G.toFunctor.obj (p.obj x)).map (p'.map (g ⊵ₗ y))
    have e : p.map (x ⊴ᵣ g) ≫ (a.right x c').inv = (a.right x c).inv ≫ p.obj x ⊴ᵣ b.map g := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← a.right_right, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, e, Functor.map_comp,
      NatTrans.comp_app_assoc, reassoc_of% G.balance_naturality_middle]
    simp only [Category.assoc, ← Functor.map_comp, a.left_left]
  naturality_right x c {y y'} h := by
    change (G.toFunctor.obj (p.obj (x ⊙ᵣ c))).map (p'.map h) ≫
        (G.toFunctor.map (a.right x c).inv).app _ ≫ (G.balance _ _ _).hom ≫
          (G.toFunctor.obj (p.obj x)).map (a.left c y').hom =
      ((G.toFunctor.map (a.right x c).inv).app _ ≫ (G.balance _ _ _).hom ≫
          (G.toFunctor.obj (p.obj x)).map (a.left c y).hom) ≫
        (G.toFunctor.obj (p.obj x)).map (p'.map (c ⊴ₗ h))
    rw [NatTrans.naturality_assoc, reassoc_of% G.balance_naturality_right]
    simp only [Category.assoc, ← Functor.map_comp, a.left_right]
  pentagon x c c' y := by
    let T := G.toFunctor
    change ((T.map (a.right x (c ⊗ c')).inv).app _ ≫ (G.balance _ _ _).hom ≫
          (T.obj (p.obj x)).map (a.left (c ⊗ c') y).hom) ≫
        (T.obj (p.obj x)).map (p'.map (αₗ c c' y).hom) =
      (T.map (p.map (αᵣ x c c').hom)).app _ ≫
        ((T.map (a.right (x ⊙ᵣ c) c').inv).app _ ≫ (G.balance _ _ _).hom ≫
          (T.obj (p.obj (x ⊙ᵣ c))).map (a.left c' y).hom) ≫
        (T.map (a.right x c).inv).app _ ≫ (G.balance _ _ _).hom ≫
          (T.obj (p.obj x)).map (a.left c (c' ⊙ₗ y)).hom
    rw [← cancel_epi ((T.map (p.obj x ⊴ᵣ Functor.LaxMonoidal.μ b c c' ≫
      (a.right x (c ⊗ c')).hom)).app (p'.obj y))]
    simp only [Category.assoc, Functor.map_comp, NatTrans.comp_app]
    calc _ = (G.balance (p.obj x) (b.obj c ⊗ b.obj c') (p'.obj y)).hom ≫
          (T.obj (p.obj x)).map (Functor.LaxMonoidal.μ b c c' ⊵ₗ p'.obj y ≫
            (a.left (c ⊗ c') y).hom ≫ p'.map (αₗ c c' y).hom) := by
            rw [Iso.map_hom_inv_id_app_assoc, reassoc_of% G.balance_naturality_middle]
            simp only [Functor.map_comp]
            rfl
      _ = (T.map (αᵣ (p.obj x) (b.obj c) (b.obj c')).hom).app (p'.obj y) ≫
          (G.balance (p.obj x ⊙ᵣ b.obj c) (b.obj c') (p'.obj y)).hom ≫
            (T.obj (p.obj x ⊙ᵣ b.obj c)).map (a.left c' y).hom ≫
              (G.balance (p.obj x) (b.obj c) (p'.obj (c' ⊙ₗ y))).hom ≫
                (T.obj (p.obj x)).map (a.left c (c' ⊙ₗ y)).hom := by
            rw [a.left_assoc, Functor.map_comp, Functor.map_comp, reassoc_of% G.pentagon,
              reassoc_of% G.balance_naturality_right]
      _ = _ := by
            rw [← NatTrans.comp_app_assoc, ← T.map_comp, ← NatTrans.comp_app_assoc, ← T.map_comp,
              Category.assoc, a.right_assoc, T.map_comp, T.map_comp, NatTrans.comp_app,
              NatTrans.comp_app]
            simp only [Category.assoc, Iso.map_hom_inv_id_app_assoc]
            rw [reassoc_of% G.balance_naturality_left, ← NatTrans.naturality_assoc,
              Iso.map_hom_inv_id_app_assoc]
  triangle x y := by
    let T := G.toFunctor
    change ((T.map (a.right x (𝟙_ E)).inv).app _ ≫ (G.balance _ _ _).hom ≫
          (T.obj (p.obj x)).map (a.left (𝟙_ E) y).hom) ≫
        (T.obj (p.obj x)).map (p'.map (λₗ y).hom) = (T.map (p.map (ρᵣ x).hom)).app _
    rw [← cancel_epi ((T.map (p.obj x ⊴ᵣ Functor.LaxMonoidal.ε b ≫
      (a.right x (𝟙_ E)).hom)).app (p'.obj y))]
    simp only [Category.assoc, Functor.map_comp, NatTrans.comp_app]
    rw [Iso.map_hom_inv_id_app_assoc, reassoc_of% G.balance_naturality_middle,
      ← Functor.map_comp, ← Functor.map_comp, a.left_unit, G.triangle,
      ← NatTrans.comp_app, ← NatTrans.comp_app, ← T.map_comp, ← T.map_comp, a.right_unit]

variable (hb : IsExtensionBase k b) (hp : IsExtensionBase k p) (hp' : IsExtensionBase k p')
  (hX₁ : ∀ q : Q, IsRightExactLinear k (MonoidalRightAction.actionRight X q))
  (hX₂ : ∀ Z : X, IsRightExactLinear k (MonoidalRightAction.actionLeft Q Z))
  (hY₁ : ∀ q : Q, IsRightExactLinear k (MonoidalLeftAction.actionLeft Y q))
  (hY₂ : ∀ W : Y, IsRightExactLinear k (MonoidalLeftAction.actionRight Q W))
include hb hp hp' hX₁ hX₂ hY₁ hY₂

/-- A transformation that commutes with the balancings on bases is balanced. -/
theorem balanced_of_commutes {G G' : BalancedFunctor k Q X Y L}
    (α : G.toFunctor ⟶ G'.toFunctor)
    (h : (a.balancing G).Commutes (a.balancing G')
      fun x y => (α.app (p.obj x)).app (p'.obj y)) (Z : X) (q : Q) (W : Y) :
    (G.balance Z q W).hom ≫ (α.app Z).app (q ⊙ₗ W) =
      (α.app (Z ⊙ᵣ q)).app W ≫ (G'.balance Z q W).hom := by
  refine hb.app_eq ((hX₂ Z).comp (G.rightExactLinear_right W))
    ((hY₂ W).comp (G'.rightExactLinear_left Z))
    (fun q => (G.balance Z q W).hom ≫ (α.app Z).app (q ⊙ₗ W))
    (fun q => (α.app (Z ⊙ᵣ q)).app W ≫ (G'.balance Z q W).hom)
    (fun f => ?_) (fun f => ?_) (fun c => ?_) q
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [reassoc_of% G.balance_naturality_middle, (α.app Z).naturality, Category.assoc]
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [← NatTrans.comp_app_assoc, α.naturality, NatTrans.comp_app_assoc,
      G'.balance_naturality_middle, Category.assoc]
  refine hp.app_eq ((hX₁ (b.obj c)).comp (G.rightExactLinear_right W))
    (G'.rightExactLinear_right (b.obj c ⊙ₗ W))
    (fun Z => (G.balance Z (b.obj c) W).hom ≫ (α.app Z).app (b.obj c ⊙ₗ W))
    (fun Z => (α.app (Z ⊙ᵣ b.obj c)).app W ≫ (G'.balance Z (b.obj c) W).hom)
    (fun f => ?_) (fun f => ?_) (fun x => ?_) Z
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [reassoc_of% G.balance_naturality_left, ← NatTrans.comp_app, α.naturality,
      NatTrans.comp_app, Category.assoc]
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [← NatTrans.comp_app_assoc, α.naturality, NatTrans.comp_app_assoc,
      G'.balance_naturality_left, Category.assoc]
  refine hp'.app_eq (G.rightExactLinear_left (p.obj x ⊙ᵣ b.obj c))
    ((hY₁ (b.obj c)).comp (G'.rightExactLinear_left (p.obj x)))
    (fun W => (G.balance (p.obj x) (b.obj c) W).hom ≫ (α.app (p.obj x)).app (b.obj c ⊙ₗ W))
    (fun W => (α.app (p.obj x ⊙ᵣ b.obj c)).app W ≫ (G'.balance (p.obj x) (b.obj c) W).hom)
    (fun f => ?_) (fun f => ?_) (fun y => ?_) W
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [reassoc_of% G.balance_naturality_right, NatTrans.naturality, Category.assoc]
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [NatTrans.naturality_assoc, G'.balance_naturality_right, Category.assoc]
  have e := h x c y
  change ((G.toFunctor.map (a.right x c).inv).app _ ≫ (G.balance _ _ _).hom ≫
      (G.toFunctor.obj (p.obj x)).map (a.left c y).hom) ≫ _ =
    _ ≫ (G'.toFunctor.map (a.right x c).inv).app _ ≫ (G'.balance _ _ _).hom ≫
      (G'.toFunctor.obj (p.obj x)).map (a.left c y).hom at e
  simp only [Category.assoc] at e
  rw [NatTrans.naturality] at e
  rw [← NatTrans.comp_app_assoc, ← α.naturality, NatTrans.comp_app_assoc] at e
  change (G.balance (p.obj x) (b.obj c) (p'.obj y)).hom ≫
      (α.app (p.obj x)).app (b.obj c ⊙ₗ p'.obj y) =
    (α.app (p.obj x ⊙ᵣ b.obj c)).app (p'.obj y) ≫
      (G'.balance (p.obj x) (b.obj c) (p'.obj y)).hom
  rw [← cancel_mono ((G'.toFunctor.obj (p.obj x)).map (a.left c y).hom),
    ← cancel_epi ((G.toFunctor.map (a.right x c).inv).app (p'.obj y)), Category.assoc,
    Category.assoc]
  exact e

/-- A balancing of a bifunctor whose slices extend comes from a balanced functor. -/
theorem exists_balancedFunctor {F : U ⥤ V ⥤ L} (β : Balancing E F)
    (hl : ∀ x, ∃ H : Y ⥤ L, IsRightExactLinear k H ∧ Nonempty (p' ⋙ H ≅ F.obj x))
    (hr : ∀ y, ∃ H : X ⥤ L, IsRightExactLinear k H ∧ Nonempty (p ⋙ H ≅ F.flip.obj y))
    (hQl : ∀ q : Q, IsRightExactLinear k (tensorLeft q))
    (hQr : ∀ q : Q, IsRightExactLinear k (tensorRight q)) :
    ∃ (G : BalancedFunctor k Q X Y L) (e : restrictBoth G.toFunctor p p' ≅ F),
      (a.balancing G).Commutes β fun x y => (e.hom.app x).app y := by
  obtain ⟨T, hT, hT', i, hi, hi'⟩ := hp.exists_bifunctor hp' F hl hr
  let φ : ∀ x c y, (T.obj (p.obj x ⊙ᵣ b.obj c)).obj (p'.obj y) ≅
      (T.obj (p.obj x)).obj (b.obj c ⊙ₗ p'.obj y) := fun x c y =>
    (T.mapIso (a.right x c)).app _ ≪≫ i _ y ≪≫ β.balance x c y ≪≫ (i x _).symm ≪≫
      (T.obj (p.obj x)).mapIso (a.left c y).symm
  have key : ∀ x c y, (φ x c y).hom ≫ (T.obj (p.obj x)).map (a.left c y).hom ≫
      (i x (c ⊙ₗ y)).hom = (T.map (a.right x c).hom).app _ ≫ (i (x ⊙ᵣ c) y).hom ≫
        (β.balance x c y).hom := fun x c y => by
    change ((T.map (a.right x c).hom).app _ ≫ (i _ y).hom ≫ (β.balance x c y).hom ≫ (i x _).inv ≫
      (T.obj (p.obj x)).map (a.left c y).inv) ≫ _ = _
    simp only [Category.assoc, Iso.map_inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  -- the variables of the bifunctor
  choose m₁ hm₁ using fun c y => hp.exists_natIso
    ((hX₁ (b.obj c)).comp (hT' (p'.obj y))) (hT' (b.obj c ⊙ₗ p'.obj y))
    (NatIso.ofComponents (fun x => φ x c y) fun {x x'} f => by
      dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
        MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
        MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
      rw [← cancel_mono ((T.obj (p.obj x')).map (a.left c y).hom ≫ (i x' _).hom)]
      simp only [Category.assoc]
      rw [key]
      rw [← NatTrans.comp_app_assoc, ← T.map_comp, a.right_left, T.map_comp,
        NatTrans.comp_app_assoc, reassoc_of% hi, β.naturality_left, ← NatTrans.naturality_assoc,
        hi, reassoc_of% key])
  let μ₁ : ∀ Z c y, (T.obj (Z ⊙ᵣ b.obj c)).obj (p'.obj y) ≅
      (T.obj Z).obj (b.obj c ⊙ₗ p'.obj y) := fun Z c y => (m₁ c y).app Z
  have hμ₁ : ∀ x c y, (μ₁ (p.obj x) c y).hom = (φ x c y).hom := fun x c y => hm₁ c y x
  have n₁ : ∀ {Z Z' : X} (g : Z ⟶ Z') c y,
      (T.map (g ⊵ᵣ b.obj c)).app _ ≫ (μ₁ Z' c y).hom = (μ₁ Z c y).hom ≫ (T.map g).app _ :=
    fun g c y => (m₁ c y).hom.naturality g
  have n₁₂ : ∀ Z {c c'} (f : c ⟶ c') y, (T.map (Z ⊴ᵣ b.map f)).app _ ≫ (μ₁ Z c' y).hom =
      (μ₁ Z c y).hom ≫ (T.obj Z).map (b.map f ⊵ₗ p'.obj y) := fun Z {c c'} f y =>
    hp.app_eq ((hX₁ (b.obj c)).comp (hT' (p'.obj y))) (hT' (b.obj c' ⊙ₗ p'.obj y))
      (fun Z => (T.map (Z ⊴ᵣ b.map f)).app _ ≫ (μ₁ Z c' y).hom)
      (fun Z => (μ₁ Z c y).hom ≫ (T.obj Z).map (b.map f ⊵ₗ p'.obj y))
      (fun g => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [← NatTrans.comp_app_assoc, ← T.map_comp, ← MonoidalRightAction.action_exchange,
          T.map_comp, NatTrans.comp_app_assoc, n₁, Category.assoc])
      (fun g => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [reassoc_of% (n₁ g c y), ← NatTrans.naturality, Category.assoc])
      (fun x => by
        change (T.map (p.obj x ⊴ᵣ b.map f)).app (p'.obj y) ≫ (μ₁ (p.obj x) c' y).hom =
          (μ₁ (p.obj x) c y).hom ≫ (T.obj (p.obj x)).map (b.map f ⊵ₗ p'.obj y)
        rw [hμ₁, hμ₁, ← cancel_mono ((T.obj (p.obj x)).map (a.left c' y).hom ≫ (i x _).hom)]
        simp only [Category.assoc]
        rw [key, ← NatTrans.comp_app_assoc, ← T.map_comp, a.right_right, T.map_comp,
          NatTrans.comp_app_assoc, reassoc_of% hi, β.naturality_middle, ← Functor.map_comp_assoc,
          a.left_left, Functor.map_comp_assoc, hi', reassoc_of% key]) Z
  have n₁₃ : ∀ Z c {y y'} (h : y ⟶ y'),
      (T.obj (Z ⊙ᵣ b.obj c)).map (p'.map h) ≫ (μ₁ Z c y').hom =
        (μ₁ Z c y).hom ≫ (T.obj Z).map (b.obj c ⊴ₗ p'.map h) := fun Z c {y y'} h =>
    hp.app_eq ((hX₁ (b.obj c)).comp (hT' (p'.obj y))) (hT' (b.obj c ⊙ₗ p'.obj y'))
      (fun Z => (T.obj (Z ⊙ᵣ b.obj c)).map (p'.map h) ≫ (μ₁ Z c y').hom)
      (fun Z => (μ₁ Z c y).hom ≫ (T.obj Z).map (b.obj c ⊴ₗ p'.map h))
      (fun g => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [← NatTrans.naturality_assoc, n₁, Category.assoc])
      (fun g => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [reassoc_of% (n₁ g c y), ← NatTrans.naturality, Category.assoc])
      (fun x => by
        change (T.obj (p.obj x ⊙ᵣ b.obj c)).map (p'.map h) ≫ (μ₁ (p.obj x) c y').hom =
          (μ₁ (p.obj x) c y).hom ≫ (T.obj (p.obj x)).map (b.obj c ⊴ₗ p'.map h)
        rw [hμ₁, hμ₁, ← cancel_mono ((T.obj (p.obj x)).map (a.left c y').hom ≫ (i x _).hom)]
        simp only [Category.assoc]
        rw [key, NatTrans.naturality_assoc, reassoc_of% hi', β.naturality_right,
          ← Functor.map_comp_assoc, a.left_right, Functor.map_comp_assoc, hi',
          reassoc_of% key]) Z
  choose m₂ hm₂ using fun Z c => hp'.exists_natIso
    (hT (Z ⊙ᵣ b.obj c)) ((hY₁ (b.obj c)).comp (hT Z))
    (NatIso.ofComponents (fun y => μ₁ Z c y) fun h => n₁₃ Z c h)
  let μ₂ : ∀ Z c W, (T.obj (Z ⊙ᵣ b.obj c)).obj W ≅ (T.obj Z).obj (b.obj c ⊙ₗ W) :=
    fun Z c W => (m₂ Z c).app W
  have hμ₂ : ∀ Z c y, (μ₂ Z c (p'.obj y)).hom = (μ₁ Z c y).hom := fun Z c y => hm₂ Z c y
  have n₂ : ∀ Z c {W W' : Y} (h : W ⟶ W'), (T.obj (Z ⊙ᵣ b.obj c)).map h ≫ (μ₂ Z c W').hom =
      (μ₂ Z c W).hom ≫ (T.obj Z).map (b.obj c ⊴ₗ h) := fun Z c _ _ h =>
    (m₂ Z c).hom.naturality h
  have n₂₁ : ∀ {Z Z' : X} (g : Z ⟶ Z') c W, (T.map (g ⊵ᵣ b.obj c)).app W ≫ (μ₂ Z' c W).hom =
      (μ₂ Z c W).hom ≫ (T.map g).app (b.obj c ⊙ₗ W) := fun {Z Z'} g c W =>
    hp'.app_eq (hT (Z ⊙ᵣ b.obj c)) ((hY₁ (b.obj c)).comp (hT Z'))
      (fun W => (T.map (g ⊵ᵣ b.obj c)).app W ≫ (μ₂ Z' c W).hom)
      (fun W => (μ₂ Z c W).hom ≫ (T.map g).app (b.obj c ⊙ₗ W))
      (fun h => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [NatTrans.naturality_assoc, n₂, Category.assoc])
      (fun h => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [reassoc_of% (n₂ Z c h), NatTrans.naturality, Category.assoc])
      (fun y => by
        rw [hμ₂, hμ₂]
        exact n₁ g c y) W
  have n₂₂ : ∀ Z {c c'} (f : c ⟶ c') W, (T.map (Z ⊴ᵣ b.map f)).app W ≫ (μ₂ Z c' W).hom =
      (μ₂ Z c W).hom ≫ (T.obj Z).map (b.map f ⊵ₗ W) := fun Z {c c'} f W =>
    hp'.app_eq (hT (Z ⊙ᵣ b.obj c)) ((hY₁ (b.obj c')).comp (hT Z))
      (fun W => (T.map (Z ⊴ᵣ b.map f)).app W ≫ (μ₂ Z c' W).hom)
      (fun W => (μ₂ Z c W).hom ≫ (T.obj Z).map (b.map f ⊵ₗ W))
      (fun h => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [NatTrans.naturality_assoc, n₂, Category.assoc])
      (fun h => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [reassoc_of% (n₂ Z c h), ← Functor.map_comp, MonoidalLeftAction.action_exchange,
          Functor.map_comp, Category.assoc])
      (fun y => by
        rw [hμ₂, hμ₂]
        exact n₁₂ Z f y) W
  choose m₃ hm₃ using fun Z W => hb.exists_natIso
    ((hX₂ Z).comp (hT' W)) ((hY₂ W).comp (hT Z))
    (NatIso.ofComponents (fun c => μ₂ Z c W) fun f => n₂₂ Z f W)
  let μ₃ : ∀ Z q W, (T.obj (Z ⊙ᵣ q)).obj W ≅ (T.obj Z).obj (q ⊙ₗ W) :=
    fun Z q W => (m₃ Z W).app q
  have hμ₃ : ∀ Z c W, (μ₃ Z (b.obj c) W).hom = (μ₂ Z c W).hom := fun Z c W => hm₃ Z W c
  have n₃ : ∀ Z {q q' : Q} (f : q ⟶ q') W, (T.map (Z ⊴ᵣ f)).app W ≫ (μ₃ Z q' W).hom =
      (μ₃ Z q W).hom ≫ (T.obj Z).map (f ⊵ₗ W) := fun Z _ _ f W => (m₃ Z W).hom.naturality f
  have n₃₁ : ∀ {Z Z' : X} (g : Z ⟶ Z') q W, (T.map (g ⊵ᵣ q)).app W ≫ (μ₃ Z' q W).hom =
      (μ₃ Z q W).hom ≫ (T.map g).app (q ⊙ₗ W) := fun {Z Z'} g q W =>
    hb.app_eq ((hX₂ Z).comp (hT' W)) ((hY₂ W).comp (hT Z'))
      (fun q => (T.map (g ⊵ᵣ q)).app W ≫ (μ₃ Z' q W).hom)
      (fun q => (μ₃ Z q W).hom ≫ (T.map g).app (q ⊙ₗ W))
      (fun f => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [← NatTrans.comp_app_assoc, ← T.map_comp, MonoidalRightAction.action_exchange,
          T.map_comp, NatTrans.comp_app_assoc, n₃, Category.assoc])
      (fun f => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [reassoc_of% (n₃ Z f W), NatTrans.naturality, Category.assoc])
      (fun c => by
        rw [hμ₃, hμ₃]
        exact n₂₁ g c W) q
  have n₃₂ : ∀ Z q {W W' : Y} (h : W ⟶ W'), (T.obj (Z ⊙ᵣ q)).map h ≫ (μ₃ Z q W').hom =
      (μ₃ Z q W).hom ≫ (T.obj Z).map (q ⊴ₗ h) := fun Z q {W W'} h =>
    hb.app_eq ((hX₂ Z).comp (hT' W)) ((hY₂ W').comp (hT Z))
      (fun q => (T.obj (Z ⊙ᵣ q)).map h ≫ (μ₃ Z q W').hom)
      (fun q => (μ₃ Z q W).hom ≫ (T.obj Z).map (q ⊴ₗ h))
      (fun f => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [← NatTrans.naturality_assoc, n₃, Category.assoc])
      (fun f => by
        dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
          MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
          MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
        rw [reassoc_of% (n₃ Z f W), ← Functor.map_comp, ← MonoidalLeftAction.action_exchange,
          Functor.map_comp, Category.assoc])
      (fun c => by
        rw [hμ₃, hμ₃]
        exact n₂ Z c h) q
  have key' : ∀ x c y, (μ₃ (p.obj x) (b.obj c) (p'.obj y)).hom ≫
      (T.obj (p.obj x)).map (a.left c y).hom ≫ (i x (c ⊙ₗ y)).hom =
        (T.map (a.right x c).hom).app _ ≫ (i (x ⊙ᵣ c) y).hom ≫ (β.balance x c y).hom :=
    fun x c y => by
      rw [hμ₃, hμ₂, hμ₁]
      exact key x c y
  let G : BalancedFunctor k Q X Y L :=
    { toFunctor := T
      rightExactLinear_left := hT
      rightExactLinear_right := hT'
      balance := μ₃
      balance_naturality_left := n₃₁
      balance_naturality_middle := fun Z _ _ f W => n₃ Z f W
      balance_naturality_right := n₃₂
      pentagon := fun Z q q' W => by
        refine hb.app_eq (((hQr q').comp (hX₂ Z)).comp (hT' W))
          ((hY₂ (q' ⊙ₗ W)).comp (hT Z))
          (fun q => (μ₃ Z (q ⊗ q') W).hom ≫ (T.obj Z).map (αₗ q q' W).hom)
          (fun q => (T.map (αᵣ Z q q').hom).app W ≫ (μ₃ (Z ⊙ᵣ q) q' W).hom ≫
            (μ₃ Z q (q' ⊙ₗ W)).hom)
          (fun f => ?_) (fun f => ?_) (fun c => ?_) q
        · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
            MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
            MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
          rw [reassoc_of% n₃, ← Functor.map_comp, MonoidalLeftAction.whiskerRight_actionHomLeft]
          simp
        · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
            MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
            MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
          rw [← NatTrans.comp_app_assoc, ← T.map_comp,
            MonoidalRightAction.actionHomRight_whiskerRight]
          simp [reassoc_of% n₃₁, n₃]
        refine hb.app_eq (((hQl (b.obj c)).comp (hX₂ Z)).comp (hT' W))
          (((hY₂ W).comp (hY₁ (b.obj c))).comp (hT Z))
          (fun q' => (μ₃ Z (b.obj c ⊗ q') W).hom ≫ (T.obj Z).map (αₗ _ q' W).hom)
          (fun q' => (T.map (αᵣ Z (b.obj c) q').hom).app W ≫ (μ₃ (Z ⊙ᵣ b.obj c) q' W).hom ≫
            (μ₃ Z (b.obj c) (q' ⊙ₗ W)).hom)
          (fun f => ?_) (fun f => ?_) (fun c' => ?_) q'
        · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
            MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
            MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
          rw [reassoc_of% n₃, ← Functor.map_comp, MonoidalLeftAction.whiskerLeft_actionHomLeft]
          simp
        · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
            MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
            MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
          rw [← NatTrans.comp_app_assoc, ← T.map_comp,
            MonoidalRightAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
            Iso.inv_hom_id, Category.comp_id, T.map_comp, NatTrans.comp_app_assoc,
            reassoc_of% n₃, n₃₂]
          simp
        refine hp.app_eq ((hX₁ (b.obj c ⊗ b.obj c')).comp (hT' W))
          (hT' (b.obj c ⊙ₗ b.obj c' ⊙ₗ W))
          (fun Z => (μ₃ Z (b.obj c ⊗ b.obj c') W).hom ≫ (T.obj Z).map (αₗ _ _ W).hom)
          (fun Z => (T.map (αᵣ Z (b.obj c) (b.obj c')).hom).app W ≫
            (μ₃ (Z ⊙ᵣ b.obj c) (b.obj c') W).hom ≫ (μ₃ Z (b.obj c) (b.obj c' ⊙ₗ W)).hom)
          (fun g => ?_) (fun g => ?_) (fun x => ?_) Z
        · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
            MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
            MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
          rw [reassoc_of% n₃₁]
          simp
        · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
            MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
            MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
          rw [← NatTrans.comp_app_assoc, ← T.map_comp]
          simp [reassoc_of% n₃₁, n₃₁]
        refine hp'.app_eq (hT (p.obj x ⊙ᵣ (b.obj c ⊗ b.obj c')))
          (((hY₁ (b.obj c')).comp (hY₁ (b.obj c))).comp (hT (p.obj x)))
          (fun W => (μ₃ (p.obj x) (b.obj c ⊗ b.obj c') W).hom ≫ (T.obj _).map (αₗ _ _ W).hom)
          (fun W => (T.map (αᵣ (p.obj x) (b.obj c) (b.obj c')).hom).app W ≫
            (μ₃ (p.obj x ⊙ᵣ b.obj c) (b.obj c') W).hom ≫
              (μ₃ (p.obj x) (b.obj c) (b.obj c' ⊙ₗ W)).hom)
          (fun g => ?_) (fun g => ?_) (fun y => ?_) W
        · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
            MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
            MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
          rw [reassoc_of% n₃₂]
          simp [← Functor.map_comp]
        · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
            MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
            MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
          simp [reassoc_of% n₃₂, n₃₂]
        change (μ₃ (p.obj x) (b.obj c ⊗ b.obj c') (p'.obj y)).hom ≫
            (T.obj (p.obj x)).map (αₗ (b.obj c) (b.obj c') (p'.obj y)).hom =
          (T.map (αᵣ (p.obj x) (b.obj c) (b.obj c')).hom).app (p'.obj y) ≫
            (μ₃ (p.obj x ⊙ᵣ b.obj c) (b.obj c') (p'.obj y)).hom ≫
              (μ₃ (p.obj x) (b.obj c) (b.obj c' ⊙ₗ p'.obj y)).hom
        rw [← cancel_mono ((T.obj (p.obj x)).map (b.obj c ⊴ₗ (a.left c' y).hom ≫
          (a.left c (c' ⊙ₗ y)).hom) ≫ (i x (c ⊙ₗ c' ⊙ₗ y)).hom)]
        simp only [Category.assoc, Functor.map_comp]
        calc _ = (T.map (p.obj x ⊴ᵣ Functor.LaxMonoidal.μ b c c')).app _ ≫
              (μ₃ (p.obj x) (b.obj (c ⊗ c')) (p'.obj y)).hom ≫
                (T.obj (p.obj x)).map (a.left (c ⊗ c') y).hom ≫
                  (i x ((c ⊗ c') ⊙ₗ y)).hom ≫ (F.obj x).map (αₗ c c' y).hom := by
                rw [← hi', reassoc_of% n₃]
                simp only [← Functor.map_comp_assoc, a.left_assoc]
          _ = (T.map (αᵣ (p.obj x) (b.obj c) (b.obj c')).hom).app _ ≫
              (T.map ((a.right x c).hom ⊵ᵣ b.obj c')).app _ ≫
              (T.map (a.right (x ⊙ᵣ c) c').hom).app _ ≫ (i _ y).hom ≫
                (β.balance (x ⊙ᵣ c) c' y).hom ≫ (β.balance x c (c' ⊙ₗ y)).hom := by
                rw [reassoc_of% key', β.pentagon, ← reassoc_of% hi]
                simp only [← NatTrans.comp_app_assoc, ← T.map_comp, a.right_assoc]
          _ = _ := by
                rw [← reassoc_of% key', reassoc_of% n₃₁, ← NatTrans.naturality_assoc, ← key',
                  reassoc_of% n₃₂]
      triangle := fun Z W => by
        refine hp.app_eq ((hX₁ (𝟙_ Q)).comp (hT' W)) (hT' W)
          (fun Z => (μ₃ Z (𝟙_ Q) W).hom ≫ (T.obj Z).map (λₗ W).hom)
          (fun Z => (T.map (ρᵣ Z).hom).app W) (fun g => ?_) (fun g => ?_) (fun x => ?_) Z
        · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
            MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
            MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
          rw [reassoc_of% n₃₁]
          simp
        · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
            MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
            MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
          rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← T.map_comp, ← T.map_comp,
            MonoidalRightAction.actionUnitIso_hom_naturality]
        refine hp'.app_eq (hT (p.obj x ⊙ᵣ 𝟙_ Q)) (hT (p.obj x))
          (fun W => (μ₃ (p.obj x) (𝟙_ Q) W).hom ≫ (T.obj _).map (λₗ W).hom)
          (fun W => (T.map (ρᵣ (p.obj x)).hom).app W) (fun g => ?_) (fun g => ?_) (fun y => ?_) W
        · rw [reassoc_of% n₃₂]
          simp [← Functor.map_comp]
        · simp
        rw [← cancel_mono (i x y).hom, Category.assoc]
        calc _ = (T.map (p.obj x ⊴ᵣ Functor.LaxMonoidal.ε b)).app _ ≫
              (μ₃ (p.obj x) (b.obj (𝟙_ E)) (p'.obj y)).hom ≫
                (T.obj (p.obj x)).map (a.left (𝟙_ E) y).hom ≫
                  (i x (𝟙_ E ⊙ₗ y)).hom ≫ (F.obj x).map (λₗ y).hom := by
                rw [← hi', reassoc_of% n₃]
                simp only [← Functor.map_comp_assoc, a.left_unit]
          _ = _ := by
                rw [reassoc_of% key', β.triangle, ← hi]
                simp only [← NatTrans.comp_app_assoc, ← T.map_comp, a.right_unit] }
  refine ⟨G, NatIso.ofComponents
    (fun x => NatIso.ofComponents (fun y => i x y) fun h => hi' x h)
    (fun f => NatTrans.ext (funext fun y => hi f y)), fun x c y => ?_⟩
  change ((T.map (a.right x c).inv).app _ ≫ (μ₃ _ _ _).hom ≫
    (T.obj (p.obj x)).map (a.left c y).hom) ≫ (i x _).hom = (i _ y).hom ≫ (β.balance x c y).hom
  rw [Category.assoc, Category.assoc, key']
  simp

end BaseActions

end Canon
