import Canon.Other.Proofs.HigherCategory.TensorMorita.Horizontal
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BalancedCode

/-!
# Squares of balanced functors

Three bimodule functors between the categories of two balanced functors and an isomorphism that
commutes with all comparisons form a square; a horizontal composite of bimodule functors is one.
Squares are pasted, transformations of them whiskered, and in this way a horizontal composite of
finite bimodule categories gives a square of their codes.

## Main definitions

* `Canon.BimoduleBalancedFunctor.Square`: squares of balanced functors;
* `Canon.BimoduleBalancedFunctor.Square.comp`: pasting;
* `Canon.BimoduleFunctor.HorizontalComposite.codedSquare`: the square of the codes.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

namespace Canon

universe w v u u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ u₁₁ u₁₂

namespace BimoduleBalancedFunctor

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u₄} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₅} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction E N] [BimoduleCategory k D E N]
  {P : Type u₆} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction E P] [BimoduleCategory k C E P]
  {M' : Type u₇} [Category.{v} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction C M'] [MonoidalRightAction D M'] [BimoduleCategory k C D M']
  {N' : Type u₈} [Category.{v} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction D N'] [MonoidalRightAction E N'] [BimoduleCategory k D E N']
  {P' : Type u₉} [Category.{v} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction C P'] [MonoidalRightAction E P'] [BimoduleCategory k C E P']

/-- A square of balanced functors: bimodule functors `F`, `G`, `H` and a natural isomorphism
between `H (B m n)` and `B' (F m) (G n)` commuting with the balancings and the outer actions. -/
structure Square (B : BimoduleBalancedFunctor k C D E M N P)
    (B' : BimoduleBalancedFunctor k C D E M' N' P') (F : BimoduleFunctor k C D M M')
    (G : BimoduleFunctor k D E N N') (H : BimoduleFunctor k C E P P') where
  /-- The comparison on an object `B m n`. -/
  iso (m : M) (n : N) :
    H.toFunctor.obj ((B.toFunctor.obj m).obj n) ≅
      (B'.toFunctor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)
  naturality_left {m m' : M} (f : m ⟶ m') (n : N) :
    H.toFunctor.map ((B.toFunctor.map f).app n) ≫ (iso m' n).hom =
      (iso m n).hom ≫ (B'.toFunctor.map (F.toFunctor.map f)).app (G.toFunctor.obj n)
  naturality_right (m : M) {n n' : N} (g : n ⟶ n') :
    H.toFunctor.map ((B.toFunctor.obj m).map g) ≫ (iso m n').hom =
      (iso m n).hom ≫ (B'.toFunctor.obj (F.toFunctor.obj m)).map (G.toFunctor.map g)
  balance (m : M) (d : D) (n : N) :
    H.toFunctor.map (B.balance m d n).hom ≫ (iso m (d ⊙ₗ n)).hom =
      (iso (m ⊙ᵣ d) n).hom ≫
        (B'.toFunctor.map (δᵣ F.toFunctor m d)).app (G.toFunctor.obj n) ≫
          (B'.balance (F.toFunctor.obj m) d (G.toFunctor.obj n)).hom ≫
            (B'.toFunctor.obj (F.toFunctor.obj m)).map (μₗ G.toFunctor d n)
  leftAction (c : C) (m : M) (n : N) :
    μₗ H.toFunctor c ((B.toFunctor.obj m).obj n) ≫ H.toFunctor.map (B.leftIso c m n).hom ≫
        (iso (c ⊙ₗ m) n).hom =
      c ⊴ₗ (iso m n).hom ≫
        (B'.leftIso c (F.toFunctor.obj m) (G.toFunctor.obj n)).hom ≫
          (B'.toFunctor.map (μₗ F.toFunctor c m)).app (G.toFunctor.obj n)
  rightAction (m : M) (n : N) (e : E) :
    μᵣ H.toFunctor ((B.toFunctor.obj m).obj n) e ≫ H.toFunctor.map (B.rightIso m n e).hom ≫
        (iso m (n ⊙ᵣ e)).hom =
      (iso m n).hom ⊵ᵣ e ≫
        (B'.rightIso (F.toFunctor.obj m) (G.toFunctor.obj n) e).hom ≫
          (B'.toFunctor.obj (F.toFunctor.obj m)).map (μᵣ G.toFunctor n e)

namespace Square

variable {B : BimoduleBalancedFunctor k C D E M N P}
  {B' : BimoduleBalancedFunctor k C D E M' N' P'}
  {F F₁ : BimoduleFunctor k C D M M'} {G G₁ : BimoduleFunctor k D E N N'}
  {H H₁ : BimoduleFunctor k C E P P'}

/-- Transformations of the three functors that commute with the comparisons of two squares. -/
def IsTransformation (s : Square B B' F G H) (s₁ : Square B B' F₁ G₁ H₁)
    (η : F.toFunctor ⟶ F₁.toFunctor) (θ : G.toFunctor ⟶ G₁.toFunctor)
    (ζ : H.toFunctor ⟶ H₁.toFunctor) : Prop :=
  ∀ (m : M) (n : N),
    ζ.app ((B.toFunctor.obj m).obj n) ≫ (s₁.iso m n).hom =
      (s.iso m n).hom ≫ (B'.toFunctor.map (η.app m)).app (G.toFunctor.obj n) ≫
        (B'.toFunctor.obj (F₁.toFunctor.obj m)).map (θ.app n)

theorem inv_naturality_left (s : Square B B' F G H) {m m' : M} (f : m ⟶ m') (n : N) :
    (B'.toFunctor.map (F.toFunctor.map f)).app (G.toFunctor.obj n) ≫ (s.iso m' n).inv =
      (s.iso m n).inv ≫ H.toFunctor.map ((B.toFunctor.map f).app n) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, s.naturality_left]

theorem inv_naturality_right (s : Square B B' F G H) (m : M) {n n' : N} (g : n ⟶ n') :
    (B'.toFunctor.obj (F.toFunctor.obj m)).map (G.toFunctor.map g) ≫ (s.iso m n').inv =
      (s.iso m n).inv ≫ H.toFunctor.map ((B.toFunctor.obj m).map g) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, s.naturality_right]

theorem inv_leftAction (s : Square B B' F G H) (c : C) (m : M) (n : N) :
    (B'.toFunctor.map (μₗ F.toFunctor c m)).app (G.toFunctor.obj n) ≫ (s.iso (c ⊙ₗ m) n).inv ≫
        H.toFunctor.map (B.leftIso c m n).inv =
      (B'.leftIso c (F.toFunctor.obj m) (G.toFunctor.obj n)).inv ≫ c ⊴ₗ (s.iso m n).inv ≫
        μₗ H.toFunctor c ((B.toFunctor.obj m).obj n) := by
  rw [← cancel_epi (B'.leftIso c (F.toFunctor.obj m) (G.toFunctor.obj n)).hom,
    ← cancel_epi (c ⊴ₗ (s.iso m n).hom), Iso.hom_inv_id_assoc, ← reassoc_of% s.leftAction c m n]
  simp [← Functor.map_comp, ← MonoidalLeftAction.actionHomRight_comp_assoc]

theorem inv_balance (s : Square B B' F G H) (m : M) (d : D) (n : N) :
    (B'.toFunctor.map (μᵣ F.toFunctor m d)).app (G.toFunctor.obj n) ≫ (s.iso (m ⊙ᵣ d) n).inv ≫
        H.toFunctor.map (B.balance m d n).hom =
      (B'.balance (F.toFunctor.obj m) d (G.toFunctor.obj n)).hom ≫
        (B'.toFunctor.obj (F.toFunctor.obj m)).map (μₗ G.toFunctor d n) ≫
          (s.iso m (d ⊙ₗ n)).inv := by
  rw [← cancel_mono (s.iso m (d ⊙ₗ n)).hom]
  simp [s.balance, ← NatTrans.comp_app_assoc, ← Functor.map_comp]

theorem inv_rightAction (s : Square B B' F G H) (m : M) (n : N) (e : E) :
    (s.iso m n).inv ⊵ᵣ e ≫ μᵣ H.toFunctor ((B.toFunctor.obj m).obj n) e ≫
        H.toFunctor.map (B.rightIso m n e).hom =
      (B'.rightIso (F.toFunctor.obj m) (G.toFunctor.obj n) e).hom ≫
        (B'.toFunctor.obj (F.toFunctor.obj m)).map (μᵣ G.toFunctor n e) ≫
          (s.iso m (n ⊙ᵣ e)).inv := by
  rw [← cancel_mono (s.iso m (n ⊙ᵣ e)).hom]
  simp [s.rightAction, ← MonoidalRightAction.comp_actionHomLeft_assoc]

variable {M'' : Type u₁₀} [Category.{v} M''] [Preadditive M''] [Linear k M'']
  [MonoidalLeftAction C M''] [MonoidalRightAction D M''] [BimoduleCategory k C D M'']
  {N'' : Type u₁₁} [Category.{v} N''] [Preadditive N''] [Linear k N'']
  [MonoidalLeftAction D N''] [MonoidalRightAction E N''] [BimoduleCategory k D E N'']
  {P'' : Type u₁₂} [Category.{v} P''] [Preadditive P''] [Linear k P'']
  [MonoidalLeftAction C P''] [MonoidalRightAction E P''] [BimoduleCategory k C E P'']
  {B'' : BimoduleBalancedFunctor k C D E M'' N'' P''}
  {F' F'₁ : BimoduleFunctor k C D M' M''} {G' G'₁ : BimoduleFunctor k D E N' N''}
  {H' H'₁ : BimoduleFunctor k C E P' P''}

/-- Pasting of squares. -/
def comp (s : Square B B' F G H) (t : Square B' B'' F' G' H') :
    Square B B'' (F.comp F') (G.comp G') (H.comp H') where
  iso m n := H'.toFunctor.mapIso (s.iso m n) ≪≫ t.iso (F.toFunctor.obj m) (G.toFunctor.obj n)
  naturality_left {m m'} f n := by
    change H'.toFunctor.map (H.toFunctor.map _) ≫ H'.toFunctor.map _ ≫
        (t.iso (F.toFunctor.obj m') (G.toFunctor.obj n)).hom =
      (H'.toFunctor.map _ ≫ (t.iso (F.toFunctor.obj m) (G.toFunctor.obj n)).hom) ≫
        (B''.toFunctor.map (F'.toFunctor.map (F.toFunctor.map f))).app
          (G'.toFunctor.obj (G.toFunctor.obj n))
    rw [← Functor.map_comp_assoc, s.naturality_left, Functor.map_comp_assoc, t.naturality_left,
      Category.assoc]
  naturality_right m {n n'} g := by
    change H'.toFunctor.map (H.toFunctor.map _) ≫ H'.toFunctor.map _ ≫
        (t.iso (F.toFunctor.obj m) (G.toFunctor.obj n')).hom =
      (H'.toFunctor.map _ ≫ (t.iso (F.toFunctor.obj m) (G.toFunctor.obj n)).hom) ≫
        (B''.toFunctor.obj (F'.toFunctor.obj (F.toFunctor.obj m))).map
          (G'.toFunctor.map (G.toFunctor.map g))
    rw [← Functor.map_comp_assoc, s.naturality_right, Functor.map_comp_assoc, t.naturality_right,
      Category.assoc]
  balance m d n := by
    change H'.toFunctor.map (H.toFunctor.map _) ≫ H'.toFunctor.map _ ≫ _ =
      (H'.toFunctor.map _ ≫ _) ≫
        (B''.toFunctor.map (F'.toFunctor.map (δᵣ F.toFunctor m d) ≫
          δᵣ F'.toFunctor (F.toFunctor.obj m) d)).app (G'.toFunctor.obj (G.toFunctor.obj n)) ≫
        (B''.balance (F'.toFunctor.obj (F.toFunctor.obj m)) d
          (G'.toFunctor.obj (G.toFunctor.obj n))).hom ≫
        (B''.toFunctor.obj (F'.toFunctor.obj (F.toFunctor.obj m))).map
            (μₗ G'.toFunctor d (G.toFunctor.obj n) ≫
          G'.toFunctor.map (μₗ G.toFunctor d n))
    rw [← Functor.map_comp_assoc, s.balance]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [t.naturality_right, reassoc_of% t.balance, reassoc_of% t.naturality_left]
  leftAction c m n := by
    change (μₗ H'.toFunctor c _ ≫ H'.toFunctor.map (μₗ H.toFunctor c _)) ≫
        H'.toFunctor.map (H.toFunctor.map _) ≫ H'.toFunctor.map _ ≫ _ =
      c ⊴ₗ (H'.toFunctor.map _ ≫ (t.iso (F.toFunctor.obj m) (G.toFunctor.obj n)).hom) ≫
        (B''.leftIso c (F'.toFunctor.obj (F.toFunctor.obj m))
          (G'.toFunctor.obj (G.toFunctor.obj n))).hom ≫
        (B''.toFunctor.map (μₗ F'.toFunctor c (F.toFunctor.obj m) ≫
          F'.toFunctor.map (μₗ F.toFunctor c m))).app (G'.toFunctor.obj (G.toFunctor.obj n))
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, s.leftAction]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc,
      MonoidalLeftAction.actionHomRight_comp]
    rw [← μₗ_naturality_right_assoc, t.naturality_left, reassoc_of% t.leftAction]
  rightAction m n e := by
    change (μᵣ H'.toFunctor _ e ≫ H'.toFunctor.map (μᵣ H.toFunctor _ e)) ≫
        H'.toFunctor.map (H.toFunctor.map _) ≫ H'.toFunctor.map _ ≫ _ =
      (H'.toFunctor.map _ ≫ (t.iso (F.toFunctor.obj m) (G.toFunctor.obj n)).hom) ⊵ᵣ e ≫
        (B''.rightIso (F'.toFunctor.obj (F.toFunctor.obj m))
          (G'.toFunctor.obj (G.toFunctor.obj n)) e).hom ≫
        (B''.toFunctor.obj (F'.toFunctor.obj (F.toFunctor.obj m))).map
            (μᵣ G'.toFunctor (G.toFunctor.obj n) e ≫
          G'.toFunctor.map (μᵣ G.toFunctor n e))
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, s.rightAction]
    simp only [Functor.map_comp, Category.assoc, MonoidalRightAction.comp_actionHomLeft]
    rw [← μᵣ_naturality_left_assoc, t.naturality_right, reassoc_of% t.rightAction]

/-- A transformation of squares whiskered by a square on the left. -/
theorem IsTransformation.whiskerLeft (s : Square B B' F G H) {t : Square B' B'' F' G' H'}
    {t₁ : Square B' B'' F'₁ G'₁ H'₁} {η : F'.toFunctor ⟶ F'₁.toFunctor}
    {θ : G'.toFunctor ⟶ G'₁.toFunctor} {ζ : H'.toFunctor ⟶ H'₁.toFunctor}
    (h : IsTransformation t t₁ η θ ζ) :
    IsTransformation (s.comp t) (s.comp t₁) (Functor.whiskerLeft F.toFunctor η)
      (Functor.whiskerLeft G.toFunctor θ) (Functor.whiskerLeft H.toFunctor ζ) := fun m n ↦ by
  change ζ.app _ ≫ H'₁.toFunctor.map _ ≫
      (t₁.iso (F.toFunctor.obj m) (G.toFunctor.obj n)).hom =
    (H'.toFunctor.map _ ≫ (t.iso (F.toFunctor.obj m) (G.toFunctor.obj n)).hom) ≫
      (B''.toFunctor.map (η.app (F.toFunctor.obj m))).app (G'.toFunctor.obj (G.toFunctor.obj n)) ≫
        (B''.toFunctor.obj (F'₁.toFunctor.obj (F.toFunctor.obj m))).map
          (θ.app (G.toFunctor.obj n))
  rw [← NatTrans.naturality_assoc, h, Category.assoc]

/-- A transformation of squares whiskered by a square on the right. -/
theorem IsTransformation.whiskerRight {s : Square B B' F G H} {s₁ : Square B B' F₁ G₁ H₁}
    {η : F.toFunctor ⟶ F₁.toFunctor} {θ : G.toFunctor ⟶ G₁.toFunctor}
    {ζ : H.toFunctor ⟶ H₁.toFunctor} (h : IsTransformation s s₁ η θ ζ)
    (t : Square B' B'' F' G' H') :
    IsTransformation (s.comp t) (s₁.comp t) (Functor.whiskerRight η F'.toFunctor)
      (Functor.whiskerRight θ G'.toFunctor) (Functor.whiskerRight ζ H'.toFunctor) := fun m n ↦ by
  change H'.toFunctor.map (ζ.app _) ≫ H'.toFunctor.map _ ≫
      (t.iso (F₁.toFunctor.obj m) (G₁.toFunctor.obj n)).hom =
    (H'.toFunctor.map _ ≫ (t.iso (F.toFunctor.obj m) (G.toFunctor.obj n)).hom) ≫
      (B''.toFunctor.map (F'.toFunctor.map (η.app m))).app
          (G'.toFunctor.obj (G.toFunctor.obj n)) ≫
        (B''.toFunctor.obj (F'.toFunctor.obj (F₁.toFunctor.obj m))).map
          (G'.toFunctor.map (θ.app n))
  rw [← Functor.map_comp_assoc, h]
  simp only [Functor.map_comp, Category.assoc]
  rw [t.naturality_right, reassoc_of% t.naturality_left]

/-- The square from a balanced functor carried to other categories back to it. -/
def collapse (B : BimoduleBalancedFunctor k C D E M N P) (I : BimoduleFunctor k C D M' M)
    (J : BimoduleFunctor k D E N' N) (S : BimoduleFunctor k C E P P')
    (S' : BimoduleFunctor k C E P' P) (e : S.comp S' ≅ BimoduleFunctor.id k C E P) :
    Square ((B.pullback I J).postcomp S) B I J S' :=
  let ε (x : P) : S'.toFunctor.obj (S.toFunctor.obj x) ≅ x :=
    { hom := e.hom.toNatTrans.app x
      inv := e.inv.toNatTrans.app x
      hom_inv_id := congrArg (fun t ↦ (BimoduleTransformation.toNatTrans t).app x) e.hom_inv_id
      inv_hom_id := congrArg (fun t ↦ (BimoduleTransformation.toNatTrans t).app x) e.inv_hom_id }
  have hε : ∀ {x y : P} (f : x ⟶ y),
      S'.toFunctor.map (S.toFunctor.map f) ≫ (ε y).hom = (ε x).hom ≫ f :=
    fun f ↦ e.hom.toNatTrans.naturality f
  have hεl : ∀ (c : C) (x : P), μₗ S'.toFunctor c (S.toFunctor.obj x) ≫
      S'.toFunctor.map (μₗ S.toFunctor c x) ≫ (ε (c ⊙ₗ x)).hom = c ⊴ₗ (ε x).hom :=
    fun c x ↦ (Category.assoc _ _ _).symm.trans
      ((e.hom.left_comm c x).trans (Category.comp_id _))
  have hεr : ∀ (x : P) (a : E), μᵣ S'.toFunctor (S.toFunctor.obj x) a ≫
      S'.toFunctor.map (μᵣ S.toFunctor x a) ≫ (ε (x ⊙ᵣ a)).hom = (ε x).hom ⊵ᵣ a :=
    fun x a ↦ (Category.assoc _ _ _).symm.trans
      ((e.hom.right_comm x a).trans (Category.comp_id _))
  { iso := fun m n ↦ ε ((B.toFunctor.obj (I.toFunctor.obj m)).obj (J.toFunctor.obj n))
    naturality_left := fun f n ↦ hε _
    naturality_right := fun m _ _ g ↦ hε _
    balance := fun m d n ↦ hε _
    leftAction := fun c m n ↦ by
      change μₗ S'.toFunctor c _ ≫ S'.toFunctor.map (μₗ S.toFunctor c _ ≫ S.toFunctor.map
          ((B.leftIso c (I.toFunctor.obj m) (J.toFunctor.obj n)).hom ≫
            (B.toFunctor.map (μₗ I.toFunctor c m)).app (J.toFunctor.obj n))) ≫
          (ε ((B.toFunctor.obj (I.toFunctor.obj (c ⊙ₗ m))).obj (J.toFunctor.obj n))).hom =
        c ⊴ₗ (ε ((B.toFunctor.obj (I.toFunctor.obj m)).obj (J.toFunctor.obj n))).hom ≫ _
      rw [Functor.map_comp, Category.assoc, hε, reassoc_of% hεl]
    rightAction := fun m n a ↦ by
      change μᵣ S'.toFunctor _ a ≫ S'.toFunctor.map (μᵣ S.toFunctor _ a ≫ S.toFunctor.map
          ((B.rightIso (I.toFunctor.obj m) (J.toFunctor.obj n) a).hom ≫
            (B.toFunctor.obj (I.toFunctor.obj m)).map (μᵣ J.toFunctor n a))) ≫
          (ε ((B.toFunctor.obj (I.toFunctor.obj m)).obj (J.toFunctor.obj (n ⊙ᵣ a)))).hom =
        (ε ((B.toFunctor.obj (I.toFunctor.obj m)).obj (J.toFunctor.obj n))).hom ⊵ᵣ a ≫ _
      rw [Functor.map_comp, Category.assoc, hε, reassoc_of% hεr] }

/-- The square from a balanced functor to the one carried to other categories. -/
def expand (B : BimoduleBalancedFunctor k C D E M N P) (I : BimoduleFunctor k C D M' M)
    (J : BimoduleFunctor k D E N' N) (S : BimoduleFunctor k C E P P')
    (I' : BimoduleFunctor k C D M M') (J' : BimoduleFunctor k D E N N')
    (a : I'.comp I ≅ BimoduleFunctor.id k C D M) (b : J'.comp J ≅ BimoduleFunctor.id k D E N) :
    Square B ((B.pullback I J).postcomp S) I' J' S :=
  let α (m : M) : m ≅ I.toFunctor.obj (I'.toFunctor.obj m) :=
    { hom := a.inv.toNatTrans.app m
      inv := a.hom.toNatTrans.app m
      hom_inv_id := congrArg (fun t ↦ (BimoduleTransformation.toNatTrans t).app m) a.inv_hom_id
      inv_hom_id := congrArg (fun t ↦ (BimoduleTransformation.toNatTrans t).app m) a.hom_inv_id }
  let β (n : N) : n ≅ J.toFunctor.obj (J'.toFunctor.obj n) :=
    { hom := b.inv.toNatTrans.app n
      inv := b.hom.toNatTrans.app n
      hom_inv_id := congrArg (fun t ↦ (BimoduleTransformation.toNatTrans t).app n) b.inv_hom_id
      inv_hom_id := congrArg (fun t ↦ (BimoduleTransformation.toNatTrans t).app n) b.hom_inv_id }
  have hα : ∀ {m m' : M} (f : m ⟶ m'),
      f ≫ (α m').hom = (α m).hom ≫ I.toFunctor.map (I'.toFunctor.map f) :=
    fun f ↦ a.inv.toNatTrans.naturality f
  have hβ : ∀ {n n' : N} (g : n ⟶ n'),
      g ≫ (β n').hom = (β n).hom ≫ J.toFunctor.map (J'.toFunctor.map g) :=
    fun g ↦ b.inv.toNatTrans.naturality g
  have hαl : ∀ (c : C) (m : M), (α (c ⊙ₗ m)).hom =
      c ⊴ₗ (α m).hom ≫ μₗ I.toFunctor c _ ≫ I.toFunctor.map (μₗ I'.toFunctor c m) :=
    fun c m ↦ (Category.id_comp _).symm.trans (a.inv.left_comm c m)
  have hαr : ∀ (m : M) (d : D), (α (m ⊙ᵣ d)).hom =
      (α m).hom ⊵ᵣ d ≫ μᵣ I.toFunctor _ d ≫ I.toFunctor.map (μᵣ I'.toFunctor m d) :=
    fun m d ↦ (Category.id_comp _).symm.trans (a.inv.right_comm m d)
  have hβl : ∀ (d : D) (n : N), (β (d ⊙ₗ n)).hom =
      d ⊴ₗ (β n).hom ≫ μₗ J.toFunctor d _ ≫ J.toFunctor.map (μₗ J'.toFunctor d n) :=
    fun d n ↦ (Category.id_comp _).symm.trans (b.inv.left_comm d n)
  have hβr : ∀ (n : N) (e : E), (β (n ⊙ᵣ e)).hom =
      (β n).hom ⊵ᵣ e ≫ μᵣ J.toFunctor _ e ≫ J.toFunctor.map (μᵣ J'.toFunctor n e) :=
    fun n e ↦ (Category.id_comp _).symm.trans (b.inv.right_comm n e)
  let q (m : M) (n : N) : (B.toFunctor.obj m).obj n ≅
      (B.toFunctor.obj (I.toFunctor.obj (I'.toFunctor.obj m))).obj
        (J.toFunctor.obj (J'.toFunctor.obj n)) :=
    (B.toFunctor.mapIso (α m)).app n ≪≫
      (B.toFunctor.obj (I.toFunctor.obj (I'.toFunctor.obj m))).mapIso (β n)
  { iso := fun m n ↦ S.toFunctor.mapIso (q m n)
    naturality_left := fun {m m'} f n ↦ by
      change S.toFunctor.map _ ≫ S.toFunctor.map (q m' n).hom =
        S.toFunctor.map (q m n).hom ≫ S.toFunctor.map
        ((B.toFunctor.map (I.toFunctor.map (I'.toFunctor.map f))).app _)
      simp only [q, ← Functor.map_comp, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
        Category.assoc]
      rw [NatTrans.naturality, ← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc,
        ← Functor.map_comp, ← Functor.map_comp, hα]
    naturality_right := fun m {n n'} g ↦ by
      change S.toFunctor.map _ ≫ S.toFunctor.map (q m n').hom =
        S.toFunctor.map (q m n).hom ≫ S.toFunctor.map
        ((B.toFunctor.obj (I.toFunctor.obj (I'.toFunctor.obj m))).map
            (J.toFunctor.map (J'.toFunctor.map g)))
      simp only [q, ← Functor.map_comp, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
        Category.assoc]
      rw [NatTrans.naturality_assoc, ← Functor.map_comp, hβ]
    balance := fun m d n ↦ by
      change S.toFunctor.map _ ≫ S.toFunctor.map (q m (d ⊙ₗ n)).hom =
        S.toFunctor.map (q (m ⊙ᵣ d) n).hom ≫
        S.toFunctor.map ((B.toFunctor.map (I.toFunctor.map (δᵣ I'.toFunctor m d))).app
          (J.toFunctor.obj (J'.toFunctor.obj n))) ≫
        S.toFunctor.map ((B.toFunctor.map (δᵣ I.toFunctor _ d)).app _ ≫
          (B.balance _ d _).hom ≫ (B.toFunctor.obj _).map (μₗ J.toFunctor d _)) ≫
        S.toFunctor.map ((B.toFunctor.obj _).map (J.toFunctor.map (μₗ J'.toFunctor d n)))
      simp only [q, ← Functor.map_comp, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
        Category.assoc]
      refine congrArg S.toFunctor.map ?_
      rw [hαr, hβl]
      simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
      rw [← reassoc_of% B.balance_naturality_left,
        ← reassoc_of% (B.balance_naturality_right (I.toFunctor.obj (I'.toFunctor.obj m)) d
          (β n).hom)]
      refine congrArg (_ ≫ ·) ?_
      simp only [NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
      simp [← Functor.map_comp_assoc]
    leftAction := fun c m n ↦ by
      change μₗ S.toFunctor c _ ≫ S.toFunctor.map _ ≫ S.toFunctor.map (q (c ⊙ₗ m) n).hom =
        c ⊴ₗ S.toFunctor.map (q m n).hom ≫
          (μₗ S.toFunctor c _ ≫ S.toFunctor.map ((B.leftIso c _ _).hom ≫
            (B.toFunctor.map (μₗ I.toFunctor c _)).app _)) ≫
          S.toFunctor.map ((B.toFunctor.map (I.toFunctor.map (μₗ I'.toFunctor c m))).app
            (J.toFunctor.obj (J'.toFunctor.obj n)))
      rw [Category.assoc, μₗ_naturality_right_assoc]
      simp only [q, ← Functor.map_comp, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
        Category.assoc]
      refine congrArg (fun t ↦ _ ≫ S.toFunctor.map t) ?_
      rw [hαl]
      simp only [Functor.map_comp, NatTrans.comp_app, MonoidalLeftAction.actionHomRight_comp,
        Category.assoc]
      rw [reassoc_of% B.leftIso_naturality_right, reassoc_of% B.leftIso_naturality_middle]
      simp only [NatTrans.naturality, NatTrans.naturality_assoc]
    rightAction := fun m n e ↦ by
      change μᵣ S.toFunctor _ e ≫ S.toFunctor.map _ ≫ S.toFunctor.map (q m (n ⊙ᵣ e)).hom =
        S.toFunctor.map (q m n).hom ⊵ᵣ e ≫
          (μᵣ S.toFunctor _ e ≫ S.toFunctor.map ((B.rightIso _ _ e).hom ≫
            (B.toFunctor.obj _).map (μᵣ J.toFunctor _ e))) ≫
          S.toFunctor.map ((B.toFunctor.obj (I.toFunctor.obj (I'.toFunctor.obj m))).map
            (J.toFunctor.map (μᵣ J'.toFunctor n e)))
      rw [Category.assoc, μᵣ_naturality_left_assoc]
      simp only [q, ← Functor.map_comp, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
        Category.assoc]
      refine congrArg (fun t ↦ _ ≫ S.toFunctor.map t) ?_
      rw [hβr]
      simp only [Functor.map_comp, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
      rw [reassoc_of% B.rightIso_naturality_middle, reassoc_of% B.rightIso_naturality_left] }

end Square

end BimoduleBalancedFunctor

section Code

variable {k : Type w} [Field k] {C D E : FiniteTensorCat.{w, w, u} k}
  {M M' : FiniteBimoduleCat.{w, w, u} k C.carrier D.carrier}
  {N N' : FiniteBimoduleCat.{w, w, u} k D.carrier E.carrier}
  {R R' : FiniteBimoduleCat.{w, w, u} k C.carrier E.carrier}
  {B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier}
  {B' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier R'.carrier}
  {F F₁ : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier}
  {G G₁ : BimoduleFunctor k D.carrier E.carrier N.carrier N'.carrier}
  {H H₁ : BimoduleFunctor k C.carrier E.carrier R.carrier R'.carrier}

/-- The square of a horizontal composite, over the codes of the tensor categories. -/
def BimoduleFunctor.HorizontalComposite.decodedSquare
    (h : BimoduleFunctor.HorizontalComposite B B' F G H) :
    BimoduleBalancedFunctor.Square B.decoded B'.decoded
      ((BimoduleFunctor.restrict C.decode D.decode C.isRightExactLinear_decode
        D.isRightExactLinear_decode).obj F)
      ((BimoduleFunctor.restrict D.decode E.decode D.isRightExactLinear_decode
        E.isRightExactLinear_decode).obj G)
      ((BimoduleFunctor.restrict C.decode E.decode C.isRightExactLinear_decode
        E.isRightExactLinear_decode).obj H) where
  iso := h.iso
  naturality_left := h.naturality_left
  naturality_right := h.naturality_right
  balance m d n := h.balance m (D.decode.obj d) n
  leftAction c m n := h.leftAction (C.decode.obj c) m n
  rightAction m n e := h.rightAction m n (E.decode.obj e)

/-- The square of codes of a horizontal composite. -/
def BimoduleFunctor.HorizontalComposite.codedSquare
    (h : BimoduleFunctor.HorizontalComposite B B' F G H) :
    BimoduleBalancedFunctor.Square B.coded B'.coded ((M.codeMap M').obj F) ((N.codeMap N').obj G)
      ((R.codeMap R').obj H) :=
  ((BimoduleBalancedFunctor.Square.collapse B.decoded M.decode N.decode R.encode R.decode
      (BimoduleFunctor.nonempty_ofEquivalence_comp_iso (k := k)
        R.codeEquivalence.symm).1.some).comp h.decodedSquare).comp
    (BimoduleBalancedFunctor.Square.expand B'.decoded M'.decode N'.decode R'.encode M'.encode
      N'.encode
      (BimoduleFunctor.nonempty_ofEquivalence_comp_iso (k := k) M'.codeEquivalence.symm).1.some
      (BimoduleFunctor.nonempty_ofEquivalence_comp_iso (k := k) N'.codeEquivalence.symm).1.some)

/-- A horizontal transformation is a transformation of the squares of codes. -/
theorem BimoduleFunctor.HorizontalComposite.IsHorizontalTransformation.coded
    {h : BimoduleFunctor.HorizontalComposite B B' F G H}
    {h₁ : BimoduleFunctor.HorizontalComposite B B' F₁ G₁ H₁} {η : F ⟶ F₁} {θ : G ⟶ G₁}
    {ζ : H ⟶ H₁} (ht : h.IsHorizontalTransformation h₁ η θ ζ) :
    h.codedSquare.IsTransformation h₁.codedSquare ((M.codeMap M').map η).toNatTrans
      ((N.codeMap N').map θ).toNatTrans ((R.codeMap R').map ζ).toNatTrans :=
  BimoduleBalancedFunctor.Square.IsTransformation.whiskerRight
    (BimoduleBalancedFunctor.Square.IsTransformation.whiskerLeft _
      (t := h.decodedSquare) (t₁ := h₁.decodedSquare) (η := η.toNatTrans) (θ := θ.toNatTrans)
      (ζ := ζ.toNatTrans) ht) _

end Code

end Canon

end
