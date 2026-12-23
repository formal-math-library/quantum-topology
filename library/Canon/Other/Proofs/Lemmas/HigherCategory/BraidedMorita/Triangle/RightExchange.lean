import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition

/-!
# Commutation of an element paired from crossed elements

Let `e` in a `D`-`T`-bimodule and `f` in a `T`-`D`-bimodule commute with objects of `D` through
monoidal functors `fst` and `snd` into `T`, and let `mid` be a third functor, reversing tensor
products, which on `f` agrees with `fst` and on `e` with `snd`. The element paired from `e` and
`f` then commutes with every object of `D`, multiplicatively.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v u u₁ u₂ u₃ u₄

/-- Two monoidal functors and one functor reversing tensor products, whose values commute. -/
structure CrossingFrame (D : Type u₁) [Category.{v} D] [MonoidalCategory D]
    (T : Type u₂) [Category.{v} T] [MonoidalCategory T] where
  /-- The functor through which `D` is moved past the first element. -/
  fst : D ⥤ T
  [fstMonoidal : fst.Monoidal]
  /-- The functor through which `D` is moved past the second element. -/
  snd : D ⥤ T
  [sndMonoidal : snd.Monoidal]
  /-- The functor agreeing with each of the others on one element. -/
  mid : D ⥤ T
  /-- It reverses tensor products. -/
  midMul (x y : D) : mid.obj y ⊗ mid.obj x ≅ mid.obj (x ⊗ y)
  /-- Values of the first and of the second functor commute. -/
  fstSnd (x y : D) : fst.obj x ⊗ snd.obj y ≅ snd.obj y ⊗ fst.obj x
  /-- Values of the first and of the third functor commute. -/
  fstMid (x y : D) : fst.obj x ⊗ mid.obj y ≅ mid.obj y ⊗ fst.obj x
  /-- Values of the second and of the third functor commute. -/
  sndMid (y x : D) : snd.obj y ⊗ mid.obj x ≅ mid.obj x ⊗ snd.obj y

instance {D : Type u₁} [Category.{v} D] [MonoidalCategory D] {T : Type u₂} [Category.{v} T]
    [MonoidalCategory T] (F : CrossingFrame D T) : F.fst.Monoidal :=
  F.fstMonoidal

instance {D : Type u₁} [Category.{v} D] [MonoidalCategory D] {T : Type u₂} [Category.{v} T]
    [MonoidalCategory T] (F : CrossingFrame D T) : F.snd.Monoidal :=
  F.sndMonoidal

/-- The bookkeeping for the commutation of a product: left and right translations `L`, `R` slide
past the two agreements `H` and `G`. -/
theorem commutation_algebra {K : Type u} [Category.{v} K]
    {xyz xyz' xz xz' xl xl' xm xm' xr xr' zl zm zm' zr zr' zy zy' : K}
    {o₁ o₂ o₃ p q p' n : K}
    {L₀ : xyz ≅ o₁} {R₀ : xyz' ≅ o₂} {μ₁ : o₁ ≅ xl'} {μ₂ : o₂ ≅ zr'}
    {h₀ : o₁ ≅ o₃} {g₀ : o₂ ≅ o₃}
    {A : xyz ≅ xz} {A' : xyz' ≅ zy} {cL : xz ≅ xl} {L₁ : xl ≅ xl'}
    {cR : zy ≅ zr} {R₃ : zr ≅ zr'}
    {M : zy' ≅ xz'} {cR' : xz' ≅ xr} {L₃ : xr ≅ xr'} {cL' : zy' ≅ zl} {R₁ : zl ≅ xr'}
    {ch : xl ≅ xm} {L₂ : xm ≅ xm'} {H₁ : xl' ≅ xm'}
    {cg : zr ≅ zm} {R₂ : zm ≅ zm'} {G₁ : zr' ≅ zm'}
    {cg' : xr ≅ xm} {κ : xr' ≅ p} {G₂ : p ≅ q} {κ₁ : xm' ≅ q}
    {ch' : zl ≅ zm} {H₂ : p ≅ p'} {κ₂ : p' ≅ zm'}
    {H₃ : q ≅ n} {G₃ : p' ≅ n} {m : n ≅ o₃}
    (e₁ : L₀ ≪≫ μ₁ = A ≪≫ cL ≪≫ L₁) (e₂ : R₀ ≪≫ μ₂ = A' ≪≫ cR ≪≫ R₃)
    (e₃ : M ≪≫ cR' ≪≫ L₃ = cL' ≪≫ R₁) (e₄ : ch ≪≫ L₂ = L₁ ≪≫ H₁)
    (e₅ : cg ≪≫ R₂ = R₃ ≪≫ G₁) (e₆ : cg' ≪≫ L₂ = L₃ ≪≫ κ ≪≫ G₂ ≪≫ κ₁.symm)
    (e₇ : ch' ≪≫ R₂ = R₁ ≪≫ κ ≪≫ H₂ ≪≫ κ₂)
    (e₈ : h₀ = μ₁ ≪≫ H₁ ≪≫ κ₁ ≪≫ H₃ ≪≫ m)
    (e₉ : g₀ = μ₂ ≪≫ G₁ ≪≫ κ₂.symm ≪≫ G₃ ≪≫ m)
    (e₀ : G₂ ≪≫ H₃ = H₂ ≪≫ G₃)
    {U : xz ≅ xz'} {V : zy' ≅ zy}
    (eU : U = cL ≪≫ ch ≪≫ cg'.symm ≪≫ cR'.symm) (eV : V = cL' ≪≫ ch' ≪≫ cg.symm ≪≫ cR.symm) :
    (L₀ ≪≫ h₀ ≪≫ g₀.symm ≪≫ R₀.symm) ≪≫ A' =
      A ≪≫ U ≪≫ M.symm ≪≫ V := by
  subst e₈ e₉ eU eV
  have f₁ : L₀ = A ≪≫ cL ≪≫ L₁ ≪≫ μ₁.symm := by simpa using congrArg (· ≪≫ μ₁.symm) e₁
  have f₂ : R₀ = A' ≪≫ cR ≪≫ R₃ ≪≫ μ₂.symm := by simpa using congrArg (· ≪≫ μ₂.symm) e₂
  have f₃ : cR' = M.symm ≪≫ cL' ≪≫ R₁ ≪≫ L₃.symm := by
    simpa using congrArg (fun i ↦ M.symm ≪≫ i ≪≫ L₃.symm) e₃
  have f₄ : ch = L₁ ≪≫ H₁ ≪≫ L₂.symm := by simpa using congrArg (· ≪≫ L₂.symm) e₄
  have f₅ : cg = R₃ ≪≫ G₁ ≪≫ R₂.symm := by simpa using congrArg (· ≪≫ R₂.symm) e₅
  have f₆ : cg' = L₃ ≪≫ κ ≪≫ G₂ ≪≫ κ₁.symm ≪≫ L₂.symm := by
    simpa using congrArg (· ≪≫ L₂.symm) e₆
  have f₇ : ch' = R₁ ≪≫ κ ≪≫ H₂ ≪≫ κ₂ ≪≫ R₂.symm := by
    simpa using congrArg (· ≪≫ R₂.symm) e₇
  have f₀ : G₂.inv ≫ H₂.hom = H₃.hom ≫ G₃.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (congrArg Iso.hom e₀).symm
  subst f₁ f₂ f₃ f₄ f₅ f₆ f₇
  ext
  simp [reassoc_of% f₀]

namespace CrossingFrame

variable {D : Type u₁} [Category.{v} D] [MonoidalCategory D]
  {T : Type u₂} [Category.{v} T] [MonoidalCategory T] (F : CrossingFrame D T)

section

variable {M : Type u₃} [Category.{v} M] [MonoidalLeftAction D M] [MonoidalRightAction T M]
  (χ : ∀ (x : D) (m : M) (t : T), (x ⊙ₗ m) ⊙ᵣ t ≅ x ⊙ₗ (m ⊙ᵣ t))

/-- An element of a category with commuting actions of `D` and `T`, moved past `D` by the first
functor, on which the second and the third functor agree, compatibly with tensor products and
with each other. -/
structure Left (e : M) where
  /-- Moving an object of `D` past the element. -/
  move (x : D) : x ⊙ₗ e ≅ e ⊙ᵣ F.fst.obj x
  move_natural {x y : D} (g : x ⟶ y) :
    g ⊵ₗ e ≫ (move y).hom = (move x).hom ≫ e ⊴ᵣ F.fst.map g
  move_tensor (x y : D) :
    (move (x ⊗ y)).hom ≫ e ⊴ᵣ δ F.fst x y ≫ (αᵣ e (F.fst.obj x) (F.fst.obj y)).hom =
      (αₗ x y e).hom ≫ x ⊴ₗ (move y).hom ≫
        (χ x e (F.fst.obj y)).inv ≫ (move x).hom ⊵ᵣ F.fst.obj y
  /-- The second and the third functor agree on the element. -/
  agree (x : D) : e ⊙ᵣ F.snd.obj x ≅ e ⊙ᵣ F.mid.obj x
  agree_natural {x y : D} (g : x ⟶ y) :
    e ⊴ᵣ F.snd.map g ≫ (agree y).hom = (agree x).hom ≫ e ⊴ᵣ F.mid.map g
  agree_tensor (x y : D) :
    (agree (x ⊗ y)).hom = e ⊴ᵣ δ F.snd x y ≫ (αᵣ e (F.snd.obj x) (F.snd.obj y)).hom ≫
      (agree x).hom ⊵ᵣ F.snd.obj y ≫ (αᵣ e (F.mid.obj x) (F.snd.obj y)).inv ≫
        e ⊴ᵣ (F.sndMid y x).inv ≫ (αᵣ e (F.snd.obj y) (F.mid.obj x)).hom ≫
          (agree y).hom ⊵ᵣ F.mid.obj x ≫ (αᵣ e (F.mid.obj y) (F.mid.obj x)).inv ≫
            e ⊴ᵣ (F.midMul x y).hom
  move_agree (x y : D) :
    x ⊴ₗ (agree y).hom ≫ (χ x e (F.mid.obj y)).inv ≫
        (move x).hom ⊵ᵣ F.mid.obj y ≫ (αᵣ e (F.fst.obj x) (F.mid.obj y)).inv =
      (χ x e (F.snd.obj y)).inv ≫ (move x).hom ⊵ᵣ F.snd.obj y ≫
        (αᵣ e (F.fst.obj x) (F.snd.obj y)).inv ≫ e ⊴ᵣ (F.fstSnd x y).hom ≫
          (αᵣ e (F.snd.obj y) (F.fst.obj x)).hom ≫ (agree y).hom ⊵ᵣ F.fst.obj x ≫
            (αᵣ e (F.mid.obj y) (F.fst.obj x)).inv ≫ e ⊴ᵣ (F.fstMid x y).inv

end

variable {N : Type u₄} [Category.{v} N] [MonoidalLeftAction T N] [MonoidalRightAction D N]
  (χ : ∀ (t : T) (n : N) (y : D), (t ⊙ₗ n) ⊙ᵣ y ≅ t ⊙ₗ (n ⊙ᵣ y))

/-- An element of a category with commuting actions of `T` and `D`, moved past `D` by the second
functor, on which the first and the third functor agree, compatibly with tensor products and
with each other. -/
structure Right (f : N) where
  /-- Moving an object of `D` past the element. -/
  move (x : D) : F.snd.obj x ⊙ₗ f ≅ f ⊙ᵣ x
  move_natural {x y : D} (g : x ⟶ y) :
    F.snd.map g ⊵ₗ f ≫ (move y).hom = (move x).hom ≫ f ⊴ᵣ g
  move_tensor (x y : D) :
    (move (x ⊗ y)).hom ≫ (αᵣ f x y).hom =
      δ F.snd x y ⊵ₗ f ≫ (αₗ (F.snd.obj x) (F.snd.obj y) f).hom ≫
        F.snd.obj x ⊴ₗ (move y).hom ≫ (χ (F.snd.obj x) f y).inv ≫
          (move x).hom ⊵ᵣ y
  /-- The first and the third functor agree on the element. -/
  agree (x : D) : F.fst.obj x ⊙ₗ f ≅ F.mid.obj x ⊙ₗ f
  agree_natural {x y : D} (g : x ⟶ y) :
    F.fst.map g ⊵ₗ f ≫ (agree y).hom = (agree x).hom ≫ F.mid.map g ⊵ₗ f
  agree_tensor (x y : D) :
    (agree (x ⊗ y)).hom = δ F.fst x y ⊵ₗ f ≫ (αₗ (F.fst.obj x) (F.fst.obj y) f).hom ≫
      F.fst.obj x ⊴ₗ (agree y).hom ≫ (αₗ (F.fst.obj x) (F.mid.obj y) f).inv ≫
        (F.fstMid x y).hom ⊵ₗ f ≫ (αₗ (F.mid.obj y) (F.fst.obj x) f).hom ≫
          F.mid.obj y ⊴ₗ (agree x).hom ≫ (αₗ (F.mid.obj y) (F.mid.obj x) f).inv ≫
            (F.midMul x y).hom ⊵ₗ f
  move_agree (x y : D) :
    (agree x).hom ⊵ᵣ y ≫ (χ (F.mid.obj x) f y).hom ≫
        F.mid.obj x ⊴ₗ (move y).inv ≫ (αₗ (F.mid.obj x) (F.snd.obj y) f).inv =
      (χ (F.fst.obj x) f y).hom ≫ F.fst.obj x ⊴ₗ (move y).inv ≫
        (αₗ (F.fst.obj x) (F.snd.obj y) f).inv ≫ (F.fstSnd x y).hom ⊵ₗ f ≫
          (αₗ (F.snd.obj y) (F.fst.obj x) f).hom ≫ F.snd.obj y ⊴ₗ (agree x).hom ≫
            (αₗ (F.snd.obj y) (F.mid.obj x) f).inv ≫ (F.sndMid y x).hom ⊵ₗ f

end CrossingFrame

section

variable {k : Type w} [CommRing k]
  {D : Type u₁} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {T : Type u₂} [Category.{v} T] [MonoidalCategory T] [Preadditive T] [Linear k T]
  {M : Type u₃} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction D M] [MonoidalRightAction T M] [BimoduleCategory k D T M]
  {N : Type u₄} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction T N] [MonoidalRightAction D N] [BimoduleCategory k T D N]
  {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear k Z]
  [MonoidalLeftAction D Z] [MonoidalRightAction D Z] [BimoduleCategory k D D Z]
  (B : BimoduleBalancedFunctor k D T D M N Z) (e : M) (f : N) {F : CrossingFrame D T}

variable {e f} (l : F.Left (BimoduleCategory.middle k) e)
  (r : F.Right (BimoduleCategory.middle k) f)

/-- An object of `D` acting from the left on a translate. -/
def leftTranslate (x : D) (t : T) :
    x ⊙ₗ (B.toFunctor.obj e).obj (t ⊙ₗ f) ≅ (B.toFunctor.obj e).obj ((F.fst.obj x ⊗ t) ⊙ₗ f) :=
  B.leftIso x e (t ⊙ₗ f) ≪≫ (B.toFunctor.mapIso (l.move x)).app _ ≪≫
    B.balance e (F.fst.obj x) (t ⊙ₗ f) ≪≫
      (B.toFunctor.obj e).mapIso (αₗ (F.fst.obj x) t f).symm

/-- An object of `D` acting from the right on a translate. -/
def rightTranslate (t : T) (y : D) :
    (B.toFunctor.obj e).obj (t ⊙ₗ f) ⊙ᵣ y ≅ (B.toFunctor.obj e).obj ((t ⊗ F.snd.obj y) ⊙ₗ f) :=
  B.rightIso e (t ⊙ₗ f) y ≪≫
    (B.toFunctor.obj e).mapIso (BimoduleCategory.middle k t f y ≪≫
      (MonoidalLeftAction.actionLeft N t).mapIso (r.move y).symm ≪≫ (αₗ t (F.snd.obj y) f).symm)

/-- An object of `D` acting from the left on the paired element. -/
def leftGenerator (x : D) :
    x ⊙ₗ (B.toFunctor.obj e).obj f ≅ (B.toFunctor.obj e).obj ((F.fst.obj x) ⊙ₗ f) :=
  B.leftIso x e f ≪≫ (B.toFunctor.mapIso (l.move x)).app _ ≪≫ B.balance e (F.fst.obj x) f

/-- An object of `D` acting from the right on the paired element. -/
def rightGenerator (y : D) :
    (B.toFunctor.obj e).obj f ⊙ᵣ y ≅ (B.toFunctor.obj e).obj ((F.snd.obj y) ⊙ₗ f) :=
  B.rightIso e f y ≪≫ (B.toFunctor.obj e).mapIso (r.move y).symm

/-- The first functor agrees with the third on translates. -/
def firstAgree (x : D) (t : T) :
    (B.toFunctor.obj e).obj ((t ⊗ F.fst.obj x) ⊙ₗ f) ≅
      (B.toFunctor.obj e).obj ((t ⊗ F.mid.obj x) ⊙ₗ f) :=
  (B.toFunctor.obj e).mapIso (αₗ t (F.fst.obj x) f ≪≫
    (MonoidalLeftAction.actionLeft N t).mapIso (r.agree x) ≪≫ (αₗ t (F.mid.obj x) f).symm)

/-- The second functor agrees with the third on translates. -/
def secondAgree (y : D) (t : T) :
    (B.toFunctor.obj e).obj ((F.snd.obj y ⊗ t) ⊙ₗ f) ≅
      (B.toFunctor.obj e).obj ((F.mid.obj y ⊗ t) ⊙ₗ f) :=
  (B.toFunctor.obj e).mapIso (αₗ (F.snd.obj y) t f) ≪≫
    (B.balance e (F.snd.obj y) (t ⊙ₗ f)).symm ≪≫ (B.toFunctor.mapIso (l.agree y)).app _ ≪≫
      B.balance e (F.mid.obj y) (t ⊙ₗ f) ≪≫
        (B.toFunctor.obj e).mapIso (αₗ (F.mid.obj y) t f).symm

/-- The second functor agrees with the third on the generator. -/
def secondAgreeGenerator (y : D) :
    (B.toFunctor.obj e).obj ((F.snd.obj y) ⊙ₗ f) ≅ (B.toFunctor.obj e).obj ((F.mid.obj y) ⊙ₗ f) :=
  (B.balance e (F.snd.obj y) f).symm ≪≫ (B.toFunctor.mapIso (l.agree y)).app f ≪≫
    B.balance e (F.mid.obj y) f

/-- The commutation of the paired element with an object of `D`. -/
def pairedCommutation (x : D) :
    x ⊙ₗ (B.toFunctor.obj e).obj f ≅ (B.toFunctor.obj e).obj f ⊙ᵣ x :=
  leftGenerator B l x ≪≫ (B.toFunctor.obj e).mapIso (r.agree x) ≪≫
    (secondAgreeGenerator B l x).symm ≪≫ (rightGenerator B r x).symm

theorem leftTranslate_hom (x : D) (t : T) :
    (leftTranslate B l x t).hom = (B.leftIso x e (t ⊙ₗ f)).hom ≫
      (B.toFunctor.map (l.move x).hom).app _ ≫ (B.balance e (F.fst.obj x) (t ⊙ₗ f)).hom ≫
        (B.toFunctor.obj e).map (αₗ (F.fst.obj x) t f).inv :=
  rfl

theorem rightTranslate_hom (t : T) (y : D) :
    (rightTranslate B r t y).hom = (B.rightIso e (t ⊙ₗ f) y).hom ≫ (B.toFunctor.obj e).map
      ((BimoduleCategory.middle k t f y).hom ≫ t ⊴ₗ (r.move y).inv ≫
        (αₗ t (F.snd.obj y) f).inv) :=
  rfl

theorem leftGenerator_hom (x : D) :
    (leftGenerator B l x).hom = (B.leftIso x e f).hom ≫
      (B.toFunctor.map (l.move x).hom).app f ≫ (B.balance e (F.fst.obj x) f).hom :=
  rfl

theorem rightGenerator_hom (y : D) :
    (rightGenerator B r y).hom =
      (B.rightIso e f y).hom ≫ (B.toFunctor.obj e).map (r.move y).inv :=
  rfl

theorem firstAgree_hom (x : D) (t : T) :
    (firstAgree B r x t).hom = (B.toFunctor.obj e).map ((αₗ t (F.fst.obj x) f).hom ≫
      t ⊴ₗ (r.agree x).hom ≫ (αₗ t (F.mid.obj x) f).inv) :=
  rfl

theorem secondAgree_hom (y : D) (t : T) :
    (secondAgree B l y t).hom = (B.toFunctor.obj e).map (αₗ (F.snd.obj y) t f).hom ≫
      (B.balance e (F.snd.obj y) (t ⊙ₗ f)).inv ≫ (B.toFunctor.map (l.agree y).hom).app _ ≫
        (B.balance e (F.mid.obj y) (t ⊙ₗ f)).hom ≫
          (B.toFunctor.obj e).map (αₗ (F.mid.obj y) t f).inv :=
  rfl

theorem secondAgreeGenerator_hom (y : D) :
    (secondAgreeGenerator B l y).hom = (B.balance e (F.snd.obj y) f).inv ≫
      (B.toFunctor.map (l.agree y).hom).app f ≫ (B.balance e (F.mid.obj y) f).hom :=
  rfl

/-- Two balancings followed by associativity are one balancing. -/
theorem balance_balance_assocInv (m : M) (a b : T) (n : N) :
    (B.balance (m ⊙ᵣ a) b n).hom ≫ (B.balance m a (b ⊙ₗ n)).hom ≫
        (B.toFunctor.obj m).map (αₗ a b n).inv =
      (B.toFunctor.map (αᵣ m a b).inv).app n ≫ (B.balance m (a ⊗ b) n).hom := by
  rw [← cancel_mono ((B.toFunctor.obj m).map (αₗ a b n).hom)]
  simp only [Category.assoc, Iso.map_inv_hom_id, Category.comp_id, B.pentagon]
  simp [← NatTrans.comp_app_assoc, ← Functor.map_comp]

/-- Associativity followed by a balancing backwards. -/
theorem map_assoc_balance_inv (m : M) (a b : T) (n : N) :
    (B.toFunctor.obj m).map (αₗ a b n).hom ≫ (B.balance m a (b ⊙ₗ n)).inv =
      (B.balance m (a ⊗ b) n).inv ≫ (B.toFunctor.map (αᵣ m a b).hom).app n ≫
        (B.balance (m ⊙ᵣ a) b n).hom := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  simpa using B.pentagon m a b n

theorem left_right_generator (x y : D) :
    (BimoduleCategory.middle k x ((B.toFunctor.obj e).obj f) y).hom ≫
        x ⊴ₗ (rightGenerator B r y).hom ≫ (leftTranslate B l x (F.snd.obj y)).hom =
      (leftGenerator B l x).hom ⊵ᵣ y ≫ (rightTranslate B r (F.fst.obj x) y).hom := by
  simp only [leftGenerator_hom, rightGenerator_hom, leftTranslate_hom, rightTranslate_hom,
    MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
    Functor.map_comp, Category.assoc]
  rw [reassoc_of% (B.leftIso_naturality_right x e (r.move y).inv),
    ← reassoc_of% (B.leftIso_rightIso x e f y),
    reassoc_of% (B.rightIso_balance e (F.fst.obj x) f y), NatTrans.naturality_assoc,
    reassoc_of% (B.balance_naturality_right e (F.fst.obj x) (r.move y).inv),
    reassoc_of% (B.rightIso_naturality_left (l.move x).hom f y)]
  simp only [Iso.map_inv_hom_id_assoc]

theorem leftGenerator_tensor (x y : D) :
    (leftGenerator B l (x ⊗ y)).hom ≫ (B.toFunctor.obj e).map (δ F.fst x y ⊵ₗ f) =
      (αₗ x y ((B.toFunctor.obj e).obj f)).hom ≫ x ⊴ₗ (leftGenerator B l y).hom ≫
        (leftTranslate B l x (F.fst.obj y)).hom := by
  simp only [leftGenerator_hom, leftTranslate_hom,
    MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [reassoc_of% (B.leftIso_balance x e (F.fst.obj y) f),
    reassoc_of% (B.leftIso_naturality_middle x (l.move y).hom f),
    ← reassoc_of% (B.leftIso_assoc x y e f)]
  rw [← reassoc_of% (B.balance_naturality_left (l.move x).hom (F.fst.obj y) f),
    ← B.balance_naturality_middle e (δ F.fst x y) f]
  rw [← cancel_mono ((B.toFunctor.obj e).map (αₗ (F.fst.obj x) (F.fst.obj y) f).hom)]
  simp only [Category.assoc, B.pentagon, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
  simp [l.move_tensor]

theorem rightGenerator_tensor (x y : D) :
    (rightGenerator B r (x ⊗ y)).hom ≫ (B.toFunctor.obj e).map (δ F.snd x y ⊵ₗ f) =
      (αᵣ ((B.toFunctor.obj e).obj f) x y).hom ≫ (rightGenerator B r x).hom ⊵ᵣ y ≫
        (rightTranslate B r (F.snd.obj x) y).hom := by
  simp only [rightGenerator_hom, rightTranslate_hom, MonoidalRightAction.comp_actionHomLeft,
    Functor.map_comp, Category.assoc]
  rw [reassoc_of% (B.rightIso_naturality_middle e (r.move x).inv y),
    ← reassoc_of% (B.rightIso_assoc e f x y)]
  simp only [← Functor.map_comp]
  refine congrArg (fun u ↦ _ ≫ (B.toFunctor.obj e).map u) ?_
  have h := r.move_tensor x y
  rw [Iso.inv_comp_eq]
  simp [reassoc_of% h, ← MonoidalLeftAction.actionHomRight_comp_assoc]

theorem leftTranslate_agree (x y : D) :
    x ⊴ₗ (B.toFunctor.obj e).map (r.agree y).hom ≫ (leftTranslate B l x (F.mid.obj y)).hom =
      (leftTranslate B l x (F.fst.obj y)).hom ≫ (firstAgree B r y (F.fst.obj x)).hom := by
  simp only [leftTranslate_hom, firstAgree_hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% (B.leftIso_naturality_right x e (r.agree y).hom), NatTrans.naturality_assoc,
    reassoc_of% (B.balance_naturality_right e (F.fst.obj x) (r.agree y).hom)]
  simp [← Functor.map_comp]

theorem rightTranslate_secondAgree (x y : D) :
    (secondAgreeGenerator B l x).hom ⊵ᵣ y ≫ (rightTranslate B r (F.mid.obj x) y).hom =
      (rightTranslate B r (F.snd.obj x) y).hom ≫ (secondAgree B l x (F.snd.obj y)).hom := by
  have h : (B.balance e (F.snd.obj x) f).inv ⊵ᵣ y ≫ (B.rightIso (e ⊙ᵣ F.snd.obj x) f y).hom =
      (B.rightIso e (F.snd.obj x ⊙ₗ f) y).hom ≫
        (B.toFunctor.obj e).map (BimoduleCategory.middle k (F.snd.obj x) f y).hom ≫
          (B.balance e (F.snd.obj x) (f ⊙ᵣ y)).inv := by
    rw [← cancel_epi ((B.balance e (F.snd.obj x) f).hom ⊵ᵣ y),
      MonoidalRightAction.hom_inv_actionHomLeft_assoc,
      reassoc_of% (B.rightIso_balance e (F.snd.obj x) f y)]
    simp
  simp only [secondAgreeGenerator_hom, rightTranslate_hom, secondAgree_hom, Functor.map_comp,
    MonoidalRightAction.comp_actionHomLeft, Category.assoc, Iso.map_inv_hom_id_assoc]
  rw [reassoc_of% (B.rightIso_balance e (F.mid.obj x) f y),
    reassoc_of% (B.rightIso_naturality_left (l.agree x).hom f y), reassoc_of% h,
    Iso.map_inv_hom_id_assoc,
    ← reassoc_of% (B.balance_naturality_right e (F.mid.obj x) (r.move y).inv),
    ← NatTrans.naturality_assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  rw [Iso.inv_comp_eq,
    ← reassoc_of% (B.balance_naturality_right e (F.snd.obj x) (r.move y).inv)]
  simp

theorem leftTranslate_secondAgree (x y : D) :
    x ⊴ₗ (secondAgreeGenerator B l y).hom ≫ (leftTranslate B l x (F.mid.obj y)).hom =
      (leftTranslate B l x (F.snd.obj y)).hom ≫
        (B.toFunctor.obj e).map ((F.fstSnd x y).hom ⊵ₗ f) ≫ (secondAgree B l y (F.fst.obj x)).hom ≫
          (B.toFunctor.obj e).map ((F.fstMid x y).inv ⊵ₗ f) := by
  have h : x ⊴ₗ (B.balance e (F.snd.obj y) f).inv ≫ (B.leftIso x (e ⊙ᵣ F.snd.obj y) f).hom =
      (B.leftIso x e (F.snd.obj y ⊙ₗ f)).hom ≫ (B.balance (x ⊙ₗ e) (F.snd.obj y) f).inv ≫
        (B.toFunctor.map (BimoduleCategory.middle k x e (F.snd.obj y)).hom).app f := by
    rw [← cancel_epi (x ⊴ₗ (B.balance e (F.snd.obj y) f).hom),
      MonoidalLeftAction.actionHomRight_hom_inv_assoc,
      reassoc_of% (B.leftIso_balance x e (F.snd.obj y) f)]
    simp [← NatTrans.comp_app, ← Functor.map_comp]
  have a := congrArg (fun u ↦ (BimoduleCategory.middle k x e (F.snd.obj y)).hom ≫ u)
    (l.move_agree x y)
  simp only [secondAgreeGenerator_hom, leftTranslate_hom, secondAgree_hom,
    MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [reassoc_of% (B.leftIso_balance x e (F.mid.obj y) f),
    reassoc_of% (B.leftIso_naturality_middle x (l.agree y).hom f), reassoc_of% h,
    ← reassoc_of% (B.balance_naturality_left (l.move x).hom (F.mid.obj y) f)]
  refine congrArg (_ ≫ ·) ?_
  rw [Iso.inv_comp_eq,
    ← reassoc_of% (B.balance_naturality_left (l.move x).hom (F.snd.obj y) f),
    balance_balance_assocInv B e, reassoc_of% (balance_balance_assocInv B e (F.fst.obj x)),
    ← reassoc_of% (B.balance_naturality_middle e (F.fstSnd x y).hom f),
    reassoc_of% (map_assoc_balance_inv B e (F.snd.obj y)), Iso.hom_inv_id_assoc,
    ← reassoc_of% (B.balance_naturality_left (l.agree y).hom (F.fst.obj x) f),
    reassoc_of% (balance_balance_assocInv B e (F.mid.obj y)),
    ← B.balance_naturality_middle e (F.fstMid x y).inv f]
  simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp]
  refine congrArg (fun u ↦ (B.toFunctor.map u).app f ≫ _) ?_
  simpa using a

theorem rightTranslate_agree (x y : D) :
    (B.toFunctor.obj e).map (r.agree x).hom ⊵ᵣ y ≫ (rightTranslate B r (F.mid.obj x) y).hom =
      (rightTranslate B r (F.fst.obj x) y).hom ≫
        (B.toFunctor.obj e).map ((F.fstSnd x y).hom ⊵ₗ f) ≫ (firstAgree B r x (F.snd.obj y)).hom ≫
          (B.toFunctor.obj e).map ((F.sndMid y x).hom ⊵ₗ f) := by
  simp only [rightTranslate_hom, firstAgree_hom, Category.assoc, Functor.map_comp]
  rw [reassoc_of% (B.rightIso_naturality_middle e (r.agree x).hom y)]
  simp only [← Functor.map_comp]
  rw [r.move_agree x y]

theorem firstAgree_tensor (x y : D) :
    (B.toFunctor.obj e).map (r.agree (x ⊗ y)).hom =
      (B.toFunctor.obj e).map (δ F.fst x y ⊵ₗ f) ≫ (firstAgree B r y (F.fst.obj x)).hom ≫
        (B.toFunctor.obj e).map ((F.fstMid x y).hom ⊵ₗ f) ≫ (firstAgree B r x (F.mid.obj y)).hom ≫
          (B.toFunctor.obj e).map ((F.midMul x y).hom ⊵ₗ f) := by
  simp [firstAgree_hom, r.agree_tensor]

theorem secondAgree_tensor (x y : D) :
    (secondAgreeGenerator B l (x ⊗ y)).hom =
      (B.toFunctor.obj e).map (δ F.snd x y ⊵ₗ f) ≫ (secondAgree B l x (F.snd.obj y)).hom ≫
        (B.toFunctor.obj e).map ((F.sndMid y x).inv ⊵ₗ f) ≫ (secondAgree B l y (F.mid.obj x)).hom ≫
          (B.toFunctor.obj e).map ((F.midMul x y).hom ⊵ₗ f) := by
  simp only [secondAgreeGenerator_hom, secondAgree_hom, Category.assoc]
  rw [Iso.inv_comp_eq,
    ← reassoc_of% (B.balance_naturality_middle e (δ F.snd x y) f),
    reassoc_of% (map_assoc_balance_inv B e (F.snd.obj x)), Iso.hom_inv_id_assoc,
    ← reassoc_of% (B.balance_naturality_left (l.agree x).hom (F.snd.obj y) f),
    reassoc_of% (balance_balance_assocInv B e (F.mid.obj x)),
    ← reassoc_of% (B.balance_naturality_middle e (F.sndMid y x).inv f),
    reassoc_of% (map_assoc_balance_inv B e (F.snd.obj y)), Iso.hom_inv_id_assoc,
    ← reassoc_of% (B.balance_naturality_left (l.agree y).hom (F.mid.obj x) f),
    reassoc_of% (balance_balance_assocInv B e (F.mid.obj y)),
    ← B.balance_naturality_middle e (F.midMul x y).hom f]
  simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp]
  rw [← l.agree_tensor]

theorem secondAgree_firstAgree (x y : D) :
    (secondAgree B l y (F.fst.obj x)).hom ≫ (firstAgree B r x (F.mid.obj y)).hom =
      (firstAgree B r x (F.snd.obj y)).hom ≫ (secondAgree B l y (F.mid.obj x)).hom := by
  simp only [secondAgree_hom, firstAgree_hom, Functor.map_comp, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  simp only [Iso.map_inv_hom_id_assoc]
  rw [← reassoc_of% (B.balance_naturality_right e (F.mid.obj y) (r.agree x).hom),
    ← NatTrans.naturality_assoc, Iso.inv_comp_eq,
    ← reassoc_of% (B.balance_naturality_right e (F.snd.obj y) (r.agree x).hom)]
  simp

/-- The commutation of the paired element respects tensor products. -/
theorem pairedCommutation_tensor (x y : D) :
    (pairedCommutation B l r (x ⊗ y)).hom ≫ (αᵣ ((B.toFunctor.obj e).obj f) x y).hom =
      (αₗ x y ((B.toFunctor.obj e).obj f)).hom ≫ x ⊴ₗ (pairedCommutation B l r y).hom ≫
        (BimoduleCategory.middle k x ((B.toFunctor.obj e).obj f) y).inv ≫
          (pairedCommutation B l r x).hom ⊵ᵣ y := by
  -- `L` and `R` move an action to the translates, `h` and `g` are the two agreements
  let z := (B.toFunctor.obj e).obj f
  let ψ : T ⥤ Z := MonoidalLeftAction.actionRight T f ⋙ B.toFunctor.obj e
  let μ₁ : ψ.obj (F.fst.obj (x ⊗ y)) ≅ ψ.obj (F.fst.obj x ⊗ F.fst.obj y) :=
    ψ.mapIso (Functor.Monoidal.μIso F.fst x y).symm
  let μ₂ : ψ.obj (F.snd.obj (x ⊗ y)) ≅ ψ.obj (F.snd.obj x ⊗ F.snd.obj y) :=
    ψ.mapIso (Functor.Monoidal.μIso F.snd x y).symm
  let cl {a b : Z} (u : a ≅ b) : x ⊙ₗ a ≅ x ⊙ₗ b := (MonoidalLeftAction.actionLeft Z x).mapIso u
  let cr {a b : Z} (u : a ≅ b) : a ⊙ᵣ y ≅ b ⊙ᵣ y :=
    (MonoidalRightAction.actionRight Z y).mapIso u
  let h (u : D) : ψ.obj (F.fst.obj u) ≅ ψ.obj (F.mid.obj u) :=
    (B.toFunctor.obj e).mapIso (r.agree u)
  let g := fun u ↦ secondAgreeGenerator B (f := f) l u
  let H := fun u t ↦ firstAgree B (e := e) r u t
  let G := fun u t ↦ secondAgree B (f := f) l u t
  let L := fun t ↦ leftTranslate B (f := f) l x t
  let R := fun t ↦ rightTranslate B (e := e) r t y
  let κ := ψ.mapIso (F.fstSnd x y)
  let κ₁ := ψ.mapIso (F.fstMid x y)
  let κ₂ := ψ.mapIso (F.sndMid y x)
  let m := ψ.mapIso (F.midMul x y)
  have e₁ : leftGenerator B l (x ⊗ y) ≪≫ μ₁ =
      αₗ x y z ≪≫ cl (leftGenerator B l y) ≪≫ L _ := Iso.ext (leftGenerator_tensor B l x y)
  have e₂ : rightGenerator B r (x ⊗ y) ≪≫ μ₂ =
      αᵣ z x y ≪≫ cr (rightGenerator B r x) ≪≫ R _ := Iso.ext (rightGenerator_tensor B r x y)
  have e₃ : BimoduleCategory.middle k x z y ≪≫ cl (rightGenerator B r y) ≪≫ L _ =
      cr (leftGenerator B l x) ≪≫ R _ := Iso.ext (left_right_generator B l r x y)
  have e₄ : cl (h y) ≪≫ L _ = L _ ≪≫ H y _ := Iso.ext (leftTranslate_agree B l r x y)
  have e₅ : cr (g x) ≪≫ R _ = R _ ≪≫ G x _ := Iso.ext (rightTranslate_secondAgree B l r x y)
  have e₆ : cl (g y) ≪≫ L _ = L _ ≪≫ κ ≪≫ G y _ ≪≫ κ₁.symm :=
    Iso.ext (leftTranslate_secondAgree B l x y)
  have e₇ : cr (h x) ≪≫ R _ = R _ ≪≫ κ ≪≫ H x _ ≪≫ κ₂ :=
    Iso.ext (rightTranslate_agree B r x y)
  have e₈ : h (x ⊗ y) = μ₁ ≪≫ H y _ ≪≫ κ₁ ≪≫ H x _ ≪≫ m :=
    Iso.ext (firstAgree_tensor B r x y)
  have e₉ : g (x ⊗ y) = μ₂ ≪≫ G x _ ≪≫ κ₂.symm ≪≫ G y _ ≪≫ m :=
    Iso.ext (secondAgree_tensor B l x y)
  have e₀ : G y (F.fst.obj x) ≪≫ H x _ = H x _ ≪≫ G y _ :=
    Iso.ext (secondAgree_firstAgree B l r x y)
  have hF : ∀ (Ψ : Z ⥤ Z) {a₁ a₂ a₃ a₄ a₅ : Z} (u₁ : a₁ ≅ a₂) (u₂ : a₂ ≅ a₃) (u₃ : a₄ ≅ a₃)
      (u₄ : a₅ ≅ a₄), Ψ.mapIso (u₁ ≪≫ u₂ ≪≫ u₃.symm ≪≫ u₄.symm) =
        Ψ.mapIso u₁ ≪≫ Ψ.mapIso u₂ ≪≫ (Ψ.mapIso u₃).symm ≪≫ (Ψ.mapIso u₄).symm :=
    fun Ψ _ _ _ _ _ u₁ u₂ u₃ u₄ ↦ Iso.ext (by simp)
  have hl := fun {a₁ a₂ a₃ a₄ a₅ : Z} ↦
    hF (MonoidalLeftAction.actionLeft Z x) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₅ := a₅)
  have hr := fun {a₁ a₂ a₃ a₄ a₅ : Z} ↦
    hF (MonoidalRightAction.actionRight Z y) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₅ := a₅)
  exact congrArg Iso.hom (commutation_algebra (U := cl (pairedCommutation B l r y))
    (V := cr (pairedCommutation B l r x)) e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₀
    (hl _ _ _ _) (hr _ _ _ _))

/-- The commutation of the paired element is natural. -/
theorem pairedCommutation_natural {x y : D} (g : x ⟶ y) :
    g ⊵ₗ (B.toFunctor.obj e).obj f ≫ (pairedCommutation B l r y).hom =
      (pairedCommutation B l r x).hom ≫ (B.toFunctor.obj e).obj f ⊴ᵣ g := by
  have h₁ : g ⊵ₗ (B.toFunctor.obj e).obj f ≫ (leftGenerator B l y).hom =
      (leftGenerator B l x).hom ≫ (B.toFunctor.obj e).map (F.fst.map g ⊵ₗ f) := by
    simp only [leftGenerator_hom, Category.assoc]
    rw [reassoc_of% (B.leftIso_naturality_left g e f), ← B.balance_naturality_middle,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp, l.move_natural, Functor.map_comp,
      NatTrans.comp_app_assoc]
  have h₂ : (B.toFunctor.obj e).obj f ⊴ᵣ g ≫ (rightGenerator B r y).hom =
      (rightGenerator B r x).hom ≫ (B.toFunctor.obj e).map (F.snd.map g ⊵ₗ f) := by
    simp only [rightGenerator_hom, Category.assoc]
    rw [reassoc_of% (B.rightIso_naturality_right e f g), ← Functor.map_comp, ← Functor.map_comp,
      (Iso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (r.move_natural g)).trans (Iso.inv_hom_id_assoc _ _))).symm]
  have h₃ : (B.toFunctor.obj e).map (F.snd.map g ⊵ₗ f) ≫ (secondAgreeGenerator B l y).hom =
      (secondAgreeGenerator B l x).hom ≫ (B.toFunctor.obj e).map (F.mid.map g ⊵ₗ f) := by
    simp only [secondAgreeGenerator_hom, Category.assoc]
    rw [← B.balance_naturality_middle, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      ← l.agree_natural, Iso.eq_inv_comp, ← reassoc_of% (B.balance_naturality_middle e
        (F.snd.map g) f)]
    simp
  let gen := rightGenerator B (e := e) r x
  let gen' := rightGenerator B (e := e) r y
  have h₄ : gen.inv ≫ (B.toFunctor.obj e).obj f ⊴ᵣ g =
      (B.toFunctor.obj e).map (F.snd.map g ⊵ₗ f) ≫ gen'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h₂]
  have h₅ : (secondAgreeGenerator B l x).inv ≫ (B.toFunctor.obj e).map (F.snd.map g ⊵ₗ f) =
      (B.toFunctor.obj e).map (F.mid.map g ⊵ₗ f) ≫ (secondAgreeGenerator B l y).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h₃]
  simp only [pairedCommutation, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% h₁, ← Functor.map_comp_assoc, r.agree_natural, Functor.map_comp_assoc, h₄,
    reassoc_of% h₅]

/-- The commutation of the paired element with the unit is trivial. -/
theorem pairedCommutation_unit :
    (pairedCommutation B l r (𝟙_ D)).hom ≫ (ρᵣ ((B.toFunctor.obj e).obj f)).hom =
      (λₗ ((B.toFunctor.obj e).obj f)).hom := by
  let z := (B.toFunctor.obj e).obj f
  let θ := pairedCommutation B l r
  have ht := pairedCommutation_tensor B l r (𝟙_ D) (𝟙_ D)
  have hn := pairedCommutation_natural B l r (λ_ (𝟙_ D)).hom
  have hρ : z ⊴ᵣ (λ_ (𝟙_ D)).hom = (αᵣ z (𝟙_ D) (𝟙_ D)).hom ≫ (ρᵣ z).hom ⊵ᵣ 𝟙_ D := by simp
  have hl : (λ_ (𝟙_ D)).hom ⊵ₗ z = (αₗ (𝟙_ D) (𝟙_ D) z).hom ≫ (λₗ (𝟙_ D ⊙ₗ z)).hom := by simp
  change (λ_ (𝟙_ D)).hom ⊵ₗ z ≫ (θ (𝟙_ D)).hom = (θ (𝟙_ D ⊗ 𝟙_ D)).hom ≫ z ⊴ᵣ _ at hn
  rw [hρ, reassoc_of% ht, hl, Category.assoc, cancel_epi] at hn
  -- both sides are now the commutation with the unit, once and twice
  let w : z ≅ z := (λₗ z).symm ≪≫ θ (𝟙_ D) ≪≫ ρᵣ z
  suffices hw : w.hom = 𝟙 z by
    change (θ (𝟙_ D)).hom ≫ (ρᵣ z).hom = (λₗ z).hom
    rw [← cancel_epi (λₗ z).inv, Iso.inv_hom_id]
    exact hw
  have e₁ : (θ (𝟙_ D)).hom = (λₗ z).hom ≫ w.hom ≫ (ρᵣ z).inv := by simp [w]
  rw [e₁] at hn
  simp at hn
  have q : (BimoduleCategory.middle k (𝟙_ D) z (𝟙_ D)).inv ≫ (ρᵣ (𝟙_ D ⊙ₗ z)).hom ≫ (λₗ z).hom =
      (λₗ (z ⊙ᵣ 𝟙_ D)).hom ≫ (ρᵣ z).hom := by
    rw [Iso.inv_comp_eq, reassoc_of% (BimoduleCategory.triangle_left (k := k) (C := D) z (𝟙_ D))]
    simp
  rw [reassoc_of% q, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at hn
  have hn' : w.hom ≫ (ρᵣ z).inv = w.hom ≫ w.hom ≫ (ρᵣ z).inv :=
    (cancel_epi _).1 ((cancel_epi _).1 hn)
  rw [cancel_epi] at hn'
  have hw : 𝟙 z ≫ (ρᵣ z).inv = w.hom ≫ (ρᵣ z).inv := (Category.id_comp _).trans hn'
  exact ((cancel_mono _).1 hw).symm

end

end Canon
