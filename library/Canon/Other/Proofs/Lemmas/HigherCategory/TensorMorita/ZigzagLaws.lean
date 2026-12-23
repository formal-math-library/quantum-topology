import Canon.Other.Proofs.HigherCategory.TensorMorita.Zigzag

/-!
# The laws of a zigzag, one by one

The conjuncts of the coherence of the two comparisons in a zigzag of bimodule categories, named.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace Canon

universe w v u

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular

variable {k : Type w} [CommRing k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]



variable
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction C N] [BimoduleCategory k D C N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction C P] [BimoduleCategory k C C P]
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction D Q] [MonoidalRightAction D Q] [BimoduleCategory k D D Q]
  {Bp : BimoduleBalancedFunctor k C D C M N P} {Bq : BimoduleBalancedFunctor k D C D N M Q}
  {η : BimoduleFunctor k C C C P} {ε : BimoduleFunctor k D D Q D}

namespace IsBimoduleZigzagLeft

variable {ext : BimoduleBalancedFunctor k C C D P M M}
  {iso : ∀ (m' : M) (n : N) (m : M),
      (ext.toFunctor.obj ((Bp.toFunctor.obj m').obj n)).obj m ≅
        m' ⊙ᵣ ε.toFunctor.obj ((Bq.toFunctor.obj n).obj m)}
  {triangle : ∀ (c : C) (m : M),
      (ext.toFunctor.obj (η.toFunctor.obj c)).obj m ≅ c ⊙ₗ m}
  (h : IsBimoduleZigzagLeft Bp Bq η ε ext iso triangle)
include h

/-- In a zigzag, the comparison on the generators is natural in the first variable. -/
theorem iso_naturality_left {a b : M} (f : a ⟶ b) (n : N) (m : M) :
    (ext.toFunctor.map ((Bp.toFunctor.map f).app n)).app m ≫ (iso b n m).hom =
      (iso a n m).hom ≫ f ⊵ᵣ ε.toFunctor.obj ((Bq.toFunctor.obj n).obj m) :=
  h.1 f n m

/-- In a zigzag, the comparison on the generators is natural in the middle variable. -/
theorem iso_naturality_middle (m' : M) {a b : N} (f : a ⟶ b) (m : M) :
    (ext.toFunctor.map ((Bp.toFunctor.obj m').map f)).app m ≫ (iso m' b m).hom =
      (iso m' a m).hom ≫ m' ⊴ᵣ ε.toFunctor.map ((Bq.toFunctor.map f).app m) :=
  h.2.1 m' f m

/-- In a zigzag, the comparison on the generators is natural in the last variable. -/
theorem iso_naturality_right (m' : M) (n : N) {a b : M} (f : a ⟶ b) :
    (ext.toFunctor.obj ((Bp.toFunctor.obj m').obj n)).map f ≫ (iso m' n b).hom =
      (iso m' n a).hom ≫ m' ⊴ᵣ ε.toFunctor.map ((Bq.toFunctor.obj n).map f) :=
  h.2.2.1 m' n f

/-- In a zigzag, the comparison on the generators commutes with the first balancing. -/
theorem iso_balance_fst (m' : M) (d : D) (n : N) (m : M) :
    (ext.toFunctor.map (Bp.balance m' d n).hom).app m ≫ (iso m' (d ⊙ₗ n) m).hom =
      (iso (m' ⊙ᵣ d) n m).hom ≫ (MonoidalRightAction.actionAssocIso m' d _).inv ≫
        m' ⊴ᵣ (μₗ ε.toFunctor d ((Bq.toFunctor.obj n).obj m) ≫
          ε.toFunctor.map (Bq.leftIso d n m).hom) :=
  h.2.2.2.1 m' d n m

/-- In a zigzag, the comparison on the generators commutes with the second balancing. -/
theorem iso_balance_snd (m' : M) (n : N) (c : C) (m : M) :
    (iso m' (n ⊙ᵣ c) m).hom ≫ m' ⊴ᵣ ε.toFunctor.map (Bq.balance n c m).hom =
      (ext.toFunctor.map (Bp.rightIso m' n c).inv).app m ≫
        (ext.balance ((Bp.toFunctor.obj m').obj n) c m).hom ≫ (iso m' n (c ⊙ₗ m)).hom :=
  h.2.2.2.2.1 m' n c m

/-- In a zigzag, the comparison on the generators commutes with the left action. -/
theorem iso_leftAction (c : C) (m' : M) (n : N) (m : M) :
    c ⊴ₗ (iso m' n m).hom ≫ (BimoduleCategory.middle k c m' _).inv =
      (ext.leftIso c ((Bp.toFunctor.obj m').obj n) m).hom ≫
        (ext.toFunctor.map (Bp.leftIso c m' n).hom).app m ≫ (iso (c ⊙ₗ m') n m).hom :=
  h.2.2.2.2.2.1 c m' n m

/-- In a zigzag, the comparison on the generators commutes with the right action. -/
theorem iso_rightAction (m' : M) (n : N) (m : M) (d : D) :
    (iso m' n m).hom ⊵ᵣ d ≫ (MonoidalRightAction.actionAssocIso m' _ d).inv ≫
        m' ⊴ᵣ (μᵣ ε.toFunctor ((Bq.toFunctor.obj n).obj m) d ≫
          ε.toFunctor.map (Bq.rightIso n m d).hom) =
      (ext.rightIso ((Bp.toFunctor.obj m').obj n) m d).hom ≫ (iso m' n (m ⊙ᵣ d)).hom :=
  h.2.2.2.2.2.2.1 m' n m d

/-- In a zigzag, the comparison on the image of the unit is natural in the first variable. -/
theorem triangle_naturality_left {a b : C} (f : a ⟶ b) (m : M) :
    (ext.toFunctor.map (η.toFunctor.map f)).app m ≫ (triangle b m).hom =
      (triangle a m).hom ≫ f ⊵ₗ m :=
  h.2.2.2.2.2.2.2.1 f m

/-- In a zigzag, the comparison on the image of the unit is natural in the last variable. -/
theorem triangle_naturality_right (c : C) {a b : M} (f : a ⟶ b) :
    (ext.toFunctor.obj (η.toFunctor.obj c)).map f ≫ (triangle c b).hom =
      (triangle c a).hom ≫ c ⊴ₗ f :=
  h.2.2.2.2.2.2.2.2.1 c f

/-- In a zigzag, the comparison on the image of the unit commutes with the balancing. -/
theorem triangle_balance (c c' : C) (m : M) :
    (ext.toFunctor.map (μᵣ η.toFunctor c c')).app m ≫ (triangle (c ⊗ c') m).hom ≫
        (MonoidalLeftAction.actionAssocIso c c' m).hom =
      (ext.balance (η.toFunctor.obj c) c' m).hom ≫ (triangle c (c' ⊙ₗ m)).hom :=
  h.2.2.2.2.2.2.2.2.2.1 c c' m

/-- In a zigzag, the comparison on the image of the unit commutes with the left action. -/
theorem triangle_leftAction (c' c : C) (m : M) :
    (ext.leftIso c' (η.toFunctor.obj c) m).hom ≫
        (ext.toFunctor.map (μₗ η.toFunctor c' c)).app m ≫ (triangle (c' ⊗ c) m).hom ≫
          (MonoidalLeftAction.actionAssocIso c' c m).hom =
      c' ⊴ₗ (triangle c m).hom :=
  h.2.2.2.2.2.2.2.2.2.2.1 c' c m

/-- In a zigzag, the comparison on the image of the unit commutes with the right action. -/
theorem triangle_rightAction (c : C) (m : M) (d : D) :
    (ext.rightIso (η.toFunctor.obj c) m d).hom ≫ (triangle c (m ⊙ᵣ d)).hom =
      (triangle c m).hom ⊵ᵣ d ≫ (BimoduleCategory.middle k c m d).hom :=
  h.2.2.2.2.2.2.2.2.2.2.2 c m d

end IsBimoduleZigzagLeft

namespace IsBimoduleZigzagRight

variable {ext : BimoduleBalancedFunctor k D C C N P N}
  {iso : ∀ (n' : N) (m : M) (n : N),
      (ext.toFunctor.obj n').obj ((Bp.toFunctor.obj m).obj n) ≅
        ε.toFunctor.obj ((Bq.toFunctor.obj n').obj m) ⊙ₗ n}
  {triangle : ∀ (n : N) (c : C),
      (ext.toFunctor.obj n).obj (η.toFunctor.obj c) ≅ n ⊙ᵣ c}
  (h : IsBimoduleZigzagRight Bp Bq η ε ext iso triangle)
include h

/-- In a zigzag, the comparison on the generators is natural in the first variable. -/
theorem iso_naturality_left {a b : N} (f : a ⟶ b) (m : M) (n : N) :
    (ext.toFunctor.map f).app ((Bp.toFunctor.obj m).obj n) ≫ (iso b m n).hom =
      (iso a m n).hom ≫ ε.toFunctor.map ((Bq.toFunctor.map f).app m) ⊵ₗ n :=
  h.1 f m n

/-- In a zigzag, the comparison on the generators is natural in the middle variable. -/
theorem iso_naturality_middle (n' : N) {a b : M} (f : a ⟶ b) (n : N) :
    (ext.toFunctor.obj n').map ((Bp.toFunctor.map f).app n) ≫ (iso n' b n).hom =
      (iso n' a n).hom ≫ ε.toFunctor.map ((Bq.toFunctor.obj n').map f) ⊵ₗ n :=
  h.2.1 n' f n

/-- In a zigzag, the comparison on the generators is natural in the last variable. -/
theorem iso_naturality_right (n' : N) (m : M) {a b : N} (f : a ⟶ b) :
    (ext.toFunctor.obj n').map ((Bp.toFunctor.obj m).map f) ≫ (iso n' m b).hom =
      (iso n' m a).hom ≫ ε.toFunctor.obj ((Bq.toFunctor.obj n').obj m) ⊴ₗ f :=
  h.2.2.1 n' m f

/-- In a zigzag, the comparison on the generators commutes with the first balancing. -/
theorem iso_balance_fst (n' : N) (c : C) (m : M) (n : N) :
    (iso (n' ⊙ᵣ c) m n).hom ≫ ε.toFunctor.map (Bq.balance n' c m).hom ⊵ₗ n =
      (ext.balance n' c ((Bp.toFunctor.obj m).obj n)).hom ≫
        (ext.toFunctor.obj n').map (Bp.leftIso c m n).hom ≫ (iso n' (c ⊙ₗ m) n).hom :=
  h.2.2.2.1 n' c m n

/-- In a zigzag, the comparison on the generators commutes with the second balancing. -/
theorem iso_balance_snd (n' : N) (m : M) (d : D) (n : N) :
    (ext.toFunctor.obj n').map (Bp.balance m d n).hom ≫ (iso n' m (d ⊙ₗ n)).hom ≫
        (MonoidalLeftAction.actionAssocIso _ d n).inv ≫
          (μᵣ ε.toFunctor ((Bq.toFunctor.obj n').obj m) d ≫
            ε.toFunctor.map (Bq.rightIso n' m d).hom) ⊵ₗ n =
      (iso n' (m ⊙ᵣ d) n).hom :=
  h.2.2.2.2.1 n' m d n

/-- In a zigzag, the comparison on the generators commutes with the left action. -/
theorem iso_leftAction (d : D) (n' : N) (m : M) (n : N) :
    d ⊴ₗ (iso n' m n).hom ≫ (MonoidalLeftAction.actionAssocIso d _ n).inv ≫
        (μₗ ε.toFunctor d ((Bq.toFunctor.obj n').obj m) ≫
          ε.toFunctor.map (Bq.leftIso d n' m).hom) ⊵ₗ n =
      (ext.leftIso d n' ((Bp.toFunctor.obj m).obj n)).hom ≫ (iso (d ⊙ₗ n') m n).hom :=
  h.2.2.2.2.2.1 d n' m n

/-- In a zigzag, the comparison on the generators commutes with the right action. -/
theorem iso_rightAction (n' : N) (m : M) (n : N) (c : C) :
    (iso n' m n).hom ⊵ᵣ c ≫ (BimoduleCategory.middle k _ n c).hom =
      (ext.rightIso n' ((Bp.toFunctor.obj m).obj n) c).hom ≫
        (ext.toFunctor.obj n').map (Bp.rightIso m n c).hom ≫ (iso n' m (n ⊙ᵣ c)).hom :=
  h.2.2.2.2.2.2.1 n' m n c

/-- In a zigzag, the comparison on the image of the unit is natural in the first variable. -/
theorem triangle_naturality_left {a b : N} (f : a ⟶ b) (c : C) :
    (ext.toFunctor.map f).app (η.toFunctor.obj c) ≫ (triangle b c).hom =
      (triangle a c).hom ≫ f ⊵ᵣ c :=
  h.2.2.2.2.2.2.2.1 f c

/-- In a zigzag, the comparison on the image of the unit is natural in the last variable. -/
theorem triangle_naturality_right (n : N) {a b : C} (f : a ⟶ b) :
    (ext.toFunctor.obj n).map (η.toFunctor.map f) ≫ (triangle n b).hom =
      (triangle n a).hom ≫ n ⊴ᵣ f :=
  h.2.2.2.2.2.2.2.2.1 n f

/-- In a zigzag, the comparison on the image of the unit commutes with the balancing. -/
theorem triangle_balance (n : N) (c' c : C) :
    (ext.balance n c' (η.toFunctor.obj c)).hom ≫
        (ext.toFunctor.obj n).map (μₗ η.toFunctor c' c) ≫ (triangle n (c' ⊗ c)).hom ≫
          (MonoidalRightAction.actionAssocIso n c' c).hom =
      (triangle (n ⊙ᵣ c') c).hom :=
  h.2.2.2.2.2.2.2.2.2.1 n c' c

/-- In a zigzag, the comparison on the image of the unit commutes with the left action. -/
theorem triangle_leftAction (d : D) (n : N) (c : C) :
    (ext.leftIso d n (η.toFunctor.obj c)).hom ≫ (triangle (d ⊙ₗ n) c).hom =
      d ⊴ₗ (triangle n c).hom ≫ (BimoduleCategory.middle k d n c).inv :=
  h.2.2.2.2.2.2.2.2.2.2.1 d n c

/-- In a zigzag, the comparison on the image of the unit commutes with the right action. -/
theorem triangle_rightAction (n : N) (c c' : C) :
    (ext.rightIso n (η.toFunctor.obj c) c').hom ≫
        (ext.toFunctor.obj n).map (μᵣ η.toFunctor c c') ≫ (triangle n (c ⊗ c')).hom ≫
          (MonoidalRightAction.actionAssocIso n c c').hom =
      (triangle n c).hom ⊵ᵣ c' :=
  h.2.2.2.2.2.2.2.2.2.2.2 n c c'

end IsBimoduleZigzagRight

end Canon
