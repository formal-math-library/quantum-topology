import Canon.Other.Proofs.HigherCategory.TensorMorita.Composition

/-!
# Zigzags of bimodule categories

For a `C`-`D`-bimodule category `M`, a `D`-`C`-bimodule category `N`, relative tensor products
`P` of `(M, N)` and `Q` of `(N, M)`, a unit `C ⟶ P` and a counit `Q ⟶ D`: the data showing that
a zigzag composite is isomorphic to an identity. As composites of bimodule categories are only
defined up to equivalence, a zigzag is written out on objects of the form `m' ⊠ n`: a balanced
functor out of `(P, M)` that extends `(m' ⊠ n, m) ↦ m' ◁ ε (n ⊠ m)` must send `(η c, m)` to
`c ▷ m`. The coherence of the two comparisons is stated for any targets of balanced functors, as
it is the same in other settings in which composites have their own universal property.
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

section Laws

variable
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction C N] [BimoduleCategory k D C N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction C P] [BimoduleCategory k C C P]
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction D Q] [MonoidalRightAction D Q] [BimoduleCategory k D D Q]
  (Bp : BimoduleBalancedFunctor k C D C M N P) (Bq : BimoduleBalancedFunctor k D C D N M Q)
  (η : BimoduleFunctor k C C C P) (ε : BimoduleFunctor k D D Q D)

/-- The coherence laws of a zigzag at `M`: for a balanced functor `ext` out of `(P, M)`, the
comparisons `iso` of its values on the objects `(m' ⊠ n, m)` and `triangle` of its values on
the objects `(η c, m)` are natural and compatible with the balancings and with both actions. -/
def IsBimoduleZigzagLeft (ext : BimoduleBalancedFunctor k C C D P M M)
    (iso : ∀ (m' : M) (n : N) (m : M),
      (ext.toFunctor.obj ((Bp.toFunctor.obj m').obj n)).obj m ≅
        m' ⊙ᵣ ε.toFunctor.obj ((Bq.toFunctor.obj n).obj m))
    (triangle : ∀ (c : C) (m : M),
      (ext.toFunctor.obj (η.toFunctor.obj c)).obj m ≅ c ⊙ₗ m) : Prop :=
  (∀ {a b : M} (f : a ⟶ b) (n : N) (m : M),
    (ext.toFunctor.map ((Bp.toFunctor.map f).app n)).app m ≫ (iso b n m).hom =
      (iso a n m).hom ≫ f ⊵ᵣ ε.toFunctor.obj ((Bq.toFunctor.obj n).obj m)) ∧
  (∀ (m' : M) {a b : N} (f : a ⟶ b) (m : M),
    (ext.toFunctor.map ((Bp.toFunctor.obj m').map f)).app m ≫ (iso m' b m).hom =
      (iso m' a m).hom ≫ m' ⊴ᵣ ε.toFunctor.map ((Bq.toFunctor.map f).app m)) ∧
  (∀ (m' : M) (n : N) {a b : M} (f : a ⟶ b),
    (ext.toFunctor.obj ((Bp.toFunctor.obj m').obj n)).map f ≫ (iso m' n b).hom =
      (iso m' n a).hom ≫ m' ⊴ᵣ ε.toFunctor.map ((Bq.toFunctor.obj n).map f)) ∧
  (∀ (m' : M) (d : D) (n : N) (m : M),
    (ext.toFunctor.map (Bp.balance m' d n).hom).app m ≫ (iso m' (d ⊙ₗ n) m).hom =
      (iso (m' ⊙ᵣ d) n m).hom ≫ (MonoidalRightAction.actionAssocIso m' d _).inv ≫
        m' ⊴ᵣ (μₗ ε.toFunctor d ((Bq.toFunctor.obj n).obj m) ≫
          ε.toFunctor.map (Bq.leftIso d n m).hom)) ∧
  (∀ (m' : M) (n : N) (c : C) (m : M),
    (iso m' (n ⊙ᵣ c) m).hom ≫ m' ⊴ᵣ ε.toFunctor.map (Bq.balance n c m).hom =
      (ext.toFunctor.map (Bp.rightIso m' n c).inv).app m ≫
        (ext.balance ((Bp.toFunctor.obj m').obj n) c m).hom ≫ (iso m' n (c ⊙ₗ m)).hom) ∧
  (∀ (c : C) (m' : M) (n : N) (m : M),
    c ⊴ₗ (iso m' n m).hom ≫ (BimoduleCategory.middle k c m' _).inv =
      (ext.leftIso c ((Bp.toFunctor.obj m').obj n) m).hom ≫
        (ext.toFunctor.map (Bp.leftIso c m' n).hom).app m ≫ (iso (c ⊙ₗ m') n m).hom) ∧
  (∀ (m' : M) (n : N) (m : M) (d : D),
    (iso m' n m).hom ⊵ᵣ d ≫ (MonoidalRightAction.actionAssocIso m' _ d).inv ≫
        m' ⊴ᵣ (μᵣ ε.toFunctor ((Bq.toFunctor.obj n).obj m) d ≫
          ε.toFunctor.map (Bq.rightIso n m d).hom) =
      (ext.rightIso ((Bp.toFunctor.obj m').obj n) m d).hom ≫ (iso m' n (m ⊙ᵣ d)).hom) ∧
  (∀ {a b : C} (f : a ⟶ b) (m : M),
    (ext.toFunctor.map (η.toFunctor.map f)).app m ≫ (triangle b m).hom =
      (triangle a m).hom ≫ f ⊵ₗ m) ∧
  (∀ (c : C) {a b : M} (f : a ⟶ b),
    (ext.toFunctor.obj (η.toFunctor.obj c)).map f ≫ (triangle c b).hom =
      (triangle c a).hom ≫ c ⊴ₗ f) ∧
  (∀ (c c' : C) (m : M),
    (ext.toFunctor.map (μᵣ η.toFunctor c c')).app m ≫ (triangle (c ⊗ c') m).hom ≫
        (MonoidalLeftAction.actionAssocIso c c' m).hom =
      (ext.balance (η.toFunctor.obj c) c' m).hom ≫ (triangle c (c' ⊙ₗ m)).hom) ∧
  (∀ (c' c : C) (m : M),
    (ext.leftIso c' (η.toFunctor.obj c) m).hom ≫
        (ext.toFunctor.map (μₗ η.toFunctor c' c)).app m ≫ (triangle (c' ⊗ c) m).hom ≫
          (MonoidalLeftAction.actionAssocIso c' c m).hom =
      c' ⊴ₗ (triangle c m).hom) ∧
  (∀ (c : C) (m : M) (d : D),
    (ext.rightIso (η.toFunctor.obj c) m d).hom ≫ (triangle c (m ⊙ᵣ d)).hom =
      (triangle c m).hom ⊵ᵣ d ≫ (BimoduleCategory.middle k c m d).hom)

/-- Comparisons subject to the laws of a zigzag at `M`, whatever universal property `Bp` and
`Bq` have. -/
def BimoduleZigzagLeftData :=
  Σ' (ext : _) (iso : _) (triangle : _), IsBimoduleZigzagLeft Bp Bq η ε ext iso triangle

namespace BimoduleZigzagLeftData

variable {Bp Bq η ε} (z : BimoduleZigzagLeftData Bp Bq η ε)

/-- The balanced functor out of `(P, M)`. -/
abbrev ext : BimoduleBalancedFunctor k C C D P M M := z.1

/-- Its comparison on the objects `(m' ⊠ n, m)`. -/
abbrev iso := z.2.1

/-- Its comparison on the objects `(η c, m)`. -/
abbrev triangle := z.2.2.1

/-- The two comparisons are natural and coherent. -/
theorem coherent : IsBimoduleZigzagLeft Bp Bq η ε z.ext z.iso z.triangle := z.2.2.2

end BimoduleZigzagLeftData

/-- The coherence laws of a zigzag at `N`: for a balanced functor `ext` out of `(N, P)`, the
comparisons `iso` of its values on the objects `(n', m ⊠ n)` and `triangle` of its values on
the objects `(n, η c)` are natural and compatible with the balancings and with both actions. -/
def IsBimoduleZigzagRight (ext : BimoduleBalancedFunctor k D C C N P N)
    (iso : ∀ (n' : N) (m : M) (n : N),
      (ext.toFunctor.obj n').obj ((Bp.toFunctor.obj m).obj n) ≅
        ε.toFunctor.obj ((Bq.toFunctor.obj n').obj m) ⊙ₗ n)
    (triangle : ∀ (n : N) (c : C),
      (ext.toFunctor.obj n).obj (η.toFunctor.obj c) ≅ n ⊙ᵣ c) : Prop :=
  (∀ {a b : N} (f : a ⟶ b) (m : M) (n : N),
    (ext.toFunctor.map f).app ((Bp.toFunctor.obj m).obj n) ≫ (iso b m n).hom =
      (iso a m n).hom ≫ ε.toFunctor.map ((Bq.toFunctor.map f).app m) ⊵ₗ n) ∧
  (∀ (n' : N) {a b : M} (f : a ⟶ b) (n : N),
    (ext.toFunctor.obj n').map ((Bp.toFunctor.map f).app n) ≫ (iso n' b n).hom =
      (iso n' a n).hom ≫ ε.toFunctor.map ((Bq.toFunctor.obj n').map f) ⊵ₗ n) ∧
  (∀ (n' : N) (m : M) {a b : N} (f : a ⟶ b),
    (ext.toFunctor.obj n').map ((Bp.toFunctor.obj m).map f) ≫ (iso n' m b).hom =
      (iso n' m a).hom ≫ ε.toFunctor.obj ((Bq.toFunctor.obj n').obj m) ⊴ₗ f) ∧
  (∀ (n' : N) (c : C) (m : M) (n : N),
    (iso (n' ⊙ᵣ c) m n).hom ≫ ε.toFunctor.map (Bq.balance n' c m).hom ⊵ₗ n =
      (ext.balance n' c ((Bp.toFunctor.obj m).obj n)).hom ≫
        (ext.toFunctor.obj n').map (Bp.leftIso c m n).hom ≫ (iso n' (c ⊙ₗ m) n).hom) ∧
  (∀ (n' : N) (m : M) (d : D) (n : N),
    (ext.toFunctor.obj n').map (Bp.balance m d n).hom ≫ (iso n' m (d ⊙ₗ n)).hom ≫
        (MonoidalLeftAction.actionAssocIso _ d n).inv ≫
          (μᵣ ε.toFunctor ((Bq.toFunctor.obj n').obj m) d ≫
            ε.toFunctor.map (Bq.rightIso n' m d).hom) ⊵ₗ n =
      (iso n' (m ⊙ᵣ d) n).hom) ∧
  (∀ (d : D) (n' : N) (m : M) (n : N),
    d ⊴ₗ (iso n' m n).hom ≫ (MonoidalLeftAction.actionAssocIso d _ n).inv ≫
        (μₗ ε.toFunctor d ((Bq.toFunctor.obj n').obj m) ≫
          ε.toFunctor.map (Bq.leftIso d n' m).hom) ⊵ₗ n =
      (ext.leftIso d n' ((Bp.toFunctor.obj m).obj n)).hom ≫ (iso (d ⊙ₗ n') m n).hom) ∧
  (∀ (n' : N) (m : M) (n : N) (c : C),
    (iso n' m n).hom ⊵ᵣ c ≫ (BimoduleCategory.middle k _ n c).hom =
      (ext.rightIso n' ((Bp.toFunctor.obj m).obj n) c).hom ≫
        (ext.toFunctor.obj n').map (Bp.rightIso m n c).hom ≫ (iso n' m (n ⊙ᵣ c)).hom) ∧
  (∀ {a b : N} (f : a ⟶ b) (c : C),
    (ext.toFunctor.map f).app (η.toFunctor.obj c) ≫ (triangle b c).hom =
      (triangle a c).hom ≫ f ⊵ᵣ c) ∧
  (∀ (n : N) {a b : C} (f : a ⟶ b),
    (ext.toFunctor.obj n).map (η.toFunctor.map f) ≫ (triangle n b).hom =
      (triangle n a).hom ≫ n ⊴ᵣ f) ∧
  (∀ (n : N) (c' c : C),
    (ext.balance n c' (η.toFunctor.obj c)).hom ≫
        (ext.toFunctor.obj n).map (μₗ η.toFunctor c' c) ≫ (triangle n (c' ⊗ c)).hom ≫
          (MonoidalRightAction.actionAssocIso n c' c).hom =
      (triangle (n ⊙ᵣ c') c).hom) ∧
  (∀ (d : D) (n : N) (c : C),
    (ext.leftIso d n (η.toFunctor.obj c)).hom ≫ (triangle (d ⊙ₗ n) c).hom =
      d ⊴ₗ (triangle n c).hom ≫ (BimoduleCategory.middle k d n c).inv) ∧
  (∀ (n : N) (c c' : C),
    (ext.rightIso n (η.toFunctor.obj c) c').hom ≫
        (ext.toFunctor.obj n).map (μᵣ η.toFunctor c c') ≫ (triangle n (c ⊗ c')).hom ≫
          (MonoidalRightAction.actionAssocIso n c c').hom =
      (triangle n c).hom ⊵ᵣ c')

/-- Comparisons subject to the laws of a zigzag at `N`, whatever universal property `Bp` and
`Bq` have. -/
def BimoduleZigzagRightData :=
  Σ' (ext : _) (iso : _) (triangle : _), IsBimoduleZigzagRight Bp Bq η ε ext iso triangle

namespace BimoduleZigzagRightData

variable {Bp Bq η ε} (z : BimoduleZigzagRightData Bp Bq η ε)

/-- The balanced functor out of `(N, P)`. -/
abbrev ext : BimoduleBalancedFunctor k D C C N P N := z.1

/-- Its comparison on the objects `(n', m ⊠ n)`. -/
abbrev iso := z.2.1

/-- Its comparison on the objects `(n, η c)`. -/
abbrev triangle := z.2.2.1

/-- The two comparisons are natural and coherent. -/
theorem coherent : IsBimoduleZigzagRight Bp Bq η ε z.ext z.iso z.triangle := z.2.2.2

end BimoduleZigzagRightData

end Laws

section Zigzag

variable
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction C N] [BimoduleCategory k D C N]
  {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction C P] [BimoduleCategory k C C P]
  {Q : Type u} [Category.{v} Q] [Abelian Q] [Linear k Q]
  [MonoidalLeftAction D Q] [MonoidalRightAction D Q] [BimoduleCategory k D D Q]
  (Bp : BimoduleBalancedFunctor k C D C M N P) (Bq : BimoduleBalancedFunctor k D C D N M Q)
  (η : BimoduleFunctor k C C C P) (ε : BimoduleFunctor k D D Q D)

/-- For relative tensor products `Bp` of `M` and `N` and `Bq` of `N` and `M`, a unit `η` and a
counit `ε`: the data showing that the zigzag `M ⟶ P ⊠ M ⟶ M` is isomorphic to the identity. By the
universal property of `Bp`, the values `iso` make `ext` the composite of the associator and the
counit, and `triangle` is its isomorphism with the identity on the image of the unit.


-/
structure BimoduleZigzagLeft (_hBp : Bp.toBalancedFunctor.IsRelativeTensor)
    (_hBq : Bq.toBalancedFunctor.IsRelativeTensor) where
  /-- The composite `(M ⊠_D N) ⊠_C M ⟶ M`, as a balanced functor. -/
  ext : BimoduleBalancedFunctor k C C D P M M
  /-- On `(m' ⊠ n, m)` it is `m' ◁ ε (n ⊠ m)`. -/
  iso (m' : M) (n : N) (m : M) :
    (ext.toFunctor.obj ((Bp.toFunctor.obj m').obj n)).obj m ≅
      m' ⊙ᵣ ε.toFunctor.obj ((Bq.toFunctor.obj n).obj m)
  /-- It sends `(η c, m)` to `c ▷ m`. -/
  triangle (c : C) (m : M) :
    (ext.toFunctor.obj (η.toFunctor.obj c)).obj m ≅ c ⊙ₗ m
  /-- Both are natural and compatible with the balancings and with the two actions. -/
  coherent : IsBimoduleZigzagLeft Bp Bq η ε ext iso triangle

/-- For relative tensor products `Bp` of `M` and `N` and `Bq` of `N` and `M`, a unit `η` and a
counit `ε`: the data showing that the zigzag `N ⟶ N ⊠ P ⟶ N` is isomorphic to the identity. By the
universal property of `Bp`, the values `iso` make `ext` the composite of the associator and the
counit, and `triangle` is its isomorphism with the identity on the image of the unit.


-/
structure BimoduleZigzagRight (_hBp : Bp.toBalancedFunctor.IsRelativeTensor)
    (_hBq : Bq.toBalancedFunctor.IsRelativeTensor) where
  /-- The composite `N ⊠_C (M ⊠_D N) ⟶ N`, as a balanced functor. -/
  ext : BimoduleBalancedFunctor k D C C N P N
  /-- On `(n', m ⊠ n)` it is `ε (n' ⊠ m) ▷ n`. -/
  iso (n' : N) (m : M) (n : N) :
    (ext.toFunctor.obj n').obj ((Bp.toFunctor.obj m).obj n) ≅
      ε.toFunctor.obj ((Bq.toFunctor.obj n').obj m) ⊙ₗ n
  /-- It sends `(n, η c)` to `n ◁ c`. -/
  triangle (n : N) (c : C) :
    (ext.toFunctor.obj n).obj (η.toFunctor.obj c) ≅ n ⊙ᵣ c
  /-- Both are natural and compatible with the balancings and with the two actions. -/
  coherent : IsBimoduleZigzagRight Bp Bq η ε ext iso triangle

end Zigzag

end Canon
