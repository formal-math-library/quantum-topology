import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Reversal.Balanced
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Reversal.Centered

/-!
# Composites of bimodules under reversal

A balanced functor exhibiting the composite of reversed bimodules exhibits, with its variables
exchanged, the composite of the bimodules in the other order, centred structures included.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.15.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v v₁ v₂ v₃ v₄ v₅ v₆ v₇ u u₁ u₂ u₃ u₄ u₅ u₆ u₇

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear
  MonoidalLeftAction.monoidalOppositeLeftAction MonoidalRightAction.monoidalOppositeRightAction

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

attribute [local instance] BimoduleCategory.mop

/-- The compatibility of two centred structures read backwards. -/
theorem inv_carries {X : Type*} [Category X] {a b la ra fa ba : X} {e : a ≅ b} {l : a ≅ la}
    {r : b ≅ ra} {f : fa ≅ ra} {t : fa ≅ ba} {g : la ≅ ba}
    (h : e.inv ≫ l.hom = r.hom ≫ f.inv ≫ t.hom ≫ g.inv) :
    e.hom ≫ r.hom = l.hom ≫ g.hom ≫ t.inv ≫ f.hom := by
  have h' := (Iso.inv_comp_eq e).1 h
  rw [h']
  simp

namespace BimoduleBalancedFunctor

/-- A balanced functor of reversed bimodules with its variables exchanged. -/
def flip (T : BimoduleBalancedFunctor k Eᴹᵒᵖ Dᴹᵒᵖ Cᴹᵒᵖ N M P) :
    BimoduleBalancedFunctor k C D E M N P where
  toBalancedFunctor := T.toBalancedFunctor.flip
  leftIso c m n := T.rightIso n m (MonoidalOpposite.mop c)
  rightIso m n e := T.leftIso (MonoidalOpposite.mop e) n m
  leftIso_naturality_left f m n := T.rightIso_naturality_right n m f.mop
  leftIso_naturality_middle c _ _ g n :=
    T.rightIso_naturality_middle n g (MonoidalOpposite.mop c)
  leftIso_naturality_right c m _ _ h :=
    T.rightIso_naturality_left h m (MonoidalOpposite.mop c)
  rightIso_naturality_left g n e :=
    T.leftIso_naturality_right (MonoidalOpposite.mop e) n g
  rightIso_naturality_middle m _ _ h e :=
    T.leftIso_naturality_middle (MonoidalOpposite.mop e) h m
  rightIso_naturality_right m n _ _ f := T.leftIso_naturality_left f.mop n m
  leftIso_assoc c c' m n :=
    T.rightIso_assoc n m (MonoidalOpposite.mop c') (MonoidalOpposite.mop c)
  leftIso_unit m n := T.rightIso_unit n m
  rightIso_assoc m n e e' :=
    T.leftIso_assoc (MonoidalOpposite.mop e') (MonoidalOpposite.mop e) n m
  rightIso_unit m n := T.leftIso_unit n m
  leftIso_balance c m d n := by
    have h := T.rightIso_balance n (MonoidalOpposite.mop d) m (MonoidalOpposite.mop c)
    exact flip_pentagon (A := (MonoidalRightAction.actionRight P (MonoidalOpposite.mop c)).mapIso
        (T.balance n (MonoidalOpposite.mop d) m))
      (B := T.balance n (MonoidalOpposite.mop d) (c ⊙ₗ m))
      (B' := (T.toFunctor.obj n).mapIso (BimoduleCategory.middle k c m d)) h
  rightIso_balance m d n e := by
    have h := T.leftIso_balance (MonoidalOpposite.mop e) n (MonoidalOpposite.mop d) m
    exact flip_pentagon (A := (MonoidalLeftAction.actionLeft P (MonoidalOpposite.mop e)).mapIso
        (T.balance n (MonoidalOpposite.mop d) m))
      (B' := T.balance (MonoidalOpposite.mop e ⊙ₗ n) (MonoidalOpposite.mop d) m)
      (B := (T.toFunctor.mapIso (BimoduleCategory.middle k d n e)).app m) h
  leftIso_rightIso c m n e := by
    have h := T.leftIso_rightIso (MonoidalOpposite.mop e) n m (MonoidalOpposite.mop c)
    refine ((Iso.eq_inv_comp (BimoduleCategory.middle k c ((T.toFunctor.obj n).obj m) e)).1 ?_).symm
    exact h

variable {A : Type u} [Category.{v₁} A] [MonoidalCategory A]
  {F : A ⥤ DrinfeldCenter C} [F.Monoidal] {G : A ⥤ DrinfeldCenter D} [G.Monoidal]
  {H : A ⥤ DrinfeldCenter E} [H.Monoidal]

/-- Exchanging the variables carries reversed centred structures to the centred structures. -/
theorem CarriesCentering.flip {T : BimoduleBalancedFunctor k Eᴹᵒᵖ Dᴹᵒᵖ Cᴹᵒᵖ N M P}
    {η : CenteredStructure k F G M} {η' : CenteredStructure k G H N}
    {θ : CenteredStructure k F H P} (h : T.CarriesCentering η'.mop η.mop θ.mop) :
    T.flip.CarriesCentering η η' θ := fun a m n ↦
  inv_carries (e := θ.iso a ((T.toFunctor.obj n).obj m))
    (l := T.rightIso n m (MonoidalOpposite.mop (F.obj a).1))
    (r := T.leftIso (MonoidalOpposite.mop (H.obj a).1) n m)
    (f := (T.toFunctor.mapIso (η'.iso a n)).app m)
    (t := T.balance n (MonoidalOpposite.mop (G.obj a).1) m)
    (g := (T.toFunctor.obj n).mapIso (η.iso a m)) (h a n m)

end BimoduleBalancedFunctor

end Canon
