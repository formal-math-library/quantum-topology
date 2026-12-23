import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.ReverseBimodule

/-!
# Balanced functors under reversal

A balanced functor out of `M` and `N` over `D` is a balanced functor out of `N` and `M` over
`Dᴹᵒᵖ` with the variables exchanged. This is an equivalence of categories compatible with
composition, so it carries balanced Deligne–Kelly products to balanced Deligne–Kelly products.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u u₁ u₂ u₃ u₄

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear

variable {k : Type w} [CommRing k]
  {D : Type u₁} [Category.{v} D] [MonoidalCategory D]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction D M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction D N]
  {L : Type u₄} [Category.{v} L] [Preadditive L] [Linear k L]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction

namespace BalancedFunctor

/-- A balanced functor over `Dᴹᵒᵖ` with its variables exchanged. -/
def flip (T : BalancedFunctor k Dᴹᵒᵖ N M L) : BalancedFunctor k D M N L where
  toFunctor := T.toFunctor.flip
  rightExactLinear_left m := T.rightExactLinear_right m
  rightExactLinear_right n := T.rightExactLinear_left n
  balance m d n := (T.balance n (MonoidalOpposite.mop d) m).symm
  balance_naturality_left f d n := flip_square
    (T.balance_naturality_right n (MonoidalOpposite.mop d) f)
  balance_naturality_middle m _ _ g n := flip_square (T.balance_naturality_middle n g.mop m)
  balance_naturality_right m d _ _ h := flip_square
    (T.balance_naturality_left h (MonoidalOpposite.mop d) m)
  pentagon m d d' n := flip_pentagon
    (B := T.balance (d' ⊙ₗ n) (MonoidalOpposite.mop d) m)
    (B' := T.balance n (MonoidalOpposite.mop d') (m ⊙ᵣ d))
    (T.pentagon n (MonoidalOpposite.mop d') (MonoidalOpposite.mop d) m) |>.trans (by rfl)
  triangle m n :=
    (Iso.inv_comp_eq _).2 (T.triangle n m).symm

/-- A balanced functor over `D` as one over `Dᴹᵒᵖ` with its variables exchanged. -/
def unflip (T : BalancedFunctor k D M N L) : BalancedFunctor k Dᴹᵒᵖ N M L where
  toFunctor := T.toFunctor.flip
  rightExactLinear_left n := T.rightExactLinear_right n
  rightExactLinear_right m := T.rightExactLinear_left m
  balance n d m := (T.balance m d.unmop n).symm
  balance_naturality_left f d m := flip_square (T.balance_naturality_right m d.unmop f)
  balance_naturality_middle n _ _ g m := flip_square (T.balance_naturality_middle m g.unmop n)
  balance_naturality_right n d _ _ h := flip_square (T.balance_naturality_left h d.unmop n)
  pentagon n d d' m := flip_pentagon
    (B := T.balance (m ⊙ᵣ d'.unmop) d.unmop n)
    (B' := T.balance m d'.unmop (d.unmop ⊙ₗ n))
    (T.pentagon m d'.unmop d.unmop n)
  triangle n m := (Iso.inv_comp_eq _).2 (T.triangle m n).symm

variable (k D M N L)

/-- Exchanging the variables, as a functor. -/
def flipFunctor : BalancedFunctor k Dᴹᵒᵖ N M L ⥤ BalancedFunctor k D M N L where
  obj := flip
  map {T T'} α :=
    { toNatTrans := (CategoryTheory.flipFunctor N M L).map α.toNatTrans
      comm := fun m d n ↦ (flip_square (e := T.balance n (MonoidalOpposite.mop d) m)
        (e' := T'.balance n (MonoidalOpposite.mop d) m)
        (α.comm n (MonoidalOpposite.mop d) m).symm).symm }

/-- Exchanging the variables backwards, as a functor. -/
def unflipFunctor : BalancedFunctor k D M N L ⥤ BalancedFunctor k Dᴹᵒᵖ N M L where
  obj := unflip
  map {T T'} α :=
    { toNatTrans := (CategoryTheory.flipFunctor M N L).map α.toNatTrans
      comm := fun n d m ↦ (flip_square (e := T.balance m d.unmop n)
        (e' := T'.balance m d.unmop n) (α.comm m d.unmop n).symm).symm }

/-- Exchanging the variables on balanced functors cocontinuous in each variable. -/
def flipCocontinuous : CocontinuousBalancedFunctor k Dᴹᵒᵖ N M L ⥤
    CocontinuousBalancedFunctor k D M N L :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ flipFunctor k D M N L)
    fun T ↦ ⟨T.property.cocontinuousLinear_right, T.property.cocontinuousLinear_left⟩

instance : (flipCocontinuous k D M N L).IsEquivalence where
  faithful := ⟨fun {T T'} f g h ↦ by
    apply ObjectProperty.hom_ext
    exact congrArg ((unflipFunctor k D M N L).map ·) congr($(h).hom)⟩
  full := ⟨fun {T T'} f ↦ ⟨ObjectProperty.homMk ((unflipFunctor k D M N L).map f.hom), rfl⟩⟩
  essSurj := ⟨fun T ↦ ⟨⟨unflip T.obj,
    T.property.cocontinuousLinear_right, T.property.cocontinuousLinear_left⟩, ⟨Iso.refl _⟩⟩⟩

variable {k D M N} {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- Exchanging the variables keeps being a balanced Deligne–Kelly product. -/
theorem IsBalancedDeligneKellyProduct.flip {T : BalancedFunctor k Dᴹᵒᵖ N M P}
    (h : T.IsBalancedDeligneKellyProduct) : T.flip.IsBalancedDeligneKellyProduct where
  isLocallyPresentable := h.isLocallyPresentable
  isCocontinuousBilinear :=
    ⟨h.isCocontinuousBilinear.cocontinuousLinear_right,
      h.isCocontinuousBilinear.cocontinuousLinear_left⟩
  isEquivalence L _ _ _ _ := by
    have := h.isEquivalence L
    exact Functor.isEquivalence_of_iso
      (F := cocontinuousPostcomp h.isCocontinuousBilinear L ⋙ flipCocontinuous k D M N L)
      (NatIso.ofComponents (fun G ↦ Iso.refl _) fun f ↦
        (Category.comp_id _).trans (Category.id_comp _).symm)

end BalancedFunctor

end Canon
