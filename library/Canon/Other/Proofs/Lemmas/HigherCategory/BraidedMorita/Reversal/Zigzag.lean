import Canon.Other.Proofs.HigherCategory.TensorMorita.Zigzag
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Reversal.BimoduleBalanced
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Reversal.Hom
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.ZigzagLaws

/-!
# Zigzags under reversal

Exchanging all variables turns a zigzag between reversed bimodules at the left into one at the
right, and conversely.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear
  monoidalOppositeMonoidalPreadditive monoidalOppositeMonoidalLinear
  MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction BimoduleCategory.regular
  MonoidalLeftAction.monoidalOppositeLeftAction MonoidalRightAction.monoidalOppositeRightAction
  BimoduleCategory.mop

variable {k : Type w} [CommRing k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [∀ X : Cᴹᵒᵖ, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : Cᴹᵒᵖ, PreservesFiniteColimits (tensorRight X)]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]
  [∀ X : Dᴹᵒᵖ, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : Dᴹᵒᵖ, PreservesFiniteColimits (tensorRight X)]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction C N] [BimoduleCategory k D C N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction C P] [BimoduleCategory k C C P]
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction D Q] [MonoidalRightAction D Q] [BimoduleCategory k D D Q]
  {Bp : BimoduleBalancedFunctor k Cᴹᵒᵖ Dᴹᵒᵖ Cᴹᵒᵖ N M P}
  {Bq : BimoduleBalancedFunctor k Dᴹᵒᵖ Cᴹᵒᵖ Dᴹᵒᵖ M N Q}
  {η : BimoduleFunctor k Cᴹᵒᵖ Cᴹᵒᵖ Cᴹᵒᵖ P} {ε : BimoduleFunctor k Dᴹᵒᵖ Dᴹᵒᵖ Q Dᴹᵒᵖ}

/-- The square of a zigzag with two balancings, read backwards. -/
theorem inv_zigzag {X : Type*} [Category X] {a b a₁ c c₁ : X} {x : a ⟶ b} {y : c ⟶ c₁}
    {t : b ≅ c₁} {e : a₁ ≅ c} {l : a₁ ≅ a} (h : x ≫ t.hom = l.inv ≫ e.hom ≫ y) :
    y ≫ t.inv = e.inv ≫ l.hom ≫ x := by
  have hx : x = l.inv ≫ e.hom ≫ y ≫ t.inv := by
    rw [← cancel_mono t.hom, h]
    simp
  rw [hx]
  simp

/-- The square of a zigzag with two balancings, read backwards in the other order. -/
theorem inv_zigzag' {X : Type*} [Category X] {a b a₁ c c₁ : X} {x : a ⟶ b} {y : c ⟶ c₁}
    {t : b ≅ c₁} {e : a ≅ a₁} {l : a₁ ≅ c} (h : x ≫ t.hom = e.hom ≫ l.hom ≫ y) :
    y ≫ t.inv = l.inv ≫ e.inv ≫ x := by
  have hx : x = e.hom ≫ l.hom ≫ y ≫ t.inv := by
    rw [← cancel_mono t.hom, h]
    simp
  rw [hx]
  simp

/-- A right zigzag of reversed bimodules is a left zigzag of the bimodules. -/
def BimoduleZigzagRightData.flip (z : BimoduleZigzagRightData Bp Bq η ε) :
    BimoduleZigzagLeftData Bp.flip Bq.flip η.ofOppositeUnit ε.ofOppositeCounit :=
  ⟨z.ext.flip,
    fun m' n m => z.iso m n m',
    fun c m => z.triangle m (MonoidalOpposite.mop c),
    ⟨fun f n m => z.coherent.iso_naturality_right m n f,
     fun m' _ _ f m => z.coherent.iso_naturality_middle m f m',
     fun m' n _ _ f => z.coherent.iso_naturality_left f n m',
     fun m' d n m => (Iso.inv_comp_eq
       ((z.ext.toFunctor.obj m).mapIso (Bp.balance n (MonoidalOpposite.mop d) m'))).2
         (z.coherent.iso_balance_snd m n (MonoidalOpposite.mop d) m').symm,
     fun m' n c m => inv_zigzag'
       (t := ((MonoidalLeftAction.actionRight Dᴹᵒᵖ m').mapIso
         (ε.toFunctor.mapIso (Bq.balance m (MonoidalOpposite.mop c) n))))
       (e := z.ext.balance m (MonoidalOpposite.mop c) ((Bp.toFunctor.obj n).obj m'))
       (l := (z.ext.toFunctor.obj m).mapIso (Bp.leftIso (MonoidalOpposite.mop c) n m'))
       (z.coherent.iso_balance_fst m (MonoidalOpposite.mop c) n m'),
     fun c m' n m => z.coherent.iso_rightAction m n m' (MonoidalOpposite.mop c),
     fun m' n m d => z.coherent.iso_leftAction (MonoidalOpposite.mop d) m n m',
     fun f m => z.coherent.triangle_naturality_right m f.mop,
     fun c _ _ f => z.coherent.triangle_naturality_left f (MonoidalOpposite.mop c),
     fun c c' m => (Iso.eq_inv_comp _).2
       (z.coherent.triangle_balance m (MonoidalOpposite.mop c') (MonoidalOpposite.mop c)),
     fun c' c m =>
       z.coherent.triangle_rightAction m (MonoidalOpposite.mop c) (MonoidalOpposite.mop c'),
     fun c m d =>
       z.coherent.triangle_leftAction (MonoidalOpposite.mop d) m (MonoidalOpposite.mop c)⟩⟩

/-- A left zigzag of reversed bimodules is a right zigzag of the bimodules. -/
def BimoduleZigzagLeftData.flip (z : BimoduleZigzagLeftData Bp Bq η ε) :
    BimoduleZigzagRightData Bp.flip Bq.flip η.ofOppositeUnit ε.ofOppositeCounit :=
  ⟨z.ext.flip,
    fun n' m n => z.iso n m n',
    fun n c => z.triangle (MonoidalOpposite.mop c) n,
    ⟨fun f m n => z.coherent.iso_naturality_right n m f,
     fun n' _ _ f n => z.coherent.iso_naturality_middle n f n',
     fun n' m _ _ f => z.coherent.iso_naturality_left f m n',
     fun n' c m n => inv_zigzag
       (t := ((MonoidalRightAction.actionLeft Dᴹᵒᵖ n).mapIso
         (ε.toFunctor.mapIso (Bq.balance m (MonoidalOpposite.mop c) n'))))
       (e := z.ext.balance ((Bp.toFunctor.obj n).obj m) (MonoidalOpposite.mop c) n')
       (l := (z.ext.toFunctor.mapIso (Bp.rightIso n m (MonoidalOpposite.mop c))).app n')
       (z.coherent.iso_balance_snd n m (MonoidalOpposite.mop c) n'),
     fun n' m d n => (Iso.inv_comp_eq
       ((z.ext.toFunctor.mapIso (Bp.balance n (MonoidalOpposite.mop d) m)).app n')).2
         (z.coherent.iso_balance_fst n (MonoidalOpposite.mop d) m n').symm,
     fun d n' m n => z.coherent.iso_rightAction n m n' (MonoidalOpposite.mop d),
     fun n' m n c => z.coherent.iso_leftAction (MonoidalOpposite.mop c) n m n',
     fun f c => z.coherent.triangle_naturality_right (MonoidalOpposite.mop c) f,
     fun n _ _ f => z.coherent.triangle_naturality_left f.mop n,
     fun n c' c => (Iso.inv_comp_eq _).2
       (z.coherent.triangle_balance (MonoidalOpposite.mop c) (MonoidalOpposite.mop c') n),
     fun d n c =>
       z.coherent.triangle_rightAction (MonoidalOpposite.mop c) n (MonoidalOpposite.mop d),
     fun n c c' =>
       z.coherent.triangle_leftAction (MonoidalOpposite.mop c') (MonoidalOpposite.mop c) n⟩⟩

end Canon
