import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Words
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Tensor.Basic

/-!
# Words of the two actions on linear presheaves

At an argument, a word of the action on the values is the word at the value, and a word of the
action on the arguments is the value at the word read backwards. The mates of dots and crossings
of the latter are those of the arguments, the crossing up to sign.

## Main definitions

* `Canon.TwoKacMoody.Action.backObj`, `Canon.TwoKacMoody.Action.backMap`: words read backwards.

## Main statements

* `Canon.TwoKacMoody.Action.preAction_mateDot_app`,
  `Canon.TwoKacMoody.Action.preAction_mateCross_app`: the mates on the arguments.
-/

noncomputable section

open CategoryTheory Opposite

namespace Canon.TwoKacMoody.Action

open SignedIndex

universe u v₁ v₂ w₁ w₂ z

variable {k : Type z} [CommRing k] {C₁ : Type v₁} [Category.{w₁} C₁] [Preadditive C₁]
  [Linear k C₁] {C₂ : Type v₂} [Category.{w₂} C₂] [Preadditive C₂] [Linear k C₂] {I : Type u}

section back

variable (A : Action k C₂ I)

/-- The object reached from `X` along a path, the first entry acting first. -/
def backObj : SignedSequence I → C₂ → C₂
  | [], X => X
  | s :: w, X => backObj w ((A.G s).obj X)

/-- The action of a path read backwards on morphisms. -/
def backMap : ∀ (w : SignedSequence I) {X Y : C₂}, (X ⟶ Y) → (A.backObj w X ⟶ A.backObj w Y)
  | [], _, _, f => f
  | s :: w, _, _, f => backMap w ((A.G s).map f)

lemma backObj_append : ∀ (u v : SignedSequence I) (X : C₂),
    A.backObj (u ++ v) X = A.backObj v (A.backObj u X)
  | [], _, _ => rfl
  | s :: u, v, X => backObj_append u v ((A.G s).obj X)

@[simp] lemma backMap_eqToHom : ∀ (w : SignedSequence I) {X Y : C₂} (h : X = Y),
    A.backMap w (eqToHom h) = eqToHom (congrArg (A.backObj w) h)
  | [], _, _, _ => rfl
  | s :: w, _, _, h => by
    show A.backMap w ((A.G s).map (eqToHom h)) = _
    rw [eqToHom_map, backMap_eqToHom w]
    rfl

end back

section pre

variable (C₁) (A₂ : Action k C₂ I)

lemma prePath_obj : ∀ (w : SignedSequence I) (M : LinearPresheaf k C₂ C₁) (X : C₂),
    ((preAction C₁ A₂).pathObj w M).obj.obj (op X) = M.obj.obj (op (A₂.backObj w X))
  | [], _, _ => rfl
  | s :: w, M, X => prePath_obj w M ((A₂.G s).obj X)

/-- The mate of a dot on the arguments is that of the arguments. -/
lemma preAction_mateDot_app (i : I) (M : LinearPresheaf k C₂ C₁) (X : C₂) :
    ((preAction C₁ A₂).mateDot i M).hom.app (op X) = M.obj.map (A₂.mateDot i X).op := by
  show M.obj.map ((A₂.G (neg i)).map (A₂.counitApp i X)).op ≫
    M.obj.map ((A₂.G (neg i)).map ((A₂.dot i).app ((A₂.G (neg i)).obj X))).op ≫
      M.obj.map (A₂.unitApp i ((A₂.G (neg i)).obj X)).op = _
  rw [M.map_op_comp, M.map_op_comp, mateDot, Functor.map_comp, Category.assoc]

/-- The mate of a crossing on the arguments is, up to sign, that of the arguments. -/
lemma preAction_mateCross_app (i j : I) (M : LinearPresheaf k C₂ C₁) (X : C₂) :
    ((preAction C₁ A₂).mateCross i j M).hom.app (op X) =
      (KLR.crossSign i j : k) • M.obj.map (A₂.mateCross i j X).op := by
  show M.obj.map ((A₂.G (neg j)).map ((A₂.G (neg i)).map (A₂.counitApp j X))).op ≫
    M.obj.map ((A₂.G (neg j)).map ((A₂.G (neg i)).map ((A₂.G (pos j)).map
        (A₂.counitApp i ((A₂.G (neg j)).obj X))))).op ≫
      ((KLR.crossSign i j : k) • M.obj.map ((A₂.G (neg j)).map ((A₂.G (neg i)).map
        (A₂.crossApp i j ((A₂.G (neg i)).obj ((A₂.G (neg j)).obj X))))).op) ≫
        M.obj.map ((A₂.G (neg j)).map
          (A₂.unitApp i ((A₂.G (pos j)).obj ((A₂.G (neg i)).obj ((A₂.G (neg j)).obj X))))).op ≫
          M.obj.map (A₂.unitApp j ((A₂.G (neg i)).obj ((A₂.G (neg j)).obj X))).op = _
  simp only [Linear.smul_comp, Linear.comp_smul, M.map_op_comp, mateCross, mateCrossInner,
    Functor.map_comp, Category.assoc]

end pre

end Canon.TwoKacMoody.Action

end
