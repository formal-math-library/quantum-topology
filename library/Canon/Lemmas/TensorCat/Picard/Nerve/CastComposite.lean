/-
Composites between objects equal to given ones.
-/
import Canon.TensorCat.Picard.BimodClass

/-!
# Transport of composites along equalities of objects

* `TensorCat.BimodClass.castComposite`: a composite of three objects of a class, read between
  equal objects; it is heterogeneously equal to the composite and is allowed when that is.
-/

noncomputable section

namespace TensorCat.BimodClass

universe w v u t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} {S : BimodClass.{w, v, u, t} k C}

/-- A composite between objects equal to given ones. -/
def castComposite {M N P M' N' P' : S.Obj} (hM : M = M') (hN : N = N') (hP : P = P')
    (c : FinBimodCat.Composite (S.toBimod M) (S.toBimod N) (S.toBimod P)) :
    FinBimodCat.Composite (S.toBimod M') (S.toBimod N') (S.toBimod P') :=
  hP ▸ hN ▸ hM ▸ c

theorem castComposite_heq {M N P M' N' P' : S.Obj} (hM : M = M') (hN : N = N') (hP : P = P')
    (c : FinBimodCat.Composite (S.toBimod M) (S.toBimod N) (S.toBimod P)) :
    HEq (castComposite hM hN hP c) c := by
  subst hM hN hP
  rfl

theorem isComposite_castComposite {M N P M' N' P' : S.Obj} (hM : M = M') (hN : N = N')
    (hP : P = P') {c : FinBimodCat.Composite (S.toBimod M) (S.toBimod N) (S.toBimod P)}
    (hc : S.IsComposite c) : S.IsComposite (castComposite hM hN hP c) := by
  subst hM hN hP
  exact hc

end TensorCat.BimodClass
