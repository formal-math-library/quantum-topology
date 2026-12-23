import Canon.CategoryTheory.Monoidal.Module.Presentable
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Balancing

/-!
# Transformations that commute with balancings

For module categories in `Pr` a transformation of functors of two variables commutes with two
coherent balancings, as in `Canon.Balancing.Commutes`, exactly when it is a balanced natural
transformation, as in `CategoryTheory.Pr.IsBalancedNatTrans`.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

namespace Published3.Links.BalancingCommutes

universe w v u

variable {k : Type w} [CommRing k] {A M N E : Pr.{w, v, u} k} [MonoidalCategory A]
  [MonoidalRightAction A M] [MonoidalLeftAction A N] {P Q : M ⥤ N ⥤ E}

/-- The components of a natural transformation commute with two balancings exactly when the
transformation is balanced. -/
theorem commutes_iff (β : Canon.Balancing A P) (β' : Canon.Balancing A Q) (η : P ⟶ Q) :
    β.Commutes β' (fun m n ↦ (η.app m).app n) ↔
      Pr.IsBalancedNatTrans A η β.balance β'.balance :=
  Iff.rfl

end Published3.Links.BalancingCommutes
