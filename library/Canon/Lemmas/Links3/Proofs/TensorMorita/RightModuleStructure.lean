import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Lemmas.Links3.Proofs.TensorMorita.Bimodule
import Canon.Lemmas.TensorCat.LaxLineator
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Associativity
import Canon.Published3.TensorCat.BalancedRightModule

/-!
# Right module structures on balanced functors

The proofs on the associativity of balanced products use coherent isomorphisms
`F (m, n) ⊙ᵣ e ≅ F (m, n ⊙ᵣ e)` for a balanced functor `F` on `M × N`, where a second category acts
on `N` from the right.  These are the official right module structures on `F`.

## Main result

* `Published3.Links.BalancedRightModule.equiv`: the correspondence, which keeps the isomorphisms.
-/

universe w v u

namespace Published3.Links.BalancedRightModule

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxRightLinear Functor.RightLinear

variable {k : Type w} [Field k]
  {A : Type u} [Category.{v} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {E : Type u} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction A N] [MonoidalRightAction E N] [B : Canon.BimoduleCategory k A E N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalRightAction E P]

/-- **Right module structures on balanced functors**: the coherent isomorphisms of the proofs for a
balanced functor are the official right module structures on it, with the same isomorphisms. -/
def equiv (F : TensorCat.BalancedFunctor k A M N P) :
    Canon.BalancedFunctor.RightComparison (E := E) F.toOther ≃
      letI := (bimoduleCategoryEquiv B).1
      BalancedFunctor.RightModuleStructure F E :=
  letI := (bimoduleCategoryEquiv B).1
  { toFun c :=
      { rightLinear := fun m => TensorCat.rightLinearOfLaxLineator (F.functor.obj m) (c.iso m)
          (fun n _ _ f => c.naturality_right m n f) (fun g e => c.naturality_middle m g e)
          (c.assoc m) fun n => (c.unit m n).symm
        naturality := fun g n e => (CommSq.vert_inv ⟨c.naturality_left g n e⟩).w
        balancing := fun m a n e => by
          change (F.balancing m a (n ⊙ᵣ e)).hom ≫ (F.functor.obj m).map (B.middle a n e).inv ≫
            (c.iso m (a ⊙ₗ n) e).inv = (c.iso (m ⊙ᵣ a) n e).inv ≫ (F.balancing m a n).hom ⊵ᵣ e
          exact (Category.assoc _ _ _).symm.trans
            (CommSq.vert_inv ⟨c.balance_comm m a n e⟩).w }
    invFun c :=
      letI := c.rightLinear
      { iso := fun m n e => μᵣIso (F.functor.obj m) n e
        naturality_left := fun {m m'} g n e => (CommSq.vert_inv
          (g := (μᵣIso (F.functor.obj m) n e).symm) (h := (μᵣIso (F.functor.obj m') n e).symm)
          ⟨c.naturality g n e⟩).w
        naturality_middle := fun m _ _ h e => μᵣ_naturality_left (F.functor.obj m) h e
        naturality_right := fun m n _ _ f => μᵣ_naturality_right (F.functor.obj m) n f
        assoc := fun m n e e' => μᵣ_associativity (F.functor.obj m) n e e'
        unit := fun m n => (μᵣ_unitality (F.functor.obj m) n).symm
        balance_comm := fun m a n e => (CommSq.vert_inv
          (g := (μᵣIso (F.functor.obj (m ⊙ᵣ a)) n e).symm)
          (h := (μᵣIso (F.functor.obj m) (a ⊙ₗ n) e).symm)
          ⟨(Category.assoc _ _ _).trans (c.balancing m a n e)⟩).w }
    left_inv _ := rfl
    right_inv _ := rfl }

end Published3.Links.BalancedRightModule
