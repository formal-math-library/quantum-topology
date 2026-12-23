import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Product
import Canon.Published3.ModuleCategory.InternalHomFunctor

/-!
# The internal Hom functor as a module functor

Let a monoidal category `C` act on a category `L`, and let `U` be a right adjoint of the action
`c ↦ c ⊙ₗ g` on an object `g` of `L`.  The proofs make `U` a lax module functor, and a cocontinuous
module functor if its structure maps are invertible.  This is the official module functor
`Hom(g, -)`, for any choice of the internal Homs out of `g`.

## Main definitions and results

* `Published3.Links.InternalHomFunctor.comparison`: the isomorphism of `U l` with `Hom(g, l)`.
* `Published3.Links.InternalHomFunctor.homLaxLeftLinear_comparison`: it respects the lax structures.
* `Published3.Links.InternalHomFunctor.homObjIso`: it is an isomorphism of module functors.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

noncomputable section

namespace Published3.Links.InternalHomFunctor

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : Type u} [Category.{v} L]
  [MonoidalLeftAction C L] {g : L} {U : L ⥤ C} (adj : actionRight C g ⊣ U)
  (ih : ∀ l : L, InternalHom C g l)

/-- The values of a right adjoint of the action on `g` are the internal Homs out of `g`. -/
def comparison (l : L) : U.obj l ≅ (ih l).obj where
  hom := (ih l).homEquiv _ (Canon.InternalEnd.ev adj l)
  inv := Canon.InternalEnd.transpose adj (ih l).ev
  hom_inv_id := Canon.InternalEnd.ext adj
    (by simp [InternalHom.homEquiv_actionHomLeft_comp_ev])
  inv_hom_id := (ih l).hom_ext_ev (by simp [InternalHom.homEquiv_actionHomLeft_comp_ev])

/-- The isomorphism carries the evaluation to the evaluation. -/
@[reassoc]
theorem comparison_ev (l : L) :
    (comparison adj ih l).hom ⊵ₗ g ≫ (ih l).ev = Canon.InternalEnd.ev adj l :=
  InternalHom.homEquiv_actionHomLeft_comp_ev _ _

/-- The isomorphism is natural. -/
theorem comparison_naturality {l l' : L} (f : l ⟶ l') :
    U.map f ≫ (comparison adj ih l').hom = (comparison adj ih l).hom ≫ Ostrik.ihomMap ih f := by
  refine (ih l').hom_ext_ev ?_
  rw [comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc, comparison_ev,
    Ostrik.ihomMap_ev, comparison_ev_assoc, Canon.InternalEnd.map_ev]

/-- **The structure maps** `c ⊗ Hom(g, l) ⟶ Hom(g, c ⊙ₗ l)` agree. -/
theorem homLaxLeftLinear_comparison (c : C) (l : L) :
    (Canon.CocontinuousModuleFunctor.homLaxLeftLinear adj).μₗ c l ≫
        (comparison adj ih (c ⊙ₗ l)).hom =
      c ◁ (comparison adj ih l).hom ≫ internalHomComparison ih c l := by
  refine (ih (c ⊙ₗ l)).hom_ext_ev ?_
  change (Canon.InternalEnd.tau adj c l ≫ _) ⊵ₗ g ≫ _ = (_ ≫ Ostrik.tau ih c l) ⊵ₗ g ≫ _
  rw [comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc, comparison_ev,
    Canon.InternalEnd.tau_ev, Ostrik.tau_ev, whiskerLeft_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp, comparison_ev]

variable {k : Type w} [CommRing k] [Preadditive C] [Linear k C] [Preadditive L] [Linear k L]
  [∀ c l, IsIso (Canon.InternalEnd.tau adj c l)] (hU : Canon.IsCocontinuousLinear k U)
  (h : ∀ (c : C) (l : L), IsIso (internalHomComparison ih c l))

/-- **The module functor** `Hom(g, -)`: the one of the proofs is isomorphic to the official one. -/
def homObjIso :
    (⟨(Canon.CocontinuousModuleFunctor.homObj adj hU).obj.functor⟩ : ModuleFunctor C L C) ≅
      internalHomModuleFunctor ih h :=
  ModuleFunctor.isoMk (NatIso.ofComponents (comparison adj ih) (comparison_naturality adj ih))
    fun c l => by
      have := h c l
      change (comparison adj ih (c ⊙ₗ l)).hom ≫ inv (internalHomComparison ih c l) =
        inv (Canon.InternalEnd.tau adj c l) ≫ c ◁ (comparison adj ih l).hom
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact homLaxLeftLinear_comparison adj ih c l

/-- The isomorphism of module functors carries the evaluation to the evaluation. -/
theorem homObjIso_ev (l : L) :
    (homObjIso adj ih hU h).hom.natTrans.app l ⊵ₗ g ≫ (ih l).ev = Canon.InternalEnd.ev adj l :=
  comparison_ev adj ih l

end Published3.Links.InternalHomFunctor

end
