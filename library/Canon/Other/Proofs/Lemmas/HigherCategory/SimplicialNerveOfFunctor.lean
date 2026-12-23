import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Simplices of the coherent nerve from strict chains

A functor from a finite linear order into the ordinary category under a simplicial category gives
a simplex of the coherent nerve, constant on all path spaces.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory

universe u

namespace Canon

variable {C : Type u} [Category.{0} C] [SimplicialCategory.{0} C] {m : ℕ}

/-- The simplex of the coherent nerve given by a strict chain of morphisms. -/
noncomputable def simplexOfChain (F : ULift.{0} (Fin (m + 1)) ⥤ C) :
    (SimplicialNerve C).obj (op ⦋m⦌) where
  obj x := F.obj x.as
  map x y :=
    { app := fun L ↦ ↾fun p ↦ ((F.obj x.as ⟶[SSet] F.obj y.as)).map
        (SimplexCategory.const L.unop ⦋0⦌ 0).op
        (homEquiv' (F.obj x.as) (F.obj y.as)
            (F.map (homOfLE (SimplicialThickening.Path.le (p.obj 0)))))
      naturality := fun L L' u ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
        refine Eq.trans ?_ ((F.obj x.as ⟶[SSet] F.obj y.as).map_comp_apply _ u _)
        refine congrArg (fun k ↦ (F.obj x.as ⟶[SSet] F.obj y.as).map k _) ?_
        exact Quiver.Hom.unop_inj (Subsingleton.elim _ _) }
  map_id x := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    show (F.obj x.as ⟶[SSet] F.obj x.as).map _ (homEquiv' _ _ (F.map _)) = _
    rw [Subsingleton.elim (homOfLE _) (𝟙 x.as), F.map_id]
    dsimp [homEquiv']
    rw [eHomEquiv_id]
    exact (NatTrans.naturality_apply (eId SSet (F.obj x.as))
      (SimplexCategory.const L.unop ⦋0⦌ 0).op PUnit.unit).symm)
  map_comp x y z := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    show (F.obj x.as ⟶[SSet] F.obj z.as).map _ (homEquiv' _ _ (F.map _)) = _
    rw [Subsingleton.elim (homOfLE _) (homOfLE (SimplicialThickening.Path.le (p.1.obj 0)) ≫
      homOfLE (SimplicialThickening.Path.le (p.2.obj 0))), F.map_comp]
    dsimp [homEquiv']
    rw [eHomEquiv_comp]
    exact (NatTrans.naturality_apply (eComp SSet (F.obj x.as) (F.obj y.as) (F.obj z.as))
      (SimplexCategory.const L.unop ⦋0⦌ 0).op _).symm)

end Canon
