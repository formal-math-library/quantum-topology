/-
Gluing the simplicial group of homeomorphisms.
-/
import Canon.Lemmas.StatementNotions.PLHomeoGroup.Inverses
import Canon.StatementNotions.PLHomeoGluing

/-!
# Gluing the simplicial group of homeomorphisms

If `Z` is obtained from `X` by gluing, then the homeomorphisms of `X` that fix the boundary induce
homeomorphisms of `Z`.  On chains this is `PLBlob.Gluing.IsCompatible.homeoChainsMap`.

## Main definitions

* `PLBlob.Gluing.homeoGroupMap g`: the map of the simplicial groups.
-/

open CategoryTheory

noncomputable section

namespace PLBlob.Gluing

variable {k : ℕ} {X Z : Manifold (k + 1)} (g : Gluing X Z)

open homeoSimplices in
/-- The simplex of homeomorphisms of the glued manifold that is induced by one of `X`. -/
def glueSimplex {j : SimplexCategoryᵒᵖ} (f : (homeoGroup X).obj j) : (homeoGroup Z).obj j :=
  homeoSimplices.mk (fun t => descend g g (eval f t))
    (g.isCompatible_one.isPLFamily_descend (bijective_eval f) (eval_incl f) (isPLFamily_eval f))
    (fun t => g.isCompatible_one.bijective_descend (bijective_eval f t) (eval_incl f t))
    fun t => g.isCompatible_one.descend_incl (bijective_eval f t) (eval_incl f t)

theorem member_glueSimplex {j : SimplexCategoryᵒᵖ} (f : (homeoGroup X).obj j) (t) (x : X) :
    homeoGroup.member (g.glueSimplex f) t (g.proj x) = g.proj (homeoGroup.member f t x) :=
  g.isCompatible_one.descend_proj (homeoSimplices.bijective_eval f t)
    (homeoSimplices.eval_incl f t) x

/-- The map of simplicial groups that sends a family of homeomorphisms of `X` to the induced family
of homeomorphisms of the glued manifold. -/
def homeoGroupMap : homeoGroup X ⟶ homeoGroup Z where
  app _ := GrpCat.ofHom
    { toFun := g.glueSimplex
      map_one' := homeoGroup.ext fun t => g.proj_surjective.forall.2 (g.member_glueSimplex 1 t)
      map_mul' f f' := homeoGroup.ext fun t => g.proj_surjective.forall.2 fun x =>
        (g.member_glueSimplex (f * f') t x).trans <| (g.member_glueSimplex f t _).symm.trans <|
          congrArg _ (g.member_glueSimplex f' t x).symm }
  naturality _ _ _ := rfl

end PLBlob.Gluing

end
