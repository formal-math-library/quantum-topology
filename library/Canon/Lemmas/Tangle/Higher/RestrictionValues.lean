import Canon.Lemmas.Bordism.Higher.PointCountTheory
import Canon.Lemmas.HigherCat.CoherentReindexEval
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.Tangle.Higher.Configuration
import Canon.Tangle.Higher.Tower

/-!
# The values of restricted functors on tangles

A strict map out of framed bordisms, restricted to tangles, takes at every tangle of every level
its value at the tuple of pieces.  For tangles of dimension zero and the map that counts points
the value at a cell is the number of points of the tangle in that cell.  A functor into a diagram
with constant paths is strictly natural.

## Main results

* `HigherTangle.evalAt_restriction`.
* `HigherTangle.ncard_vertexPoints_toBord`.
* `HigherTangle.Tang.monoidalFun_evalAt_map`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Bundle

namespace HigherTangle

open HigherBord HigherCat InfinityCat

variable {m k : ℕ}

/-- The restriction of a natural transformation takes at a vertex of any level of the tangles,
in either end of the arrow, its value at the image of the vertex. -/
theorem evalAt_restriction (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k)
    (F : PBordFrGamma k k ⟶ C) (d : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ)
    (x : (arrowFunctor (Tang.empty 0 m k)).obj d _⦋0⦌) :
    (coherentHom.evalAt
        (CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙ (tailIndex m k).op)
        (F := arrowFunctor (Tang.empty 0 m k)) (G := underlyingEm.pointed m C) d x).app (op ⦋0⦌)
        (((Tang.restriction m C).app (op (zeroIndex k))).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans F)) =
      ((Functor.uncurry.map F).app ((arrowFunctor (deloopIndexUnit m k)).obj d)).app (op ⦋0⦌)
        (((Tang.toBordPointed m k).app d).app (op ⦋0⦌) x) := by
  refine (congrArg (fun g => g (symmMonoidalFun.ofNatTrans F))
    (congrArg (fun g => ConcreteCategory.hom (NatTrans.app g (op ⦋0⦌)))
      ((coherentHom.map_evalAt (F := Functor.uncurry.obj (PBordFrGamma k k))
        (G := Functor.uncurry.obj C) (arrowFunctor (deloopIndexUnit m k))
        (arrowFunctor_deloopIndexUnit_comp_snd m k) (Tang.toBordPointed m k)
        (𝟙 (underlyingEm.pointed m C)) d x).trans (Category.comp_id _)))).trans ?_
  exact coherentNat.evalAt_ofNatTrans _ _ _

/-- The points over the first vertex of the entry of a cell are those of the tangle in that
cell. -/
theorem ncard_vertexPoints_toBord {K : Fin (m + k) → SimplexCategory} {l : ℕ}
    (σ : TangSimplex 0 m k (fun i => (K i).len) l)
    (c : ∀ i, Fin (K (Fin.castAdd k i)).len) :
    (GraphInf.vertexPoints (σ.bordTuple.1.2
      (DeltaN.cellEquiv ((headIndex m k).obj K) c))).ncard =
      {x | x ∈ σ.piece c ∧ x.2.2 = ExtSimplex.vertex 0}.ncard := by
  have e : σ.bordTuple.1.2 (DeltaN.cellEquiv ((headIndex m k).obj K) c) =
      (σ.framedPiece c).graphInf :=
    congrArg (fun d => (σ.framedPiece d).graphInf) ((DeltaN.cellEquiv _).symm_apply_apply c)
  rw [e, ← Set.ncard_image_of_injective {x | x ∈ σ.piece c ∧ x.2.2 = ExtSimplex.vertex 0}
    (f := fun x : Total 0 (m + k) l => (squashTotal x).toInf) fun x y h => by
      have := congrArg unsquashTotal (Total.toInf_injective h)
      rwa [unsquashTotal_squashTotal, unsquashTotal_squashTotal] at this]
  congr 1
  ext y
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hy⟩
    obtain ⟨x, u, hx, -, rfl⟩ := σ.mem_graphInf_framedPiece.1 hz
    exact ⟨x.1, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hs⟩, rfl⟩
    refine ⟨⟨σ.bordPoint ⟨x, hx.1⟩ 0, σ.mem_graphInf_framedPiece.2
      ⟨⟨x, hx.1⟩, 0, hx, ?_, rfl⟩, rfl⟩, hs⟩
    rw [map_zero]
    exact Submodule.zero_mem _

/-- The values on the deloopings of a functor into a diagram with constant paths are strictly
natural in the multi-index. -/
theorem Tang.monoidalFun_evalAt_map
    (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    {d d' : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ} (g : d ⟶ d')
    (hG : HasConstantPaths (G.obj d')) (x : (arrowFunctor (Tang.empty 0 m k)).obj d _⦋0⦌)
    (Z : (Tang.monoidalFun m k G).Obj) :
    (coherentHom.evalAt
        (CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙ (tailIndex m k).op)
        (F := arrowFunctor (Tang.empty 0 m k)) (G := G) d'
        (((arrowFunctor (Tang.empty 0 m k)).map g).app (op ⦋0⦌) x)).app (op ⦋0⦌) Z =
      (G.map g).app (op ⦋0⦌) ((coherentHom.evalAt
        (CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙ (tailIndex m k).op)
        (F := arrowFunctor (Tang.empty 0 m k)) (G := G) d x).app (op ⦋0⦌) Z) := by
  let P := CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙ (tailIndex m k).op
  let F := arrowFunctor (Tang.empty 0 m k) ⊗
    (P ⋙ (NUpleSimplicialSpace.cell.{0} k).obj (zeroIndex k))
  have h := coherentNat.evalAt_map (F := F) (G := G) g hG
    (⟨x, ULift.up (Quot.mk _ (toZero (P.obj d).unop))⟩ : F.obj d _⦋0⦌)
  have e : ((F.map g).app (op ⦋0⦌) (⟨x, ULift.up (Quot.mk _ (toZero (P.obj d).unop))⟩ :
      F.obj d _⦋0⦌)) =
      ⟨((arrowFunctor (Tang.empty 0 m k)).map g).app (op ⦋0⦌) x,
        ULift.up (Quot.mk _ (toZero (P.obj d').unop))⟩ :=
    Prod.ext rfl (congrArg ULift.up (congrArg (Quot.mk _)
      (funext fun _ => Subsingleton.elim _ _)))
  rw [e] at h
  exact congrArg (fun f => f Z)
    (congrArg (fun f => ConcreteCategory.hom (NatTrans.app f (op ⦋0⦌))) h)

end HigherTangle
