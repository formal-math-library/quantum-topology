import Canon.CobordismLurie.AnyUniverse
import Canon.Lemmas.Bordism.Higher.FrameRestriction
import Canon.Lemmas.HigherCat.MonoidalFunAction

/-!
# Values of lifted theories restricted along frames

A functor restricted along a pairing at a constant parameter takes at an object the value of the
functor at that object paired with the parameter. For the lifted bordisms with an
`(X, E)`-structure and the frames of `E`, the value at the framed point is the value at the point
with the structure of the frame.

## Main results

* `StandardForms.AnySize.evalObj_pair_const`: the value of a functor restricted along a pairing.
* `StandardForms.AnySize.liftedEvalPoint_liftedEvalFrames_const`: the case of the frames.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite
open HigherCat HigherBord CobordismLurie

namespace StandardForms.AnySize

/-- A simplex of functors, restricted along a pairing `j` at a constant simplex `s` and evaluated
at an object `p`, is its value at the object `j (p, s)`. -/
theorem evalObj_pair_const {n : ℕ} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} {S : SSet.{w}}
    (j : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.obj m).obj K ⊗ S ⟶ (A'.obj m).obj K)
    (hmap : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (A.obj m).map g ▷ S ≫ j m K' = j m K ≫ (A'.obj m).map g)
    (happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.map f).app K ▷ S ≫ j m' K = j m K ≫ (A'.map f).app K)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (s : S _⦋0⦌) (p : (A.obj (1 : ℕ)).Obj)
    (k : SimplexCategoryᵒᵖ) (T : (symmMonoidalFun A' C).core.obj k) :
    (symmMonoidalFun.evalObj C p).app k
        ((symmMonoidalFun.pair j hmap happ C).app k (T, S.map (k.unop.const ⦋0⦌ 0).op s)) =
      (symmMonoidalFun.evalObj C
        ((j (1 : ℕ) (op (zeroIndex n))).app (op ⦋0⦌) (p, s))).app k T := by
  rw [symmMonoidalFun.evalObj_eq, symmMonoidalFun.evalObj_eq]
  refine congrArg SSet.yonedaEquiv ?_
  refine (congrArg (fun β => CoherentFamily.evalAt _ _ (CoherentFamily.pair _ β T.1))
    (yonedaEquiv_symm_map_const s k)).trans ?_
  exact CoherentFamily.evalAt_pair_const _ s _ _ T.1

/-- A simplex of theories on the lifted bordisms with an `(X, E)`-structure, restricted along the
constant frame `b` to the lifted framed bordisms and evaluated at the framed point, is its value at
the point with the structure of `b`. -/
theorem liftedEvalPoint_liftedEvalFrames_const {n : ℕ} {X : Type} [TopologicalSpace X]
    {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (b : Bundle.OrthonormalFrameB n E)
    (k : SimplexCategoryᵒᵖ)
    (T : (symmMonoidalFun
      (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.obj k) :
    (liftedEvalPoint n C).app k
        (((liftedEvalFrames n E C).app k T).1.app k (𝟙 k)
          (ULift.up (ContinuousMap.const _ b))) =
      (symmMonoidalFun.evalObj C (ULift.up (PBordStrGamma.point b.proj b.basis))).app k T := by
  change (symmMonoidalFun.evalObj C _).app k ((symmMonoidalFun.pair (liftedFrame n E)
    (liftedFrame_map n E) (liftedFrame_app n E) C).app k
      ((symmMonoidalFun _ C).core.map (𝟙 k) T, _)) = _
  rw [Functor.map_id_apply, ← StableStrTuple.frame_point b]
  exact evalObj_pair_const (liftedFrame n E) (liftedFrame_map n E) (liftedFrame_app n E) C
    (ULift.up (ContinuousMap.const _ b)) (ULift.up (PBordFrGamma.point n)) k T

end StandardForms.AnySize
