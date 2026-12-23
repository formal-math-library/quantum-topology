import Canon.Lemmas.Bordism.Higher.PointCountTheory
import Canon.Lemmas.HigherCat.CoherentReindexEval
import Canon.Lemmas.Tangle.Higher.TowerSquares
import Canon.Lemmas.Tangle.Higher.TwoGaps
import Canon.Tangle.Higher.MonoidalFunctors

/-!
# Monoidal functors out of the configurations in `ℝ^0` and in `ℝ^1`

For `k = 0` the monoidal functors out of tangles are functors out of configurations of points.
Into a `Γ`-set whose values at `⟨0⟩` and `⟨1⟩` are points there is one monoidal functor out of
the configurations in `ℝ^0`, which only see these values.  The configurations in `ℝ^1` see the
value at `⟨2⟩`: for the quotient of Segal's `Γ`-set of the natural numbers that identifies the
tuples with at most one nonzero entry, counting points with the weights `0` and `1` gives two
monoidal functors.

## Main results

* `HigherTangle.PairTargets.subsingleton_stageZero`: one functor out of configurations in `ℝ^0`.
* `HigherTangle.PairTargets.not_subsingleton_stageOne`: more than one out of those in `ℝ^1`.
-/

namespace HigherTangle

namespace PairTargets

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Bundle
  HigherBord HigherCat InfinityCat

/-- A `Γ`-set as a symmetric monoidal object with discrete levels and no directions. -/
def setGamma (S : SegalGamma ⥤ Type) : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0 :=
  S ⋙ discrete ⋙ Functor.const _

/-- A tuple of numbers has at most one nonzero entry. -/
def small {m : ℕ} (a : Fin m → ℕ) : Prop := ∀ i j, a i ≠ 0 → a j ≠ 0 → i = j

/-- Pushing forward keeps a tuple small. -/
theorem small.push {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) {a : Fin m → ℕ} (h : small a) :
    small (gammaPush f a) := by
  intro i j hi hj
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  split_ifs at hp with hpi
  · split_ifs at hq with hqj
    · obtain rfl := h p q hp hq
      exact Fin.succ_injective _ (hpi.symm.trans hqj)
    · exact absurd rfl hq
  · exact absurd rfl hp

/-- Tuples are identified when they are equal or both small. -/
def smallRel (m : ℕ) (a b : Fin m → ℕ) : Prop := a = b ∨ small a ∧ small b

/-- The quotient of Segal's `Γ`-set of the natural numbers by `smallRel`. -/
def pairSet : SegalGamma ⥤ Type where
  obj m := Quot (smallRel m)
  map f := ↾Quot.map (gammaPush f.hom.toFun) fun _ _ h =>
    h.elim (fun e => Or.inl (congrArg _ e)) fun h => Or.inr ⟨h.1.push _, h.2.push _⟩
  map_id m := by
    ext q
    induction q using Quot.ind with | _ a
    exact congrArg (Quot.mk _) (gammaPush_id a)
  map_comp f g := by
    ext q
    induction q using Quot.ind with | _ a
    exact congrArg (Quot.mk _) (gammaPush_comp f.hom.toFun g.hom.toFun g.hom.map_point a).symm

/-- The quotient with discrete levels. -/
abbrev pairGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0 :=
  setGamma pairSet

/-- The map from the natural numbers to the quotient. -/
def toPair : (gammaConst 0).obj (AddCommMonCat.of ℕ) ⟶ pairGamma where
  app m :=
    { app := fun _ => discrete.map (↾fun a : Fin m → ℕ => Quot.mk (smallRel m) a)
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- A value of the quotient at `⟨n⟩` with `n ≤ 1` is unique. -/
theorem subsingleton_pairSet (n : ℕ) (hn : n ≤ 1) : Subsingleton (pairSet.obj n) :=
  ⟨fun p q => Quot.induction_on₂ p q fun a b => Quot.sound (Or.inr
    ⟨fun i j _ _ => Fin.ext (by have := i.2; have := j.2; omega),
      fun i j _ _ => Fin.ext (by have := i.2; have := j.2; omega)⟩)⟩

/-- The configurations in `ℝ^0` only see the values at `⟨0⟩` and `⟨1⟩`: into a `Γ`-set with one
element at both there is at most one monoidal functor out of them. -/
theorem subsingleton_stageZero (S : SegalGamma ⥤ Type)
    (hS : ∀ n : ℕ, n ≤ 1 → Subsingleton (S.obj n)) :
    Subsingleton (Tang.monoidalFun 0 0 (underlyingEm.pointed 0 (setGamma S))).Obj := by
  have hle : ∀ d : Fin 2 × (Fin (0 + 0) → SimplexCategory)ᵒᵖ,
      (show ℕ from ((arrowFunctor (deloopIndexUnit 0 0)).obj d).1) ≤ 1 := by
    rintro ⟨i, K⟩
    fin_cases i
    · exact Nat.zero_le 1
    · exact le_of_eq (Finset.prod_empty (f := fun j : Fin 0 => ((headIndex 0 0).obj K.unop j).len))
  refine ⟨fun Z Z' => Subtype.ext (funext fun n => funext fun σ => SSet.hom_ext fun q =>
    ConcreteCategory.hom_ext _ _ fun a => ?_)⟩
  have := hS _ (hle σ.right)
  exact Subsingleton.elim (α := S.obj ((arrowFunctor (deloopIndexUnit 0 0)).obj σ.right).1) _ _

/-- Counting points in `ℝ^1` with the weights `0` and `1` gives two monoidal functors into the
quotient: at two points in neighbouring gaps they take values `(0, 0)` and `(1, 1)`. -/
theorem not_subsingleton_stageOne :
    ¬ Subsingleton (Tang.monoidalFun 1 0 (underlyingEm.pointed 1 pairGamma)).Obj := by
  intro hsub1
  let F : ℕ → (PBordFrGamma 0 0 ⟶ pairGamma) := fun a =>
    (PBordStrGamma.countTrans (EuclideanSpace ℝ (Fin 0))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) a) ≫ toPair
  let g : symmMonoidalFun (PBordFrGamma 0 0) pairGamma ⟶
      Tang.monoidalFun 1 0 (underlyingEm.pointed 1 pairGamma) :=
    coherentHom.map (F := Functor.uncurry.obj (PBordFrGamma 0 0))
      (G := Functor.uncurry.obj pairGamma) (arrowFunctor (deloopIndexUnit 1 0))
      (arrowFunctor_comp_eq_snd _ _ rfl rfl fun _ => rfl) (Tang.toBordPointed 1 0)
      (𝟙 (underlyingEm.pointed 1 pairGamma))
  let v : ℕ → (pairSet.obj (2 : ℕ)) := fun a =>
    (coherentHom.evalAt
      (CategoryTheory.Prod.snd (Fin 2) (Fin (1 + 0) → SimplexCategory)ᵒᵖ ⋙ (tailIndex 1 0).op)
      (F := arrowFunctor (Tang.empty 0 1 0)) (G := underlyingEm.pointed 1 pairGamma)
      ((1 : Fin 2), op (oneIndex 2)) twoGaps).app (op ⦋0⦌)
      ((g.app (op (zeroIndex 0))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (F a)))
  have hv : v 0 = v 1 := congrArg (fun Z : (Tang.monoidalFun 1 0
      (underlyingEm.pointed 1 pairGamma)).Obj => (coherentHom.evalAt
    (CategoryTheory.Prod.snd (Fin 2) (Fin (1 + 0) → SimplexCategory)ᵒᵖ ⋙ (tailIndex 1 0).op)
    (F := arrowFunctor (Tang.empty 0 1 0)) (G := underlyingEm.pointed 1 pairGamma)
    ((1 : Fin 2), op (oneIndex 2)) twoGaps).app (op ⦋0⦌) Z) (hsub1.elim _ _)
  have hv' : ∀ a : ℕ, v a = Quot.mk (smallRel 2) (fun _ => a) := by
    intro a
    refine ((congrArg (fun g => g (symmMonoidalFun.ofNatTrans (F a)))
      (congrArg (fun g => ConcreteCategory.hom (NatTrans.app g (op ⦋0⦌)))
        ((coherentHom.map_evalAt (F := Functor.uncurry.obj (PBordFrGamma 0 0))
          (G := Functor.uncurry.obj pairGamma) (arrowFunctor (deloopIndexUnit 1 0))
          (arrowFunctor_comp_eq_snd _ _ rfl rfl fun _ => rfl) (Tang.toBordPointed 1 0)
          (𝟙 (underlyingEm.pointed 1 pairGamma)) ((1 : Fin 2), op (oneIndex 2)) twoGaps).trans
            (Category.comp_id _)))).trans (coherentNat.evalAt_ofNatTrans _ _ _)).trans ?_
    refine congrArg (Quot.mk (smallRel 2)) (funext fun β => ?_)
    refine (congrArg (fun g : (Tang 0 1 0).obj (op (oneIndex 2)) ⟶
        (underlyingEm 1 (PBordFrGamma 0 0)).obj (op (oneIndex 2)) =>
      (GraphInf.vertexPoints ((g.app (op ⦋0⦌) twoGaps : StableStrTuple (EuclideanSpace ℝ (Fin 0))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) 0 0
        (DeltaN.numCells ((headIndex 1 0).obj (oneIndex 2)))
        (fun j => ((tailIndex 1 0).obj (oneIndex 2) j).len) 0).1.2 β)).ncard • a)
      (Tang.toBordPointed_app 1 0 (op (oneIndex 2))).2).trans ?_
    obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv ((headIndex 1 0).obj (oneIndex 2))).surjective β
    refine (congrArg (· • a) ?_).trans (one_nsmul a)
    refine (congrArg (fun d => (GraphInf.vertexPoints ((twoGaps.framedPiece d).graphInf)).ncard)
      ((DeltaN.cellEquiv ((headIndex 1 0).obj (oneIndex 2))).symm_apply_apply c)).trans ?_
    rw [StrSimplex.ncard_vertexPoints]
    refine Eq.trans ?_ ((congrArg Set.ncard (twoGaps_piece c)).trans (Set.ncard_singleton _))
    rw [← Set.ncard_image_of_injective {x | x ∈ twoGaps.piece c ∧ x.2.2 = ExtSimplex.vertex 0}
      (f := squashTotal) fun x y hxy => by
        simpa only [unsquashTotal_squashTotal] using congrArg unsquashTotal hxy]
    congr 1
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hs⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hs⟩
  have hp : small (fun _ : Fin 2 => (0 : ℕ)) ↔ small (fun _ : Fin 2 => (1 : ℕ)) :=
    iff_of_eq (congrArg (Quot.lift (fun a : Fin 2 → ℕ => small a) fun a b h =>
      h.elim (fun e => congrArg _ e) fun h => propext ⟨fun _ => h.2, fun _ => h.1⟩)
      ((hv' 0).symm.trans (hv.trans (hv' 1))))
  exact absurd (hp.1 (fun _ _ h => absurd rfl h) 0 1 Nat.one_ne_zero Nat.one_ne_zero)
    Fin.zero_ne_one

end PairTargets

end HigherTangle
