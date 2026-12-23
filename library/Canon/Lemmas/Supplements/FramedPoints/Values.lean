import Canon.Bordism.Higher.Framed
import Canon.HigherCat.MultiplicativeZigzag
import Canon.Lemmas.HigherCat.GammaMonoid

/-!
# Values of theories of framed bordisms in a commutative monoid

A symmetric monoidal functor from the framed bordisms to a commutative monoid gives an element to
every framed bordism.  It does not change along paths and under the selection of intervals, and it
is additive.

## Main definitions and results

* `Supplements.FramedPoints.value f K q`: the element that `f` gives to `q`.
* `Supplements.FramedPoints.app_eq_value`: the functor is determined by these elements.
* `Supplements.FramedPoints.value_eq_sum`: the value of a disjoint union is the sum of the values.
-/

open CategoryTheory Opposite Simplicial HigherCat

noncomputable section

namespace Supplements.FramedPoints

open HigherBord

variable {n d : ℕ} {M : Type} [AddCommMonoid M]

/-- The element that a symmetric monoidal functor to a commutative monoid gives to a bordism. -/
def value (f : PBordFrGamma n d ⟶ (gammaConst d).obj (AddCommMonCat.of M))
    (K : (Fin d → SimplexCategory)ᵒᵖ) (q : (((PBordFrGamma n d).obj (1 : ℕ)).obj K) _⦋0⦌) : M :=
  (((f.app (1 : ℕ)).app K).app (op ⦋0⦌) q : Fin 1 → M) 0

variable (f : PBordFrGamma n d ⟶ (gammaConst d).obj (AddCommMonCat.of M))

/-- Bordisms joined by a path have the same value. -/
theorem value_congr {K : (Fin d → SimplexCategory)ᵒᵖ}
    {q q' : (((PBordFrGamma n d).obj (1 : ℕ)).obj K) _⦋0⦌} (h : SSet.π₀.mk q = SSet.π₀.mk q') :
    value f K q = value f K q' :=
  congrFun (congrArg (discreteHomEquiv ((f.app (1 : ℕ)).app K)) h :) 0

/-- Selecting intervals does not change the value. -/
theorem value_map {K K' : (Fin d → SimplexCategory)ᵒᵖ} (g : K ⟶ K')
    (q : (((PBordFrGamma n d).obj (1 : ℕ)).obj K) _⦋0⦌) :
    value f K' ((((PBordFrGamma n d).obj (1 : ℕ)).map g).app (op ⦋0⦌) q) = value f K q :=
  congrFun (congrArg (fun t => t.app (op ⦋0⦌) q) ((f.app (1 : ℕ)).naturality g) :) 0

/-- The functor gives to a tuple the values of its entries. -/
theorem app_eq_value {m : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ}
    (p : (((PBordFrGamma n d).obj m).obj K) _⦋0⦌) (β : Fin m) :
    (((f.app m).app K).app (op ⦋0⦌) p : Fin m → M) β =
      value f K ((((PBordFrGamma n d).map (SegalGamma.segalMorphism m β)).app K).app (op ⦋0⦌) p) :=
  (congrFun ((congrArg (fun t => (t.app K).app (op ⦋0⦌) p)
    (f.naturality (SegalGamma.segalMorphism m β))).trans (gammaConst_map_segalMorphism m β
      (((f.app m).app K).app (op ⦋0⦌) p) K (op ⦋0⦌))) 0).symm

/-- **The value of a disjoint union is the sum of the values.** -/
theorem value_eq_sum {m : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ}
    (p : (((PBordFrGamma n d).obj m).obj K) _⦋0⦌)
    {q : (((PBordFrGamma n d).obj (1 : ℕ)).obj K) _⦋0⦌}
    (hq : q.1 = (p.1.1, fun _ => ⋃ β, p.1.2 β))
    {e : Fin m → (((PBordFrGamma n d).obj (1 : ℕ)).obj K) _⦋0⦌}
    (he : ∀ β, (e β).1 = (p.1.1, fun _ => p.1.2 β)) :
    value f K q = ∑ β, value f K (e β) := by
  have h1 : (((PBordFrGamma n d).map (SegalGamma.foldMorphism m)).app K).app (op ⦋0⦌) p = q := by
    refine Subtype.ext (Eq.trans ?_ hq.symm)
    refine Prod.ext rfl (funext fun j => Set.iUnion_congr fun β => ?_)
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact iSup_pos rfl
  have h2 : ∀ β, (((PBordFrGamma n d).map (SegalGamma.segalMorphism m β)).app K).app (op ⦋0⦌) p =
      e β := fun β => by
    refine Subtype.ext (Eq.trans ?_ (he β).symm)
    refine Prod.ext rfl (funext fun j => ?_)
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have h : ∀ β', (SegalGamma.segalMorphism m β).hom.toFun β'.succ = Fin.succ 0 ↔ β' = β :=
      fun β' => by
        simp only [SegalGamma.segalMorphism, InducedCategory.homMk_hom]
        split_ifs <;> simp_all [Fin.ext_iff]
    show ⋃ β' : Fin m, ⋃ (_ : (SegalGamma.segalMorphism m β).hom.toFun β'.succ = Fin.succ 0),
      p.1.2 β' = p.1.2 β
    simp only [h, Set.iUnion_iUnion_eq_left]
  have h3 := congrArg (fun t => (t.app K).app (op ⦋0⦌) p) (f.naturality (SegalGamma.foldMorphism m))
  rw [← h1]
  refine (congrFun h3 0).trans ?_
  show gammaPush _ (((f.app m).app K).app (op ⦋0⦌) p) 0 = _
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← h2, ← app_eq_value]
  exact if_pos rfl

end Supplements.FramedPoints
