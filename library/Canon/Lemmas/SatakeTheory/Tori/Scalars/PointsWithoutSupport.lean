import Canon.Lemmas.SatakeTheory.Tori.Scalars.PointMoves

/-!
# Spectral points over outputs that see no points of the curve

Over a scalar or a colour of base kind a spectral point is no more than its tuple.

## Main definitions and results

* `SatakeTheory.SeesNothing`: the tuples at which no point counts.
* `SatakeTheory.points_ext_of_seesNothing`: spectral points over these are determined by their tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  SSet.ArrowRetraction
open LanglandsTheory.SpectralFibration (Triples SeesGraphs tupleChains exists_support_app
  tripleEnd_hom tripleArrow_start tupleMorphism slotSupports_iff eq_module_or_seesGraphs
  eq_module_of_slotMap_module)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {K : SSet.{u + 1}}

/-- No point of the curve counts at a tuple. -/
def SeesNothing (a : (heckeTupleFunctor X).Elements) : Prop :=
  outputSlot a.1.1 ≠ .module ∧ ¬ SeesGraphs (outputSlot a.1.1)

/-- No point of the curve counts at a part of such a tuple. -/
theorem SeesNothing.not_support {a b : (heckeTupleFunctor X).Elements} (h : SeesNothing a)
    (g : a ⟶ b) {e : (heckePairFunctor X).Elements} (he : heckeSupportProperty X e)
    (hb : (NatTrans.mapElements (heckePairTuple X)).obj e = b) : False := by
  subst hb
  have hg := slotMap_outputSlot g.1.1
  rcases (slotSupports_iff _ _ _).1 he with hm | ⟨hs, -⟩
  · exact h.1 (eq_module_of_slotMap_module g.1.1.post (hm ▸ hg))
  · exact (eq_module_or_seesGraphs g.1.1.post hg hs).elim h.1 h.2

/-- There are no triples over such tuples. -/
theorem isEmpty_triples {q : K ⟶ (heckeTuples X).left}
    (h : ∀ v : K _⦋0⦌, SeesNothing (nerveEquiv ((q ≫ tupleChains X).app _ v)))
    (n : SimplexCategoryᵒᵖ) : IsEmpty ((Triples q).obj n) := by
  refine ⟨fun t => ?_⟩
  let m : (Triples q) _⦋0⦌ := (Triples q).map (SimplexCategory.const ⦋0⦌ n.unop 0).op t
  obtain ⟨e, he, heb, -⟩ := exists_support_app (tripleEnd q _) m
  let β := toHomotopy (tripleArrow q (heckeSupport X).hom)
  have hs : nerveEquiv ((β ≫ tupleChains X).app _ ((ι₀ ≫ 𝟙 _).app _ m)) =
      nerveEquiv ((q ≫ tupleChains X).app _ ((triplePoint q _).app _ m)) :=
    congrArg (fun f : Triples q ⟶ _ => nerveEquiv ((f ≫ tupleChains X).app _ m))
      (tripleArrow_start q)
  exact (hs ▸ h ((triplePoint q _).app _ m) :
    SeesNothing (nerveEquiv ((β ≫ tupleChains X).app _ ((ι₀ ≫ 𝟙 _).app _ m)))).not_support
      (tupleMorphism (LanglandsSpectral.vertexEdge m) β) he (heb.trans (congrArg
        (fun f : Triples q ⟶ _ => nerveEquiv ((f ≫ tupleChains X).app _ m)) (tripleEnd_hom q)))

/-- **Spectral points over tuples that see nothing are determined by their tuples.** -/
theorem points_ext_of_seesNothing {w w' : K ⟶ (localSystemPoints X W).left}
    (h : w ≫ (localSystemPoints X W).hom = w' ≫ (localSystemPoints X W).hom)
    (hv : ∀ v : K _⦋0⦌, SeesNothing
      (nerveEquiv (((w' ≫ (localSystemPoints X W).hom) ≫ tupleChains X).app _ v))) : w = w' :=
  points_ext h rfl (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun t =>
    ((isEmpty_triples hv n).false t).elim)

end SatakeTheory
