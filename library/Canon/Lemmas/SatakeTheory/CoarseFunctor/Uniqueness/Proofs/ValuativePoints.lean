import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Surjective
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Points over valuation rings

Let `V` be a valuation ring over `k` with fraction field `K`.  A `K`-point of a proper scheme comes
from a `V`-point, and so does a `K`-point of a functor that is ind-projective over a scheme `Y`, as
soon as its image in `Y` comes from a `V`-point.

## Main results

* `SatakeTheory.CoarseFunctor.exists_point_over_valuationRing`
* `SatakeTheory.CoarseFunctor.exists_indPoint_over_valuationRing`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry LanglandsStatement Opposite

namespace SatakeTheory.CoarseFunctor

variable {k V K : Type u} [CommRing k] [CommRing V] [IsDomain V] [ValuationRing V] [Field K]
  [Algebra k V] [Algebra k K] [Algebra V K] [IsScalarTower k V K] [IsFractionRing V K]

variable (k V K) in
/-- The inclusion of a valuation ring in its fraction field, as a map of algebras. -/
abbrev fractionHom : CommAlgCat.of k V ⟶ CommAlgCat.of k K :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k V K)

/-- A point over the fraction field lifts along a proper map if its image does. -/
theorem exists_lift_over_valuationRing {Z Y : Over (Spec (CommRingCat.of k))} (q : Z ⟶ Y)
    [IsProper q.left] (z : testScheme (.of k K) ⟶ Z) (y : testScheme (.of k V) ⟶ Y)
    (h : z ≫ q = testHom (fractionHom k V K) ≫ y) :
    ∃ z' : testScheme (.of k V) ⟶ Z, testHom (fractionHom k V K) ≫ z' = z ∧ z' ≫ q = y := by
  have hq : ValuativeCriterion.Existence q.left := by
    have := UniversallyClosed.eq_valuativeCriterion ▸ (inferInstance : UniversallyClosed q.left)
    exact this.1
  obtain ⟨⟨l⟩⟩ := hq
    { R := V, K := K, i₁ := z.left, i₂ := y.left, commSq := ⟨congrArg CommaMorphism.left h⟩ }
  let t : (testScheme (CommAlgCat.of k V)).left ⟶ Z.left := l.l
  have ht : t ≫ q.left = y.left := l.fac_right
  exact ⟨Over.homMk t (by rw [← Over.w q, reassoc_of% ht, Over.w y]),
    Over.OverMorphism.ext l.fac_left, Over.OverMorphism.ext ht⟩

/-- **Points of a proper scheme extend over valuation rings.** -/
theorem exists_point_over_valuationRing {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    (x : testScheme (.of k K) ⟶ X) :
    ∃ y : testScheme (.of k V) ⟶ X, testHom (fractionHom k V K) ≫ y = x := by
  let t : X ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk X.hom
  have : IsProper t.left := inferInstanceAs (IsProper X.hom)
  obtain ⟨y, hy, -⟩ := exists_lift_over_valuationRing t x (Over.homMk (testScheme _).hom)
    (Over.OverMorphism.ext ((Over.w x).trans (Over.w (testHom (fractionHom k V K))).symm))
  exact ⟨y, hy⟩

/-- **Points of an ind-projective functor extend over valuation rings** if their images do. -/
theorem exists_indPoint_over_valuationRing {F : CommAlgCat.{u} k ⥤ Type (max u w)}
    {Y : Over (Spec (CommRingCat.of k))}
    {p : F ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj Y ⋙ uliftFunctor.{w}}
    (hp : IsIndProjectiveOnAlgebras (k := CommRingCat.of k) (F := F) p) (a : F.obj (.of k K))
    (y : testScheme (.of k V) ⟶ Y)
    (h : (p.app _ a).down = testHom (fractionHom k V K) ≫ y) :
    ∃ b : F.obj (.of k V), F.map (fractionHom k V K) b = a ∧ (p.app _ b).down = y := by
  obtain ⟨J, _, _, Z, ι, hZ, hq⟩ := hp
  obtain ⟨j, z, rfl⟩ := hZ.exists_preimage _ a
  obtain ⟨q, hq, e⟩ := hq j
  have := hq.isProper
  have e' (R : CommAlgCat.{u} k) (s : testScheme R ⟶ Z.obj j) :
      (p.app R ((ι j).app R ⟨s⟩)).down = s ≫ q :=
    (congrArg (fun t => (t.app R (ULift.up s)).down) e).symm
  obtain ⟨z', hz, hy⟩ := exists_lift_over_valuationRing q z.down y ((e' _ z.down).symm.trans h)
  exact ⟨(ι j).app _ ⟨z'⟩, (NatTrans.naturality_apply (ι j) _ _).symm.trans
    (congrArg ((ι j).app _) (congrArg ULift.up hz)), (e' _ z').trans hy⟩

end SatakeTheory.CoarseFunctor
