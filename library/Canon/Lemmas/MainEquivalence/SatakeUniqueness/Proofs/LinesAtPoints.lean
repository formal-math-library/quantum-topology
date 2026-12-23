import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.PointLines
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.Rigidity

/-!
# Half-twisted crystals that differ by a line bundle on the curve

A line bundle with a connection on the curve is trivial at each rational point.  So if the
half-twisted crystals over one step of two crystals on pairs of loops differ by one, then both
crystals have the same value at each pair of loops over the ground field.  If this value is
invertible, then the line bundle is trivial.

## Main results

* `SatakeTheory.MainEquivalence.eq_one_of_rootedCrystals_of_line`: this statement.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra Opposite
  LanglandsStatement LanglandsSpectral SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor ofFunctorMap toFinal)
open DerivedGeometry.Prestack (pullbackClass pullbackClass_pullbackClass sheafClass toPoint)
open SatakeTheory.LocalHecke (stepPoint)

namespace SatakeTheory.MainEquivalence

/-- Line bundles are trivial at the points of the final prestack. -/
theorem pullbackClass_deRham_base_eq_one {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
    (l : (Tori.connectiveClasses Y)ˣ) (y : (ClassicalPrestack.base k).deRham ⟶ Y) :
    pullbackClass y l.val.1 = 1 := by
  obtain ⟨s⟩ := LanglandsTheory.nonempty_pointToBase k
  have h := congrArg (pullbackClass (toPoint (ClassicalPrestack.base k).deRham))
    (_root_.MainEquivalence.pullbackClass_point_eq_one_of_mul (congrArg Subtype.val l.val_inv)
      l.val.2 l.inv.2 (s ≫ y))
  rwa [map_one, pullbackClass_pullbackClass, ← Category.assoc,
    LanglandsTheory.hom_deRham_base_ext (toPoint _ ≫ s) (𝟙 _), Category.id_comp] at h

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {hH : IsReductive k H}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X}
  {F : AdjointForm k H}
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}

/-- **Half-twisted crystals do not differ by a line bundle on the curve** if one of the crystals on
loops is invertible at one pair. -/
theorem eq_one_of_rootedCrystals_of_line (g : LoopGroup k H k)
    (l : (Tori.connectiveClasses (LanglandsStatement.schemeDeRham X))ˣ)
    {N N' : Crystals (loopPrestack k H (Fin 2))}
    (hN : IsUnit (pullbackClass (deRhamMap (groundPairAt g 0)) (sheafClass N.as.as)))
    (h : sheafClass ((rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd).obj N').as.as =
      pullbackClass (deRhamMap (stepPoint hL)) l.val.1 *
        sheafClass ((rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd).obj N).as.as) :
    l = 1 := by
  refine Units.ext (Subtype.ext (eq_one_of_rootedCrystals g
    (l.isUnit.map (Submonoid.subtype _)) hN ?_ h))
  obtain ⟨z, hz, hi, α, hα⟩ := exists_constantSection 𝒜 hH F g
  have := algebra_smooth_of_isOpenImmersion (z.obj.1.points 0)
  obtain ⟨φ⟩ := LanglandsTheory.exists_algHom_of_finiteType (k := k) (B := z.obj.1.algebra)
  let J := spinorRoots hH 𝒜 F hasOneLabel_identity hL
  obtain ⟨y⟩ : Nonempty ((ClassicalPrestack.base k).toBasedCategory ⥤ᵇ (ofFunctor (coyoneda.obj (op
      ((spinorChains hH 𝒜 F hasOneLabel_identity).p.obj z)))).toBasedCategory) :=
    ⟨(toGround k).comp (ofFunctorMap (coyoneda.map (CommAlgCat.ofHom φ).op))⟩
  have key (M : Crystals (loopPrestack k H (Fin 2))) : pullbackClass (deRhamMap y)
      (pullbackClass (deRhamMap ((pointsTo z).comp J)) (sheafClass
        ((rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd).obj M).as.as)) =
      pullbackClass (deRhamMap (groundPairAt g 0)) (sheafClass M.as.as) := by
    rw [pullbackClass_deRhamMap_comp (pointsTo z), pullbackClass_spinorRoots,
      ← pullbackClass_deRhamMap_comp (pointsTo z), pullbackClass_pointsTo_comp hα,
      pullbackClass_deRhamMap_comp (toFinal _), pullbackClass_pullbackClass (deRhamMap y),
      pullbackClass_pullbackClass, LanglandsTheory.hom_deRham_base_ext (deRhamMap y ≫ _) (𝟙 _),
      Category.id_comp]
  have h' := congrArg (pullbackClass (deRhamMap y))
    (congrArg (pullbackClass (deRhamMap ((pointsTo z).comp J))) h)
  rw [map_mul, map_mul, key, key, pullbackClass_pullbackClass] at h'
  exact h'.trans ((congrArg (· * _) ((pullbackClass_pullbackClass _ _ _).trans
    (pullbackClass_deRham_base_eq_one l _))).trans (one_mul _))

end SatakeTheory.MainEquivalence

end
