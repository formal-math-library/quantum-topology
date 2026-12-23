import Canon.DerivedGeometry.ClassifyingStack
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.LocalOverPullback
import Canon.Lemmas.InfinityCat.NerveAsSmall
import Canon.Lemmas.MainEquivalence.ClassifyingPrestack.BarConstruction
import Canon.Lemmas.FurtherNotions.InfinityTests.SimplicialShape

/-!
# The classifying prestack is the realisation of the bar construction

The bar construction of `G = Spec H` maps to the classifying prestack by a right cofinal map.  So
the maps from the classifying prestack to a prestack `W` are the compatible families of points of
`W` over the tensor powers of `H`: the classifying prestack is the geometric realisation of the bar
construction among prestacks.

## Main results

* `MainEquivalence.isLocalOver_of_isRightCofinal`: left fibrations are local along right cofinal
  maps.
* `MainEquivalence.isRightCofinal_barToTorsors`: the bar construction is right cofinal.
* `MainEquivalence.isLocalAlong_barToClassifying`: the realisation.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry FoundationalLemmas.Cofinal Limits

noncomputable section

namespace MainEquivalence

/-- Left fibrations are local along right cofinal maps. -/
theorem isLocalOver_of_isRightCofinal {S T B : SSet.{u}} {p : S ⟶ T} (hp : IsRightCofinal p)
    (t : T ⟶ B) {W : Over B} (hW : leftFibrations W.hom) : IsLocalOver W p t := by
  have hq : leftFibrations (pullback.snd W.hom t) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback W.hom t) hW
  have : KanComplex (mapOver (Over.mk (𝟙 T)).hom (Over.mk (pullback.snd W.hom t)).hom) :=
    hq.kanComplex_mapOver (𝟙 T)
  have : KanComplex (mapOver (Over.mk p).hom (Over.mk (pullback.snd W.hom t)).hom) :=
    hq.kanComplex_mapOver p
  have h : IsLocalOver (Over.mk (pullback.snd W.hom t)) p (𝟙 T) := by
    rw [IsLocalOver.iff_of_eq (Category.comp_id p), isLocalAlong_iff_isEquivalence_precomp]
    exact (isEquivalence_iff_isWeakEquivalence _).2
      ((isRightCofinal_iff_leftFibrations p).1 hp _ _ hq).isWeakEquivalence
  exact (IsLocalOver.pullback_iff t p (𝟙 T)).1 h

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The bar construction, as a functor of small categories. -/
abbrev smallBarTorsors : AsSmall.{u + 1} SimplexCategory ⥤ AsSmall.{u + 1} (TrivialTorsors k H) :=
  (AsSmall.down : AsSmall.{u + 1} SimplexCategory ⥤ SimplexCategory) ⋙ barTorsors k H ⋙
    (AsSmall.up : TrivialTorsors k H ⥤ AsSmall.{u + 1} (TrivialTorsors k H))

/-- The categories of maps from the bar construction to a trivial torsor are contractible. -/
theorem isRightCofinal_smallBarTorsors : IsRightCofinal (nerveMap (smallBarTorsors k H)) := by
  refine isRightCofinal_nerveMap_of_isWeakEquivalence _ fun y => ?_
  let up : TrivialTorsors k H ⥤ AsSmall.{u + 1} (TrivialTorsors k H) := AsSmall.up
  let down : AsSmall.{u + 1} SimplexCategory ⥤ SimplexCategory := AsSmall.down
  have : up.IsEquivalence := AsSmall.equiv.isEquivalence_functor
  have : down.IsEquivalence := AsSmall.equiv.isEquivalence_inverse
  let P := CostructuredArrow.pre down (barTorsors k H ⋙ up) y
  let Q := CostructuredArrow.post (barTorsors k H) up (AsSmall.down.obj y)
  exact isWeakEquivalence_nerve_of_equivalence (P.asEquivalence.trans Q.asEquivalence.symm)
    (toBarCone _) (fromBarTip _)

/-- The bar construction, as a map to the points of the classifying prestack. -/
def barToTorsors : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ nerve (TrivialTorsors k H) :=
  nerveMap (smallBarTorsors k H) ≫ nerveOfAsSmall (TrivialTorsors k H)

/-- **The bar construction is right cofinal in the classifying prestack.** -/
theorem isRightCofinal_barToTorsors : IsRightCofinal (barToTorsors k H) := by
  let e : nerve (AsSmall.{u + 1} (TrivialTorsors k H)) ≅ nerve (TrivialTorsors k H) :=
    { hom := nerveOfAsSmall _, inv := nerveToAsSmall _ }
  have h : IsCofinal (opFunctor.map (nerveMap (smallBarTorsors k H)) ≫ (opFunctor.mapIso e).hom) :=
    (isCofinal_comp_iso_iff _ _).2 (isRightCofinal_smallBarTorsors k H)
  rwa [Functor.mapIso_hom, ← Functor.map_comp] at h

/-- The bar construction of `G`, as a diagram of animated algebras: the cosimplicial algebra of the
tensor powers of `H`. -/
def barPoints : Over (animatedAlgebras k) :=
  Over.mk (nerveMap ((AsSmall.down : AsSmall.{u + 1} SimplexCategory ⥤ SimplexCategory) ⋙
    barCosimplicialAlgebra k H ⋙
      (AsSmall.up : CommAlgCat.{u} k ⥤ AsSmall.{u + 1} (CommAlgCat.{u} k))) ≫
        nerveOfAsSmall (CommAlgCat.{u} k) ≫ animatedAlgebras.ofAlgebraFunctor k)

/-- The bar construction maps to the classifying prestack. -/
def barToClassifying : barPoints k H ⟶ classifyingPoints k H :=
  Over.homMk (barToTorsors k H) rfl

/-- **The classifying prestack is the realisation of the bar construction**: maps from it to a
prestack are maps from the bar construction. -/
theorem isLocalAlong_barToClassifying {W : Over (animatedAlgebras k)} (hW : leftFibrations W.hom) :
    IsLocalAlong (barToClassifying k H) W :=
  isLocalOver_of_isRightCofinal (isRightCofinal_barToTorsors k H) (classifyingPoints k H).hom hW

end MainEquivalence

end
