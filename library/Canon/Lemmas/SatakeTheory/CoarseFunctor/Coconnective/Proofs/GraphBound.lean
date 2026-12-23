import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.BoundedMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.PerfectCoefficient
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.ConservativeProduct
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.FieldSections

/-!
# Pullback along a map with perfect graph

Let `N` be a sheaf on a perfect Artin stack `Y` that every compact sheaf sees as bounded below: its
suspensions of high order have only zero maps to `N`. If `s` is a map from a classical affine scheme
`S` to `Y` such that the pushforward of the structure sheaf along the graph of `s` has a dual, then
the pullback of `N` to `S` is bounded below. For this dual is built from finitely many pullbacks of
compact sheaves on `Y`, and these see the pullback of `N` to `S × Y` as a sum of copies of `N`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `SatakeTheory.CoarseFunctor.factorsFiniteSums_le_boundedMapsTo_pullback`: the product.
* `SatakeTheory.CoarseFunctor.boundedMapsTo_pullback_of_graph`: the graph.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial MonoidalCategory
  Opposite SSet InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsSpectral LanglandsSpectral.RankOne
  CategoryTheory.Triangulated.CompactThick
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {S Y : Prestack k}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours
  Tori.preservesCoproducts_tensorLeft preservesCoproducts_tensorRight
  Tori.preservesCoproducts_pullbackColourMap

/-- Pushforward from the product with an affine prestack detects zero. -/
theorem isZero_of_subsingleton_pullback_hom {y : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (hy : IsStronglyInitial y) {X : ColoursQCoh hm (prod S Y)}
    (h : ∀ Z, Subsingleton ((pullbackColourMap hm (prod.snd S Y)).obj Z ⟶ X)) : IsZero X := by
  let E : qcohHo.obj (op (prod S Y)) ⥤ ColoursQCoh hm (prod S Y) := hoToColours hm (prod S Y)
  have : E.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm (prod S Y))
  let e : hoToColours hm Y ⋙ pullbackColourMap hm (prod.snd S Y) ≅
      sheafPullback (prod.snd S Y) ⋙ E :=
    underlyingToColoursIso (C := qcohMonoidal hm Y) (D := qcohMonoidal hm (prod S Y))
      (isSymMonFunctor_pullback hm (prod.snd S Y))
  have h' (Z) : Subsingleton ((sheafPullback (prod.snd S Y)).obj Z ⟶ E.inv.obj X) :=
    have : Subsingleton (E.obj ((sheafPullback (prod.snd S Y)).obj Z) ⟶ E.obj (E.inv.obj X)) :=
      ((e.app Z).homCongr (E.asEquivalence.counitIso.app X).symm).subsingleton_congr.1 (h _)
    E.map_injective.subsingleton
  have := (isStableCategory_qcoh (prod S Y)).quasicategory
  obtain ⟨z, hz⟩ : HasZeroObject (qcohHo.obj (op (prod S Y))) :=
    hasZeroObject_hoFunctor (C := (QCoh (prod S Y) : SSet.{u + 1}))
      (isStableCategory_qcoh _).exists_zero
  have : IsIso (hz.to_ (E.inv.obj X)) := isIso_of_bijective_sheafPullback hm (prod.snd S Y)
    (leftFibrations_dgPointsMap_prodSnd S Y)
      (LanglandsTheory.isAffineMorphism_dgPointsMap_prodSnd hy Y) _ fun Z =>
        ⟨fun a b _ => hz.eq_of_tgt a b, fun g => ⟨hz.from_ _, (h' Z).elim _ _⟩⟩
  exact IsZero.of_full_of_faithful_of_isZero E.inv X (hz.of_iso (asIso (hz.to_ _)).symm)

/-- **Compact sheaves on the product with an affine scheme** see pullbacks as bounded below. -/
theorem factorsFiniteSums_le_boundedMapsTo_pullback {y : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (hy : IsStronglyInitial y)
    (hO : ∀ n : ℤ, n ≠ 0 → Subsingleton ((𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶ 𝟙_ (ColoursQCoh hm S)))
    (hY : IsPerfectArtinStack Y) {N : ColoursQCoh hm Y}
    (hN : factorsFiniteSums.{u} (ColoursQCoh hm Y) ≤ boundedMapsTo N) :
    factorsFiniteSums.{u} (ColoursQCoh hm (prod S Y)) ≤
      boundedMapsTo ((pullbackColourMap hm (prod.snd S Y)).obj N) := fun K hK => by
  have hS : IsPerfectArtinStack S := isPerfectArtinStack_of_isStronglyInitial hy
  obtain ⟨G, adj, hG⟩ := exists_cocontinuous_pushforward_prodSnd hm hS Y
  obtain ⟨R, ⟨a⟩, -⟩ := exists_adjunction_homotopyColours (C := qcohMonoidal hm Y)
    (D := qcohMonoidal hm (prod S Y)) (isSymMonFunctor_pullback hm (prod.snd S Y)) adj
  have hR := fun J : Type u => preservesCoproducts_colourRightAdjoint (C := qcohMonoidal hm Y)
    (D := qcohMonoidal hm (prod S Y)) (isSymMonFunctor_pullback hm (prod.snd S Y))
    (isCocomplete_qcoh _) adj hG a J
  let adjR : pullbackColourMap hm (prod.snd S Y) ⊣ R := a
  have : R.Additive := adjR.right_adjoint_additive
  have := locallySmallColours hm (isPerfectArtinStack_prod hS hY)
  obtain ⟨L, x, hx, hdet⟩ := exists_dualisable_generators hm hY
  obtain ⟨S₀, a₀, -⟩ := exists_pushforward_toPoint hm S hS.2.1 hS.2.2
  have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hm (point k)) (D := qcohMonoidal hm S)
    (isSymMonFunctor_pullback hm (toPoint S)) a₀
  let adj₀ := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm (toPoint S))
  obtain ⟨B, v, hv⟩ := exists_isColimit_sections adj₀ hO
  obtain ⟨hc⟩ := Tori.nonempty_isColimit_exteriorSections hS adj₀ adjR hv N
  have hx' (l) : factorsFiniteSums.{u} (ColoursQCoh hm Y) (x l) := by
    obtain ⟨P, ⟨_⟩⟩ := hx l 0
    exact (factorsFiniteSums.{u} _).prop_of_iso ((shiftFunctorZero _ ℤ).app (x l))
      (factorsFiniteSums_of_exactPairing hY _ P)
  refine boundedMapsTo_of_adjunction.{u} adjR (fun X hX => ?_) hx' hdet (fun l => ?_) hK
  · exact isZero_of_subsingleton_pullback_hom hy fun Z =>
      (adjR.homEquiv _ _).subsingleton_congr.2 ⟨fun a b => hX.eq_of_tgt a b⟩
  · exact boundedMapsTo_of_iso (R.mapIso (whiskerLeftIso _ (Functor.Monoidal.εIso _).symm ≪≫ ρ_ _))
      (boundedMapsTo_of_isColimit.{u} (hx' l) (hN _ (hx' l)) hc)

/-- **Pullback along a map with perfect graph**: if the compact sheaves on `Y` see `N` as bounded
below, so does the structure sheaf of `S` the pullback of `N`. -/
theorem boundedMapsTo_pullback_of_graph {y : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (hy : IsStronglyInitial y)
    (hO : ∀ n : ℤ, n ≠ 0 → Subsingleton ((𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶ 𝟙_ (ColoursQCoh hm S)))
    (hY : IsPerfectArtinStack Y) {s : S ⟶ Y} {R : ColoursQCoh hm S ⥤ ColoursQCoh hm (prod S Y)}
    (adj : pullbackColourMap hm (prod.lift (𝟙 S) s) ⊣ R)
    (hR : ∃ P, Nonempty (ExactPairing (R.obj (𝟙_ _)) P)) {N : ColoursQCoh hm Y}
    (hN : factorsFiniteSums.{u} (ColoursQCoh hm Y) ≤ boundedMapsTo N) :
    boundedMapsTo ((pullbackColourMap hm s).obj N) (𝟙_ (ColoursQCoh hm S)) := by
  have hS : IsPerfectArtinStack S := isPerfectArtinStack_of_isStronglyInitial hy
  have hSY := isPerfectArtinStack_prod hS hY
  let F := pullbackColourMap hm (prod.lift (𝟙 S) s)
  let M := (pullbackColourMap hm (prod.snd S Y)).obj N
  obtain ⟨P, ⟨_⟩⟩ := hR
  let _ := BraidedCategory.exactPairing_swap (R.obj (𝟙_ _)) P
  have h₁ : boundedMapsTo M ((tensorRight P).obj (𝟙_ _)) :=
    (boundedMapsTo M).prop_of_iso (λ_ P).symm (factorsFiniteSums_le_boundedMapsTo_pullback hy hO hY
      hN _ (factorsFiniteSums_of_exactPairing hSY P (R.obj (𝟙_ _))))
  have h₂ := (boundedMapsTo_obj_iff (tensorRightAdjunction P (R.obj (𝟙_ _)))).1 h₁
  have hp : IsIso (adj.projectionMap M (𝟙_ _)) := by
    obtain ⟨G, ⟨a⟩⟩ := exists_adjunction_underlyingPullback hm exists_isPresentable_moduleCategory
      isStableCategory_moduleCategory exists_adjunction_baseChange (prod.lift (𝟙 S) s)
      (underlyingQCat (qcohMonoidal hm S)).property
      (underlyingQCat (qcohMonoidal hm (prod S Y))).property hS hSY
    exact isIso_projectionMap (C := qcohMonoidal hm (prod S Y)) (D := qcohMonoidal hm S)
      (isSymMonFunctor_pullback hm (prod.lift (𝟙 S) s)) a
      (satisfiesProjectionFormula_pullback hm (fun R => isSymmetricMonoidal_modProj R)
        exists_isPresentable_moduleCategory isStableCategory_moduleCategory
        (fun R K hK => isCompatibleWithColimitsOfShape_modProj R K hK) exists_adjunction_baseChange
        (prod.lift (𝟙 S) s) hS hSY a) adj M (𝟙_ _)
  have h₃ := (boundedMapsTo_obj_iff adj).2
    (boundedMapsTo_of_iso (asIso (adj.projectionMap M (𝟙_ _))) h₂)
  have e : F.obj M ≅ (pullbackColourMap hm s).obj N :=
    (pullbackColourMapComp hm (prod.lift (𝟙 S) s) (prod.snd S Y)).app N ≪≫
      eqToIso (by rw [Prestack.prod.lift_snd])
  exact (boundedMapsTo _).prop_of_iso (Functor.Monoidal.εIso F).symm
    (boundedMapsTo_of_iso (ρ_ _ ≪≫ e) h₃)

end SatakeTheory.CoarseFunctor

end
