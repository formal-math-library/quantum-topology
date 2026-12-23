import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ExteriorUniversal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SliceArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ProductArrows

/-!
# Universal arrows pulled back to a locally trivial fibration

Let `F : W ⟶ V` be a map of prestacks in groupoids that is a product with `G` over the charts of
`V`, and let `K` be a crystal on `W` that comes from `G` there.  An arrow from a crystal on the
slice at `s` that is universal to pullback from `V`, pulled back to the slice of `W` and tensored
with `K`, is universal to pullback from `W`.

## Main results

* `SatakeTheory.CoarseFunctor.isPullback_doubleChange`: the slices of a slice.
* `SatakeTheory.CoarseFunctor.isUniversalArrowTo_tensor_slice`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal DerivedGeometry
  DerivedGeometry.ClassicalPrestack InfinityCat LanglandsSpectral Opposite

namespace SatakeTheory.CoarseFunctor

section Slices

variable {k : Type u} [CommRing k] {W V : ClassicalPrestack k}
  (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory) (s b : V.obj)

/-- The slice at `b` of the slice of `F` at `s`, over that of the morphisms out of `s`. -/
abbrev doubleChange : (sliceTotal ((elementsProj W (F.toFunctor ⋙ coyoneda.obj (op s))).comp F)
    b).toBasedCategory ⥤ᵇ
      (sliceTotal (elementsProj V (coyoneda.obj (op s))) b).toBasedCategory :=
  sliceChange (elementsProj V (coyoneda.obj (op s))) (sliceMap F s) b

/-- **The slices of a slice** are base changes. -/
theorem isPullback_doubleChange : IsPullback (pointsMap (doubleChange F s b))
    (pointsMap (sliceChange F (elementsProj W (F.toFunctor ⋙ coyoneda.obj (op s))) b))
    (pointsMap (sliceMap (elementsProj V (coyoneda.obj (op s))) b)) (pointsMap (sliceMap F b)) :=
  IsPullback.of_right ((isPullback_nerve_elementsBaseMap
    (elementsProj W (F.toFunctor ⋙ coyoneda.obj (op s))).toFunctor
      (F.toFunctor ⋙ coyoneda.obj (op b))).paste_horiz (isPullback_pointsMap_sliceMap F s)) rfl
    (isPullback_pointsMap_sliceMap (elementsProj V (coyoneda.obj (op s))) b).flip

end Slices

variable {k : Type u} [Field k] [CharZero k] {W V : ClassicalPrestack k}
  (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory) {Λ : Type (u + 1)} (a : Λ → V.obj)
  (ha : ∀ x : V.obj, IsReduced (V.p.obj x) → ∀ p : PrimeSpectrum (V.p.obj x),
    ∃ (i : Λ) (b : V.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
      (V.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (V.p.map m).hom.toRingHom))

include ha in
/-- **Universal arrows pulled back to a locally trivial fibration** and tensored with a sheaf that
comes from the fibre are universal. -/
theorem isUniversalArrowTo_tensor_slice (s : V.obj) {P : ObjectProperty V.obj} (hP : ∀ i, P (a i))
    (hpair : ∀ i b, P b → ∃ (c : V.obj) (m : a i ⟶ c) (n : b ⟶ c), P c ∧
      ∀ {y : V.obj} (f : a i ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    (hs : ∀ b, P b → ∀ x : V.obj, ∃ (c : V.obj) (m : x ⟶ c) (n : b ⟶ c),
      (V.p.map m).hom.toRingHom.Smooth ∧
        ∀ {y : V.obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {G : Prestack k} {K : sheafColours W.deRham} {K₀ : sheafColours G}
    (hprod : ∀ b, P b → ∃ Φ : (sliceTotal F b).deRham ⟶ G,
      Prestack.IsPointwiseEquivalence (Prestack.prod.lift (deRhamMap (sliceMap F b)) Φ) ∧
        Nonempty ((colourPullback Φ).obj K₀ ≅
          (colourPullback (deRhamMap (elementsProj W _))).obj K))
    {A : sheafColours (sliceBase s).deRham} {E : sheafColours V.deRham}
    {η : A ⟶ (colourPullback (deRhamMap (elementsProj V (coyoneda.obj (op s))))).obj E}
    (hη : (colourPullback (deRhamMap (elementsProj V (coyoneda.obj (op s))))).IsUniversalArrowTo
      η) :
    (colourPullback (deRhamMap (elementsProj W (F.toFunctor ⋙
      coyoneda.obj (op s))))).IsUniversalArrowTo
        (((colourPullback (deRhamMap (sliceMap F s))).map η ≫
            eqToHom (colourPullback_obj_eq (deRhamMap_sliceMap_comp F s) E)) ▷
          (colourPullback (deRhamMap (elementsProj W (F.toFunctor ⋙ coyoneda.obj (op s))))).obj K ≫
            μ (colourPullback (deRhamMap (elementsProj W (F.toFunctor ⋙ coyoneda.obj (op s)))))
              ((colourPullback (deRhamMap F)).obj E) K) := by
  have := quasicategory_dgAlgebra k
  let T := elementsProj W (F.toFunctor ⋙ coyoneda.obj (op s))
  let π := elementsProj V (coyoneda.obj (op s))
  obtain ⟨M, N, ζ, hζ, hk⟩ := exists_sheafArrow
    (((colourPullback (deRhamMap (sliceMap F s))).map η ≫
      eqToHom (colourPullback_obj_eq (deRhamMap_sliceMap_comp F s) E)) ▷
        (colourPullback (deRhamMap T)).obj K ≫
          μ (colourPullback (deRhamMap T)) ((colourPullback (deRhamMap F)).obj E) K)
  obtain ⟨M', N', ζ', hζ', hk'⟩ := exists_sheafArrow η
  refine hζ.1 (isUniversalArrowTo_of_isKeptUniversal F a ha T hP hpair fun b hb => (hk _).2 ?_)
  obtain ⟨e, he, happ⟩ := exists_colourPullback_square (deRhamMap_sliceChange_comp F T b).symm
  obtain ⟨Φ, hΦ, ⟨i⟩⟩ := hprod b hb
  have hu := (hk' _).1 (isKeptUniversal_sliceMap π (hs b hb) (hζ'.2 hη))
  have w : deRhamMap (doubleChange F s b) ≫ deRhamMap (sliceMap π b) =
    deRhamMap (sliceChange F T b) ≫ deRhamMap (sliceMap F b) :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)
  have hp : SSet.leftFibrations (Prestack.Hom.points (deRhamMap (sliceMap π b))) :=
    leftFibrations_points_deRhamMap (sliceMap π b) (MorphismProperty.of_isPullback
      (P := SSet.leftHornInclusions.rlp) (isPullback_pointsMap_sliceMap π b).flip
        (leftFibrations_pointsMap_elementsProj V _))
  have w₀ := deRhamMap_sliceChange_comp π (sliceMap F s) b
  obtain ⟨t, -, ht⟩ := exists_colourPullback_square
    (Prestack.prod.map_fst (deRhamMap (sliceMap π b)) (𝟙 G)).symm
  have hx := isUniversalArrowTo_prodMap_tensor hp (fun A => ⟨_, ht A⟩) hu K₀
  rw [ht] at hx
  have key := isUniversalArrowTo_tensor_of_product hp
    (isPullback_points_deRhamMap (isPullback_doubleChange F s b) w) w hΦ hx
  rw [← happ]
  refine (isUniversalArrowTo_map_tensor_iff e _ K).2 ?_
  refine isUniversalArrowTo_tensor_of_iso ?_
    (colourPullback_obj_eq (deRhamMap_sliceMap_comp F b) E) ?_ i key
  · exact colourPullback_obj_eq w₀ A
  rw [happ]
  refine (CategoryTheory.comp_eqToHom_heq _ _).trans
    (HEq.trans ?_ (CategoryTheory.comp_eqToHom_heq _ _).symm)
  refine (map_heq _ rfl (colourPullback_obj_eq (deRhamMap_sliceMap_comp π b).symm E).symm
    (CategoryTheory.comp_eqToHom_heq _ _)).trans ((colourPullback_map_heq w₀ η).trans (HEq.symm ?_))
  exact (map_heq _ rfl (colourPullback_obj_eq (deRhamMap_sliceMap_comp F s) E).symm
    (CategoryTheory.comp_eqToHom_heq _ _)).trans (colourPullback_map_heq rfl η)

end SatakeTheory.CoarseFunctor
