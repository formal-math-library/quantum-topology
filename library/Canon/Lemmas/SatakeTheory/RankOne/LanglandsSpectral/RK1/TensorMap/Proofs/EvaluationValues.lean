import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.RationalRestrictions
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Functor.Representable
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Jacobian.Generation
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Jacobian.PointMap
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.EvaluationClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TensorMap.AtlasTransformation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TensorMap.Proofs.ReachedTransformation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TensorMap.SquareAtlas

/-!
# Maps of pairs of line bundles with isomorphic values pull classes back alike

Two maps from the square of the Picard stack of a curve to the classifying stack of `𝔾ₘ` whose
values at the points over reduced algebras are isomorphic pull classes back alike, when the second
is trivial on the pairs of bundles trivial at the rational point: the pairs of universal bundles
are an atlas, the isomorphisms can be made natural on the reduced points reached from it, and
classes only read those.

Original citation: Mumford, Picard groups of moduli problems.
See more: Stacks Project, Tags 0B9K and 0B9N (after Mumford, 1965).

## Main results

* `LanglandsSpectral.RK1.pointClassPullback_eq_of_reached`.
* `LanglandsSpectral.RK1.pointClassPullback_eq_of_areVerticallyIso`.
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite InfinityCat InfinityFoundations
open MonoidalCategory CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack
open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry ClassicalLanglands
  ClassicalLanglands.Picard

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open SatakeTheory.RankOne _root_.LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- **Maps with values naturally isomorphic on the reduced reached points pull classes back
alike.** -/
theorem pointClassPullback_eq_of_reached
    {Y Z : @ClassicalPrestack.{u} (CommRingCat.of k)
      (@CommRingCat.instCommRingObjForgetRingHomCarrier (CommRingCat.of k))}
    {ι : Type (u + 1)}
    (a : ι → Y.obj)
    (ha : ∀ y : Y.obj, _root_.IsReduced (Y.p.obj y) → ∀ p : PrimeSpectrum (Y.p.obj y),
      ∃ (i : ι) (b : Y.obj) (m : y ⟶ b), Nonempty (a i ⟶ b) ∧
        (Y.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (Y.p.map m).hom.toRingHom))
    {F G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    (η : ∀ q, _root_.IsReduced (Y.p.obj q) → reachedObjects a q → (F.obj q ⟶ G.obj q))
    (hη : ∀ q hr hq, Z.p.map (η q hr hq) = eqToHom ((F.w_obj q).trans (G.w_obj q).symm))
    (hnat : ∀ {p q : Y.obj} (hrp : _root_.IsReduced (Y.p.obj p))
      (hrq : _root_.IsReduced (Y.p.obj q)) (hp : reachedObjects a p) (hq : reachedObjects a q)
      (f : p ⟶ q), F.map f ≫ η q hrq hq = η p hrp hp ≫ G.map f)
    {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (e : unitSheaf (ClassicalPrestack.deRham (k := k) Z) ⟶
      (hoPullback (toPoint (ClassicalPrestack.deRham (k := k) Z))).obj L) :
    pointClassPullback (ClassicalPrestack.deRhamMap (k := k) F) e =
      pointClassPullback (ClassicalPrestack.deRhamMap (k := k) G) e := by
  let R := ClassicalPrestack.restrictPointsι Y (reachedObjects a) (reachedObjects_of_hom a)
  refine pointClassPullback_injective (ClassicalPrestack.deRhamMap (k := k) R)
    (isEquivalence_pullback_reached a ha) ?_
  rw [pointClassPullback_deRhamMap_comp, pointClassPullback_deRhamMap_comp]
  obtain ⟨h, hh, h₀, h₁⟩ := exists_deRhamHomotopy_of_reduced (F := R.comp F) (G := R.comp G)
    (fun q hq => η q.obj hq q.property) (fun q hq => hη q.obj hq q.property)
    fun {p q} hp hq f => hnat hp hq p.property q.property f.hom
  exact pointClassPullback_eq_of_homotopy (V := ClassicalPrestack.deRham (k := k) Z) h h₀ h₁ hh e

/-- **Maps naturally isomorphic on the reduced points reached from a family of maps from a scheme
pull classes back alike.** -/
theorem pointClassPullback_eq_of_atlas {V : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {ι : Type}
    {Y Z : @ClassicalPrestack.{u} (CommRingCat.of k)
      (@CommRingCat.instCommRingObjForgetRingHomCarrier (CommRingCat.of k))}
    (A : ι → (schemePrestack V).toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (ha : ∀ y : Y.obj, _root_.IsReduced (Y.p.obj y) → ∀ p : PrimeSpectrum (Y.p.obj y),
      ∃ (i : Σ _ : ι, (schemePrestack V).obj) (b : Y.obj) (m : y ⟶ b),
        Nonempty ((A i.1).obj i.2 ⟶ b) ∧ (Y.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (Y.p.map m).hom.toRingHom))
    {F G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    (h : ∃ η : ∀ q, IsReachedReduced A q → (F.obj q ⟶ G.obj q),
      (∀ q hq, Z.p.map (η q hq) = eqToHom ((F.w_obj q).trans (G.w_obj q).symm)) ∧
      ∀ {p q : Y.obj} (hp : IsReachedReduced A p) (hq : IsReachedReduced A q) (f : p ⟶ q),
        F.map f ≫ η q hq = η p hp ≫ G.map f)
    {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (e : unitSheaf (ClassicalPrestack.deRham (k := k) Z) ⟶
      (hoPullback (toPoint (ClassicalPrestack.deRham (k := k) Z))).obj L) :
    pointClassPullback (ClassicalPrestack.deRhamMap (k := k) F) e =
      pointClassPullback (ClassicalPrestack.deRhamMap (k := k) G) e := by
  obtain ⟨η, hη, hnat⟩ := h
  have hr : ∀ q, reachedObjects (fun i : Σ _ : ι, (schemePrestack V).obj => (A i.1).obj i.2) q →
      ∃ (i : ι) (z : (schemePrestack V).obj), Nonempty ((A i).obj z ⟶ q) :=
    fun q ⟨i, hi⟩ => ⟨i.1, i.2, hi⟩
  exact pointClassPullback_eq_of_reached
    (fun i : Σ _ : ι, (schemePrestack V).obj => (A i.1).obj i.2) ha
    (fun q h hq => η q ⟨h, hr q hq⟩) (fun q h hq => hη q ⟨h, hr q hq⟩)
    (fun {p q} hrp hrq hp hq f => hnat ⟨hrp, hr p hp⟩ ⟨hrq, hr q hq⟩ f) e

variable [IsAlgClosed k] {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom]
  (x : 𝟙_ (Over (AlgebraicGeometry.Spec (CommRingCat.of k))) ⟶ X)

include x in
omit [CharZero k] in
/-- A reduced separated quasi-compact square of schemes representing all degree parts. -/
theorem exists_representingScheme :
    ∃ (W : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
      (_ : ∀ d : ℤ, (picardDegreeFunctor x d).RepresentableBy W),
      IsSeparated (W ⊗ W).hom ∧ CompactSpace (W ⊗ W).left ∧
        AlgebraicGeometry.IsReduced (W ⊗ W).left := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨J, r, j, -, -, -, hsm⟩ := C.exists_picardScheme x (d := 0)
  let := jacobianGrpObj C x r
  obtain ⟨f, hf⟩ := C.exists_pointMap x r
  have : Smooth J.hom := SmoothOfRelativeDimension.smooth
    (n := (TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1) _
  have := (C.isProper_and_connectedSpace x f r
    (fun a b c c' hc hc' ↦ C.classAt_mul_eq_homEquiv x r a b c c' hc hc') hf).1
  have : GeometricallyReduced J.hom := GeometricallyReduced.of_smooth J.hom
  have : AlgebraicGeometry.IsReduced J.left := isReduced_of_smooth J.hom
  have : IsProper (J ⊗ J).hom :=
    inferInstanceAs (IsProper (pullback.fst J.hom J.hom ≫ J.hom))
  exact ⟨J, fun d => r.ofIso (C.nonempty_picardDegreeFunctor_iso x 0 d).some, inferInstance,
    QuasiCompact.compactSpace_of_compactSpace (J ⊗ J).hom, isReduced_tensor_left_of_smooth⟩

/-- **Maps with isomorphic values at reduced points pull classes back alike**, the second being
trivial where both bundles are trivial at `x`. -/
theorem pointClassPullback_eq_of_areVerticallyIso
    (F F' : (picardSquare X).toBasedCategory ⥤ᵇ
      (classifyingGm (CommRingCat.of k)).toBasedCategory)
    (hFF' : ∀ q, _root_.IsReduced ((picardSquare X).p.obj q) → AreVerticallyIso q F F')
    (htr : ∀ q, IsTrivialised ((evaluationAt x).obj ((picardSquareFst X).obj q)) →
      IsTrivialised ((evaluationAt x).obj ((picardSquareSnd X).obj q)) →
      IsTrivialised (F'.obj q))
    {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (e : unitSheaf (ClassicalPrestack.deRham (k := k) (classifyingGm (CommRingCat.of k))) ⟶
      (hoPullback (toPoint (ClassicalPrestack.deRham (k := k)
        (classifyingGm (CommRingCat.of k))))).obj L) :
    pointClassPullback (ClassicalPrestack.deRhamMap (k := k) F) e =
      pointClassPullback (ClassicalPrestack.deRhamMap (k := k) F') e := by
  obtain ⟨W, r, _, _, _⟩ := exists_representingScheme x
  choose U hU using fun d => exists_isUniversal (r d)
  choose h φ hφ using hFF'
  exact pointClassPullback_eq_of_atlas (k := k) (pairAtlas U)
    (fun y _ p => exists_smooth_reach_atlasPoint hU y p)
    (exists_natural_of_atlas (K := CommRingCat.of k) (N := picardSquare X)
    φ hφ (fun a ha => exists_picardSquare_loop a ha) (pairAtlas U)
    (fun de z => htr _ (isTrivialised_familyAtlas x (hU de.1).trivial_along.some _)
      (isTrivialised_familyAtlas x (hU de.2).trivial_along.some _))
    (fun {de de'} {z z'} _ m => ⟨(eq_of_pairAtlas_hom hU m).1,
      CategoryOfElements.homMk z z' ((picardSquare X).p.map m) (eq_of_pairAtlas_hom hU m).2,
      ((Category.id_comp _).trans (Category.comp_id _)).symm⟩)) e

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
