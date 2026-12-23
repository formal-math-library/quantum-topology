import Canon.Lemmas.DerivedGeometry.SpecDiscretePoints
import Canon.Lemmas.InfinityCat.DiscreteSectionsRestriction
import Canon.Lemmas.InfinityCat.FibreComponentsInvertible
import Canon.Lemmas.InfinityCat.NerveElementSections
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.Proofs.LoopsSpec
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Proofs.FinitePointsLocality
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.PointValues
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.Transfer

/-!
# Families valued in an affine scheme are determined at a point

Let `U` be separated of finite type with a coordinate that has a chart sheet on which the functions
with equal images in the first order thickening are the constants.  Over an ordinary algebra
families on the de Rham prestack of `U` valued in the affine prestack of an ordinary algebra are,
on components, determined by their values at a rational point; so one with constant value is
constant.

## Main results

* `LanglandsStatement.PointedPoints.injective_mapπ₀_evalSection_spec`
* `LanglandsStatement.π₀_mk_eq_constants_of_evalSection`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat
  InfinityCat.mappingFibration SatakeTheory.RankOne.InfinityCat.mappingFibration
open DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
  SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.LinePoint
open LanglandsStatement.FormalLine (SheetsOf sheetsIncl thickPoint IsChartSheet)
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open SSet (leftFibrations pullbackFibreMap)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement

open _root_.LanglandsStatement
open SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine (pointsFunctorOf)

variable {k : Type u} [Field k] [CharZero k]
  {U : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType U.hom] [IsSeparated U.hom]
  {c : ∀ A : CommAlgCat.{u} k, (pointsFunctorOf k U).obj A → A}
  {hmap : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (q : (pointsFunctorOf k U).obj A),
    c B ((pointsFunctorOf k U).map f q) = f.hom (c A q)}
  {t : SheetsOf (coordinateSheets hmap)} (ht : IsChartSheet t finitePoints_thickening_mem)
  (hconst : ∀ q : t ⟶ thickPoint finitePoints_thickening_mem t 2,
    ((sheetsIncl _).map q).toAlgHom (coord k ((sheetsIncl _).obj t).alg) =
        coord k (((sheetsIncl _).obj t).thickening 2).alg →
      ∀ a, ((sheetsIncl _).map q).toAlgHom a =
          (((sheetsIncl _).obj t).toThickening 2).toAlgHom a →
        a ∈ Set.range (algebraMap k ((sheetsIncl _).obj t).alg))

namespace PointedPoints

include ht hconst in
/-- **Over an ordinary algebra families in an affine prestack are determined at a point.** -/
theorem injective_mapπ₀_evalSection_spec (hT : InfinityCat.IsEquivalence (toAnimated k))
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U) (H R : CommAlgCat.{u} k) :
    Function.Injective (SSet.mapπ₀ (pullbackFibreMap
      (evalSection (pointSection p) (Prestack.Spec (vertex H)).obj).left (Over.w _)
      (SSet.const (X := Δ[0]) (vertex R)))) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨Ψ, hΨ, ⟨e⟩⟩ := ProjectiveLine.exists_reducedPiZero_functor k
  let w := animatedAlgebras.ofAlgebraFunctor k
  let W := (Prestack.Spec (vertex H)).obj
  have hW : leftFibrations W.hom := (Prestack.Spec (vertex H)).property
  let g := nerveMap (values Ψ p R)
  let i₀ : (nerve (Index Ψ p) : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm (ratIndex Ψ p)
  have hg : SSet.const (X := Δ[0]) i₀ ≫ g = SSet.const (nerveEquiv.symm R) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  have hk₀ : SSet.const (X := Δ[0]) i₀ ≫ g ≫ w = SSet.const (vertex R) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w) hg).trans (SSet.const_comp _ _))
  have hcongr : ∀ {A : SSet.{u + 1}} {r : A ⟶ animatedAlgebras k} {Z : SSet.{u + 1}}
      {z : Z ⟶ animatedAlgebras k} (f f' : A ⟶ Z) (hf : f ≫ z = r) (hf' : f' ≫ z = r),
      f = f' → mapOver.precomp f hf W.hom = mapOver.precomp f' hf' W.hom := by
    rintro _ _ _ _ f _ _ _ rfl
    rfl
  have compat : pullbackFibreMap (evalSection (pointSection p) W).left (Over.w _)
        (SSet.const (X := Δ[0]) (vertex R)) =
      (fibrePairs (vertex R) ≫ mapOver.precomp (pairs hΨ p R) (pairs_hom hΨ p R) W.hom) ≫
        mapOver.restrictVertex (g ≫ w) W.hom i₀ hk₀ := by
    rw [← fibrePairs_precomp_sectionPair]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    show _ = _ ≫ mapOver.precomp _ hk₀ W.hom ≫ _
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ _) (Eq.trans ?_ (SSet.ArrowRetraction.precomp_comp _ _ _ _ _).symm)
    exact hcongr _ _ _ _ (pairs_none hΨ p R).symm
  have := InfinityCat.kanComplex_fibre_of_leftFibration
    (leftFibrations_hom (N := (schemeDeRham U).obj) hW) (vertex R)
  have := hW.kanComplex_mapOver (g ≫ w)
  have hP := ((HigherCat.isWeakEquivalence_of_isIso (fibrePairs (vertex R))).comp
    (isWeakEquivalence_precomp_pairs hΨ p R hT hW)).bijective_mapπ₀
  obtain ⟨ε, hε, hεD⟩ := exists_trivialFibration_specPoints_elements H
  have hd := ReducedPoints.isDiscreteLeftFibration_ofFunctor (coyoneda.obj (op H))
  have hdet : ∀ s s' : nerve (Index Ψ p) ⟶
      (ClassicalPrestack.ofFunctor (coyoneda.obj (op H))).points,
      s ≫ (ClassicalPrestack.ofFunctor (coyoneda.obj (op H))).pointsProjection = g →
      s' ≫ (ClassicalPrestack.ofFunctor (coyoneda.obj (op H))).pointsProjection = g →
      s.app (op ⦋0⦌) i₀ = s'.app (op ⦋0⦌) i₀ → s = s' := by
    intro s s' hs hs' h
    obtain ⟨x, hx, hxs⟩ := exists_elements_of_nerveSection (values Ψ p R) s hs
    obtain ⟨x', hx', hxs'⟩ := exists_elements_of_nerveSection (values Ψ p R) s' hs'
    have hi : x (ratIndex Ψ p) = x' (ratIndex Ψ p) := by
      have h' := congrArg (fun G => G.obj 0)
        ((hxs (ratIndex Ψ p)).symm.trans (h.trans (hxs' (ratIndex Ψ p))))
      exact eq_of_heq (Sigma.mk.inj_iff.1 h').2
    have hxx := eq_of_eq_ratIndex e ht hconst hx hx' hi
    refine hd.hom_ext (hs.trans hs'.symm) fun v => ?_
    obtain ⟨i, rfl⟩ := (nerveEquiv (C := Index Ψ p)).symm.surjective v
    exact (hxs i).trans ((congrArg (fun y => ComposableArrows.mk₀
      ((coyoneda.obj (op H)).elementsMk ((values Ψ p R).obj i) y)) (hxx i)).trans (hxs' i).symm)
  intro a b hab
  rw [compat] at hab
  exact hP.1 (injective_mapπ₀_restrictVertex_of_discrete hW hd hε hεD g i₀ hk₀ hdet
    ((SSet.mapπ₀_comp_apply _ _ a).symm.trans (hab.trans (SSet.mapπ₀_comp_apply _ _ b))))

end PointedPoints

open SatakeTheory.RankOne.LanglandsStatement.PointedPoints (vertex)

include ht hconst in
/-- **A family with constant value at a point is constant on components.** -/
theorem π₀_mk_eq_constants_of_evalSection (hT : InfinityCat.IsEquivalence (toAnimated k))
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U)
    (H T : Type u) [CommRing H] [Algebra k H] [CommRing T] [Algebra k T]
    (σ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      (Prestack.Spec (resolvedPoint (CommDGAlgCat.ofAlgebra k H))).obj)
    (v : (pullback (mappingFibration (schemeDeRham U).obj
        (Prestack.Spec (resolvedPoint (CommDGAlgCat.ofAlgebra k H))).obj).hom
      (SSet.const (X := Δ[0]) (resolvedPoint (CommDGAlgCat.ofAlgebra k T)))) _⦋0⦌)
    (hv : SSet.mapπ₀ (pullbackFibreMap (evalSection (pointSection p) _).left (Over.w _) _)
        (SSet.π₀.mk v) =
      SSet.π₀.mk (SSet.yonedaEquiv (sectionFibrePoint σ _))) :
    SSet.π₀.mk v = SSet.π₀.mk (SSet.yonedaEquiv (sectionFibrePoint (constantsSection _ σ) _)) := by
  have := animatedAlgebras.quasicategory k
  let N := (schemeDeRham U).obj
  let A := CommAlgCat.of k H
  let W := Prestack.Spec (resolvedPoint (CommDGAlgCat.ofAlgebra k H))
  let t := resolvedPoint (CommDGAlgCat.ofAlgebra k T)
  obtain ⟨d, hd⟩ := exists_invertible_edge_resolvedPoint (Iso.refl A)
  obtain ⟨d', hd'⟩ := exists_isInvertibleEdge_symm hd
  obtain ⟨u, hu⟩ := exists_map_spec_of_isStronglyInitial W.property
    (AffineOpenPoints.isStronglyInitial_identityPoint _) (Prestack.Spec.proj_identityPoint _) d' hd'
  obtain ⟨r, hr⟩ := exists_invertible_edge_resolvedPoint (Iso.refl (CommAlgCat.of k T))
  let W' := Prestack.Spec (vertex A)
  have hM : leftFibrations (mappingFibration N W.obj).hom :=
    mappingFibration.leftFibrations_hom W.property
  have hM' : leftFibrations (mappingFibration N W'.obj).hom :=
    mappingFibration.leftFibrations_hom W'.property
  have hinj := injective_mapπ₀_fibre_of_isInvertibleEdge hM' W'.property _
    (Over.w (evalSection (pointSection p) W'.obj)) r hr
    (PointedPoints.injective_mapπ₀_evalSection_spec ht hconst hT p A (CommAlgCat.of k T))
  have hut : HigherCat.IsWeakEquivalence (pullbackFibreMap (postcomp N u).left (Over.w _)
      (SSet.const (X := Δ[0]) t)) :=
    (mapOver.isWeakEquivalence_postcomp_const_iff t _ _).1
      (isWeakEquivalence_postcomp_postcomp W.property W'.property u hu
        (Over.mk (SSet.const (X := Δ[0]) t)))
  have := InfinityCat.kanComplex_fibre_of_leftFibration hM t
  have := InfinityCat.kanComplex_fibre_of_leftFibration hM' t
  refine hut.bijective_mapπ₀.1 (hinj ?_)
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply,
    pathFibreProduct.fibreMap_comm (postcomp_comp_evalSection (pointSection p) u) t,
    SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply, hv]
  simp only [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp]
  refine congrArg (fun x => SSet.π₀.mk (SSet.yonedaEquiv x))
    (((congrArg (· ≫ _) ((sectionFibrePoint_comp _ _ _).trans ?_)))).symm
  rw [constantsSection_evalSection]

end SatakeTheory.RankOne.LanglandsStatement

end
