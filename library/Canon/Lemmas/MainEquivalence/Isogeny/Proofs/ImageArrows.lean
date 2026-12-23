import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PointArrows
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.PulledEdges
import Canon.Lemmas.SatakeTheory.HeckeKernel.FibreProducts
import Canon.Lemmas.LanglandsTheory.Hecke.TransportAlong
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.ClassicalBaseChange

/-!
# Images of points along maps of operations, as arrows of objects

Let a category be cofibred in groupoids over operations and algebras.  The objects over an
operation with an isomorphism from their image along a map of operations have arrows over this map
between their two members.  A functor to another such category and the comparison of the images
there map the objects over the first operation to them.

## Main definitions and results

* `MainEquivalence.toImage`: points of a fibre product as points with an isomorphism from their
  image.
* `MainEquivalence.PointArrows.imageArrows`: the arrows.
* `MainEquivalence.PointArrows.precomp_toImagePoints`: at the identity of an image.
* `MainEquivalence.PointArrows.precomp_pairLift`: at the images of objects under a functor.
* `MainEquivalence.PointArrows.fibreSpaceIso_hom_map`: the points over one operation under a
  functor.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd
  fiberProductMap deRhamMap)

noncomputable section

namespace MainEquivalence

section FibreProduct

variable {k : Type u} [CommRing k] {X U V : ClassicalPrestack k}
  (F : X.toBasedCategory ⥤ᵇ V.toBasedCategory) (G : U.toBasedCategory ⥤ᵇ V.toBasedCategory)

/-- A point of a fibre product as a point with an isomorphism from its image. -/
def toImage : (fiberProduct F G).toBasedCategory ⥤ᵇ (imagePoints F).toBasedCategory :=
  fiberProductMap F (BasedFunctor.id _) G

/-- The fibre product is a strict base change along it. -/
theorem isPullback_pointsMap_toImage :
    IsPullback (ClassicalPrestack.pointsMap (toImage F G))
      (ClassicalPrestack.pointsMap (fiberProductSnd F G))
      (ClassicalPrestack.pointsMap (fiberProductSnd F (BasedFunctor.id _)))
      (ClassicalPrestack.pointsMap G) :=
  isPullback_pointsMap_fiberProduct F G

end FibreProduct

namespace PointArrows

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {ρ σ : Operation π} (o : ρ ⟶ σ)

/-- A morphism over an identity is mapped to an identification. -/
theorem exists_map_eq_eqToHom {D D' : Type*} [Category* D] [Category* D'] (q : D ⥤ D') {R : D'}
    {x y : D} (m : x ⟶ y) (h : q.IsHomLift (𝟙 R) m) : ∃ e, q.map m = eqToHom e :=
  ⟨(IsHomLift.domain_eq q (𝟙 R) m).trans (IsHomLift.codomain_eq q (𝟙 R) m).symm, by
    rw [IsHomLift.fac' q (𝟙 R) m]
    simp⟩

/-- The arrows to the images, followed by isomorphisms from them. -/
def imageArrows : PointArrows p o (imagePoints (operationTransport p hlift hfac o)) :=
  ofTransformation (A := fiberProductFst _ _) (B := fiberProductSnd _ _)
    { app := fun q => transportHom p hlift o q.fst ≫ q.iso.hom.1
      naturality := fun q q' m => by
        have h₁ := (transportTransformation p hlift hfac o).naturality m.fst
        have h₂ := congrArg Subtype.val m.w
        refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q'.iso.hom.1) h₁)).trans ?_
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans
          (Category.assoc _ _ _).symm) }
    (fun q => by
      refine (congrArg Prod.fst ((p.map_comp _ _).trans
        (congrArg (· ≫ _) (map_transportHom p hlift o q.fst)))).trans ?_
      refine (congrArg (_ ≫ ·) (fiber_map_fst p q.iso.hom)).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (o ≫ ·) (eqToHom_trans _ _)))))
    fun q => by
      obtain ⟨e, he⟩ := exists_map_eq_eqToHom (operationFibre p hlift hfac σ).p q.iso.hom
        q.isHomLift
      exact ⟨(transportObj_snd p hlift o q.fst).trans e, (congrArg Prod.snd ((p.map_comp _ _).trans
        (congrArg (· ≫ _) (map_transportHom p hlift o q.fst)))).trans
          ((congrArg (_ ≫ ·) he).trans
            (eqToHom_trans (transportObj_snd p hlift o q.fst) e))⟩

theorem imageArrows_endAt_zero : (fiberProductFst _ _).toFunctor ⋙ Functor.Fiber.fiberInclusion =
    (imageArrows hlift hfac o).endAt 0 :=
  ofTransformation_endAt_zero _ _ _

theorem imageArrows_endAt_one : (fiberProductSnd _ _).toFunctor ⋙ Functor.Fiber.fiberInclusion =
    (imageArrows hlift hfac o).endAt 1 :=
  ofTransformation_endAt_one _ _ _

theorem transportArrows_endAt_zero :
    (BasedFunctor.id (operationFibre p hlift hfac ρ).toBasedCategory).toFunctor ⋙
      Functor.Fiber.fiberInclusion = (transportArrows o hlift hfac).endAt 0 :=
  ofTransformation_endAt_zero _ _ _

theorem transportArrows_endAt_one :
    (operationTransport p hlift hfac o).toFunctor ⋙ Functor.Fiber.fiberInclusion =
      (transportArrows o hlift hfac).endAt 1 :=
  ofTransformation_endAt_one _ _ _

/-- At the identity of an image they are the arrow to it. -/
theorem precomp_toImagePoints : (imageArrows hlift hfac o).precomp (toImagePoints _) =
    transportArrows o hlift hfac :=
  ext_of_components _ rfl rfl fun z => heq_of_eq
    (congrArg (· ≫ ((operationTransport p hlift hfac o).map (𝟙 z)).1)
      (Category.comp_id (transportHom p hlift o z)))

section Functor

variable {C' : Type (u + 1)} [Category.{u} C'] {p' : C' ⥤ Operation π × CommAlgCat.{u} k}
  (hlift' : ∀ (a : C') {d : Operation π × CommAlgCat.{u} k} (f : p'.obj a ⟶ d),
    ∃ (b : C') (φ : a ⟶ b), p'.IsHomLift f φ)
  (hfac' : ∀ {a b c : C'} (φ : a ⟶ b) (g : a ⟶ c) (w : p'.obj b ⟶ p'.obj c),
    p'.map φ ≫ w = p'.map g → ∃! χ : b ⟶ c, p'.map χ = w ∧ φ ≫ χ = g)
  (R : C ⥤ C') (hR : R ⋙ p' = p)

/-- The objects over one operation under a functor over operations and algebras. -/
abbrev fibreMap (ρ : Operation π) : (operationFibre p hlift hfac ρ).toBasedCategory ⥤ᵇ
    (operationFibre p' hlift' hfac' ρ).toBasedCategory :=
  fibreFunctor R (𝟭 _) hR hlift hfac hlift' hfac' ρ

variable {β : (fibreMap hlift hfac hlift' hfac' R hR ρ).comp
      (operationTransport p' hlift' hfac' o) ⟶
    (operationTransport p hlift hfac o).comp (fibreMap hlift hfac hlift' hfac' R hR σ)}
  (hβ : ∀ a, transportHom p' hlift' o (fibreObj R (𝟭 _) hR a) ≫ (β.app a).1 =
    R.map (transportHom p hlift o a))

include hβ in
/-- At the images of objects of another category they are the images of the arrows there. -/
theorem precomp_pairLift :
    (imageArrows hlift' hfac' o).precomp ((pairLift _ _ β).comp (toImage _ _)) =
      (transportArrows o hlift hfac).map R hR := by
  let v := (pairLift _ _ β).comp (toImage _ _)
  refine ext_of_components _ ?_ ?_ fun z => heq_of_eq ?_
  · exact (congrArg (v.toFunctor ⋙ ·) (imageArrows_endAt_zero hlift' hfac' o).symm).trans
      (congrArg (· ⋙ R) (transportArrows_endAt_zero hlift hfac o))
  · exact (congrArg (v.toFunctor ⋙ ·) (imageArrows_endAt_one hlift' hfac' o).symm).trans
      (congrArg (· ⋙ R) (transportArrows_endAt_one hlift hfac o))
  · refine (congrArg (· ≫ _) (hβ z)).trans ?_
    exact (R.map_comp _ _).symm

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a))
  {W' : SSet.{u + 1}} {ω' : W' ⟶ nerve (Operation π)} {a' : W' ⟶ animatedAlgebras k}
  {c' : W' ⟶ nerve C'}
  (hc' : IsPullback c' (lift ω' a')
    (lift (smallNerveMap (p' ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p' ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW' : SSet.leftFibrations (lift ω' a')) {g : W ⟶ W'} (hgc : g ≫ c' = c ≫ nerveMap R)
  {G : pullback a (toAnimated k) ⟶ pullback a' (toAnimated k)}
  (hG : G ≫ pullback.fst a' (toAnimated k) = pullback.fst a (toAnimated k) ≫ g)
  (hGω : G ≫ pullback.fst a' (toAnimated k) ≫ ω' = pullback.fst a (toAnimated k) ≫ ω)
  (hGa : G ≫ pullback.snd a' (toAnimated k) = pullback.snd a (toAnimated k))

include hgc hG hGa in
/-- The points over one operation under a functor. -/
theorem fibreSpaceIso_hom_map (ρ : Operation π) :
    (fibreSpaceIso hlift hfac hc hW ρ).hom ≫ operationPointsMap hGω ρ =
      Prestack.dgPointsMap (deRhamMap (fibreMap hlift hfac hlift' hfac' R hR ρ)) ≫
        (fibreSpaceIso hlift' hfac' hc' hW' ρ).hom := by
  refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  rw [Category.assoc, Category.assoc, operationPointsMap_snd]
  refine eq_of_chains hc' hlift' hfac' hW' (fibreMap hlift hfac hlift' hfac' R hR ρ)
    (F := Functor.Fiber.fiberInclusion ⋙ R) rfl ?_ ?_ ?_
  · have h := congrArg (· ≫ nerveMap R) (fibreSpaceIso_hom_chains hc hlift hfac hW ρ)
    simp only [Category.assoc] at h ⊢
    rw [reassoc_of% hG, hgc, h]
    rfl
  · simp only [Category.assoc]
    rw [hGω, ← pullback.condition]
    exact (SSet.comp_const ((fibreSpaceIso hlift hfac hc hW ρ).hom ≫ pullback.fst _ _) _)
  · simp only [Category.assoc]
    rw [hGa]
    exact fibreSpaceIso_hom_base hlift hfac hc hW ρ

end Functor

end PointArrows

end MainEquivalence

end
