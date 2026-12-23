import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SmoothLocal
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.FramedPoints
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.PointCharts

/-!
# Spaces of maps of crystals on a prestack with frames

Let `G` be a morphism from a functor of points `P` to a prestack in groupoids, undone by `V`, whose
images are reached smooth locally from every point over a reduced algebra.  Let an affine scheme
`Spec A` cover `P` smooth locally, so that pairs of maps out of `A` with one point are the points of
a smooth affine scheme over it, and let the automorphisms of the images over `Spec A` be the points
of an affine scheme that contracts to a smooth one.  Then the space of maps between two crystals is
contractible if the spaces of maps between their pullbacks to smooth affine schemes over `A` are.

## Main definitions and results

* `SatakeTheory.specToFunctor`: the chart `Spec A` of the functor;
* `SatakeTheory.trivialFibrations_toUnit_mapSpace_of_frames`: the spaces of maps.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
open DerivedGeometry.ClassicalPrestack (ofFunctor Frame frames autFramesEquiv)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)
open LanglandsStatement (schemeDeRham)

namespace SatakeTheory

section Lifts

variable {k : Type u} [CommRing k] {S : ClassicalPrestack k} {P : CommAlgCat.{u} k ⥤ Type u}
  {G : (ofFunctor P).toBasedCategory ⥤ᵇ S.toBasedCategory}
  {V : S.toBasedCategory ⥤ᵇ (ofFunctor P).toBasedCategory}

/-- Frames with lifts exist smooth locally when images and lifts do. -/
theorem exists_framedLift (hV : G.toFunctor ⋙ V.toFunctor = CategoryTheory.Functor.id _)
    {A : CommAlgCat.{u} k} (x : P.obj A)
    (hx : ∀ {R : CommAlgCat.{u} k} (y : P.obj R), ∃ (R' : CommAlgCat.{u} k) (f : R ⟶ R')
      (s : A ⟶ R'), f.hom.toRingHom.Smooth ∧
        Function.Surjective (PrimeSpectrum.comap f.hom.toRingHom) ∧ P.map s x = P.map f y)
    {b : S.obj} {y : (ofFunctor P).obj} (p : PrimeSpectrum (S.p.obj b)) (m : b ⟶ G.obj y)
    (hm : (S.p.map m).hom.toRingHom.Smooth)
    (hp : p ∈ Set.range (PrimeSpectrum.comap (S.p.map m).hom.toRingHom)) :
    ∃ (d : S.obj) (n : b ⟶ d), Nonempty ((framedLifts G V x).obj d) ∧
      (S.p.map n).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (S.p.map n).hom.toRingHom) := by
  obtain ⟨q, rfl⟩ := hp
  let c := G.obj y
  let φ : Frame G V c := (autFramesEquiv hV y).symm ⟨𝟙 _, S.p.map_id _⟩
  obtain ⟨R', f, s, hf, hs, h⟩ := hx (P.map (eqToHom (V.w_obj c)) (V.obj c).2)
  obtain ⟨r, rfl⟩ := hs q
  obtain ⟨d, n, e, hn, hsm, hr⟩ := OneLabel.exists_smooth_map c f hf r
  have hV : (V.map n).1 = eqToHom (V.w_obj c) ≫ f ≫ eqToHom (e.trans (V.w_obj d).symm) :=
    (Functor.congr_hom V.w n).trans (by rw [hn, Category.assoc, eqToHom_trans])
  refine ⟨d, m ≫ n, ⟨⟨⟨s ≫ eqToHom (e.trans (V.w_obj d).symm), ?_⟩, (frames G V).map n φ⟩⟩, ?_, ?_⟩
  · refine Eq.trans ?_ (V.map n).2
    rw [hV]
    refine (Functor.map_comp_apply P _ _ _).trans ((congrArg _ h).trans ?_)
    exact ((Functor.map_comp_apply P _ _ _).trans (Functor.map_comp_apply P _ _ _)).symm
  · rw [S.p.map_comp]
    exact hm.comp hsm
  · rw [S.p.map_comp]
    obtain ⟨r', hr'⟩ := hr
    exact ⟨r', congrArg (PrimeSpectrum.comap (S.p.map m).hom.toRingHom) hr'⟩

end Lifts

variable {k : Type u} [Field k] {S : ClassicalPrestack k} {P : CommAlgCat.{u} k ⥤ Type u}
  {G : (ofFunctor P).toBasedCategory ⥤ᵇ S.toBasedCategory}

/-- The map from the spectrum of an algebra to a functor that a point of the functor gives. -/
def specToFunctor {A : CommAlgCat.{u} k} (x : P.obj A) :
    (schemePointsPrestack (specOver A)).toBasedCategory ⥤ᵇ (ofFunctor P).toBasedCategory where
  toFunctor := algebraPoints A ⋙ pointChart x
  w := rfl

section Frames

variable {V : S.toBasedCategory ⥤ᵇ (ofFunctor P).toBasedCategory}
  (hV : G.toFunctor ⋙ V.toFunctor = CategoryTheory.Functor.id _)
  (hG : ∀ b : S.obj, IsReduced (S.p.obj b) → ∀ p : PrimeSpectrum (S.p.obj b),
    ∃ (y : (ofFunctor P).obj) (m : b ⟶ G.obj y), (S.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (S.p.map m).hom.toRingHom))
  {A : Type u} [CommRing A] [Algebra k A] (x : P.obj (.of k A))
  (hx : ∀ {R : CommAlgCat.{u} k} (y : P.obj R), ∃ (R' : CommAlgCat.{u} k) (f : R ⟶ R')
    (s : CommAlgCat.of k A ⟶ R'), f.hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap f.hom.toRingHom) ∧ P.map s x = P.map f y)
  {B : Type u} [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  [Algebra.Smooth A B] (t : CommAlgCat.of k A ⟶ CommAlgCat.of k B)
  (ht : ∀ {R : CommAlgCat.{u} k} (β : CommAlgCat.of k B ⟶ R), P.map (t ≫ β) x =
    P.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B) ≫ β) x)
  (ht' : ∀ {R : CommAlgCat.{u} k} (f g : CommAlgCat.of k A ⟶ R), P.map f x = P.map g x →
    ∃! β : CommAlgCat.of k B ⟶ R,
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B) ≫ β = g ∧ t ≫ β = f)
  {C : Type u} [CommRing C] [Algebra k C] [Algebra A C] [IsScalarTower k A C]
  (hC : ContractsToSmooth A C)
  (α : ∀ z : (coyoneda.obj (op (CommAlgCat.of k A))).Elements,
    {γ : CommAlgCat.of k C ⟶ z.1 // CommAlgCat.ofHom (IsScalarTower.toAlgHom k A C) ≫ γ = z.2} →
      {g : G.obj ((pointChart x).obj z) ⟶ G.obj ((pointChart x).obj z) // S.p.map g = 𝟙 _})
  (hα : ∀ z, Function.Bijective (α z))
  (hα' : ∀ {z w : (coyoneda.obj (op (CommAlgCat.of k A))).Elements} (g : z ⟶ w) γ δ,
    γ.1 ≫ g.1 = δ.1 → G.map ((pointChart x).map g) ≫ (α w δ).1 =
      (α z γ).1 ≫ G.map ((pointChart x).map g))

include ht ht' hC hα hα' in
/-- The frames with lifts at the images over the chart are the points of an affine scheme that
contracts to a smooth one. -/
theorem exists_framedElements :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra k E) (_ : Algebra A E) (_ : IsScalarTower k A E)
      (_ : ContractsToSmooth A E) (κ : ∀ z : (coyoneda.obj (op (CommAlgCat.of k A))).Elements,
        {ε : CommAlgCat.of k E ⟶ z.1 //
          CommAlgCat.ofHom (IsScalarTower.toAlgHom k A E) ≫ ε = z.2} →
            (framedLifts G V x).obj ((chartSection x hV).obj z).1),
      (∀ z, Function.Bijective (κ z)) ∧
        ∀ {z w : (coyoneda.obj (op (CommAlgCat.of k A))).Elements} (g : z ⟶ w) ε ε',
          ε.1 ≫ g.1 = ε'.1 → (framedLifts G V x).map ((chartSection x hV).map g).1 (κ z ε) =
            κ w ε' := by
  obtain ⟨E, _, _, _, _, i, c, hE, sq, hi⟩ :=
    ContractsToSmooth.exists_pushout (k := k) (ContractsToSmooth.of_smooth (A := A) B) hC
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, hE, fun z ε =>
    framedElement x hV sq ht α z ⟨ε.1, (congrArg (· ≫ ε.1) hi).trans ε.2⟩, fun z => ?_,
      fun {z w} g ε ε' h => map_framedElement x hV sq ht α hα' g _ _ h⟩
  refine (bijective_framedElement x hV sq ht α ht' hα z).comp ⟨fun ε ε' h => ?_, fun ε => ?_⟩
  · exact Subtype.ext (congrArg Subtype.val h :)
  · exact ⟨⟨ε.1, (congrArg (· ≫ ε.1) hi.symm).trans ε.2⟩, rfl⟩

include hV ht ht' hC hα hα' hG hx in
/-- **Spaces of maps of crystals on a prestack with frames.** -/
theorem trivialFibrations_toUnit_mapSpace_of_frames [CharZero k]
    {a b : (QCoh S.deRham : SSet.{u + 1}) _⦋0⦌}
    (hab : HasContractibleMaps
      ((underlyingPullback (ClassicalPrestack.deRhamMap ((specToFunctor x).comp G))).app _ a)
      ((underlyingPullback (ClassicalPrestack.deRhamMap ((specToFunctor x).comp G))).app _ b)) :
    SSet.trivialFibrations (toUnit ((QCoh S.deRham : SSet.{u + 1}).mapSpace a b)) := by
  obtain ⟨E, _, _, _, _, hE, κ, hκ, hκ'⟩ := exists_framedElements hV x t ht ht' hC α hα hα'
  refine trivialFibrations_toUnit_mapSpace_of_chart (F := framedLifts G V x) (fun b hb p => ?_) hE
    (chartSection x hV) (chartSection_base x hV) κ hκ hκ' hab
  obtain ⟨y, m, hm, hp⟩ := hG b hb p
  exact exists_framedLift hV x hx p m hm hp

end Frames

end SatakeTheory

end
