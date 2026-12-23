import Canon.Lemmas.MainEquivalence.Covectors.Proofs.AffineCovectors
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.CohomologyCovectors
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.LineTwist
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.PointRestriction

/-!
# Covectors of multiples of the value of a crystal

On a smooth chart of a prestack a crystal may be the value of a crystal on the prestack, multiplied
with an invertible one.  Then its covectors come from covectors of the crystal on the prestack.

## Main result

* `SatakeTheory.MainEquivalence.exists_covector_of_isMultipleBy`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsStatement (testScheme testHom)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsSpectral (toSheafColours)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {W : ClassicalPrestack k} (hW : W.HasAffineDiagonal) {A : Type u} [CommRing A] [Algebra k A]
  [IsNoetherianRing A] {F : StableHomotopy (isStableCategory_qcoh W.deRham)} {α : A →ₐ[k] End F}
  {w x : W.obj} (hw : W.HasInfinitesimalLifting w) [Algebra.Smooth k (W.p.obj w)]
  [IsDomain (W.p.obj x)] (hx : IsField (W.p.obj x)) {u : w ⟶ x} {χ : A →ₐ[k] W.p.obj x}
  {M : SchemeCrystals (testScheme (W.p.obj w))} {β : A →ₐ[k] End M}

include hW hw hx

/-- **Covectors on a versal chart** of a line times the value of a crystal come from covectors
of the crystal. -/
theorem exists_covector_of_isMultipleBy
    (h : IsMultipleBy (ObjectProperty.ι fun N => IsUnit (toSkeleton N))
      (fun r => (toSheafColours _).map (β r))
      (fun r => (toSheafColours _).map ((chartRestriction w).map (α r))))
    {z : W.p.obj w ⟶ W.p.obj x} (hz : W.p.map u = z)
    {θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme (W.p.obj w)))
      (testHom z)}
    (hθ : IsSchemeCovector β χ θ) :
    ∃ Φ : Covector x, IsCharacteristic α χ Φ ∧ Agrees (𝟙 _) u Φ θ := by
  obtain ⟨v, m, g, n, c, rfl, hm⟩ := exists_coordinates_near hx u
  subst hz
  have hv : Algebra.Smooth k (W.p.obj v) := smooth_of_smooth_map hm
  let S := testScheme (W.p.obj w)
  let a : testScheme (W.p.obj v) ⟶ S := testHom (W.p.map m)
  let y : ((Scheme.schemePoints (.of k)).obj S).Elements :=
    ⟨W.p.obj x, testHom (W.p.map (m ≫ g))⟩
  have : IsDomain ((ofFunctor ((Scheme.schemePoints (.of k)).obj S)).p.obj y) :=
    ‹IsDomain (W.p.obj x)›
  let g' : Frame.schemePoint a ⟶ y :=
    CategoryOfElements.homMk _ _ (W.p.map g)
      (((algSpec (CommRingCat.of k)).map_comp _ _).symm.trans
        (congrArg testHom (W.p.map_comp m g).symm))
  have hS : IsOpenImmersion (𝟙 S : S ⟶ S).left := inferInstanceAs (IsOpenImmersion (𝟙 S.left))
  have h₁ : (ofFunctor ((Scheme.schemePoints (.of k)).obj S)).HasInfinitesimalLifting
      (Frame.schemePoint a) :=
    hasInfinitesimalLifting_of_smooth (hasInfinitesimalLifting_of_isOpenImmersion (𝟙 S))
      (CategoryOfElements.homMk _ _ (W.p.map m) (show a ≫ 𝟙 S = a from Category.comp_id a)) hm
  obtain ⟨N, e, he⟩ := h
  have h₂ := (isCharacteristic_iff_of_isUnit (X := ofFunctor ((Scheme.schemePoints (.of k)).obj S))
    (x := y) (α := ((pointInverse w).mapEndAlgHom F).comp α) hx N.2 e he).1 hθ
  obtain ⟨i, h₃⟩ := (isCharacteristic_iff (x := y)
    (X := ofFunctor ((Scheme.schemePoints (.of k)).obj S)) _ χ
    (fun _ _ h₁ h₂ h₃ h₄ => haveSmoothCoproduct_scheme rfl h₃ h₄) hx h₁ c g' θ).1 h₂
  obtain ⟨q⟩ := nonempty_chartRestriction_chartModule_iso m i
  have h₄ := (CoordinateSystem.isCharacteristic_iff_of_iso (β' := chartAction α v i) (q.app F)
    fun b => q.hom.naturality (α b)).1 h₃
  obtain ⟨Φ, h₅, h₆⟩ := exists_covector_of_isCharacteristic α χ
    (fun _ _ _ _ h h' => hW.haveSmoothCoproduct h h') hx
    (hasInfinitesimalLifting_of_smooth hw m hm) c g
    (fun b => by
      obtain ⟨v, m, n, h, -⟩ := hW v b
      exact ⟨v, m, n, fun _ => h⟩) (i := i) h₄
  refine ⟨Φ, h₆, fun D D' h => ?_⟩
  obtain ⟨E, hE, hE'⟩ := exists_tangentVector_comp_eq hm.formallySmooth (W.p.map g).hom (D := D.1)
    ((congrArg (fun f : W.p.obj w ⟶ W.p.obj x => D.1 ∈ tangentVectors f.hom)
      (W.p.map_comp m g)).mp D.2)
  refine (Φ.toFun_eq_of_comp (D := ⟨E, hE⟩) rfl fun s => (LinearMap.congr_fun hE' s).symm).trans
    ((Φ.toFun_eq_sum c g ⟨E, hE⟩).trans ?_)
  rw [h₅]
  refine (Covector.toFun_eq_sum (X := ofFunctor ((Scheme.schemePoints (.of k)).obj S))
    (w := Frame.schemePoint a) (x := y) θ c g' ⟨E, hE⟩).symm.trans
      (Covector.toFun_eq_of_comp (X := ofFunctor ((Scheme.schemePoints (.of k)).obj S))
        (x := y) θ (m := toPoint (W.p.map m)) (g := g') (h := toPoint (W.p.map (m ≫ g)))
          (CategoryOfElements.ext _ _ _ (W.p.map_comp m g).symm) fun s => ?_).symm
  exact (h s).symm.trans (LinearMap.congr_fun hE' s).symm

end SatakeTheory.MainEquivalence

end
