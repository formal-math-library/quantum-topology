import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.LineSummand
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.PointVanishing
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.RootedSection

/-!
# Universal arrows on the chains with given degrees

Let one Hecke colour with one label act on the module, for a torus, and take an arrow of D-modules
on the chains with roots that is universal to pullback from the last bundle.  On the chains whose
first and last bundles have given degrees it is an isomorphism as soon as its target is invertible
there and its source is not zero at any rational chain.

## Main definitions and results

* `SatakeTheory.Tori.endDegrees`: the chains whose first and last bundles have given degrees.
* `SatakeTheory.Tori.isIso_map_endDegrees`
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack LanglandsStatement LanglandsStatement.ModuleOperation
open ClassicalLanglands LanglandsTheory LanglandsTheory.Hecke AlgebraicGeometry SatakeTheory.OneLabel
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open DerivedGeometry.Prestack (sheafPullback qcohHo sheafClass pullbackClass underlyingPullback)

noncomputable section

namespace SatakeTheory.Tori

/-- **A map into a crystal that is a split monomorphism at the images of all points is an
isomorphism along a morphism** when its target is invertible there and its source is not zero at the
image of any rational point. -/
theorem isIso_map_of_forall_isSplitMono {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {V W : ClassicalPrestack k} (hV : ∀ x : V.obj, IsReduced (V.p.obj x) → ∃ w : V.obj,
      Nonempty (w ⟶ x) ∧ Algebra.FiniteType k (V.p.obj w) ∧ IsReduced (V.p.obj w))
    (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory) {P : qcohHo.obj (op W.deRham)}
    {q : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
    (hq : IsUnit (pullbackClass (deRhamMap F) (sheafClass q))) (φ : P ⟶ hoObj q)
    (hs : ∀ v : V.obj, IsSplitMono ((sheafPullback (deRhamMap (elementsProj W
      (coyoneda.obj (op (F.obj v)))))).map φ))
    (h₀ : ∀ v : V.obj, Nonempty (V.p.obj v ≅ CommAlgCat.of k k) → ¬VanishesAt P (F.obj v)) :
    IsIso ((sheafPullback (deRhamMap F)).map φ) := by
  rw [Prestack.pullbackClass_sheafClass] at hq
  have key (ψ) (hψ : ψ = (sheafPullback (deRhamMap F)).map φ) : IsIso ψ :=
    isIso_of_forall_isSplitMono hV hq ψ (fun v => by
      rw [hψ]
      exact isSplitMono_map_map (sheafPullback_elementsProj_comp F v) φ (hs v))
      fun v hv hz => h₀ v hv ((vanishesAt_obj_iff F v).1 hz)
  exact key _ rfl

section Degrees

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] (L : StackLine (bunStack X (hopfGroup k H)))
  (ρ : ModuleOperation.{u + 1}) {r : ℕ} (χ : Fin r → (AddMonoidAlgebra k ℤ →ₐc[k] H))
  (d d' : Fin r → ℤ)

/-- The chains with roots whose first and last bundles have given degrees. -/
def endDegrees : ObjectProperty (rootedCurveFibre L ρ).obj := fun c =>
  HasDegrees χ d ((cutFunctor (GlobalCut.start ρ)).obj ((forgetCurveRoots L ρ).obj c)) ∧
    HasDegrees χ d' ((cutFunctor (finish ρ)).obj ((forgetCurveRoots L ρ).obj c))

variable {L ρ χ d d'}

/-- Degrees pass along maps of chains. -/
theorem endDegrees_of_hom {a b : (rootedCurveFibre L ρ).obj} (m : a ⟶ b)
    (h : endDegrees L ρ χ d d' a) : endDegrees L ρ χ d d' b :=
  ⟨h.1.of_hom ((cutFunctor _).map ((forgetCurveRoots L ρ).map m)),
    h.2.of_hom ((cutFunctor _).map ((forgetCurveRoots L ρ).map m))⟩

variable (L ρ χ d d') in
/-- The inclusion of the chains with given degrees. -/
abbrev endDegreesι : (restrictPoints (rootedCurveFibre L ρ) (endDegrees L ρ χ d d')
    endDegrees_of_hom).toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory :=
  restrictPointsι _ _ _

end Degrees

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

include hH

/-- Chains with given degrees descend to subalgebras of finite type. -/
theorem exists_descended_endDegrees {ρ : ModuleOperation.{u + 1}} {r : ℕ}
    {χ : Fin r → (AddMonoidAlgebra k ℤ →ₐc[k] H)} {d d' : Fin r → ℤ}
    (x : (restrictPoints (rootedCurveFibre L ρ) (endDegrees L ρ χ d d') endDegrees_of_hom).obj)
    (hx : IsReduced ((restrictPoints (rootedCurveFibre L ρ) _ endDegrees_of_hom).p.obj x)) :
    ∃ w : (restrictPoints (rootedCurveFibre L ρ) (endDegrees L ρ χ d d') endDegrees_of_hom).obj,
      Nonempty (w ⟶ x) ∧
      Algebra.FiniteType k ((restrictPoints (rootedCurveFibre L ρ) _ endDegrees_of_hom).p.obj w) ∧
      IsReduced ((restrictPoints (rootedCurveFibre L ρ) _ endDegrees_of_hom).p.obj w) := by
  have hx' : IsReduced ((rootedCurveFibre L ρ).p.obj x.1) := hx
  obtain ⟨v, ⟨n⟩, hv, -⟩ := (descended_and_adjointable_toEnd (X := X) hH (h := ρ.hom)).1
    ((forgetCurveRoots L ρ).obj x.1) hx'
  obtain ⟨a, φ, ha, hφ⟩ := exists_descended_rootedChain x.1 n hv
  have hd {E : GlobalCut ρ} {e : Fin r → ℤ}
      (he : HasDegrees χ e ((cutFunctor E).obj ((forgetCurveRoots L ρ).obj x.1))) :
      HasDegrees χ e ((cutFunctor E).obj ((forgetCurveRoots L ρ).obj a)) :=
    HasDegrees.of_injective ((cutFunctor E).map ((forgetCurveRoots L ρ).map φ)) hφ he
  exact ⟨⟨a, hd x.2.1, hd x.2.2⟩, ⟨ObjectProperty.homMk φ⟩, ha,
    isReduced_of_injective ((rootedCurveFibre L ρ).p.map φ).hom.toRingHom hφ⟩

variable {Y Z : HeckeActionOperad.{u + 1}} {h : Y ⟶ Z}
  {P : qcohHo.obj (op (deRham (rootedCurveFibre L (mapOperation h))))}
  {N : (Prestack.QCoh (rootedTuples L Z.size).deRham : SSet.{u + 1}) _⦋0⦌}
  {η : P ⟶ (sheafPullback (deRhamMap (endTuple L h))).obj (hoObj N)}
  (hη : (sheafPullback (deRhamMap (endTuple L h))).IsUniversalArrowTo η)
  [Quasicategory (Prestack.QCoh (rootedCurveFibre L (mapOperation h)).deRham : SSet.{u + 1})]
  (hP : ((rootedCurveFibre L (mapOperation h)).hoCentre (startCentre L (mapOperation h))).app P =
    𝟙 P)
  {a : Fin Y.points.index.card} (ha : actingInputs (mapOperation h) = {a})
  (hone : ∃! j, Reaches (mapOperation h) a j)
  {r : ℕ} (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {d d' : Fin r → ℤ}

include hη hP ha hone in
/-- **A universal arrow to the last bundle is an isomorphism on the chains with given degrees** when
its target is invertible there and its source is not zero at any rational chain. -/
theorem isIso_map_endDegrees
    (hN : IsUnit (pullbackClass (deRhamMap (endDegreesι L (mapOperation h) (coordinate e) d d'))
      (pullbackClass (deRhamMap (endTuple L h)) (sheafClass N))))
    (h₀ : ∀ c : (rootedCurveFibre L (mapOperation h)).obj,
      Nonempty ((rootedCurveFibre L (mapOperation h)).p.obj c ≅ CommAlgCat.of k k) →
      endDegrees L _ (coordinate e) d d' c → ¬VanishesAt P c) :
    IsIso ((sheafPullback (deRhamMap (endDegreesι L (mapOperation h) (coordinate e) d d'))).map
      η) := by
  rw [Prestack.pullbackClass_sheafClass _ N] at hN
  exact isIso_map_of_forall_isSplitMono (exists_descended_endDegrees hH)
    (endDegreesι L (mapOperation h) (coordinate e) d d') hN η
    (fun c => isSplitMono_map_finish hH hη hP ha hone e _) fun c hc => h₀ _ hc c.2

end SatakeTheory.Tori

end
