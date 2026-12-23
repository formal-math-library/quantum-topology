import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Lemmas.LanglandsSpectral.LS.PointClasses
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.PointClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Functions that vanish at a point

Let a dg point of a prestack map to a point over an ordinary algebra.  A function on the slice under
the dg point is a class of the dg algebra there; if the evaluation at the point takes this class to
zero, the function vanishes on the slice under the point.

## Main result

* `SatakeTheory.MainEquivalence.hoPull_map_eq_zero`
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral SatakeTheory.CoarseFunctor
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Points

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k} {σ : Y.points _⦋0⦌}
  {y w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K : CommAlgCat.{u} k}
  {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y)).1 →ₐ[k] K}

/-- Evaluation depends on the edge as a simplex. -/
theorem isEvaluationAlong_of_edge_eq {σ' : Y.points _⦋0⦌} (h : w = y) {ε : SSet.Edge y.1.1 σ}
    {ε' : SSet.Edge w.1.1 σ'} (he : ε'.edge = ε.edge)
    {θ' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K} (hθ : θ' ≍ θ)
    (hh : dgPoints.IsEvaluationAlong (edgeClass ε) θ) :
    dgPoints.IsEvaluationAlong (edgeClass ε') θ' := by
  subst h
  obtain rfl : σ' = σ := ε'.tgt_eq.symm.trans ((congrArg (Y.points.δ 0) he).trans ε.tgt_eq)
  obtain rfl := Edge.ext he
  obtain rfl := eq_of_heq hθ
  exact hh

/-- Along a map to a dg point that is isomorphic to a point over an algebra, functions that vanish
under the evaluation there go to zero. -/
theorem zeroHomologyMap_eq_zero (E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) y w)
    (a : hoObj w.1.1 ≅ hoObj σ)
    (hθ : dgPoints.IsEvaluationAlong (homMk (E.map (dgPoints.point Y)).toTruncated ≫ a.hom) θ)
    {f : (algebraOf ((dgPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w)).1}
    (hE : (dgPoints.algebra Y).app _ E.edge = (algebraEdge f).edge)
    {r : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y)).1} (hr : θ r = 0) :
    zeroHomologyMap f r = 0 := by
  have := pointSlice.quasicategory_base Y
  obtain ⟨hσ, -⟩ := id hθ
  have h := (constantEquiv hσ).injective (((isEvaluationAlong_iff hσ).1 (isEvaluationAlong_comp_edge
    (dgPoints.isEvaluationAlong_evaluationEquiv hσ a) E hE) r).symm.trans
      ((isEvaluationAlong_iff hσ).1 hθ r))
  rw [AlgHom.comp_apply, hr] at h
  exact (map_eq_zero_iff _ (dgPoints.evaluationEquiv hσ a).injective).1 h

end Points

variable {k : Type u} [Field k] [CharZero k]

section Values

variable {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Multiplication by zero is zero. -/
theorem scalarEnd_zero (M : StableHomotopy (isStableCategory_moduleCategory R)) :
    scalarEnd (0 : zeroHomology R.1) M = (0 : M ⟶ M) :=
  let _ : Preadditive (hoFunctor.obj (moduleCategory R)) :=
    hoPreadditive (isStableCategory_moduleCategory R)
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    inferInstanceAs (HasBinaryBiproducts (StableHomotopy (isStableCategory_moduleCategory R)))
  congrArg (fun c : CatCenter (hoFunctor.obj (moduleCategory R)) => c.app M)
    (map_zero (scalarCenter R))

/-- Along a map of dg points under which a function goes to zero, a map that is multiplication by
the function at the start is zero at the end. -/
theorem stableValue_map_eq_zero {Y : Prestack k} {y w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {hy : (dgPoints.algebra Y).app _ y = algebraVertex R}
    (hw : (dgPoints.algebra Y).app _ w = algebraVertex S) {f : R.1 ⟶ S.1}
    (E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) y w)
    (hE : (dgPoints.algebra Y).app _ E.edge = (algebraEdge f).edge)
    {r : zeroHomology R.1} (hr : zeroHomologyMap f r = 0)
    {P : StableHomotopy (isStableCategory_qcoh Y)} {ρ : P ⟶ P}
    (hρ : (stableValue hy).map ρ = scalarEnd r _) : (stableValue hw).map ρ = 0 := by
  let B : StableHomotopy (isStableCategory_moduleCategory R) ⥤
    StableHomotopy (isStableCategory_moduleCategory S) :=
    StableHomotopy.map _ _ (moduleCategoryBaseChange f)
  obtain ⟨α⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_moduleCategory S) (areNaturallyEquivalent_pointValue f hy hw E hE)
  let β : stableValue hw ≅ stableValue hy ⋙ B := α ≪≫ eqToIso (StableHomotopy.map_comp _ _)
  have h : (stableValue hy ⋙ B).map ρ = 0 := by
    refine (congrArg B.map hρ).trans ((map_baseChange_scalarEnd f r _).trans ?_)
    rw [hr]
    exact scalarEnd_zero _
  rw [← cancel_mono (β.hom.app P), β.hom.naturality, h, comp_zero, zero_comp]

end Values

/-- **Functions that vanish at a point** vanish on the slice under it. -/
theorem hoPull_map_eq_zero {Y : Prestack k} {σ : Y.points _⦋0⦌}
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {ε : SSet.Edge y.1.1 σ} {K : CommAlgCat.{u} k}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y)).1 →ₐ[k] K}
    (hh : dgPoints.IsEvaluationAlong (edgeClass ε) θ) {π : pointSlice Y σ ⟶ pointSlice Y y.1.1}
    (hπ : (Hom.points π).app _ (pointSlice.identityPoint Y σ) = altSlice.edgeVertex _ ε)
    (hy : (dgPoints.algebra (pointSlice Y y.1.1)).app _ (pointSlice.identityDGPoint Y y) =
      algebraVertex (algebraOf ((dgPoints.algebra Y).app _ y)))
    {r : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y)).1} (hr : θ r = 0)
    {ρ : unitObject (pointSlice Y y.1.1) ⟶ unitObject (pointSlice Y y.1.1)}
    (hρ : (stableValue hy).map ρ = scalarEnd r _) : (hoPull π).map ρ = 0 := by
  have := pointSlice.quasicategory_base (pointSlice Y y.1.1)
  let q := pointSlice.toBase Y y.1.1
  -- a strongly initial dg point of the slice under the point, and a map to its image
  have hF := isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) (pointSlice Y σ)
  obtain ⟨b, a, ha⟩ := hF.exists_edge_to_app (pointSlice.identityPoint Y σ)
  have hb : IsStronglyInitial b := hF.isStronglyInitial_of_app
    ((HomInitial.isStronglyInitial_identity σ).of_invStruct ha.nonempty_invStruct.some)
  have : IsIso (edgeClass a) := (isInvertibleEdge_iff_isIso_class a).1 ha
  let i : hoObj b.1.1 ≅ hoObj (pointSlice.identityPoint Y σ) := (asIso (edgeClass a)).symm
  let S := algebraOf ((dgPoints.algebra (pointSlice Y σ)).app _ b)
  have hS : (dgPoints.algebra (pointSlice Y σ)).app _ b = algebraVertex S :=
    (algebraVertex_algebraOf _).symm
  let c := (dgPointsMap π).app _ b
  have hc : (dgPoints.algebra (pointSlice Y y.1.1)).app _ c = algebraVertex S := hS
  obtain ⟨E⟩ := (pointSlice.isStronglyInitial_identityDGPoint Y y
    (isEquivalence_toAnimated k)).nonempty_edge c
  obtain ⟨f, hf⟩ := exists_algebraEdge_eq ((E.map (dgPoints.algebra _)).ofEq hy hc)
  -- the function goes to zero
  obtain ⟨η, hη⟩ := altSlice.exists_edge_identity ε
  let η' := η.ofEq rfl hπ.symm
  let o := (dgPointsMap q).app _ (pointSlice.identityDGPoint Y y)
  have hη' : dgPoints.IsEvaluationAlong (w := o) (edgeClass (η'.map (Hom.points q))) θ :=
    isEvaluationAlong_of_edge_eq (ε' := η'.map (Hom.points q)) (θ' := θ)
      (pointSlice.dgPointsMap_identityDGPoint Y y) hη HEq.rfl hh
  have h₀ : zeroHomologyMap f r = 0 := by
    refine zeroHomologyMap_eq_zero (y := o) (E.map (dgPointsMap q))
      ((hoFunctor.map (Hom.points (π ≫ q))).toFunctor.mapIso i) (θ := θ) ?_ hf.symm hr
    refine (congrArg (fun m => dgPoints.IsEvaluationAlong (w := o) m θ) ?_).mpr hη'
    exact ((imageClass_comp _ _ _).trans (congrArg
      (imageClass (Hom.points q) (edgeClass (E.map (dgPoints.point _))) ≫ ·)
      (imageClass_imageClass (Hom.points π) (Hom.points q) i.hom))).symm.trans
        (congrArg (imageClass (Hom.points q))
          ((HomInitial.isStronglyInitial_identity y.1.1).hom_eq _ (edgeClass η')))
  -- the value there is faithful
  have := StableHomotopy.isEquivalence_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_moduleCategory S) (isEquivalence_pointValue
      (isCoCartesianFibration_moduleFamilyProj k) hS hb)
  have h : ∀ G, G = stableValue hc → G.map ρ = 0 := by
    rintro _ rfl
    exact stableValue_map_eq_zero hc E hf.symm h₀ hρ
  exact (stableValue hS).map_injective ((h (hoPull π ⋙ stableValue hS)
    ((StableHomotopy.map_comp _ _).symm.trans (congrArg (StableHomotopy.map _ _)
      (underlyingPullback_comp_pointValue π hS rfl hc)))).trans
        ((stableValue hS).map_zero _ _).symm)

end SatakeTheory.MainEquivalence
