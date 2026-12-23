import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.TupleTransport
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.EvaluatedTargets
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.OneLabelSpread
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.SliceFunctions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsValues
import Canon.MainEquivalence.LeviLevel

/-!
# Functions on families of local systems come from the values at a point

Let `f : Z ⟶ W` be an affine left fibration of prestacks and `X` a smooth proper connected curve
over an algebraically closed field.  Given an affine family of local systems with values in `W`, the
local systems with values in `Z` over it are closed in their values at a point of the curve: all
functions on them are functions of the value.

## Main definitions and results

* `MainEquivalence.exists_map_value_eq`: the statement for strict pullbacks.
* `MainEquivalence.fibreEvaluation`: the value at a point, on fibre products by paths.
* `MainEquivalence.exists_pullFunction_fibreEvaluation`: the statement for these.
-/

universe u

open CategoryTheory Category MonoidalCategory AlgebraicGeometry Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsTheory
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.Tori Functor.LaxMonoidal
open SatakeTheory.MainEquivalence (isConnective_pushforward isConnective_unit isDirectImage_counit)

noncomputable section

namespace DerivedGeometry.Prestack

section

variable {k : Type u} [CommRing k] {X U V X' U' V' A A' : Prestack k} {f : X ⟶ V} {g : U ⟶ V}
  {f' : X' ⟶ V'} {g' : U' ⟶ V'} {u : X ⟶ X'} {v : U ⟶ U'} {w : V ⟶ V'} (hu : u ≫ f' = f ≫ w)
  (hv : v ≫ g' = g ≫ w) {a : A ⟶ X} {b : A ⟶ U} (w₁ : a ≫ f = b ≫ g) {a' : A' ⟶ X'} {b' : A' ⟶ U'}
  (w₂ : a' ≫ f' = b' ≫ g') {ω : A ⟶ A'} (h₁ : ω ≫ a' = a ≫ u) (h₂ : ω ≫ b' = b ≫ v)

include h₁ h₂ in
/-- Strict cones and maps of fibre products by paths. -/
theorem lift_fibreProductMap :
    fibreProduct.lift a b w₁ ≫ IntegralKernel.fibreProductMap u v w hu hv =
      ω ≫ fibreProduct.lift a' b' w₂ := by
  refine fibreProduct.hom_ext ?_ ?_ ?_
  · rw [assoc, assoc, IntegralKernel.fibreProductMap_fst, fibreProduct.lift_fst_assoc,
      fibreProduct.lift_fst, h₁]
  · rw [assoc, assoc, IntegralKernel.fibreProductMap_snd, fibreProduct.lift_snd_assoc,
      fibreProduct.lift_snd, h₂]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (IntegralKernel.fibreProductMap_path u v w hu hv)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (fibreProduct.lift_path a b w₁)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (VerticalPath.refl_map w.hom.left (Over.w w.hom))).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (fibreProduct.lift_path a' b' w₂))).symm
    have e : (a ≫ f) ≫ w = ω ≫ a' ≫ f' := by rw [reassoc_of% h₁, assoc, hu]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun m : A ⟶ V' => m.hom.left ≫ _) e).trans
      (Category.assoc _ _ _))

include h₁ h₂ in
/-- **Strict pullbacks of left fibrations** are equivalent if the fibre products by paths are. -/
theorem isPointwiseEquivalence_of_fibreProductMap
    (h : IsPointwiseEquivalence (IntegralKernel.fibreProductMap u v w hu hv))
    (hf : leftFibrations (Hom.points f)) (hf' : leftFibrations (Hom.points f'))
    (sq : IsPullback (Hom.points a) (Hom.points b) (Hom.points f) (Hom.points g))
    (sq' : IsPullback (Hom.points a') (Hom.points b') (Hom.points f') (Hom.points g')) :
    IsPointwiseEquivalence ω := by
  refine (isPointwiseEquivalence_lift_left hf' sq' (prestackHom_ext sq'.w)).of_comp_right ?_
  rw [← lift_fibreProductMap hu hv (prestackHom_ext sq.w) _ h₁ h₂]
  exact (isPointwiseEquivalence_lift_left hf sq _).comp h

end

/-- Functions on equivalent prestacks. -/
theorem bijective_pullScalar {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) {A B : Prestack k} {ω : A ⟶ B}
    (hω : IsPointwiseEquivalence ω) :
    Function.Bijective (pullScalar (colourPullbacks hm) ω) := by
  have := isEquivalence_colourPullback hω
  refine ⟨fun b b' h => (pullbackColourMap hm ω).map_injective ?_, fun g => ?_⟩
  · exact (cancel_epi (ε (pullbackColourMap hm ω))).1
      ((cancel_mono (Functor.OplaxMonoidal.η (pullbackColourMap hm ω))).1
        ((Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)))
  · obtain ⟨b, hb⟩ := (pullbackColourMap hm ω).map_surjective
      (Functor.OplaxMonoidal.η _ ≫ g ≫ ε _)
    exact ⟨b, (congrArg (fun m => ε (pullbackColourMap hm ω) ≫ m ≫ Functor.OplaxMonoidal.η _)
      hb).trans (by simp)⟩

end DerivedGeometry.Prestack

namespace MainEquivalence

variable {k : Type u} [Field k]

/-- A point of the curve is the entry of a tuple of one point. -/
theorem exists_comp_entryPoint {X : Over (Spec (CommRingCat.of k))} {J : Type u} [Unique J]
    {S : Prestack k} (x : S ⟶ schemeDeRham X) :
    ∃ z : S ⟶ tuplesDeRham X J, z ≫ entryPoint X default = x := by
  refine ⟨x ≫ ClassicalPrestack.deRhamMap (CrystalPoint.constantTuple X J) ≫ stackTuples X J, ?_⟩
  exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (stackTuples_entryPoint X default)))).trans (Category.comp_id x))

section

variable {X : Over (Spec (CommRingCat.of k))} (W : Prestack k)
  (z : point k ⟶ tuplesDeRham X PUnit.{u + 1})

/-- Restriction of local systems to the formal neighbourhood of one point. -/
abbrev restrictToPoint : localSystems X W ⟶ spreadPrestack X W PUnit.{u + 1} :=
  atPoint (localSystems X W) z ≫ restrictToTuple X W PUnit.{u + 1}

/-- The value of the restriction is the value at the point. -/
theorem restrictToPoint_entryValue : restrictToPoint W z ≫ entryValue X W default =
    evaluationAt (z ≫ entryPoint X default) W :=
  (Category.assoc _ _ _).trans (atPoint_restrictToTuple_entryValue W z default)

/-- Restriction to one point is evaluation at the finite subset with this point. -/
theorem restrictToPoint_spreadRange : restrictToPoint W z ≫ spreadRange X W PUnit.{u + 1} =
    ranSlice (localSystems X W) z ≫ ranEvaluation X W := by
  have h₁ : withTuplesRange X W PUnit.{u + 1} ≫ prod.snd _ (ranSpace X) =
      prod.snd (localSystems X W) _ ≫ tupleRange X PUnit.{u + 1} :=
    prestackHom_ext (Limits.pullback.lift_snd _ _ _)
  have h₂ : atPoint (localSystems X W) z ≫ withTuplesRange X W PUnit.{u + 1} =
      ranSlice (localSystems X W) z := by
    refine prod.hom_ext ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (withTuplesRange_fst X W _)).trans ((prod.lift_fst _ _).trans (prod.lift_fst _ _).symm))) ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (prod.lift_snd _ _)).trans ?_)
    exact (Category.assoc _ _ _).trans (prod.lift_snd _ _).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (restrictToTuple_spreadRange X W _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ranEvaluation X W) h₂)))

variable {W} in
/-- Restriction to one point commutes with maps of targets. -/
theorem restrictToPoint_spreadMap {Z : Prestack k} (f : Z ⟶ W) :
    restrictToPoint Z z ≫ spreadMap X f PUnit.{u + 1} =
      localSystemsMap X f ≫ restrictToPoint W z := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (restrictToTuple_spreadMap X f _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ restrictToTuple X W _)
    (atPoint_map (localSystems X W) z (localSystemsMap X f))).trans (Category.assoc _ _ _))

end

variable [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [GeometricallyConnected X.hom] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [Nonempty X.left] {R R' W Z T : Prestack k} {v : W ⟶ Z}

/-- **Functions on a family of local systems come from the values at a point** of the curve, for
local systems with values in an affine family. -/
theorem exists_map_value_eq (x : point k ⟶ schemeDeRham X) (hv : leftFibrations (Hom.points v))
    (ha : IsAffineMorphism (Hom.points v)) {r : R ⟶ localSystems X W} {s : R ⟶ T}
    {q : T ⟶ localSystems X Z} (sq : IsPullback (Hom.points r) (Hom.points s)
      (Hom.points (localSystemsMap X v)) (Hom.points q)) {r' : R' ⟶ W} {s' : R' ⟶ T}
    (sq' : IsPullback (Hom.points r') (Hom.points s') (Hom.points v)
      (Hom.points (q ≫ evaluationAt x Z))) {ρ : R ⟶ R'} (hr : ρ ≫ r' = r ≫ evaluationAt x W)
    (hs : ρ ≫ s' = s) {y : (dgPoints T : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    (a : 𝟙_ (sheafColours R) ⟶ 𝟙_ _) :
    ∃ b : 𝟙_ (sheafColours R') ⟶ 𝟙_ _, ε (colourPullback ρ) ≫ (colourPullback ρ).map b ≫
      Functor.OplaxMonoidal.η (colourPullback ρ) = a := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := GeometricallyConnected.connectedSpace_of_subsingleton X.hom
  obtain ⟨z, rfl⟩ := exists_comp_entryPoint (J := PUnit.{u + 1}) x
  have hπ : leftFibrations (Hom.points (localSystemsMap X v)) :=
    mappingFibration.leftFibrations_postcomp hv
  have haπ := isAffineMorphism_localSystemsMap (X := X) hv ha
  have h₁ := leftFibrations_ranSpreadMap X hv
  have h₂ := isAffineMorphism_ranSpreadMap X hv ha
  -- functions on local systems
  let A := strictPullback (ranEvaluation X Z) (ranSpreadMap X v) h₁
  let α : A ⟶ Prestack.prod (localSystems X Z) (ranSpace X) := strictPullback.fst _ _ h₁
  have sqA := (strictPullback.isPullback_points (ranEvaluation X Z) (ranSpreadMap X v) h₁).flip
  have hα : leftFibrations (Hom.points α) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sqA h₁
  have hα' : IsAffineMorphism (Hom.points α) := h₂.of_isPullback_over h₁ (ranSpread X Z).property
    (by
      rw [Hom.points_proj (ranEvaluation X Z)]
      exact (Prestack.prod (localSystems X Z) (ranSpace X)).property) sqA
  obtain ⟨c, hc', hc⟩ := exists_hom_of_isPullback sqA _ _ (ranEvaluation_ranSpreadMap X v)
  obtain ⟨Γ, adj, -⟩ := exists_iso_tensorRight_of_affine hm α hα hα'
  obtain ⟨Q, adjq, -⟩ := exists_iso_tensorRight_of_affine hm (localSystemsMap X v) hπ haπ
  obtain ⟨η, hη, H⟩ := exists_isUniversalArrowTo_localSystemsMap X hv ha sqA hc hc' adj adjq
  -- the slice over the point
  let κ := PUnit.{u + 1}
  let σ : T ⟶ spreadPrestack X Z κ := q ≫ restrictToPoint Z z
  have hσ : σ ≫ entryValue X Z default = q ≫ evaluationAt (z ≫ entryPoint X default) Z := by
    rw [Category.assoc, restrictToPoint_entryValue]
  have h₃ := leftFibrations_spreadMap X hv κ
  let E := strictPullback σ (spreadMap X v κ) h₃
  let e : E ⟶ T := strictPullback.fst _ _ h₃
  let d : E ⟶ spreadPrestack X W κ := strictPullback.snd _ _ h₃
  have sqE := (strictPullback.isPullback_points σ (spreadMap X v κ) h₃).flip
  have hE : d ≫ spreadMap X v κ = e ≫ σ := prestackHom_ext sqE.w
  -- its values at the point
  obtain ⟨ω, hω, hω'⟩ := exists_hom_of_isPullback sq' (d ≫ entryValue X W default) e (by
    rw [Category.assoc, ← spreadMap_entryValue, ← Category.assoc, hE, Category.assoc, hσ])
  have hω'' : IsPointwiseEquivalence ω := isPointwiseEquivalence_of_fibreProductMap _ _ hω
    (hω'.trans (Category.comp_id _).symm)
    (isPointwiseEquivalence_fibreProductMap_entryValue X κ v σ) h₃ hv sqE (hσ.symm ▸ sq')
  have hq : q ≫ ranSlice (localSystems X Z) z = ranSlice T z ≫ ranChange X q :=
    (atPoint_map (localSystems X Z) (z ≫ tupleRange X κ) q).symm
  obtain ⟨K, hK, hK'⟩ := exists_hom_of_isPullback sqA (d ≫ spreadRange X W κ)
    (e ≫ ranSlice T z ≫ ranChange X q) (by
      rw [Category.assoc, spreadRange_ranSpreadMap, reassoc_of% hE, ← hq, Category.assoc,
        Category.assoc, Category.assoc, restrictToPoint_spreadRange])
  have hyp : r ≫ localSystemsMap X v = s ≫ q := prestackHom_ext sq.w
  obtain ⟨l, hl, hl'⟩ := exists_hom_of_isPullback sqE
    (r ≫ restrictToPoint W z) s (by
      rw [Category.assoc, restrictToPoint_spreadMap, reassoc_of% hyp])
  have hlω : l ≫ ω = ρ := prestackHom_ext (sq'.hom_ext
    (congrArg Hom.points (by
      rw [Category.assoc, hω, reassoc_of% hl, restrictToPoint_entryValue, hr] :
        (l ≫ ω) ≫ r' = ρ ≫ r'))
    (congrArg Hom.points (by rw [Category.assoc, hω', hl', hs] : (l ≫ ω) ≫ s' = ρ ≫ s')))
  have hlK : l ≫ K = (r ≫ ranSlice (localSystems X W) z) ≫ c := prestackHom_ext (sqA.hom_ext
    (congrArg Hom.points (by
      rw [Category.assoc, hK, reassoc_of% hl, restrictToPoint_spreadRange, Category.assoc, hc',
        Category.assoc] : (l ≫ K) ≫ strictPullback.snd _ _ h₁ = (_ ≫ c) ≫ _))
    (congrArg Hom.points (by
      rw [Category.assoc, hK', reassoc_of% hl', Category.assoc, hc, ← hq, ← reassoc_of% hyp,
        Category.assoc]
      exact congrArg (r ≫ ·) (atPoint_map _ (z ≫ tupleRange X κ) (localSystemsMap X v)).symm :
        (l ≫ K) ≫ strictPullback.fst _ _ h₁ = (_ ≫ c) ≫ _)))
  obtain ⟨g, rfl⟩ := exists_pullScalar_eq_of_ranSlice hm hc
    (isConnective_pushforward hα' adj (isConnective_unit _)) hη H hy hyp
    ((isDirectImage_counit adjq _).pullImage_of_isAffineMorphism hyp hπ haπ sq) z hK' hl' hlK a
  obtain ⟨b, rfl⟩ := (bijective_pullScalar hm hω'').2 g
  exact ⟨b, (pullScalar_pullScalar (colourPullbacks hm) hlω b).symm⟩

variable {S : Prestack k} {f : Z ⟶ W}

/-- The value at a point of the curve of local systems with values in `Z` over a family of local
systems with values in `W`. -/
def fibreEvaluation (f : Z ⟶ W) (s : S ⟶ localSystems X W) (x : point k ⟶ schemeDeRham X) :
    fibreProduct (localSystemsMap X f) s ⟶ fibreProduct f (s ≫ evaluationAt x W) :=
  IntegralKernel.fibreProductMap (evaluationAt x Z) (𝟙 S) (evaluationAt x W)
    (localSystemsMap_comp_evaluationAt _ _).symm (Category.id_comp _)

attribute [local instance] RankOne.preadditiveColours in
/-- **Functions on a family of local systems come from their values at a point**, for fibre products
by paths. -/
theorem exists_pullFunction_fibreEvaluation (hf : leftFibrations (Hom.points f))
    (ha : IsAffineMorphism (Hom.points f)) {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (hw : IsStronglyInitial w) (s : S ⟶ localSystems X W) (x : point k ⟶ schemeDeRham X)
    (g : End (unitObject (fibreProduct (localSystemsMap X f) s))) :
    ∃ g', pullFunction (fibreEvaluation f s x) g' = g := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hπ : leftFibrations (Hom.points (localSystemsMap X f)) :=
    mappingFibration.leftFibrations_postcomp hf
  have sq := (strictPullback.isPullback_points s (localSystemsMap X f) hπ).flip
  have sq' := (strictPullback.isPullback_points (s ≫ evaluationAt x W) f hf).flip
  have w₁ := (strictPullback.condition s (localSystemsMap X f) hπ).symm
  have w₂ := (strictPullback.condition (s ≫ evaluationAt x W) f hf).symm
  obtain ⟨ρ, h₁, h₂⟩ := exists_hom_of_isPullback sq'
    (strictPullback.snd s (localSystemsMap X f) hπ ≫ evaluationAt x Z) (strictPullback.fst _ _ hπ)
    (by rw [Category.assoc, ← localSystemsMap_comp_evaluationAt, reassoc_of% w₁])
  have e := lift_fibreProductMap (localSystemsMap_comp_evaluationAt (x := x) f).symm
    (Category.id_comp _) w₁ w₂ h₁ (h₂.trans (Category.comp_id _).symm)
  obtain ⟨b, hb⟩ := exists_map_value_eq x hf ha sq sq' h₁ h₂ hw
    (pullScalar (colourPullbacks hm) (fibreProduct.lift _ _ w₁) (colourFunction hm _ g))
  obtain ⟨b, rfl⟩ := (bijective_pullScalar hm (isPointwiseEquivalence_lift_left hf sq' w₂)).2 b
  refine ⟨(colourFunction hm _).symm b, (colourFunction hm _).injective
    ((bijective_pullScalar hm (isPointwiseEquivalence_lift_left hπ sq w₁)).1 ?_)⟩
  rw [colourFunction_pullFunction, RingEquiv.apply_symm_apply]
  exact (pullScalar_pullScalar (colourPullbacks hm) e b).trans
    ((pullScalar_pullScalar (colourPullbacks hm) rfl b).symm.trans hb)

end MainEquivalence

end
