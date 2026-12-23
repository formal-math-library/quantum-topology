import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.DerivedGeometry.ProperPushforward.UnitClass
import Canon.Lemmas.MainEquivalence.Action.Proofs.GlobalSections
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.CarriedCrystals
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.TensorClasses
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.CompactValues
import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualRepresentations
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.StartCoefficients
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.OpenVanishing
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsAtPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.RationalPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualRepresentations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.VacuumData

/-!
# The value of a representation on the vacuum object

The left adjoint of a Langlands functor takes the structure sheaf of the stack of local systems to
the vacuum object.  Let the structure sheaf be multiplied with the value of an irreducible
representation of highest weight `μ` at a point of the curve.  The half-twisted crystal that belongs
to it is carried by the bundles with a reduction to the Borel subgroup of degree `ρ(ω) - μ`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main definitions and results

* `SatakeTheory.MainEquivalence.startDegree`: the degree of `ρ(ω)`.
* `SatakeTheory.MainEquivalence.isCarriedOver_value`: the carrier of the value.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits ClassicalLanglands HopfAlgebra SSet
  LanglandsStatement LanglandsSpectral LanglandsTheory DerivedGeometry DerivedGeometry.Prestack
  InfinityCat SatakeTheory.CoarseFunctor SatakeTheory.Tori MonoidalCategory _root_.MainEquivalence
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.PointFibre (ratPoint)
open Multiplicative (ofAdd)
open SatakeTheory.CoarseFunctor.Joint (chartComplex)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}

/-- **Crystals without vacuum coefficient** go to sheaves without global sections. -/
theorem subsingleton_unitObject_hom (hGd : HopfAlgebra.IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η) (hc : HasLanglandsLaws η S coeff c)
    {N : StableHomotopy (isStableCategory_halfTwisted L)}
    (hN : IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _)
      coeff).obj N)) :
    Subsingleton (unitObject (localSystems X BG) ⟶ (StableHomotopy.map
      (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) c).obj N) := by
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨Γ, -, ⟨adj⟩, h⟩ := exists_areNaturallyEquivalent_sections
    (LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGd hη) hc
  obtain ⟨j⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh _) h
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh (localSystems X BG))] at j
  have h₀ := hN.of_iso (j.app N).symm
  have h₁ : Subsingleton ((StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
      (underlyingPullback (toPoint (localSystems X BG)))).obj (unitObject (point k)) ⟶
        (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) c).obj N) :=
    (adj.homEquiv _ _).subsingleton_congr.2 ⟨fun _ _ => h₀.eq_of_tgt _ _⟩
  have e := congrArg hoObj (underlyingPullback_structureSheaf (toPoint (localSystems X BG)))
  change Subsingleton (hoObj _ ⟶ _)
  rw [← e]
  exact h₁

variable [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {θ : X.left.Modules}
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff) (hc : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  (x : point k ⟶ schemeDeRham X) {μ : Module.Dual ℤ Λ}

variable (P) in
/-- The degree of `ρ(θ ⊗ θ)` for a line of degree `t`. -/
abbrev startDegree (t : ℤ) : Module.Dual ℤ Λ :=
  (t • ∑ᶠ β ∈ P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ)).toIntLinearMap

include hθω hG hGd hdual hη hS hcoeff hc adj

/-- **The value of an irreducible representation** at a point of the curve, on the vacuum object, is
carried by bundles of one degree. -/
theorem isCarriedOver_value {t : ℤ} (ht : Scheme.Modules.HasLineDegree X.hom θ t)
    {U : FDComod.{u, u} k Hd} [Simple U] (hμ : Pd.toBorelTorus.IsHighestWeight U μ)
    {y : SheafClasses BG} (hy : IsRepresentationClass η (degreeZero U) y) :
    IsCarriedOver (ofBorelDegree P.toBorelTorus {startDegree P t - μ})
      (e.obj ((hoTensor (pullbackClass (evaluationAt x BG) y)).obj (unitObject _))) := by
  have : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    fun R _ _ => (DerivedCategory.nonempty_hasDerivedCategory _).some
  intro Z hZ f
  -- the functors of representations at the point
  obtain ⟨χ, hχ, hact⟩ := exists_map_actionAtPoint_iso hG hGd hη hS hc
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  obtain ⟨a, ha⟩ := exists_isColourValue hS.1 (hglobal L χ hχ) hlocal
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ) 0
  have : Unique (Labels.{u} 0) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
  obtain ⟨z, p, hz, hp⟩ := exists_withConstant_entryPoint (ι := Labels.{u} 0) x
  have := CurveBridge.isIntegral X.hom
  have := CurveBridge.isDiscreteValuationRing_stalk X.hom
    (isClosed_singleton_ratPointImage (ratPoint (p ⟨0⟩)))
  obtain ⟨s, hs⟩ := exists_isUniformizerAt (ratPoint (p ⟨0⟩))
  -- the dual representation
  have hr (Z : FDComod.{u, u} k Hd) : ∃ Z', Nonempty (ExactPairing Z Z') :=
    let ⟨h⟩ := FDComod.nonempty_hasRightDual Z
    ⟨h.rightDual, ⟨h.exact⟩⟩
  obtain ⟨U', ⟨_⟩, hdu⟩ := exists_exactPairing_of_isRepresentationClass hη U
  have : Simple U' := TensorCat.simple_of_exactPairing U U' hr fun Z =>
    let ⟨Z', ⟨_⟩⟩ := hr Z
    ⟨Z', ⟨BraidedCategory.exactPairing_swap Z Z'⟩⟩
  obtain ⟨l, hl, -⟩ := ((representationsOfReductiveGroups_proved k Hd _ hGd Pd.toBorelTorus).2.1 U'
    inferInstance).2.1
  obtain ⟨v, hv, -⟩ := exists_representationClass hη
  obtain ⟨O, hO⟩ :=
    exists_sheafClass_eq (pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)) (v U'))
  obtain ⟨o, rfl⟩ := y.exists_rep
  obtain ⟨o', ho'⟩ := (v U').exists_rep
  have hv' := hv U'
  rw [← ho'] at hv' hO
  obtain ⟨_⟩ := hdu hy hv'
  -- the bundle that carries
  obtain ⟨ι, _, D, b, R, hDt, hDr, -, -, hDl, hDp, -, -, hDb, -⟩ :=
    P.toBorelTorus.exists_cellDatum hG
  have := Fintype.ofFinite ι
  obtain ⟨w, _, hw, h₀⟩ := exists_rootPoint_isZero_coeff hG hGd hdual hη hS ha hs D b R hDt hDr hDl
    hDp hDb hθω ht hcoeff ⟨O, U', _, hv', hO⟩ (isDominant_of_isHighestWeight hG hGd hdual hμ)
    ⟨l.toAddMonoidHom, fun hM => hS.2.2.2.1 U' l _ inferInstance hl
      (isGivenByRepresentation_ofComodule hv' hO) hM _, by
        obtain ⟨g, hg⟩ := hdual.exists_loopPoint_neg_eq hG hGd hμ hl
        rw [P.toBorelTorus.loopPoint_eq_tpow hDl hDt,
          P.toBorelTorus.loopPoint_eq_tpow hDl hDt] at hg
        exact ⟨g, g⁻¹, hg.trans (by rw [map_inv])⟩⟩
  have hw' : Algebra.FiniteType k ((squareRootGerbe L).p.obj w) := inferInstance
  have hE : IsZero ((chartComplex w).obj ((ofHalfTwisted L).obj Z)) :=
    (Joint.toComplex w).map_isZero (isZero_chartRestriction
      (U := fun y => ofBorelDegree P.toBorelTorus {startDegree P t - μ} (SquareRootPoint.point y))
      (fun i ⟨E₀, d, hd, h₁, h₂, ⟨j⟩⟩ =>
        ⟨E₀, d, hd, h₁, h₂, ⟨j ≫ (squareRootGerbeProj L).map i⟩⟩) hZ
      ⟨SquareRootPoint.point w, _, rfl, hw', hw, ⟨𝟙 _⟩⟩)
  -- maps from the vacuum object
  have : ExactPairing ((colourPullback (evaluationAt x BG)).obj o)
      ((colourPullback (evaluationAt x BG)).obj o') :=
    Functor.Monoidal.mapExactPairing (colourPullback (evaluationAt x BG)) o o'
  obtain ⟨adj₁⟩ := nonempty_adjunction_tensorClass ((colourPullback (evaluationAt x BG)).obj o)
    ((colourPullback (evaluationAt x BG)).obj o')
  rw [Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback] at adj₁
  obtain ⟨i⟩ := hact ha (hp _) hO Z
  rw [hz] at i
  have h₁ := subsingleton_unitObject_hom hGd hη hc (h₀ Z hE)
  refine (adj.homEquiv _ _).injective ((adj₁.homEquiv _ _).injective ?_)
  exact (Iso.cancel_iso_inv_right _ _ i).1 (h₁.elim _ _)

end SatakeTheory.MainEquivalence

end
