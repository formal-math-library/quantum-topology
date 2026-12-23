import Canon.Lemmas.MainEquivalence.Crystals.Proofs.VanishingCrystals
import Canon.Lemmas.MainEquivalence.DeepBundles.Proofs.LowestValues
import Canon.Lemmas.MainEquivalence.DeepCoweights.DeepTypes
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.VanishingColours
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.DualActions
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.FixedPointValues
import Canon.Lemmas.MainEquivalence.HighestParts.DualBorels
import Canon.Lemmas.MainEquivalence.HighestParts.SatakeBorels

/-!
# Hecke functors and deep bounds for the degrees of bundles

A half-twisted crystal on the stack of bundles may vanish at the bundles whose degrees have given
bounds.  The action of a representation of the dual group at a point of the curve changes the bounds
by weights of the representation if they are deep.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_zeroOver_valuesAlong`: a moving point.
* `SatakeTheory.MainEquivalence.exists_forall_vanishingHalfTwisted_actionAtPoint`: a fixed point.
* `SatakeTheory.MainEquivalence.eventually_vanishing_dualAction`: the action of the dual of an
  irreducible representation moves deep strata by one.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry LanglandsStatement SSet
  ClassicalLanglands CurveField HopfAlgebra MonoidalCategory SatakeTheory.CoarseFunctor
  SatakeTheory.OneLabel TensorProduct Filter
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry.Prestack (SheafClasses sheafClass pullbackClass)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor.Presentation (restriction)
open _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

/-- The pullback of a half-twisted crystal to a product vanishes where the crystal does. -/
theorem zeroOver_hoHalfTwistedFst {k : Type u} [Field k] [CharZero k] {B : ClassicalPrestack k}
    {L : StackLine B} {O : Set (squareRootGerbe L).obj} (Y : ClassicalPrestack k)
    {T : HoHalfTwisted L} (hT : ZeroOver O ((ofHalfTwisted L).obj T)) :
    ZeroOver ((prodFst (squareRootGerbe L) Y).obj ⁻¹' O) ((StableHomotopy.map _
      (Prestack.isStableCategory_qcoh _) (halfTwistedProd L Y).ι).obj
        ((hoHalfTwistedFst L Y).obj T)) := by
  have e := Functor.congr_obj ((StableHomotopy.map_comp (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_halfTwistedProd L Y) (hE := Prestack.isStableCategory_qcoh _)
      (ModuleFibre.halfTwistedFst L Y) (halfTwistedProd L Y).ι).symm.trans
        (StableHomotopy.map_comp (hD := Prestack.isStableCategory_qcoh _)
          (LanglandsStatement.halfTwisted L).ι (Prestack.underlyingPullback
            (ClassicalPrestack.deRhamMap (prodFst (squareRootGerbe L) Y))))) T
  exact (congrArg (ZeroOver _) e).mpr ((zeroOver_pullback_iff (G := prodFst (squareRootGerbe L) Y)
    (N := (ofHalfTwisted L).obj T)).2 fun y hy ↦ hT y hy.1)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hS' : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S} {hl : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {a : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (ha : IsColourValue hS' hl a)

section Bounds

variable {ι Y F : Type u} [AddCommGroup Y] [Finite ι] {D : CellDatum k H ι Λ Y} [D.P.IsReduced]
  {b : D.P.Base} {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i))
  (hD : D.torus = P.torus) (hb : P.toBorelTorus.positiveRoots = D.P.root '' {i | b.IsPos i})
  [Field F] [Algebra k F] [IsCurveField k F] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))

include hG hGd hdual hη hS ha hD hb hψ hδ

/-- **The value of a representation at a moving point** changes deep bounds for the degrees by the
weights of the representation. -/
theorem exists_forall_zeroOver_valuesAlong {U : FDComod.{u, u} k Hd} {v : SheafClasses BG}
    (hv : IsRepresentationClass η (degreeZero U) v)
    {O : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) v) {p : b.support → ℤ}
    (hp : ∀ i, HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k
      (Module.Dual.eval ℤ Λ ((V i).weight 0)).toAddMonoidHom).comp Pd.torus) (p i) U.toComod) :
    ∃ N : ℚ, ∀ θ θ' : b.support → ℤ, (∀ i, N ≤ ∑ j, CellDatum.weightMatrix V i j * θ j) →
      (∀ i, θ i + p i ≤ θ' i) → ∀ {T : StableHomotopy (isStableCategory_halfTwisted L)},
        vanishingHalfTwisted L (fun y : BunPoint X (hopfGroup k H) ↦
          ∀ i, (restriction C y).family.LineDegreeLE (V i).c δ (genus k F) (θ' i)) T →
        ZeroOver ((prodFst (squareRootGerbe L) (pointsStack X (Labels.{u} 0))).obj ⁻¹'
          {y | ∀ i, (restriction C (SquareRootPoint.point y)).family.LineDegreeLE (V i).c δ
            (genus k F) (θ i)}) ((valuesAlong a O).obj T) := by
  obtain ⟨N, hN⟩ := exists_forall_zeroOver_of_isAction (L := L) hG hGd hdual hη hS hl V hD hb hψ hδ
  refine ⟨N, fun θ θ' hθ hθ' T hT ↦ ?_⟩
  let f : Δ[0] ⟶ (LanglandsStatement.halfTwisted L : SSet.{u + 1}) := SSet.yonedaEquiv.symm T.as.as
  have hf : SSet.yonedaEquiv f = T.as.as := SSet.yonedaEquiv.apply_symm_apply _
  let _ : Unique (Labels.{u} 0) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
  have h := hN θ hθ (e := id) (fun _ ↦ hv) (hO.trans (Fintype.prod_unique
      fun a : Labels.{u} 0 ↦ pullbackClass (Tori.entryValue X BG a) v).symm)
    (fun i _ ↦ hp i) (M := f ≫ ModuleFibre.halfTwistedFst L _)
    (N := f ≫ CartesianMonoidalCategory.lift (SSet.const O) (𝟙 _) ≫ a)
    (by exact (ha.isAction O).precomp f) (θ' := θ')
    (fun i ↦ (congrArg (θ i + ·) (Fintype.sum_unique _)).trans_le (hθ' i))
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, hf] at h
  exact h (zeroOver_hoHalfTwistedFst _ hT)

/-- **The action of a representation at a point** changes deep bounds for the degrees by the weights
of the representation. -/
theorem exists_forall_vanishingHalfTwisted_actionAtPoint {U : FDComod.{u, u} k Hd}
    {v : SheafClasses BG} (hv : IsRepresentationClass η (degreeZero U) v)
    {O : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) v) {p : b.support → ℤ}
    (hp : ∀ i, HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k
      (Module.Dual.eval ℤ Λ ((V i).weight 0)).toAddMonoidHom).comp Pd.torus) (p i) U.toComod)
    (x : Labels.{u} 0 → (testScheme (.of k k) ⟶ X)) :
    ∃ N : ℚ, ∀ θ θ' : b.support → ℤ, (∀ i, N ≤ ∑ j, CellDatum.weightMatrix V i j * θ j) →
      (∀ i, θ i + p i ≤ θ' i) → ∀ {T : StableHomotopy (isStableCategory_halfTwisted L)},
        vanishingHalfTwisted L (fun y : BunPoint X (hopfGroup k H) ↦
          ∀ i, (restriction C y).family.LineDegreeLE (V i).c δ (genus k F) (θ' i)) T →
        vanishingHalfTwisted L (fun y : BunPoint X (hopfGroup k H) ↦
          ∀ i, (restriction C y).family.LineDegreeLE (V i).c δ (genus k F) (θ i))
            ((hoActionAtPoint a x O).obj T) := by
  obtain ⟨N, hN⟩ := exists_forall_zeroOver_valuesAlong (L := L) hG hGd hdual hη hS ha V hD hb hψ hδ
    hv hO hp
  refine ⟨N, fun θ θ' hθ hθ' T hT ↦ ?_⟩
  have h := zeroOver_pullback_iff (G := withConstant x (squareRootGerbe L)) |>.2 fun y hy =>
    hN θ θ' hθ hθ' hT y hy.1
  exact (congrArg (ZeroOver _) (Functor.congr_obj (map_actionAtPoint_ofHalfTwisted a O x) T)).mpr h

end Bounds

section Duals

variable {ι F : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced]
  (hev : ∀ x l, D.P.toLinearMap x l = l x) {b : D.P.Base} {n : b.support → ℕ}
  {V : ∀ i : b.support, D.FundamentalRep b i (n i)} [Field F] [Algebra k F] [IsCurveField k F]
  {C : TwoChartCover X.hom} {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F}
  (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  (R : RootDecomposition P.torus D.P) (hD : D.torus = P.torus) {μ : Module.Dual ℤ Λ}
  {j₀ : b.support} (hj₀ : μ (D.P.root j₀) < 0)
  (hj₀' : ∀ j ∈ b.support, j ≠ j₀ → μ (D.P.root j) = 0) {q : Λ →+ ℤ}
  (β : CellDatum.DeepTypes V q μ.toAddMonoidHom j₀)

include hG hGd hdual hη hS hev hψ hδ R hD hj₀ hj₀'

/-- **The dual action of an irreducible representation** takes the half-twisted crystals that vanish
below a deep stratum to those that vanish below the stratum before it. -/
theorem eventually_vanishing_dualAction {x : Prestack.point k ⟶ schemeDeRham X}
    {U : FDComod.{u, u} k Hd} [Simple U] (hU : Pd.IsHighestWeight U μ)
    {W : HoHalfTwisted L ⥤ HoHalfTwisted L} (hW : IsDualAction hS x U W) :
    ∀ᶠ m in atTop, ∀ T, vanishingHalfTwisted L (β.below (X := X) C δ (genus k F) (m + 1)) T →
      vanishingHalfTwisted L (β.below (X := X) C δ (genus k F) m) (W.obj T) := by
  obtain ⟨χ, hχ, hl, a, ha, -, p, O, U', v, -, -, ⟨_⟩, hv, hO, rfl⟩ := hW
  obtain ⟨Qd, hQt, hQ⟩ := exists_isDual_toPinning hG hGd hdual R b
  have hμ (j) (hj : j ∈ b.support) : μ (D.P.root j) ≤ 0 := by
    obtain rfl | h := eq_or_ne j j₀
    exacts [hj₀.le, (hj₀' j hj h).le]
  have := BraidedCategory.exactPairing_swap U U'
  have hp (i) : HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k (Module.Dual.eval ℤ Λ
      ((V i).weight 0)).toAddMonoidHom).comp Qd.torus) (-μ ((V i).weight 0)) U'.toComod := by
    rw [hQt]
    refine hasWeightsLE_comp_iff.2 fun χ hχ ↦ by_contra fun h ↦ hχ.not_ge ?_
    have := (V i).apply_le_of_weightSpace_ne_bot hG hD hev R hGd hdual hμ hU
      (FDComod.weightSpace_neg_ne_bot Pd.torus h)
    exact le_neg_of_le_neg this
  obtain ⟨N, hN⟩ := exists_forall_vanishingHalfTwisted_actionAtPoint hG hGd hQ hη
    (isSatakeMap_of_isDual hG hGd hdual hQ rfl hQt hS) ha V hD
    ((show RootDecomposition (R.toBorelTorus P.isMaximalTorus b).torus D.P from R).positiveRoots_eq
      (b := b) rfl) hψ hδ hv hO hp p
  filter_upwards [β.eventually_le_sum_bound N] with m hm T hT
  refine hN (β.bound m) (β.bound (m + 1)) hm (fun i ↦ ?_) hT
  have : β.type m i - μ ((V i).weight 0) ≤ β.type (m + 1) i := β.type_sub_le m i
  simp only [CellDatum.DeepTypes.bound]
  linarith

end Duals

end SatakeTheory.MainEquivalence

end
