import Canon.Lemmas.MainEquivalence.Contraction.Proofs.CarriedConstantTerms
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.LeviExtension
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.VanishingCrystals

/-!
# Constant terms of crystals carried by the bundles below a stratum

Let `θ` be a deep type for a set `J` of simple roots. The bundles induced from Levi bundles of type
`θ` lie on the stratum of `θ`, and so not below it. Hence half-twisted crystals carried by the
bundles below the stratum have no constant term at the Levi bundles of a degree at its edge.

## Main results

* `HopfAlgebra.CellDatum.HasLeviType.subsingleton_of_lineDegreeLE`: families of induced bundles.
* `HopfAlgebra.CellDatum.exists_forall_hasNoConstantTerm`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry CurveField HopfAlgebra HopfAlgebra.BorelTorus TensorProduct DerivedGeometry
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement LanglandsTheory.BunPicard
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)
open SatakeTheory (StableHomotopy)
open PositiveGradedBialgebra SatakeTheory.Parabolic MainEquivalence SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

namespace HopfAlgebra.CellDatum

variable {k H Λ ι Y F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) [Field F] [Algebra k F] [IsCurveField k F]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  {J : Set b.support} {l : Λ →+ ℤ} (hJ : ∀ j ∈ J, l (D.P.root j) < 0)
  (hJ' : ∀ j ∉ J, l (D.P.root j) = 0)

omit [Module.Finite ℤ Λ] in
include hψ hδ hJ hJ' in
/-- Bundles induced from families of Levi bundles of a type do not lie below the stratum of the
type. -/
theorem HasLeviType.subsingleton_of_lineDegreeLE (R : RootDecomposition D.torus D.P)
    {θ : b.support → ℤ} {W : BunPoint X (leviGroup (innerAction D.torus) l)}
    (hW : HasLeviType V J δ (genus k F) θ (restriction C W).family) {j : b.support} (hj : j ∈ J)
    {y : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (f : leviBundle W ⟶ y)
    (hy : (restriction C y).family.LineDegreeLE (V j).c δ (genus k F) (θ j - 1)) :
    Subsingleton y.algebra := by
  let τ := innerAction D.torus
  let I := bunStackMap X (leviInclusion τ l)
  obtain ⟨α⟩ := nonempty_bunStackMap_comp_iso X (leviToParabolic_parabolicInclusion τ l)
  obtain ⟨W', g, θ', -⟩ := ClassicalPrestack.exists_lift_map I W (α.inv.toNatTrans.app W ≫ f)
  have hU := isOpenPart_cohomologyLE (V j).isComatrix ((θ j - 1 - 1) / δ)
    (genus k F + ((θ j - 1 - 1) % δ).toNat) C
  by_contra h
  have := not_subsingleton_iff_nontrivial.1 h
  have : Nontrivial W'.algebra := θ'.hom.map.hom.toRingHom.domain_nontrivial
  obtain ⟨w, -, -, hw, -⟩ := exists_smooth_of_forall_bundle (isReductive_fixed R l)
    (V := ![_, _]) (Q := fun _ ↦ False) (Fin.forall_fin_two.2
      ⟨isOpenPart_hasLeviType (δ := δ) (g := genus k F) (θ := θ) V hJ hJ' C, hU.inverseImage I⟩)
    (fun v hv h ↦ (not_lineDegreeLE_induced R V hψ hδ hJ hJ' hv (h 0) hj (h 1)).elim)
    (Fin.forall_fin_two.2 ⟨hW.of_hom hJ hJ' ((restriction C W).hom _ g), hU.of_hom θ'.inv hy⟩)
    (Classical.arbitrary _)
  exact hw

include hψ hδ hJ hJ' in
/-- **Crystals carried by the bundles below a deep degree** have no constant term at the Levi
bundles of this degree. -/
theorem exists_forall_hasNoConstantTerm [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (hH : IsReductive k H) {P : BorelTorus k H Λ} (hD : D.torus = P.torus) (hl : P.IsDominant l)
    {R : RootDecomposition P.torus D.P}
    (hR : leviBorelTorus hH (R.toBorelTorus P.isMaximalTorus b) l = leviBorelTorus hH P l)
    {m : ℤ} (hm : 0 ≤ m) :
    ∃ N : ℚ, ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {d : Λ →+ ℤ}, (∀ i ∈ b.support, -m ≤ d (D.P.root i)) → (∀ i, d ((V i).weight 0) ≤ θ i) →
        (∀ i ∈ J, d ((V i).weight 0) = θ i) → ∀ j ∈ J,
      ∀ {L : StackLine (bunStack X P.ambientGroup)}
        {A : StableHomotopy (isStableCategory_halfTwisted L)},
        (vanishingHalfTwisted L fun e : BunPoint X P.ambientGroup =>
          (restriction C e).family.LineDegreeLE (V j).c δ (genus k F) (θ j - 1)).leftOrthogonal A →
        ∀ (M : BunPoint X (leviGroup (innerAction P.torus) l)) [Algebra.Smooth k M.algebra],
          HasBorelDegree (leviBorelTorus hH P l) M d → HasNoConstantTerm P.torus l A M := by
  obtain ⟨B, t, U, h₁, h₂, h₃, h₄, h₅⟩ := P
  obtain rfl : D.torus = t := hD
  let P : BorelTorus k H Λ := ⟨B, D.torus, U, h₁, h₂, h₃, h₄, h₅⟩
  have hM' := isReductive_fixed R l
  obtain ⟨N₁, hN₁⟩ := exists_forall_hasLeviType_of_degreePart hJ hJ' V (κ := Fin.elim0)
    (χ := Fin.elim0) (fun a ↦ a.elim0) (fun a ↦ a.elim0) hψ hδ hm (C := C)
  obtain ⟨N₂, hN₂⟩ := exists_forall_lt_root V hm (max 0 (2 * curveGenus X - 2))
  refine ⟨max N₁ N₂, fun θ hθ d hd₁ hd₂ hd₃ j hj L A hA M _ hM p κ E _ _ hE hs ↦ ?_⟩
  have hT := isOpenPart_hasLeviType (δ := δ) (g := genus k F) (θ := θ) V hJ hJ' C
  have hU := isOpenPart_cohomologyLE (V j).isComatrix ((θ j - 1 - 1) / δ)
    (genus k F + ((θ j - 1 - 1) % δ).toNat) C
  refine (CoefficientDatum.untwisted _ p κ).isZero_coefficient_of_isCarriedBy hH hM' C
    (fun _ ↦ rfl) hT ?_ (fun W f hW ↦ isDeepFamily_of_hasBorelDegree hH P hl C hW
      (hM.of_hom hM' f) fun α hα h ↦ ?_) _ (fun w W hW y f f' ↦ ?_)
        (isCarriedBy_restrictPointsι (fun f ↦ hU.of_hom f) fun Z hZ f ↦ hA f hZ) hE hs
  · have : Algebra.FiniteType k ((bunStack X (leviGroup (innerAction D.torus) l)).p.obj M) :=
      inferInstanceAs (Algebra.FiniteType k M.algebra)
    obtain ⟨I, hI⟩ := hT.exists_ideal M
    have := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k
      (fixedIdeal (innerAction D.torus) l)) (Ideal.Quotient.mkₐ_surjective k _)
    have := Algebra.FinitePresentation.of_finiteType.1 this
    refine (hI M (𝟙 M)).2 (ClassicalPrestack.map_eq_top_of_forall_point (J := ⊤)
      (fun W f hW _ ↦ (hI W f).1 ?_) _ (Ideal.map_top _))
    exact (hN₁ θ (fun i ↦ (le_max_left _ _).trans (hθ i)) hW (degreePart_of_hasBorelDegree hψ hH
      (P := R.toBorelTorus P.isMaximalTorus b) rfl ((show RootDecomposition
        (R.toBorelTorus P.isMaximalTorus b).torus D.P from R).positiveRoots_eq (b := b) rfl) hM'
      (φ := Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction D.torus) l))
      (fun _ ↦ rfl) (fun x hx ↦ hR ▸ Ideal.mem_map_of_mem _ hx) hW (hM.of_hom hM' f))
      hd₁ hd₂ hd₃).1
  · obtain ⟨i, rfl⟩ := R.range_root.superset (P.positiveRoots_subset hα)
    have := hN₂ hJ hJ' θ (fun i ↦ (le_max_right _ _).trans (hθ i)) d hd₁ hd₂ hd₃
      (D.P.reflectionPerm i i)
    simp only [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, map_neg] at this
    have := this (by omega)
    omega
  · exact hW.subsingleton_of_lineDegreeLE V hψ hδ hJ hJ' R hj f (hU.of_hom f' w.property)

end HopfAlgebra.CellDatum

end
