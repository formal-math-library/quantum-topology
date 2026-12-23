import Canon.Lemmas.MainEquivalence.Higgs.LoopResidues
import Canon.Lemmas.MainEquivalence.Regular.FrameResidues
import Canon.Lemmas.MainEquivalence.Uniformisation.FrameLoops
import Canon.MainEquivalence.FrameDifferential

/-!
# Covectors in rational frames

The values of a covector of a bundle on changes of the bundle at a point of the curve are residues.
In a rational frame of the bundle they come from one linear map on the Lie algebra over the function
field, with values in the rational differentials.

## Main results

* `SatakeTheory.MainEquivalence.isDifferential_of_dualForms`: the linear map from the form on the
  adjoint bundle.
* `SatakeTheory.MainEquivalence.exists_differential`: the linear map.
-/

noncomputable section

universe u

/-- **Linear maps on tangent vectors over a larger ring.** -/
theorem HopfAlgebra.exists_apply_tangentBaseChange {k H F K M : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing F] [Algebra k F] [CommRing K] [Algebra k K]
    [AddCommGroup M] [Module F M] (ε : F →ₐ[k] K) (φ : tangentSpace k H F →ₗ[F] M) {Λ : M →+ K}
    (hΛ : ∀ f ω, Λ (f • ω) = ε f * Λ ω) :
    ∃ Θ : tangentSpace k H K →ₗ[K] K, ∀ v, Θ (tangentBaseChange ε v) = Λ (φ v) := by
  let e := Module.finBasis k (adjointComodule k H)
  let W := LinearEquiv.ofBijective (rowTangent (R := K) e) (bijective_rowTangent e)
  refine ⟨(Fintype.linearCombination K fun i ↦ Λ (φ (rowTangent e (Pi.single i 1)))) ∘ₗ
    W.symm.toLinearMap, fun v ↦ ?_⟩
  obtain ⟨a, rfl⟩ := (bijective_rowTangent e).2 v
  have h : tangentBaseChange ε (rowTangent e a) = W (ε ∘ a) :=
    Subtype.ext (RightComodule.comp_formOfRow e ε a)
  rw [h, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    Fintype.linearCombination_apply]
  conv_rhs => rw [pi_eq_sum_univ' a, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, hΛ]; rfl

namespace SatakeTheory.MainEquivalence

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
open ClassicalLanglands CurveField HopfAlgebra KaehlerDifferential LanglandsStatement LaurentSeries
open ClassicalLanglands.FunctionField (expansion ofOverlap ofGerm)
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor (isExpansion_laurentExpansion exists_formExpansion)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)
open DerivedGeometry.ClassicalPrestack Opposite TensorProduct
open scoped LaurentSeries PowerSeries

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {H : Type u} [CommRing H]
  [HopfAlgebra k H] {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}

/-- **The frame on the punctured disc** in terms of a rational point and the loop. -/
theorem IsLoop.specPoint_act [Algebra.FinitePresentation k H] {B : Restriction C ⟨.of k k, T⟩}
    {s : B.family.RationalPoint (ofOverlap C)}
    {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
    {ht : IsUniformizerAt x t} {r : DiscFrame ht ⟨.of k k, T⟩} {g : LoopGroup k H k}
    (h : IsLoop (.ofPoint B s) r g) :
    B.family.P.specPoint (B.family.P.act ((expansion ht).comp s.eval) g⁻¹) ≫
      B.family.ι₀.specMap ≫ B.map₀ = puncturedDiscInclusion k k ≫ r.hom := by
  obtain ⟨q, hq, hs⟩ := h
  obtain ⟨q', hq', he⟩ := exists_toGeneric ht
  obtain rfl : q' = q := (cancel_mono _).1 (hq'.trans hq.symm)
  have hb := B.family.ι₀.isBaseChange.comp B.isRealisation.isBaseChange₀
  have h₁ : B.family.P.specPoint ((expansion ht).comp s.eval) ≫ B.family.ι₀.specMap ≫ B.map₀ =
      lift (puncturedDiscInclusion k k ≫ r.hom) (loopSection k H (.of k k) g) ≫ T.act := by
    rw [← hs]
    refine (congrArg (· ≫ _) (algHomEquivSpec_comp _ s.eval)).trans
      ((Category.assoc _ _ _).trans ?_)
    exact ((reassoc_of% he) (B.family.P.specPoint s.eval ≫ B.family.ι₀.specMap ≫ B.map₀)).symm
  rw [← AffineTorsor.lift_specPoint_act, Category.assoc, hb.act, comp_lift_assoc, lift_fst_assoc,
    lift_snd, h₁]
  have h₂ := T.action.act_mul (puncturedDiscInclusion k k ≫ r.hom) (loopSection k H (.of k k) g)
    (loopSection k H (.of k k) g⁻¹)
  rw [← loopSection_mul, mul_inv_cancel] at h₂
  exact h₂.symm.trans ((congrArg (fun z => CartesianMonoidalCategory.lift _ z ≫ T.act)
    algHomEquivSpec_one).trans (T.action.act_one_point _))

variable [CharZero k] [Algebra.Smooth k H] {B : Restriction C ⟨.of k k, T⟩} {μ : H →ₗ[k] k}

/-- **The linear map of a covector in a rational frame** from its values on the generic fibre of the
adjoint bundle. -/
theorem isDifferential_of_dualForms (hμ : RightComodule.IsNormalizedIntegral μ)
    (l : B.family.AdjointForm) {s : B.family.RationalPoint (ofOverlap C)} {d : ℕ}
    (e : Module.Basis (Fin d) k (adjointComodule k H))
    (hL : IsLatticeFamily (B.family.lattice (ofOverlap C) (adjointCoeff e)))
    {φ : B.family.Fibre (ofOverlap C) (adjointCoeff e) →ₗ[FunctionField X] Ω[FunctionField X⁄k]}
    (hφ : φ ∈ dualForms (B.family.lattice (ofOverlap C) (adjointCoeff e)))
    (hφl : ∀ v : B.family.P.rows (adjointCoeff e),
      l.toFun (AffineTorsor.rowsEquivVertical e B.family.P v) =
        formPairing hL φ (poleAdele _ (ofOverlap C (C.toTwoChartCurve.coord k))
          (B.family.toFibre (ofOverlap C) _ v)))
    {v : B.family.generic (ofOverlap C) →ₐ[k] FunctionField X}
    {Φ : tangentSpace k H (FunctionField X) →ₗ[FunctionField X] Ω[FunctionField X⁄k]}
    (hv : v.comp (B.family.genericHom (ofOverlap C)).toAlgHom = s.eval)
    (hv' : ∀ a, v (algebraMap (FunctionField X) _ a) = a)
    (hΦ : ∀ b, Φ (AffineTorsor.adjointValue e v b) = φ b) :
    IsDifferential (.ofPoint B s) (l.covector hμ) Φ := by
  intro x t ht r g hg w f hf a
  have := CurveBridge.isIntegral X.hom
  have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
  have hπ : expansion ht (ofGerm t) = HahnSeries.single 1 1 :=
    (isExpansion_laurentExpansion ht).2.2.2
  obtain ⟨Λ, hΛ, hD⟩ := exists_formExpansion (expansion ht).toRingHom
    (isExpansion_laurentExpansion ht).2.1
  have hΛt (f : FunctionField X) : Λ (f • D k (FunctionField X) (ofGerm t)) = expansion ht f := by
    have h : Λ (D k (FunctionField X) (ofGerm t)) = 1 := by
      refine (hD _).trans ((congrArg _ hπ).trans ?_)
      rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]
      simp
    exact (hΛ f _).trans ((congrArg (_ * ·) h).trans (mul_one _))
  obtain ⟨Θ, hΘ⟩ := exists_apply_tangentBaseChange (expansion ht) Φ hΛ
  refine (loopForm_eq_coeff e hμ (isFunctionField_ofOverlap C) (l := l) (φ := φ) (r := r)
    (ε := expansion ht) (π := ofGerm t)
    (ρ := (B.family.generic (ofOverlap C)).act ((expansion ht).comp v) g⁻¹)
    (Φ := Θ ∘ₗ tangentAdjoint g⁻¹) (fun W g D κ h ↦ l.covector_apply hμ h) hL hφ hφl
    (fun a ↦ HahnSeries.ext (funext fun _ ↦ rfl)) (fun a ↦ ?_) ?_ hπ (fun b f hf ↦ ?_) _).trans ?_
  · exact (AffineTorsor.act_algebraMap _ _ _ a).trans (congrArg (expansion ht) (hv' a))
  · refine Eq.trans ?_ hg.specPoint_act
    rw [AffineTorsor.Hom.act_comp, AlgHom.comp_assoc, hv]
    rfl
  · exact (congrArg Θ (AffineTorsor.adjointValue_act e ((expansion ht).comp v) g⁻¹ b)).trans
      ((hΘ (AffineTorsor.adjointValue e v b)).trans ((congrArg Λ ((hΦ b).trans hf.symm)).trans
        (hΛt f)))
  · have h : tangentAdjoint g⁻¹ (tangentAdjoint g (a • tangentBaseChange (expansion ht) w)) =
        a • tangentBaseChange (expansion ht) w := by
      rw [← LinearMap.comp_apply, ← tangentAdjoint_mul, inv_mul_cancel, tangentAdjoint_one]
      rfl
    exact congrArg (HahnSeries.coeff · (-1)) ((congrArg Θ h).trans ((map_smul Θ a _).trans
      (congrArg (a * ·) ((hΘ w).trans ((congrArg Λ hf.symm).trans (hΛt f))))))

/-- **The linear map of a covector in a rational frame exists**, and the covector is the sum of the
residues of its values off the first chart. -/
theorem exists_differential (hμ : RightComodule.IsNormalizedIntegral μ) (l : B.family.AdjointForm)
    (s : B.family.RationalPoint (ofOverlap C)) :
    ∃ Φ : tangentSpace k H (FunctionField X) →ₗ[FunctionField X] Ω[FunctionField X⁄k],
      (∀ κ : B.family.P.vertical, l.toFun κ =
        ∑ᶠ (y : Place k (FunctionField X)) (_ : ofOverlap C (C.toTwoChartCurve.coord k) ∉ y.ring),
          placeResidue y (Φ (AffineTorsor.verticalValue s.eval κ))) ∧
      IsDifferential (.ofPoint B s) (l.covector hμ) Φ := by
  obtain ⟨hL, φ, v, Φ, hφ, hφl, hv, hv', hΦ, h⟩ :=
    l.exists_frameForm s (isFunctionField_ofOverlap C)
  exact ⟨Φ, h, isDifferential_of_dualForms hμ l _ hL hφ hφl hv hv' hΦ⟩

end SatakeTheory.MainEquivalence

end
