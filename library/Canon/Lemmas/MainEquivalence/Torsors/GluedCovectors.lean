import Canon.Lemmas.MainEquivalence.Regular.FrameDifferentials
import Canon.Lemmas.MainEquivalence.Regular.PrincipalTriple
import Canon.Lemmas.MainEquivalence.Torsors.FrameCovectors
import Canon.Lemmas.MainEquivalence.Torsors.RationalTorus

/-!
# Covectors at bundles glued by the torus

A covector of the stack of bundles at a bundle glued on two charts of the curve by a point of the
torus is a form on the tangent vectors over the overlap. If this form is a sum of linear forms of
the coordinates at the simple roots, given by the residues of a split pair, then the covector is
that of the pair.

## Main results

* `SatakeTheory.MainEquivalence.isSplitCovector_covector`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
  DerivedGeometry ClassicalLanglands LanglandsStatement HopfAlgebra CurveField KaehlerDifferential
  Opposite TensorProduct
open DerivedGeometry.ClassicalPrestack
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  {C : TwoChartCover X.hom} {B : Restriction C ⟨.of k k, T⟩} {ι Λ Y : Type u} [AddCommGroup Λ]
  [AddCommGroup Y] [Fintype ι] {D : CellDatum k H ι Λ Y} {b : D.P.Base} [Module.Finite ℤ Λ]

/-- **Covectors of torus bundles on two charts are split.** -/
theorem isSplitCovector_covector [Algebra.Smooth k H]
    {σ : B.family.P →ₐ[k] k ⊗[k] C.toTwoChartCurve.A}
    {γ : Multiplicative Λ →* k ⊗[k] C.toTwoChartCurve.A} (hs : B.family.IsGluedFrame σ (D.tor γ))
    {l : B.family.AdjointForm} {ℓ : ι → Module.Dual k C.toTwoChartCurve.A}
    (hℓ : ∀ i, ¬ b.IsPos i → ℓ i = 0)
    (hl : ∀ κ, l.toFun κ = D.contractedForm b ℓ (0 : k) (AffineTorsor.verticalValue σ κ))
    {p : RootPair X D b}
    (hd₀ : ∀ x : Place k (FunctionField X),
      FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∈ x.ring → p.divisor x = 0)
    (hd₁ : ∀ (x : Place k (FunctionField X)) m,
      FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉ x.ring →
        p.divisor x m = -ord x (FunctionField.ofOverlap C (γ (ofAdd m))))
    (hp : ∀ (i : b.support) a, ℓ i a = ∑ᶠ (x : Place k (FunctionField X))
      (_ : FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉ x.ring),
        placeResidue x (FunctionField.ofOverlap C (1 ⊗ₜ a) • p.form i))
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) :
    IsSplitCovector p (l.covector hμ) := by
  have := C.isDedekindDomain₀ k
  have := C.isDedekindDomain₁ k
  let ψ := FunctionField.ofOverlap C
  have hψ := isFunctionField_ofOverlap C
  let s : B.family.RationalPoint ψ :=
    ⟨ψ.comp σ, fun a ↦ congrArg ψ (hs.apply_algebraMap a)⟩
  obtain ⟨Φ, hΦ, h⟩ := exists_differential hμ l s
  classical
  let η (i : ι) : Ω[FunctionField X⁄k] := if hi : i ∈ b.support then p.form ⟨i, hi⟩ else 0
  have hη : Φ = D.rootDifferential η := by
    let S := (finite_setOf_notMem (k := k) (ψ (C.toTwoChartCurve.coord k))).toFinset
    let R : Ω[FunctionField X⁄k] →ₗ[k] k := ∑ y ∈ S, placeResidue y
    have hR (ω : Ω[FunctionField X⁄k]) : ∑ᶠ (y : Place k (FunctionField X))
        (_ : ψ (C.toTwoChartCurve.coord k) ∉ y.ring), placeResidue y ω = R ω := by
      rw [LinearMap.sum_apply]
      exact finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_notMem _)
    have hη (i : ι) (z : k ⊗[k] C.toTwoChartCurve.A) :
        ((0 : k) ^ (2 * (b.height i - 1)).toNat • (ℓ i).baseChange k) z = R (ψ z • η i) := by
      by_cases hi : i ∈ b.support
      · rw [b.height_one_of_mem_support hi, sub_self, mul_zero, Int.toNat_zero, pow_zero, one_smul]
        induction z with
        | zero => simp
        | add y z hy hz => rw [map_add, map_add, add_smul, map_add, hy, hz]
        | tmul c a =>
          have h₁ : c ⊗ₜ[k] a = c • (1 ⊗ₜ[k] a) := by simp [TensorProduct.smul_tmul']
          rw [h₁, map_smul ((ℓ i).baseChange k), map_smul ψ, smul_assoc, map_smul R, ← hR,
            show η i = p.form ⟨i, hi⟩ from dif_pos hi, ← hp, Module.Dual.baseChange_apply_tmul]
          simp
      · rw [show η i = 0 from dif_neg hi, smul_zero, map_zero]
        by_cases hi' : b.IsPos i
        · have h₁ : (2 * (b.height i - 1)).toNat ≠ 0 := fun h ↦ by
            have h₂ : 0 < b.height i := hi'
            exact hi (b.mem_support_of_height_eq_one (by omega))
          rw [zero_pow h₁, zero_smul, LinearMap.zero_apply]
        · simp [hℓ i hi']
    refine LinearMap.ext_on (D.span_tangentBaseChange (FunctionField X)) ?_
    rintro _ ⟨v, rfl⟩
    refine sub_eq_zero.1 (hψ.eq_zero_of_finsum_placeResidue fun z ↦ ?_)
    obtain ⟨κ, hκ⟩ := (AffineTorsor.bijective_verticalValue hs.apply_algebraMap).2
      (z • tangentBaseChange (Algebra.ofId k _) v)
    have h₁ := (hΦ κ).trans (hR _)
    have h₂ : AffineTorsor.verticalValue s.eval κ =
        ψ z • tangentBaseChange (Algebra.ofId k (FunctionField X)) v := by
      refine (AffineTorsor.verticalValue_comp ψ σ κ).trans ?_
      rw [hκ, tangentBaseChange_smul, tangentMap_tangentMap]
      exact congrArg (ψ z • tangentBaseChange · v) (Subsingleton.elim _ _)
    have h₃ : R (ψ z • Φ (tangentBaseChange (Algebra.ofId k (FunctionField X)) v)) =
        D.contractedForm b ℓ (0 : k) (z • tangentBaseChange (Algebra.ofId k _) v) := by
      rw [← map_smul Φ, ← h₂, ← h₁, hl, hκ]
    obtain ⟨c, a, rfl⟩ := D.exists_bigCellTangent_eq v
    have h₄ : D.contractedForm b ℓ (0 : k)
        (z • tangentBaseChange (Algebra.ofId k _) (bigCellTangent D.isRootHom (c, a))) =
          ∑ i, R (ψ (z * algebraMap k _ (a i)) • η i) := by
      rw [tangentMap_bigCellTangent, ← map_smul (bigCellTangent D.isRootHom), Prod.smul_mk]
      refine (D.rootForm_bigCellTangent _ _ _).trans ?_
      exact Finset.sum_congr rfl fun i _ ↦ hη i _
    refine (hR _).trans ?_
    rw [smul_sub, map_sub R, sub_eq_zero, h₃, h₄]
    beta_reduce
    rw [tangentMap_bigCellTangent, D.rootDifferential_bigCellTangent, Finset.smul_sum, map_sum R]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg R ?_
    rw [map_mul ψ, mul_smul, AlgHom.commutes]
    rfl
  subst hη
  refine h.isCovectorAt (fun i ↦ dif_pos i.2) (fun i hi ↦ dif_neg hi) fun {x t} ht ↦ ?_
  by_cases hx : ψ (C.toTwoChartCurve.coord k) ∈ (FunctionField.place x).ring
  · have h₁ : s.act 1 = s := by
      obtain ⟨s, h⟩ := s
      exact congr(⟨$(B.family.P.act_one s), _⟩)
    refine ⟨1, 1, 1, 0, h₁.symm ▸ hs.isRegularAt hψ (s := s) rfl hx, one_mem _, fun m ↦ ?_, ?_⟩
    · rw [hd₀ _ hx]; simp
    · simp
  · have hx' := ((FunctionField.place x).ring.mem_or_inv_mem _).resolve_left hx
    let g : Multiplicative Λ →* FunctionField X := (ψ : _ →* FunctionField X).comp γ
    obtain ⟨c, y, hy, hc⟩ := exists_pointsMap_tor_eq D ht g.toHomUnits⁻¹
    refine ⟨_, c, 1, y, hs.isRegularAt_act hψ rfl hx', one_mem _, fun m ↦ ?_, ?_⟩
    · rw [hd₁ _ _ hx, hy, ← ord_inv]
      exact congrArg _ (Units.val_inv_eq_inv_val (g.toHomUnits (ofAdd m))).symm
    · have h₁ : D.tor ((Units.coeHom _).comp g.toHomUnits⁻¹) = (D.tor g)⁻¹ := by
        refine eq_inv_of_mul_eq_one_right ((torusPoint_mul _ _ _).symm.trans ?_)
        exact (congrArg _ (MonoidHom.ext fun m ↦
          Units.mul_inv (g.toHomUnits m))).trans (torusPoint_one _)
      rw [one_mul, ← hc, h₁, map_inv, D.map_tor ψ]

end SatakeTheory.MainEquivalence
