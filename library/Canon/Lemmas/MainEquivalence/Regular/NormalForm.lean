import Canon.Lemmas.MainEquivalence.Regular.NilpotentDifferential
import Canon.Lemmas.MainEquivalence.Torsors.OppositeBase

/-!
# Nilpotent covectors that are regular at one point

A covector of the stack of bundles that is nilpotent at all points and regular at one has a normal
form: in some rational frame it is a combination of the coordinates at the positive roots, with all
simple ones.

## Main results

* `SatakeTheory.MainEquivalence.IsDifferential.exists_normalForm`: the normal form.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement HopfAlgebra CurveField KaehlerDifferential Opposite
open DerivedGeometry.ClassicalPrestack
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}

/-- **The normal form of a nilpotent covector that is regular at one point.** -/
theorem IsDifferential.exists_normalForm {ι : Type*} {Λ Y : Type u} [AddCommGroup Λ] [Fintype ι]
    [AddCommGroup Y] [ConnectedSpace (PrimeSpectrum H)] [Module.Finite ℤ Λ]
    (hG : HopfAlgebra.IsReductive k H) {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b b' : D.P.Base}
    {F : RootDecomposition D.torus D.P} (hF : D.root = F.rootCurve)
    (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i)
    {s : RationalFrame X ⟨.of k k, T⟩}
    {φ : tangentSpace k H (FunctionField X) →ₗ[FunctionField X] Ω[FunctionField X⁄k]}
    (hφ : IsDifferential s ξ φ) (hnil : ∀ (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (t : X.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t), IsNilpotentAt ht ξ)
    {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
    {ht : IsUniformizerAt x t} (hreg : IsRegularAt D b' ht ξ) :
    ∃ (g : Points k H (FunctionField X)) (η : ι → Ω[FunctionField X⁄k]),
      (∀ i, ¬ b.IsPos i → η i = 0) ∧ (∀ i ∈ b.support, η i ≠ 0) ∧
        ∀ c a, φ (tangentAdjoint g (bigCellTangent D.isRootHom (c, a))) = ∑ i, a i • η i := by
  obtain ⟨r, hr, hr'⟩ := hreg
  have hdt := D_ne_zero_of_ord_eq_one (FunctionField.place x) (FunctionField.ord_ofGerm ht)
  -- the coefficient of the differential of the coordinate
  choose c hc using fun v => exists_smul_eq_of_ne_zero hdt (φ v)
  let φ₀ : tangentSpace k H (FunctionField X) →ₗ[FunctionField X] FunctionField X :=
    { toFun := c
      map_add' := fun v w => smul_left_injective _ hdt <| by
        simp only [add_smul, hc, map_add]
      map_smul' := fun a v => smul_left_injective _ hdt <| by
        simp only [smul_eq_mul, mul_smul, hc, map_smul, RingHom.id_apply] }
  obtain ⟨σ, hσ⟩ := exists_coadjointValue_eq (T := FunctionField X)
    { toFun := fun v => φ₀ (tangentBaseChange (Algebra.ofId k (FunctionField X)) (toTangent v))
      map_add' := fun v w => by rw [map_add, tangentBaseChange_add, map_add]
      map_smul' := fun a v => by
        rw [map_smul, tangentBaseChange_smul, map_smul]
        exact (Algebra.smul_def a _).symm }
  obtain ⟨h, φ', f, hφ', hf, hf'⟩ := hφ.exists_expansion D hG (φ₀ := φ₀) hc r
  obtain ⟨g, q, hq, hq', hg⟩ := hG.exists_forall_apply_tangentAdjoint_eq_sum hF hb hb'
    (φ := φ₀) (s := σ) (fun v => LinearMap.congr_fun hσ v)
    (hφ.isNilpotentCoadjoint hnil hdt fun v => by rw [hσ]; exact hc _) _ hφ' h 1
    (fun v => (one_mul _).trans (hf v)) (fun v hv => (hf' v).trans (hr v hv)) fun i hi => by
      rw [hf']
      exact (hr' i (by rw [RootPairing.Base.height_eq_neg hb', hi])).ne_zero
  refine ⟨g, fun i => q i • KaehlerDifferential.D k (FunctionField X) (FunctionField.ofGerm t),
    fun i hi => ?_, fun i hi => ?_, fun c a => ?_⟩
  · exact (congrArg (· • _) (hq i hi)).trans (zero_smul _ _)
  · exact smul_ne_zero (hq' i (RootPairing.Base.height_one_of_mem_support hi)) hdt
  · refine (hc _).symm.trans ((congrArg (· • _) (hg c a)).trans ?_)
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, mul_smul]

end SatakeTheory.MainEquivalence
