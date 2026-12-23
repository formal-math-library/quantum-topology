import Canon.Lemmas.MainEquivalence.Higgs.ChartExpansions
import Canon.Lemmas.MainEquivalence.Higgs.Derivations
import Canon.Lemmas.MainEquivalence.Regular.ChartFunctions
import Canon.Lemmas.MainEquivalence.Torsors.FormExpansions
import Canon.Lemmas.MainEquivalence.Uniformisation.DualSeries

/-!
# Expansions of rational functions over an extension of the ground field

Let `L` be an extension of the ground field `k` of a curve and let `F` be the function field of the
curve over `L`.  A coordinate at a point over `k` gives an embedding of `F` in the Laurent series
over `L`, and a place of `F`.  It lies on a chart if the point does.

## Main results

* `ClassicalLanglands.exists_fieldExpansion`: the embedding.
* `ClassicalLanglands.fieldExpansion_map`: functions on a chart that contains the point.
* `ClassicalLanglands.coord_mem_ring_iff_of_fieldExpansion`: the charts that contain the place.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
open BeilinsonDrinfeldGrassmannian CurveField LaurentSeries TensorProduct
open ClassicalLanglands.FunctionField (expansion ofOverlap)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open IsUniformizerAt (expansionWith)
open scoped PowerSeries

/-- Series over an algebra from series over a field. -/
theorem LaurentSeries.injective_lift {k A L : Type*} [Field k] [CommRing A] [Algebra k A]
    [CommRing L] [Algebra k L] {g : A →ₐ[k] k⸨X⸩} (hg : Function.Injective g)
    {f : L ⊗[k] A →ₐ[L] L⸨X⸩} (hf : ∀ a, f (1 ⊗ₜ a) = mapCoeffAlgHom (Algebra.ofId k L) (g a)) :
    Function.Injective f := by
  have hc (r : L) (a : A) (n : ℤ) :
      (f (r ⊗ₜ a)).coeff n = r * algebraMap k L ((g a).coeff n) := by
    have h : r ⊗ₜ a = algebraMap L (L ⊗[k] A) r * 1 ⊗ₜ a := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul]
      rfl
    rw [h, map_mul, hf, AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
    rfl
  have h (φ : L →ₗ[k] k) (z : L ⊗[k] A) (n : ℤ) :
      (g (TensorProduct.lid k A (φ.rTensor A z))).coeff n = φ ((f z).coeff n) := by
    induction z with
    | zero => simp
    | add z w hz hw => simp only [map_add, HahnSeries.coeff_add, hz, hw]
    | tmul r a =>
      rw [hc, mul_comm, ← Algebra.smul_def, map_smul, LinearMap.rTensor_tmul, lid_tmul,
        Algebra.smul_def, map_mul, AlgHom.commutes, HahnSeries.algebraMap_apply',
        PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul,
        HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      rfl
  classical
  let b := Module.Basis.ofVectorSpace k L
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦
    (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i ↦ ?_)
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, map_zero, Finsupp.zero_apply]
  refine hg (HahnSeries.ext (funext fun n ↦ ?_))
  rw [h, hz, map_zero, HahnSeries.coeff_zero, map_zero]
  rfl

namespace ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t) {C : TwoChartCover X.hom}
  {L F : Type u} [Field L] [Algebra k L] [Field F] [Algebra L F]
  {ψ : L ⊗[k] C.toTwoChartCurve.A →ₐ[L] F} 

/-- **Expansions over an extension of the ground field.** -/
theorem exists_fieldExpansion (hψ : TwoChartCurve.IsFunctionField ψ) :
    ∃ ε : F →ₐ[L] L⸨X⸩, ∀ a, ε (ψ (1 ⊗ₜ a)) =
      mapCoeffAlgHom (Algebra.ofId k L) (expansion ht (ofOverlap C (1 ⊗ₜ a))) := by
  let g : C.toTwoChartCurve.A →ₐ[k] k⸨X⸩ :=
    (expansion ht).comp ((ofOverlap C).comp Algebra.TensorProduct.includeRight)
  have hg : Function.Injective g := (expansion ht).injective.comp
    ((SatakeTheory.MainEquivalence.isFunctionField_ofOverlap C).injective.comp
      (Algebra.TensorProduct.lid k _).symm.injective)
  have : @IsScalarTower k L L⸨X⸩ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq fun c ↦ by
      simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
  let f : L ⊗[k] C.toTwoChartCurve.A →ₐ[L] L⸨X⸩ := Algebra.TensorProduct.lift
    (Algebra.ofId L L⸨X⸩) ((mapCoeffAlgHom (Algebra.ofId k L)).comp g) fun _ _ ↦ .all _ _
  have hf (a : C.toTwoChartCurve.A) : f (1 ⊗ₜ a) = mapCoeffAlgHom (Algebra.ofId k L) (g a) :=
    (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul]; rfl)
  let _ : Algebra (L ⊗[k] C.toTwoChartCurve.A) F := ψ.toRingHom.toAlgebra
  have : IsScalarTower L (L ⊗[k] C.toTwoChartCurve.A) F :=
    .of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  have : IsFractionRing (L ⊗[k] C.toTwoChartCurve.A) F := hψ.isFractionRing
  exact ⟨IsFractionRing.liftAlgHom (LaurentSeries.injective_lift hg hf), fun a ↦
    (IsFractionRing.lift_algebraMap (LaurentSeries.injective_lift hg hf) (1 ⊗ₜ a)).trans (hf a)⟩

variable {ht} {ε : F →ₐ[L] L⸨X⸩} (hε : ∀ a, ε (ψ (1 ⊗ₜ a)) =
  mapCoeffAlgHom (Algebra.ofId k L) (expansion ht (ofOverlap C (1 ⊗ₜ a))))

include hε

/-- The uniformiser over an extension of the ground field. -/
theorem exists_fieldExpansion_eq : ∃ π : F, ε π = HahnSeries.single 1 1 := by
  have hl (a : k ⊗[k] C.toTwoChartCurve.A) : ε (ψ (1 ⊗ₜ TensorProduct.lid k _ a)) =
      mapCoeffAlgHom (Algebra.ofId k L) (expansion ht (ofOverlap C a)) := by
    rw [hε]
    exact congrArg (fun z ↦ mapCoeffAlgHom (Algebra.ofId k L) (expansion ht (ofOverlap C z)))
      ((TensorProduct.lid k _).symm_apply_apply a)
  obtain ⟨a, b, h⟩ :=
    (SatakeTheory.MainEquivalence.isFunctionField_ofOverlap C).exists_eq_div (FunctionField.ofGerm t)
  refine ⟨ψ (1 ⊗ₜ TensorProduct.lid k _ a) / ψ (1 ⊗ₜ TensorProduct.lid k _ b), ?_⟩
  have hX : expansion ht (FunctionField.ofGerm t) = HahnSeries.single 1 1 := by
    have := CurveBridge.isIntegral X.hom
    have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
    exact (ht.laurentExpansion_algebraMap t).trans
      ((congrArg (HahnSeries.ofPowerSeries ℤ k) ht.expansion_self).trans PowerSeries.coe_X)
  rw [map_div₀, hl, hl, ← map_div₀, ← map_div₀, ← h, hX]
  refine HahnSeries.ext (funext fun n ↦ ?_)
  rw [coeff_mapCoeffAlgHom, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs
  · exact map_one _
  · exact map_zero _

/-- Functions on a chart have power series if the point lies there. -/
theorem fieldExpansion_map {A' : Type u} [CommRing A'] [Algebra k A']
    {i : A' →ₐ[k] C.toTwoChartCurve.A} {ε' : A' →ₐ[k] k⟦X⟧}
    (h : ∀ a, expansion ht (ofOverlap C (1 ⊗ₜ i a)) = (ε' a : k⟦X⟧))
    {f : L ⊗[k] A' →+* L ⊗[k] C.toTwoChartCurve.A} (hf : ∀ r a, f (r ⊗ₜ a) = r ⊗ₜ i a)
    (b : L ⊗[k] A') : ε (ψ (f b)) = (expansionWith ε' L b : L⟦X⟧) := by
  induction b with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add, PowerSeries.coe_add]
  | tmul r a =>
    have h₁ : r ⊗ₜ i a = algebraMap L (L ⊗[k] C.toTwoChartCurve.A) r * 1 ⊗ₜ i a := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul]
      rfl
    refine HahnSeries.ext (funext fun n ↦ ?_)
    rw [hf, h₁, map_mul, map_mul, hε, h, AlgHom.commutes, AlgHom.commutes,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, coeff_mapCoeffAlgHom, PowerSeries.coeff_coe,
      PowerSeries.coeff_coe, coeff_expansionWith]
    split_ifs
    · rw [map_zero, smul_zero]
    · exact (mul_comm _ _).trans (Algebra.smul_def _ _).symm

omit hε in
/-- Rational functions are regular at a point if their expansion has no pole. -/
theorem mem_place_ring_iff (ht : IsUniformizerAt x t) (f : FunctionField X) :
    f ∈ (FunctionField.place x).ring ↔ ∀ n < 0, (expansion ht f).coeff n = 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [mem_ring_iff _ hf, ← FunctionField.order_expansion ht hf]
  refine ⟨fun h n hn ↦ HahnSeries.coeff_eq_zero_of_lt_order (hn.trans_le h), fun h ↦ ?_⟩
  by_contra! h'
  exact HahnSeries.coeff_order_eq_zero.not.2 ((map_ne_zero _).2 hf) (h _ h')

variable {P : Place L F} (hP : ∀ f, f ∈ P.ring ↔ ∃ g : L⟦X⟧, (g : L⸨X⸩) = ε f)

include hP

/-- Functions over the ground field are regular at the place if they are regular at the point. -/
theorem mem_ring_iff_of_fieldExpansion (a : C.toTwoChartCurve.A) :
    ψ (1 ⊗ₜ a) ∈ P.ring ↔ ofOverlap C (1 ⊗ₜ a) ∈ (FunctionField.place x).ring := by
  rw [hP, hε, mem_place_ring_iff ht]
  refine (mem_range_algebraMap_iff (x := mapCoeffAlgHom (Algebra.ofId k L)
    (expansion ht (ofOverlap C (1 ⊗ₜ a))))).trans (forall₂_congr fun n _ ↦ ?_)
  exact map_eq_zero (algebraMap k L)

/-- **The charts that contain the place.** -/
theorem coord_mem_ring_iff_of_fieldExpansion :
    (ψ (C.toTwoChartCurve.coord L) ∈ P.ring ↔ ratPointImage x ∈ C.U₀) ∧
      ((ψ (C.toTwoChartCurve.coord L))⁻¹ ∈ P.ring ↔ ratPointImage x ∈ C.U₁) := by
  have h := SatakeTheory.MainEquivalence.coord_mem_ring_iff C x
  have h₀ : (C.toTwoChartCurve.coord L : L ⊗[k] C.toTwoChartCurve.A) =
    1 ⊗ₜ C.toTwoChartCurve.i₀ C.toTwoChartCurve.t := (C.toTwoChartCurve.res₀_tmul_t L).symm
  have h₁ : (↑(C.toTwoChartCurve.coord L)⁻¹ : L ⊗[k] C.toTwoChartCurve.A) =
    1 ⊗ₜ C.toTwoChartCurve.i₁ C.toTwoChartCurve.s := (C.toTwoChartCurve.res₁_tmul_s L).symm
  rw [← map_units_inv] at h ⊢
  rw [h₀, h₁, mem_ring_iff_of_fieldExpansion hε hP, mem_ring_iff_of_fieldExpansion hε hP]
  exact h

end ClassicalLanglands
