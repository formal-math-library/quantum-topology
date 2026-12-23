import Canon.Lemmas.MainEquivalence.Higgs.ChartExpansions
import Canon.Lemmas.MainEquivalence.Regular.ChartFunctions
import Canon.Lemmas.MainEquivalence.Torsors.FormExpansions
import Canon.Lemmas.FurtherProofs.BundlePicard.DivisorSum

/-!
# Coordinates at general points of a curve

Let `A` be the functions on an affine part of a curve over an algebraically closed field of
characteristic zero. A function that is not constant is a coordinate, up to its value, at all points
of this part but finitely many.

## Main results

* `SatakeTheory.MainEquivalence.isUniformizerAt_of_ord_eq_one`: coordinates have order one.
* `SatakeTheory.MainEquivalence.exists_uniformizer_sub`: coordinates at general points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet ClassicalLanglands CurveField TensorProduct
open ClassicalLanglands.FunctionField (expansion ofGerm ofOverlap place)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open scoped PowerSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- A germ of order one is a uniformiser. -/
theorem isUniformizerAt_of_ord_eq_one {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {s : X.left.presheaf.stalk (ratPointImage y)}
    (h : ord (place y) (ofGerm s : FunctionField X) = 1) : IsUniformizerAt y s := by
  have := CurveBridge.isIntegral X.hom
  have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage y)
  obtain ⟨t, ht⟩ := exists_isUniformizerAt y
  have hs : (ofGerm s : FunctionField X) ≠ 0 := fun h0 => by simp [h0] at h
  have hs0 : s ≠ 0 := fun h0 => hs (by rw [h0, map_zero])
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs0 ht.irreducible
  have he (a) : expansion ht (ofGerm a) = ht.laurentExpansionStalk a :=
    ht.laurentExpansion_algebraMap a
  have hn : (n : ℤ) = 1 := by
    rw [← h, ← FunctionField.order_expansion ht hs, he, (ht.order_laurentExpansionStalk u n).2]
  obtain rfl : n = 1 := by exact_mod_cast hn
  rw [pow_one]
  exact ⟨by rw [Ideal.span_singleton_mul_left_unit u.isUnit, ht.span_eq],
    mul_mem u.isUnit.mem_nonZeroDivisors ht.regular⟩

variable (C : TwoChartCover X.hom)

/-- The characters of the functions on the overlap of two charts are points of the curve. -/
theorem exists_ratPoint (χ : C.toTwoChartCurve.A →ₐ[k] k) :
    ∃ y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X, ratPointImage y ∈ C.U₀ ⊓ C.U₁ ∧
      ∀ a : C.toTwoChartCurve.A, ratPointImage y ∈ X.left.basicOpen
        (show Γ(X.left, C.U₀ ⊓ C.U₁) from a) ↔ χ a ≠ 0 := by
  have hV : IsAffineOpen (C.U₀ ⊓ C.U₁) := C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t
  let χ' : Γ(X.left, C.U₀ ⊓ C.U₁) →+* k := χ.toRingHom
  let y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X :=
    Over.homMk (Spec.map (CommRingCat.ofHom χ') ≫ hV.fromSpec) <| by
      show (_ ≫ hV.fromSpec) ≫ X.hom = 𝟙 _
      rw [Category.assoc, TwoChartCover.fromSpec_comp_hom, ← Spec.map_comp, ← Spec.map_id]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext χ.commutes))
  refine ⟨y, hV.range_fromSpec.le ⟨_, rfl⟩, fun a => ?_⟩
  refine (iff_of_eq (congrArg (Spec.map (CommRingCat.ofHom χ') (IsLocalRing.closedPoint k) ∈ ·)
    (hV.fromSpec_preimage_basicOpen a))).trans ?_
  refine not_congr ?_
  show χ a ∈ IsLocalRing.maximalIdeal k ↔ χ a = 0
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

variable [CharZero k]

/-- **A function on a chart is a uniformiser at almost all points**, up to its value. -/
theorem exists_uniformizer_sub :
    ∃ a₀ b₀ : C.toTwoChartCurve.A, b₀ ≠ 0 ∧ ∀ χ : C.toTwoChartCurve.A →ₐ[k] k, χ b₀ ≠ 0 →
      ∃ (y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
        (s : X.left.presheaf.stalk (ratPointImage y)) (hs : IsUniformizerAt y s)
        (f : C.toTwoChartCurve.A →ₐ[k] k⟦X⟧),
          (∀ a, expansion hs (ofOverlap C (1 ⊗ₜ a)) = f a) ∧
            (∀ a, (f a).constantCoeff = χ a) ∧ f a₀ = PowerSeries.C (χ a₀) + PowerSeries.X := by
  have := CurveBridge.isIntegral X.hom
  have := C.nonempty_inf
  have hV : IsAffineOpen (C.U₀ ⊓ C.U₁) := C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t
  let ι : C.toTwoChartCurve.A →ₐ[k] FunctionField X :=
    (ofOverlap C).comp Algebra.TensorProduct.includeRight
  have hι : Function.Injective ι := (isFunctionField_ofOverlap C).injective.comp
    (Algebra.TensorProduct.lid k _).symm.injective
  have hιa (a : Γ(X.left, C.U₀ ⊓ C.U₁)) : ι a = X.left.germToFunctionField _ a :=
    congrArg (X.left.germToFunctionField (C.U₀ ⊓ C.U₁))
      (one_smul k (show C.toTwoChartCurve.A from a))
  obtain ⟨a₀, ha₀⟩ : ∃ a, Transcendental k (ι a) := by
    by_contra! h
    obtain ⟨z, hz⟩ := exists_transcendental (k := k) (K := FunctionField X)
    obtain ⟨a, b, rfl⟩ := (isFunctionField_ofOverlap C).exists_eq_div z
    have h' (a) : IsAlgebraic k (ofOverlap C a) := by
      have := not_not.1 (h (Algebra.TensorProduct.lid k _ a))
      rwa [show ι (Algebra.TensorProduct.lid k _ a) = ofOverlap C a from
        congrArg (ofOverlap C) ((Algebra.TensorProduct.lid k _).symm_apply_apply a)] at this
    exact hz (div_eq_mul_inv _ (ofOverlap C b) ▸ (h' a).mul (h' b).inv)
  have hne (c : k) : a₀ - algebraMap k _ c ≠ 0 := fun h => by
    have h := congrArg ι h
    rw [map_sub, AlgHom.commutes, map_zero, sub_eq_zero] at h
    exact ha₀ (h ▸ isAlgebraic_algebraMap c)
  let S := (finite_setOf_ord_sub ha₀ ∅).toFinset
  refine ⟨a₀, ∏ c ∈ S, (a₀ - algebraMap k _ c), ?_, fun χ hχ => ?_⟩
  · refine fun h => ?_
    have h := congrArg ι h
    rw [map_prod, map_zero, Finset.prod_eq_zero_iff] at h
    obtain ⟨c, -, hc⟩ := h
    exact hne c (hι (hc.trans (map_zero ι).symm))
  obtain ⟨y, hy, hb⟩ := exists_ratPoint C χ
  have hS : χ a₀ ∉ S := fun h => hχ (by
    rw [map_prod]
    exact Finset.prod_eq_zero h (by rw [map_sub, AlgHom.commutes]; exact sub_self _))
  have hord (a : C.toTwoChartCurve.A) (ha : a ≠ 0) (h : χ a = 0) : 0 < ord (place y) (ι a) := by
    have h₁ := (mem_ring_iff (place y) ((map_ne_zero_iff _ hι).2 ha)).1
      (hιa a ▸ germToFunctionField_mem_ring (x := y) _ hy)
    refine h₁.lt_of_ne fun h₂ => (hb a).1 ?_ h
    refine (CurveBridge.mem_basicOpen_iff_ord X.hom _
      ⟨_, isClosed_singleton_ratPointImage y⟩ hy).2 ?_
    rw [← hιa]
    exact ⟨(map_ne_zero_iff _ hι).2 ha, h₂.symm⟩
  let s : X.left.presheaf.stalk (ratPointImage y) := X.left.presheaf.germ _ _ hy
    (show Γ(X.left, C.U₀ ⊓ C.U₁) from a₀ - algebraMap k C.toTwoChartCurve.A (χ a₀))
  have hs : ofGerm s = ι (a₀ - algebraMap k _ (χ a₀)) :=
    (TopCat.Presheaf.germ_stalkSpecializes_apply X.left.presheaf hy
      (genericPoint_specializes (ratPointImage y)) _).trans (hιa _).symm
  have h₁ : ord (place y) (ofGerm s : FunctionField X) = 1 := by
    have h₁ := hord _ (hne (χ a₀)) (by rw [map_sub, AlgHom.commutes]; exact sub_self _)
    rw [hs]
    refine le_antisymm (not_lt.1 fun h₂ => hS ?_) h₁
    rw [map_sub, AlgHom.commutes] at h₁ h₂
    exact (Set.Finite.mem_toFinset _).2 ⟨_, h₁, .inr h₂⟩
  have hsu : IsUniformizerAt y s := isUniformizerAt_of_ord_eq_one h₁
  let _ : Algebra k Γ(X.left, C.U₀ ⊓ C.U₁) := inferInstanceAs (Algebra k C.toTwoChartCurve.A)
  obtain ⟨f, -, hf⟩ := exists_chartExpansion hsu hV le_rfl hy
    (j := Over.homMk hV.fromSpec (TwoChartCover.fromSpec_comp_hom hV)) rfl
    (i := AlgHom.id k C.toTwoChartCurve.A) fun a => (X.left.presheaf.map_id_apply _ _).symm
  let f' : C.toTwoChartCurve.A →ₐ[k] k⟦X⟧ := f
  have hf (a : C.toTwoChartCurve.A) : expansion hsu (ι a) = f' a := hf a
  have hsub (a : C.toTwoChartCurve.A) :
      f' a = PowerSeries.C (χ a) + f' (a - algebraMap k _ (χ a)) := by
    rw [map_sub, AlgHom.commutes]
    exact (add_sub_cancel _ _).symm
  refine ⟨y, s, hsu, f', hf, fun a => ?_, ?_⟩
  · rw [hsub, map_add, PowerSeries.constantCoeff_C, add_eq_left]
    rcases eq_or_ne (a - algebraMap k _ (χ a)) 0 with h0 | h0
    · rw [h0, map_zero, map_zero]
    have h := hord _ h0 (by rw [map_sub, AlgHom.commutes]; exact sub_self _)
    rw [← FunctionField.order_expansion hsu ((map_ne_zero_iff _ hι).2 h0), hf] at h
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) _ 0).symm.trans
      (HahnSeries.coeff_eq_zero_of_lt_order h)
  · rw [hsub]
    refine congrArg (_ + ·) (HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_)
    have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage y)
    have h : expansion hsu (ofGerm s) = hsu.laurentExpansionStalk s :=
      hsu.laurentExpansion_algebraMap s
    rw [← hf, ← hs, h, hsu.laurentExpansionStalk_self, HahnSeries.ofPowerSeries_X]

end SatakeTheory.MainEquivalence
