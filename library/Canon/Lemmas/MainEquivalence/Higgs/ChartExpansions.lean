import Canon.Lemmas.MainEquivalence.Higgs.ExpansionPlaces
import Canon.MainEquivalence.FramePoint

/-!
# Expansions of the functions on two charts of a curve

Let `x` be a point of a curve with a coordinate.  If `x` lies on one of two charts, the functions
there have power series, and they describe the map from the disc at `x` to the chart.

## Main results

* `ClassicalLanglands.exists_chartExpansion₀`, `ClassicalLanglands.exists_chartExpansion₁`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian LaurentSeries TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open ClassicalLanglands.FunctionField (expansion ofOverlap)
open scoped PowerSeries

namespace ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t) {C : TwoChartCover X.hom}

/-- Functions near a rational point have power series, and the disc there is given by them. -/
theorem exists_chartExpansion {V : X.left.Opens} (hV : IsAffineOpen V) (hVC : C.U₀ ⊓ C.U₁ ≤ V)
    (hx : ratPointImage x ∈ V) [Algebra k Γ(X.left, V)]
    {j : (Spec (.of Γ(X.left, V))).asOver (Spec (.of k)) ⟶ X} (hj : j.left = hV.fromSpec)
    {i : Γ(X.left, V) →ₐ[k] C.toTwoChartCurve.A}
    (hi : ∀ a, i a = X.left.presheaf.map (homOfLE hVC).op a) :
    ∃ ε : Γ(X.left, V) →ₐ[k] k⟦X⟧, discMap ht = algHomEquivSpec ε ≫ j ∧
      ∀ a, expansion ht (ofOverlap C (1 ⊗ₜ i a)) = (ε a : k⟦X⟧) := by
  have := CurveBridge.isIntegral X.hom
  have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
  have := C.nonempty_inf
  have : Nonempty V := ⟨⟨_, hx⟩⟩
  let f : Γ(X.left, V) →+* k⟦X⟧ := ht.expansion.comp (X.left.presheaf.germ V _ hx).hom
  have ho (a : Γ(X.left, V)) : ofOverlap C (1 ⊗ₜ i a) = X.left.germToFunctionField V a :=
    (congrArg (X.left.germToFunctionField (C.U₀ ⊓ C.U₁)) ((one_smul k (i a)).trans (hi a))).trans
      (X.left.presheaf.germ_res_apply (homOfLE hVC) _ _ a)
  have hf (a : Γ(X.left, V)) : expansion ht (ofOverlap C (1 ⊗ₜ i a)) = (f a : k⟦X⟧) :=
    (congrArg _ ((ho a).trans (TopCat.Presheaf.germ_stalkSpecializes_apply X.left.presheaf hx
      (genericPoint_specializes _) a).symm)).trans (ht.laurentExpansion_algebraMap _)
  let ε : Γ(X.left, V) →ₐ[k] k⟦X⟧ :=
    { f with
      commutes' c := HahnSeries.ofPowerSeries_injective (Γ := ℤ) <| (hf _).symm.trans <|
        ((expansion ht).comp ((ofOverlap C).comp
          (Algebra.TensorProduct.includeRight.comp i))).commutes c }
  exact ⟨ε, Over.OverMorphism.ext <|
    (congrArg (_ ≫ ·) (hV.fromSpecStalk_eq_fromSpecStalk hx).symm).trans <|
      (Category.assoc _ _ _).symm.trans (congrArg₂ (· ≫ ·) (Spec.map_comp _ _).symm hj.symm), hf⟩

/-- **Functions on the first chart.** -/
theorem exists_chartExpansion₀ (hx : ratPointImage x ∈ C.U₀) :
    ∃ ε : C.toTwoChartCurve.A₀ →ₐ[k] k⟦X⟧, discMap ht = algHomEquivSpec ε ≫ C.ι₀ ∧
      ∀ a, expansion ht (ofOverlap C (1 ⊗ₜ C.toTwoChartCurve.i₀ a)) = (ε a : k⟦X⟧) :=
  let _ : Algebra k Γ(X.left, C.U₀) := inferInstanceAs (Algebra k C.toTwoChartCurve.A₀)
  exists_chartExpansion ht C.isAffineOpen₀ inf_le_left hx (j := C.ι₀) rfl
    (i := C.toTwoChartCurve.i₀) fun _ ↦ rfl

/-- **Functions on the second chart.** -/
theorem exists_chartExpansion₁ (hx : ratPointImage x ∈ C.U₁) :
    ∃ ε : C.toTwoChartCurve.A₁ →ₐ[k] k⟦X⟧, discMap ht = algHomEquivSpec ε ≫ C.ι₁ ∧
      ∀ a, expansion ht (ofOverlap C (1 ⊗ₜ C.toTwoChartCurve.i₁ a)) = (ε a : k⟦X⟧) :=
  let _ : Algebra k Γ(X.left, C.U₁) := inferInstanceAs (Algebra k C.toTwoChartCurve.A₁)
  exists_chartExpansion ht C.isAffineOpen₁ inf_le_right hx (j := C.ι₁) rfl
    (i := C.toTwoChartCurve.i₁) fun _ ↦ rfl

end ClassicalLanglands
