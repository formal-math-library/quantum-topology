import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.SimplePoleSpan
import Canon.Lemmas.MainEquivalence.Higgs.FieldExpansions
import Canon.Lemmas.MainEquivalence.Torsors.RationalPlaces

/-!
# Rational points of a curve over an extension of the ground field

Let `L` be an algebraically closed extension of the ground field `k` of a curve.  The points of the
curve over `k` give infinitely many places of the function field over `L`.

## Main results

* `ClassicalLanglands.infinite_setOf_fieldExpansion`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet
open CurveField LaurentSeries TensorProduct
open ClassicalLanglands.FunctionField (expansion ofOverlap)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open scoped PowerSeries

namespace ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {L F : Type u} [Field L] [Algebra k L] [Field F] [Algebra L F]
  {ψ : L ⊗[k] C.toTwoChartCurve.A →ₐ[L] F}

/-- Rational functions over the ground field are regular at the place if they are regular at the
point. -/
theorem div_mem_ring_iff_of_fieldExpansion {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t} {ε : F →ₐ[L] L⸨X⸩}
    (hε : ∀ a, ε (ψ (1 ⊗ₜ a)) =
      mapCoeffAlgHom (Algebra.ofId k L) (expansion ht (ofOverlap C (1 ⊗ₜ a)))) {P : Place L F}
    (hP : ∀ f, f ∈ P.ring ↔ ∃ g : L⟦X⟧, (g : L⸨X⸩) = ε f) (a b : C.toTwoChartCurve.A) :
    ψ (1 ⊗ₜ a) / ψ (1 ⊗ₜ b) ∈ P.ring ↔
      ofOverlap C (1 ⊗ₜ a) / ofOverlap C (1 ⊗ₜ b) ∈ (FunctionField.place x).ring := by
  rw [hP, map_div₀, hε, hε, ← map_div₀, ← map_div₀, mem_place_ring_iff ht]
  exact (mem_range_algebraMap_iff (x := mapCoeffAlgHom (Algebra.ofId k L) (expansion ht
    (ofOverlap C (1 ⊗ₜ a) / ofOverlap C (1 ⊗ₜ b))))).trans
    (forall₂_congr fun n _ ↦ map_eq_zero (algebraMap k L))

/-- **The places of the points over the ground field** are infinitely many. -/
theorem infinite_setOf_fieldExpansion [IsAlgClosed L] [IsCurveField L F]
    (hψ : TwoChartCurve.IsFunctionField ψ) :
    {P : Place L F | ∃ (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (t : X.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t) (ε : F →ₐ[L] L⸨X⸩)
      (π : F), (∀ a, ε (ψ (1 ⊗ₜ a)) =
        mapCoeffAlgHom (Algebra.ofId k L) (expansion ht (ofOverlap C (1 ⊗ₜ a)))) ∧
      ε π = HahnSeries.single 1 1 ∧ ord P π = 1 ∧
      ∀ f, f ∈ P.ring ↔ ∃ g : L⟦X⟧, (g : L⸨X⸩) = ε f}.Infinite := by
  have h (y : Place k (FunctionField X)) : ∃ (P : Place L F)
      (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (t : X.left.presheaf.stalk (ratPointImage x))
      (ht : IsUniformizerAt x t) (ε : F →ₐ[L] L⸨X⸩) (π : F), FunctionField.place x = y ∧
        (∀ a, ε (ψ (1 ⊗ₜ a)) =
          mapCoeffAlgHom (Algebra.ofId k L) (expansion ht (ofOverlap C (1 ⊗ₜ a)))) ∧
        ε π = HahnSeries.single 1 1 ∧ ord P π = 1 ∧
        ∀ f, f ∈ P.ring ↔ ∃ g : L⟦X⟧, (g : L⸨X⸩) = ε f := by
    obtain ⟨x, hx⟩ := FunctionField.exists_place_eq y
    have := CurveBridge.isIntegral X.hom
    have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
    obtain ⟨t, ht⟩ := exists_isUniformizerAt x
    obtain ⟨ε, hε⟩ := exists_fieldExpansion ht hψ
    obtain ⟨π, hπ⟩ := exists_fieldExpansion_eq hε
    obtain ⟨P, hPπ, hP⟩ := exists_place_of_expansion (e := (ε : F →+* L⸨X⸩)) (fun c ↦
      (ε.commutes c).trans
        ((HahnSeries.algebraMap_apply' _ _).trans (HahnSeries.ofPowerSeries_C c))) hπ
    exact ⟨P, x, t, ht, ε, π, hx, hε, hπ, hPπ, hP⟩
  choose P x t ht ε π hx hε hπ hPπ hP using h
  have := infinite_place (k := k) (K := FunctionField X)
  refine Set.infinite_of_injective_forall_mem (f := P) (fun y z hyz ↦ ?_)
    fun y ↦ ⟨x y, t y, ht y, ε y, π y, hε y, hπ y, hPπ y, hP y⟩
  refine CurveBridge.place_ext (SetLike.ext fun f ↦ ?_)
  obtain ⟨a, b, rfl⟩ :=
    (SatakeTheory.MainEquivalence.isFunctionField_ofOverlap C).exists_eq_div f
  have hl (a : k ⊗[k] C.toTwoChartCurve.A) : 1 ⊗ₜ TensorProduct.lid k _ a = a :=
    (TensorProduct.lid k _).symm_apply_apply a
  have h (y) := div_mem_ring_iff_of_fieldExpansion (hε y) (hP y) (TensorProduct.lid k _ a)
    (TensorProduct.lid k _ b)
  simp only [hl, hx] at h
  rw [← h, ← h, hyz]

end ClassicalLanglands
