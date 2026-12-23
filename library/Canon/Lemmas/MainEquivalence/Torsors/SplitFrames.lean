import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.SimpleVertex
import Canon.Lemmas.MainEquivalence.Torsors.FormExpansions
import Canon.MainEquivalence.SplitCovector

/-!
# The covector of a split pair near a point

Let `p` be a split pair on a curve with its covector `ξ`. In an adapted frame on the disc at a point
the covector is a sum of residues. The orders of the coefficients at the simple roots are the zeros
of `p`, so the covector stays regular when the bundle is changed by a translation that keeps the
zeros effective.

## Main results

* `SatakeTheory.MainEquivalence.IsAdapted.exists_coeff`: the values of the covector of a split pair.
* `SatakeTheory.MainEquivalence.IsAdapted.loopForm_tpow_integral`: translations that keep the zeros
  effective.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet DerivedGeometry DerivedGeometry.ClassicalPrestack
  ClassicalLanglands LanglandsStatement HopfAlgebra CurveField KaehlerDifferential Opposite
open CategoryTheory.MonoidalCategory CartesianMonoidalCategory
open Multiplicative (ofAdd)
open scoped PowerSeries LaurentSeries

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type*}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) [Fintype ι]

/-- Translations on the coordinates of tangent vectors. -/
theorem tangentAdjoint_tpow_bigCellTangent (y : Y) (c : X →+ k⸨X⸩) (a : ι → k⸨X⸩) :
    tangentAdjoint (D.tpow (ofAdd y)) (bigCellTangent D.isRootHom (c, a)) =
      bigCellTangent D.isRootHom
        (c, fun i => HahnSeries.single (D.P.toLinearMap (D.P.root i) y) 1 * a i) := by
  refine (tangentAdjoint_torusPoint_bigCellTangent D.isRootHom _ c a).trans ?_
  simp only [← LaurentSeries.coe_unitT_zpow]
  rfl

end HopfAlgebra.CellDatum

/-- The pair with another divisor at one place. -/
def CurveField.SplitPair.addSingle {k K M ι : Type*} [Field k] [Field K] [Algebra k K]
    [IsAlgClosed k] [CharZero k] [IsCurveField k K] [AddCommGroup M] {α : ι → M}
    (p : SplitPair k K α) (y : Place k K) (l : M →+ ℤ) (h : ∀ i, 0 ≤ p.zeros i y + l (α i)) :
    SplitPair k K α where
  divisor := p.divisor + .single y l
  form := p.form
  form_ne_zero := p.form_ne_zero
  nonneg i z := by
    rw [Finsupp.add_apply, AddMonoidHom.add_apply, ← add_assoc]
    by_cases hz : z = y
    · subst hz
      rw [Finsupp.single_eq_same]
      exact h i
    · rw [Finsupp.single_eq_of_ne hz, AddMonoidHom.zero_apply, add_zero]
      exact p.nonneg i z

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  {ι Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y] [Fintype ι] {D : CellDatum k H ι Λ Y}
  [IsAlgClosed k]
  {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}
  {s : RationalFrame X ⟨.of k k, T⟩} {ht : IsUniformizerAt x t} {r : DiscFrame ht ⟨.of k k, T⟩}
  {η : ι → Ω[FunctionField X⁄k]}

/-- **The values of a covector in an adapted frame**, after a translation. -/
theorem IsAdapted.exists_loopForm_eq {d : Place k (FunctionField X) →₀ (Λ →+ ℤ)}
    (h : IsAdapted D ⊥ d η ξ s r) : ∃ f : ι → FunctionField X,
      (∀ i, f i • KaehlerDifferential.D k (FunctionField X) (FunctionField.ofGerm t) = η i) ∧
      ∀ (y : Y) (c : Λ →+ k⸨X⸩) (a : ι → k⸨X⸩),
        loopForm r ξ (tangentAdjoint (D.tpow (ofAdd y)) (bigCellTangent D.isRootHom (c, a))) =
          ∑ i, (a i * (HahnSeries.single (D.P.toLinearMap (D.P.root i) y -
            d (FunctionField.place x) (D.P.root i)) 1 *
              FunctionField.expansion ht (f i))).coeff (-1) := by
  obtain ⟨u, z, f, hu, hz, hf, -, h⟩ := h
  obtain rfl : u = 1 := hu
  refine ⟨f, hf, fun y c a => ?_⟩
  have h₁ := h c fun i => HahnSeries.single (D.P.toLinearMap (D.P.root i) (y - z)) 1 * a i
  rw [one_mul, ← D.tangentAdjoint_tpow_bigCellTangent, ← LinearMap.comp_apply, ← tangentAdjoint_mul,
    ← map_mul, ← ofAdd_add, add_sub_cancel] at h₁
  rw [h₁]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, hz]
  ring_nf

variable [CharZero k] {b : D.P.Base}

/-- **The values of the covector of a split pair**: the orders of the coefficients are the zeros. -/
theorem IsAdapted.exists_coeff {p : RootPair X D b} (h : IsAdapted D ⊥ p.divisor η ξ s r)
    (hη : ∀ i : b.support, η i = p.form i) (hη' : ∀ i ∉ b.support, η i = 0) :
    ∃ g : Y → ι → k⸨X⸩,
      (∀ y c a, loopForm r ξ (tangentAdjoint (D.tpow (ofAdd y)) (bigCellTangent D.isRootHom (c, a)))
        = ∑ i, (a i * g y i).coeff (-1)) ∧
      (∀ y, ∀ i ∉ b.support, g y i = 0) ∧ ∀ y (i : b.support), g y i ≠ 0 ∧ (g y i).order =
        p.zeros i (FunctionField.place x) + D.P.toLinearMap (D.P.root i) y := by
  obtain ⟨f, hf, h⟩ := h.exists_loopForm_eq
  refine ⟨_, h, fun y i hi => ?_, fun y i => ?_⟩
  · have h₁ := hf i
    rw [hη' i hi, smul_eq_zero_iff_left (D_ne_zero_of_ord_eq_one _ (FunctionField.ord_ofGerm ht))]
      at h₁
    simp [h₁]
  · have h₀ := p.form_ne_zero i
    rw [← hη, ← hf] at h₀
    have h₁ := left_ne_zero_of_smul h₀
    have h₂ : FunctionField.expansion ht (f i) ≠ 0 := (map_ne_zero _).2 h₁
    have h₃ : (HahnSeries.single (D.P.toLinearMap (D.P.root i) y -
        p.divisor (FunctionField.place x) (D.P.root i)) 1 : k⸨X⸩) ≠ 0 :=
      HahnSeries.single_ne_zero one_ne_zero
    refine ⟨mul_ne_zero h₃ h₂, ?_⟩
    rw [HahnSeries.order_mul h₃ h₂, HahnSeries.order_single one_ne_zero, SplitPair.zeros, ← hη,
      ← hf, formDivisor_apply, FunctionField.formOrder_smul_D ht h₁, map_neg]
    ring

/-- A covector stays regular after a translation that keeps the zeros of its pair effective. -/
theorem IsAdapted.loopForm_tpow_integral {p : RootPair X D b} (h : IsAdapted D ⊥ p.divisor η ξ s r)
    (hη : ∀ i : b.support, η i = p.form i) (hη' : ∀ i ∉ b.support, η i = 0) {y : Y}
    (hy : ∀ i : b.support, 0 ≤ p.zeros i (FunctionField.place x) + D.P.toLinearMap (D.P.root i) y)
    (v : tangentSpace k H k⟦X⟧) :
    loopForm r ξ (tangentAdjoint (D.tpow (ofAdd y)) (integral v)) = 0 := by
  obtain ⟨g, hg, hg₀, hg₁⟩ := h.exists_coeff hη hη'
  obtain ⟨c, a, rfl⟩ := D.exists_bigCellTangent_eq v
  rw [integral, tangentMap_bigCellTangent, hg]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ b.support
  · have h₁ := LaurentSeries.degreeGE_anti ((hy ⟨i, hi⟩).trans_eq (hg₁ y ⟨i, hi⟩).2.symm)
      (LaurentSeries.mem_degreeGE_order (g y i))
    have h₂ := LaurentSeries.mem_degreeGE_zero_iff.2 ⟨a i, rfl⟩
    exact LaurentSeries.mul_mem_degreeGE h₂ h₁ (-1) (by norm_num)
  · rw [hg₀ y i hi, mul_zero, HahnSeries.coeff_zero]

/-- A frame on a disc is **adapted to a covector and its split pair**. -/
def IsSplitFrame (p : RootPair X D b)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H)))
    (r : DiscFrame ht ⟨.of k k, T⟩) : Prop :=
  ∃ (s : RationalFrame X ⟨.of k k, T⟩) (η : ι → Ω[FunctionField X⁄k]),
    (∀ i : b.support, η i = p.form i) ∧ (∀ i ∉ b.support, η i = 0) ∧
    (∀ (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (t : X.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t),
      ∃ r : DiscFrame ht ⟨.of k k, T⟩, IsAdapted D ⊥ p.divisor η ξ s r) ∧
    IsAdapted D ⊥ p.divisor η ξ s r

/-- The covector of a split pair has adapted frames. -/
theorem IsSplitCovector.exists_isSplitFrame {p : RootPair X D b} (h : IsSplitCovector p ξ)
    (ht : IsUniformizerAt x t) : ∃ r : DiscFrame ht ⟨.of k k, T⟩, IsSplitFrame p ξ r := by
  obtain ⟨s, η, hη, hη', hs⟩ := h
  obtain ⟨r, hr⟩ := hs x t ht
  exact ⟨r, s, η, hη, hη', hs, hr⟩

end SatakeTheory.MainEquivalence

end
