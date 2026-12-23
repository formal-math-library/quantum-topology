import Canon.Lemmas.MainEquivalence.Torsors.CocycleNumber
import Canon.Lemmas.MainEquivalence.Torsors.MovedFrames

/-!
# Linear forms and cocycles of moved frames

Let a torus bundle on a curve be glued on two charts by a point of the torus. Linear forms on the
cohomology of the lines of the simple roots stay such forms if the point is multiplied by a dominant
cocharacter of a coordinate at a point of the curve.

## Main results

* `LanglandsStatement.TorusFrame.coboundaries_movePoint_le_ker`
* `LanglandsStatement.TorusFrame.RootCocycles.number_sub_eq_excess`: cocycles and global sections.
-/

universe u

open CategoryTheory AlgebraicGeometry Module ClassicalLanglands CurveField HopfAlgebra
open ClassicalLanglands.Picard (TwoChartCover)
open Multiplicative (ofAdd)
open SatakeTheory.MainEquivalence (IsChartCoordinate movePoint)

/-- The trivial cocharacter does not change a point of the torus. -/
theorem SatakeTheory.MainEquivalence.movePoint_zero {A Λ : Type*} [CommRing A] [AddCommGroup Λ]
    (γ : Multiplicative Λ →* A) (τ : Aˣ) : movePoint γ τ 0 = γ := by
  ext
  simp [movePoint]

namespace LanglandsStatement.TorusFrame

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H Λ ι : Type u} [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {D : CellDatum k H ι Λ (Λ →+ ℤ)}
  {b : D.P.Base}

/-- **Linear forms of a frame are forms of the moved frame.** -/
theorem coboundaries_movePoint_le_ker {P : BorelTorus k H Λ}
    {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
    {C : TwoChartCover X.hom} {γ : Multiplicative Λ →* C.toTwoChartCurve.A}
    {l : ι → Dual k C.toTwoChartCurve.A} {τ : C.toTwoChartCurve.Aˣ} (ht : IsUniformizerAt x t)
    (hτ : IsChartCoordinate C t τ)
    (hl : ∀ j, (ofPoint P C γ).coboundaries (D.P.root j) ≤ LinearMap.ker (l j))
    (hl₁ : ∀ j, l j ≠ 0 ↔ j ∈ b.support) {κ : Λ →+ ℤ}
    (hκ : ∀ i : b.support, 0 ≤ κ (D.P.root i)) (j : ι) :
    (ofPoint P C (movePoint γ τ κ)).coboundaries (D.P.root j) ≤ LinearMap.ker (l j) := by
  by_cases hj : j ∈ b.support
  · intro f hf
    exact hl j (coboundaries_movePoint_le (P := P) (γ := γ) ht hτ (hκ ⟨j, hj⟩) hf)
  · intro f _
    rw [not_not.1 (mt (hl₁ j).1 hj)]
    exact (rfl : (0 : Dual k C.toTwoChartCurve.A) f = 0)

/-- **The number of cocycles** of a frame, minus the dimensions of the global sections of the lines
of the positive roots. -/
theorem RootCocycles.number_sub_eq_excess [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) [Fintype ι]
    {P : HopfAlgebra.Pinning k H Λ} (hb : P.HasBasedRootDatum D.P b)
    {F : SchemeTorsor P.toBorelTorus.torusGroup X} {w : TorusFrame F} (c : w.RootCocycles D) :
    (c.number : ℤ) - (∑ i with 0 < b.height i,
      finrank k (LinearMap.ker (BunUnipotent.lineDifference (CommAlgCat.ofHom w.curve.i₀)
        (CommAlgCat.ofHom w.curve.i₁) (w.point (ofAdd (D.P.root i)))))) = w.excess D := by
  classical
  obtain ⟨-, R, hR⟩ := _root_.MainEquivalence.exists_rootVectors hG hb
  have hpos (i : ι) : D.P.root i ∈ P.toBorelTorus.positiveRoots ↔ 0 < b.height i := by
    rw [R.positiveRoots_eq hR]
    exact D.P.root.injective.mem_set_image
  rw [c.number_eq, excess, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finsum_eq_if, finsum_eq_if]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd ((hpos j).1 h₁) h₂
  · exact absurd ((hpos j).2 h₂) h₁
  · rfl

end LanglandsStatement.TorusFrame
