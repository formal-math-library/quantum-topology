/-
Two torsors that differ by root elements are members of one versal family.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Relations
import Canon.Lemmas.MainEquivalence.Connected.GluedTorsor
import Canon.Lemmas.MainEquivalence.Connected.NilpotentSpan
import Canon.Lemmas.MainEquivalence.Connected.VersalExtension

/-!
# Two torsors in one versal family

Let torsors on a curve under a semisimple group be glued by points of the group over the overlap
that differ by a product of root elements. They are members of a family over the affine line, and so
of a versal family over a smooth domain.

## Main results

* `HopfAlgebra.CellDatum.exists_line`: products of root elements are joined to the unit.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_versalFamily_pair`
-/

noncomputable section

open HopfAlgebra TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open Polynomial (aeval)
open SatakeTheory.CoarseFunctor

universe u

/-- **Points that differ by a product of root elements** are joined by an affine line. -/
theorem HopfAlgebra.CellDatum.exists_line {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing A] [Algebra k A] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : CellDatum k H ι X Y) {g₀ g₁ : Points k H (k ⊗[k] A)}
    (h : g₁ * g₀⁻¹ ∈ D.elementary (k ⊗[k] A)) : ∃ G : Points k H (Polynomial k ⊗[k] A),
    pointsMap k H (Algebra.TensorProduct.map (aeval (0 : k)) (AlgHom.id k A)) G = g₀ ∧
    pointsMap k H (Algebra.TensorProduct.map (aeval (1 : k)) (AlgHom.id k A)) G = g₁ := by
  let π (t : k) := Algebra.TensorProduct.map (aeval (R := k) t) (AlgHom.id k A)
  let j : k ⊗[k] A →ₐ[k] Polynomial k ⊗[k] A :=
    Algebra.TensorProduct.map (Algebra.ofId k _) (AlgHom.id k A)
  have hj (t : k) : (π t).comp j = AlgHom.id k _ :=
    Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun a ↦ by simp [π, j])
  have hg {g : Points k H (k ⊗[k] A)} (hg : g ∈ D.elementary (k ⊗[k] A)) :
      ∃ G, pointsMap k H (π 0) G = 1 ∧ pointsMap k H (π 1) G = g := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨i, r, rfl⟩ := hg
      refine ⟨D.x i (Polynomial.X ⊗ₜ 1 * j r), ?_, ?_⟩
      · rw [D.map_x, map_mul]
        simp [π, D.x_zero]
      · rw [D.map_x, map_mul, show π 1 (j r) = r from DFunLike.congr_fun (hj 1) r]
        simp [π, ← Algebra.TensorProduct.one_def]
    | one => exact ⟨1, map_one _, map_one _⟩
    | mul g g' _ _ h h' =>
      obtain ⟨G, h₀, rfl⟩ := h
      obtain ⟨G', h₀', rfl⟩ := h'
      exact ⟨G * G', by rw [map_mul, h₀, h₀', mul_one], map_mul _ _ _⟩
    | inv g _ h =>
      obtain ⟨G, h₀, rfl⟩ := h
      exact ⟨G⁻¹, by rw [map_inv, h₀, inv_one], map_inv _ _⟩
  obtain ⟨G, h₀, h₁⟩ := hg h
  have hc (t : k) : pointsMap k H (π t) (pointsMap k H j g₀) = g₀ := by
    rw [pointsMap_pointsMap_apply, hj]
    rfl
  exact ⟨G * pointsMap k H j g₀, by rw [map_mul]; exact (congrArg₂ _ h₀ (hc 0)).trans (one_mul _),
    by rw [map_mul]; exact (congrArg₂ _ h₁ (hc 1)).trans (inv_mul_cancel_right _ _)⟩

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {C : TwoChartCurve k}

/-- **Two torsors in one versal family**: torsors under a semisimple group that are glued by points
which differ by a product of root elements are members of a versal family over a smooth domain. -/
theorem exists_versalFamily_pair (hG : HopfAlgebra.IsReductive k H)
    [LieAlgebra.IsKilling k (PointDerivation k H)] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : CellDatum k H ι X Y) {T₀ T₁ : TwoChartTorsor H C k} {g₀ g₁ : Points k H (k ⊗[k] C.A)}
    (h₀ : T₀.IsGluedBy g₀) (h₁ : T₁.IsGluedBy g₁) (h : g₁ * g₀⁻¹ ∈ D.elementary (k ⊗[k] C.A)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R) (_ : Algebra.Smooth k R)
      (T : TwoChartTorsor H C R) (z₀ z₁ : R →ₐ[k] k),
      Nonempty (Hom z₀ T T₀) ∧ Nonempty (Hom z₁ T T₁) ∧ T.IsVersalFamily := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨G, hG₀, hG₁⟩ := D.exists_line h
  obtain ⟨L, hL⟩ := exists_isGluedBy G
  obtain ⟨m₀⟩ := hL.nonempty_hom_of_eq h₀ hG₀
  obtain ⟨m₁⟩ := hL.nonempty_hom_of_eq h₁ hG₁
  obtain ⟨τ, -⟩ := hL
  have : Algebra.Smooth k (Polynomial k) := ⟨inferInstance, inferInstance⟩
  obtain ⟨R, _, _, _, _, T, π, ⟨m⟩, hT⟩ := exists_isSubmersive_extension
    (verticalDerivations_le_span (L.ι₀.mapTrivialisation τ))
  exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, T, _, _, ⟨m₀.comp m⟩,
    ⟨m₁.comp m⟩, hT.isVersalFamily hμ⟩

end ClassicalLanglands.BunG.TwoChartTorsor
