/-
Frames of the contact planes over a closed set.
-/
import Canon.Lemmas.Manifold.VectorFieldThrough
import Canon.Lemmas.Manifold3.GrayStability
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.ReebField
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Frames of the contact planes

On a closed contact manifold a smooth vector field in the contact planes that has no zero on a
closed set is completed there to a positive frame of the planes by a second smooth field.

## Main results

* `Manifold3.exists_second_field`: the second field.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold3

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {ψ : (x : M) → TangentSpace (𝓡 3) x}

/-- **A second field in the contact planes**: a smooth field in the planes without zeros on a closed
set is completed there to a positive frame by another smooth field in the planes. -/
theorem exists_second_field [T2Space M] [CompactSpace M] (hα : IsContactForm o α)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    {C : Set M} (hC : IsClosed C) (hψC : ∀ x ∈ C, α x ![ψ x] = 0 ∧ ψ x ≠ 0) :
    ∃ X : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) ∧
        (∀ x, α x ![X x] = 0) ∧ ∀ x ∈ C, 0 < Manifold.extDeriv (𝓡 3) α x ![ψ x, X x] := by
  have hd := hα.1.extDeriv
  obtain ⟨R, hR, hR1, -⟩ := FurtherProofs.ContactClass.exists_reebField hα
  let t : (x : M) → Set (TangentSpace (𝓡 3) x) := fun x =>
    {w | α x ![w] = 0 ∧ (x ∈ C → 0 < Manifold.extDeriv (𝓡 3) α x ![ψ x, w])}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x v hv w hw a b ha hb hab
    obtain ⟨A, B, hA, hB, -⟩ :=
      ContactOpenBook.exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
    simp only [t, mem_ofPred_eq, hA, hB, map_add, map_smul, smul_eq_mul] at hv hw ⊢
    refine ⟨by rw [hv.1, hw.1, mul_zero, mul_zero, add_zero], fun hx => ?_⟩
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      rw [hab, zero_mul, zero_add, one_mul]
      exact hw.2 hx
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hv.2 hx)) (mul_nonneg hb (hw.2 hx).le)
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ s : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle (𝓡 3) M)) U ∧
        ∀ y ∈ U, s y ∈ t y := by
    intro x₀
    by_cases hx₀ : x₀ ∈ C
    · obtain ⟨w, hw, hw0⟩ : ∃ w, α x₀ ![w] = 0 ∧
          0 < Manifold.extDeriv (𝓡 3) α x₀ ![ψ x₀, w] := by
        obtain ⟨A, B, hA, hB, -⟩ :=
          ContactOpenBook.exists_linear_bilinear (α x₀) (Manifold.extDeriv (𝓡 3) α x₀)
        obtain ⟨w, hw, hw0⟩ : ∃ w, α x₀ ![w] = 0 ∧
            Manifold.extDeriv (𝓡 3) α x₀ ![ψ x₀, w] ≠ 0 := by
          by_contra! h
          exact (hψC x₀ hx₀).2 ((nondegenerate_of_isContactForm hα x₀).2 _ (hψC x₀ hx₀).1 h)
        rcases hw0.lt_or_gt with h | h
        · refine ⟨-w, ?_, ?_⟩
          · rw [hA, map_neg, ← hA, hw, neg_zero]
          · rw [hB, map_neg, ← hB]
            exact neg_pos.2 h
        · exact ⟨w, hw, h⟩
      obtain ⟨W, hW, rfl⟩ := Manifold.exists_contMDiff_vectorField_apply_eq x₀ w
      have hs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x =>
          (⟨x, W x - α x ![W x] • R x⟩ : TangentBundle (𝓡 3) M) :=
        hW.sub_section ((hα.1.contMDiff_apply_vectorField hW).smul_section hR)
      have hker : ∀ x, α x ![W x - α x ![W x] • R x] = 0 := fun x => by
        obtain ⟨A, -, hA, -, -⟩ :=
          ContactOpenBook.exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
        have h := hR1 x
        simp only [hA] at h ⊢
        rw [map_sub, map_smul, h, smul_eq_mul, mul_one, sub_self]
      have hpos := (hd.contMDiff_apply_vectorFields hψ hs).continuous
      refine ⟨_, (isOpen_lt continuous_const hpos).mem_nhds ?_, _, hs.contMDiffOn,
        fun y hy => ⟨hker y, fun _ => hy⟩⟩
      obtain ⟨A, B, hA, hB, -⟩ :=
        ContactOpenBook.exists_linear_bilinear (α x₀) (Manifold.extDeriv (𝓡 3) α x₀)
      rwa [mem_ofPred_eq, hw, hB, map_sub, map_smul, zero_smul, sub_zero, ← hB]
    · refine ⟨Cᶜ, hC.isOpen_compl.mem_nhds hx₀, fun _ => 0,
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) (M := M))).contMDiffOn,
        fun y hy => ⟨?_, fun h => absurd h hy⟩⟩
      obtain ⟨A, -, hA, -, -⟩ :=
        ContactOpenBook.exists_linear_bilinear (α y) (Manifold.extDeriv (𝓡 3) α y)
      rw [hA, map_zero]
  obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3)
    (TangentSpace (𝓡 3)) (n := ⊤) t ht hloc
  exact ⟨X, X.contMDiff, fun x => (hX x).1, fun x hx => (hX x).2 hx⟩

end Manifold3
