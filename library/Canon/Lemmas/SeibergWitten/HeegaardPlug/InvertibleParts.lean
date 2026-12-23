/-
Parts of the surface of a disc on which the linearised equation is invertible.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DualSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.DualUnion

/-!
# Invertible parts of the surface of a disc

If the linearised equation along the surface of a holomorphic disc and its adjoint can be solved on
finitely many parts of the surface, then also on their union.

## Main results

* `SeibergWitten.HeegaardPlug.DiscSetting.IsInvertibleOn.iUnion`
* `SeibergWitten.HeegaardPlug.DiscSetting.IsInvertibleOn.of_ofLE`
-/

open HeegaardFloer Manifold Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ a₁ b₁ t : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ} {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t} {m : ℕ}
  {G : Fin m → ℂ × ℂ → ℂ × S} {f : Fin m → ℂ → ℂ}

/-- Invertible parts of the surface of a disc are **put together**. -/
theorem DiscSetting.IsInvertibleOn.iUnion {ι' : Type*} [Fintype ι'] {E : ι' → Set (ℝ × M)}
    {K' δ' : ι' → ℝ} (hK : ∀ i, 0 ≤ K' i ∧ 0 ≤ δ' i)
    (h : ∀ i, D.IsInvertibleOn G f (E i) (K' i) (δ' i)) :
    D.IsInvertibleOn G f (⋃ i, E i) (∑ i, K' i) (∑ i, δ' i) :=
  have hS := D.isDiscSection.isCurveSetting
  ⟨.iUnion hS D.isClosed_region D.region_subset hK fun i => (h i).1, fun hd s hs =>
    .iUnion hS D.isClosed_region D.region_subset (fun i => (hs i).isTestField.1.continuous) hK
      fun i => (h i).2 hd s hs⟩

/-- Invertible parts stay so for a smaller number `t`, and for larger bounds and errors. -/
theorem DiscSetting.IsInvertibleOn.of_ofLE {t' : ℝ} (ht : t ≤ t') {E : Set (ℝ × M)}
    {K₁ K₂ δ₁ δ₂ : ℝ} (h : (D.ofLE ht).IsInvertibleOn G f E K₁ δ₁) (hK : |K₁| ≤ K₂)
    (hδ : |δ₁| ≤ δ₂) : D.IsInvertibleOn G f E K₂ δ₂ := by
  have hS := D.isDiscSection.isCurveSetting
  refine ⟨.mono (K := |K₁|) (δ := |δ₁|) hS D.region_subset ⟨h.1.eventually_mem,
    fun Z hZ hZ' hE => ?_⟩ (abs_nonneg _) hK (abs_nonneg _) hδ, fun hd s hs => ?_⟩
  · simp only [VortexSurface.IsSolvable, sq_abs]
    exact h.1.isSolvable Z hZ hZ' hE
  have h1 := h.2 hd s fun i => ⟨(hs i).isTestField, (hs i).isNormal, (hs i).mem_region,
    fun η h hη hη' hηh => ((hs i).abs_sub_le η h hη hη' hηh).trans
      (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _))⟩
  refine .mono (K := |K₁|) (δ := |δ₁|) hS D.isClosed_region D.region_subset ⟨h1.eventually_mem,
    fun Z hZ hZ' hE => ?_⟩ (abs_nonneg _) hK (abs_nonneg _) hδ
  simp only [VortexSurface.IsDualSolvable, sq_abs]
  exact h1.isDualSolvable Z hZ hZ' hE

end SeibergWitten.HeegaardPlug
