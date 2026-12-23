/-
Untwisted bands read in end charts.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.MixedLemmas.Skein.EndCharts
import Canon.Lemmas.MixedLemmas.Skein.Proofs.Untwisted

/-!
# Untwisted bands in end charts

A rectangle of the thickened surface with horizontal ends is untwisted exactly when its two ends,
read in the end charts of the marked surface, are run through in opposite directions.

## Main result

* `MixedLemmas.Skein.IsEndCharts.isUntwistedBand_iff`: untwisted rectangles in end charts.
-/

open Set Skein Skein.MarkedBridge
open scoped Manifold ContDiff

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {r : ℕ}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {g : ℝ × ℝ → F × ℝ}

/-- An end chart is a local diffeomorphism. -/
theorem IsEndCharts.isLocalDiffeomorphAt (hκ : IsEndCharts o B κ) {i : Fin r} {x : F}
    (hx : x ∈ (κ i).source) : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (κ i) x :=
  ⟨{ toPartialEquiv := (κ i).toPartialEquiv
     open_source := (κ i).open_source
     open_target := (κ i).open_target
     contMDiffOn_toFun := (hκ.isSmoothChart i).1
     contMDiffOn_invFun := (hκ.isSmoothChart i).2 }, hx, fun _ _ => rfl⟩

/-- The speed of an end of a rectangle in an end chart. -/
theorem IsEndCharts.exists_pos_mul_derivWithin (hκ : IsEndCharts o B κ) (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    {i : Fin r} {t s : ℝ} (ht : t = 0 ∨ t = 1) (hs : s ∈ Icc (-1 : ℝ) 1)
    (hx : (g (t, s)).1 ∈ (κ i).source) :
    ∃ c > 0, chartSign (-HalfPlaneBand.halfPlaneOrientation).toOther (κ i (g (t, s)).1) *
      derivWithin (fun u => (κ i (g (t, u)).1).1 1) (Icc (-1) 1) s =
        c * endSpeed o.toOther g (t, s) := by
  have hp : (t, s) ∈ bandRect := mem_bandRect_end ht hs
  have hd := hκ.isLocalDiffeomorphAt hx
  have hb := TangleStack.mem_boundary_prod_real_iff.1 ((hg.boundary_iff _ hp).2 ht)
  obtain ⟨c, hc, h⟩ := exists_pos_chartSign_mul_differential o.toOther
    (-HalfPlaneBand.halfPlaneOrientation).toOther (hd.mdifferentiableAt (by simp)) hb
    ((hd.isBoundaryPoint_iff (by simp)).1 hb)
    ((o.preservesAt_iff_other _ _ _).1 (hκ.preservesAt i _ hx))
  refine ⟨c, hc, ?_⟩
  rw [endSpeed, ← h _ (bandAcross_end hg hh hp ht).1]
  congr 1
  set f : ℝ → EuclideanHalfSpace 2 := fun u => κ i (g (t, u)).1
  have h1 : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => ((t, u) : ℝ × ℝ)) (Icc (-1) 1) s
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    ((hasFDerivAt_const t s).prodMk (hasFDerivAt_id s)).hasMFDerivAt.hasMFDerivWithinAt
  have h2 := ((hg.smooth.mdifferentiableOn (by simp)) _ hp).hasMFDerivWithinAt.comp s h1
    fun u hu => mem_bandRect_end ht hu
  have h3 := (hd.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt s
    ((hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ)) (g (t, s))).comp_hasMFDerivWithinAt s h2)
  have h4 := h3.2
  simp only [mfld_simps] at h4
  have h5 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt s
    h4).hasDerivWithinAt
  exact h5.derivWithin (uniqueDiffOn_Icc (by norm_num) s hs)

variable [T2Space F]

/-- **Untwisted rectangles in end charts.**  A rectangle with horizontal ends is untwisted exactly
when its ends run in opposite directions along the boundary, read at any point of each end in an
end chart. -/
theorem IsEndCharts.isUntwistedBand_iff (hκ : IsEndCharts o B κ) (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    {i₀ i₁ : Fin r} {s₀ s₁ : ℝ} (h₀ : s₀ ∈ Icc (-1 : ℝ) 1) (h₁ : s₁ ∈ Icc (-1 : ℝ) 1)
    (hx₀ : (g (0, s₀)).1 ∈ (κ i₀).source) (hx₁ : (g (1, s₁)).1 ∈ (κ i₁).source) :
    IsUntwistedBand (𝓡∂ 2) g ↔
      derivWithin (fun s => (κ i₀ (g (0, s)).1).1 1) (Icc (-1) 1) s₀ *
        derivWithin (fun s => (κ i₁ (g (1, s)).1).1 1) (Icc (-1) 1) s₁ < 0 := by
  obtain ⟨c₀, hc₀, e₀⟩ := hκ.exists_pos_mul_derivWithin hg hh (.inl rfl) h₀ hx₀
  obtain ⟨c₁, hc₁, e₁⟩ := hκ.exists_pos_mul_derivWithin hg hh (.inr rfl) h₁ hx₁
  set χ := chartSign (-HalfPlaneBand.halfPlaneOrientation).toOther (κ i₀ (g (0, s₀)).1)
  change χ * _ = _ at e₁
  have hχ : χ * χ = 1 := chartSign_mul_self _ _
  set d₀ := derivWithin (fun s => (κ i₀ (g (0, s)).1).1 1) (Icc (-1) 1) s₀
  set d₁ := derivWithin (fun s => (κ i₁ (g (1, s)).1).1 1) (Icc (-1) 1) s₁
  have e : d₀ * d₁ = c₀ * c₁ *
      (endSpeed o.toOther g (0, s₀) * endSpeed o.toOther g (1, s₁)) := by
    linear_combination (-(d₀ * d₁)) * hχ + χ * d₁ * e₀ + c₀ * endSpeed o.toOther g (0, s₀) * e₁
  rw [isUntwistedBand_iff_endSpeed_mul_neg o.toOther hg hh h₀ h₁, e]
  exact (smul_neg_iff_of_pos_left (mul_pos hc₀ hc₁)).symm

end MixedLemmas.Skein
