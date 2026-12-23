/-
The adjoint of the linearised equation on a cover of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveProducts
import Canon.Lemmas.SeibergWitten.VortexSurface.NearlyDualSolvable
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableCover

/-!
# The adjoint equation on a cover of a curve

If the adjoint of the linearised equation of a holomorphic curve can nearly be solved on finitely
many parts that cover a part of the curve, then it can nearly be solved there.

## Main results

* `SeibergWitten.VortexSurface.curveIntegral_sum`: the integral over the curve of a sum.
* `SeibergWitten.VortexSurface.isNearlyDualSolvable_of_cover`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ],
    ‖h‖ ≤ C * (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))

omit [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [MeasurableSpace Y]
  [BorelSpace Y] in
/-- The product of two spinors one of which is zero off a part of the curve. -/
theorem isCurveFunction_inner {Z : Set (ℝ × Y)} (hZ : IsClosed Z) (hZΩ : Z ⊆ Ω)
    {x η : ℝ → Y → ℍ[ℝ]} (hx : Continuous fun p : ℝ × Y => x p.1 p.2) (hη : IsCompactPath η)
    (h : ∀ t y, σ t y = 0 → (t, y) ∉ Z → x t y = 0 ∨ η t y = 0) :
    IsCurveFunction σ Ω fun t y => ⟪x t y, η t y⟫ := by
  have h1 : IsCompactPath fun t y => ⟪x t y, η t y⟫ :=
    hη.of_eq_zero (hx.inner hη.1) fun t y h => by rw [h, inner_zero_right]
  refine ⟨h1.1, h1.2, (closure_minimal (fun p hp => ?_) hZ).trans hZΩ⟩
  by_contra h2
  obtain h3 | h3 := h _ _ hp.1 h2 <;> exact hp.2 (by simp [h3])

omit [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [MeasurableSpace Y]
  [BorelSpace Y] in
/-- The defect of an adjoint is a function on the curve. -/
theorem isCurveFunction_inner_sub {Z : Set (ℝ × Y)} (hZ : IsClosed Z) (hZΩ : Z ⊆ Ω)
    {x η w w' : ℝ → Y → ℍ[ℝ]} (hx : Continuous fun p : ℝ × Y => x p.1 p.2) (hη : IsCompactPath η)
    (hw : Continuous fun p : ℝ × Y => w p.1 p.2) (hw' : IsCompactPath w')
    (h : ∀ t y, σ t y = 0 → (t, y) ∉ Z → (x t y = 0 ∨ η t y = 0) ∧ w t y = 0) :
    IsCurveFunction σ Ω fun t y => ⟪x t y, η t y⟫ - ⟪w t y, w' t y⟫ := by
  have h1 := isCurveFunction_inner hZ hZΩ hx hη fun t y h0 hy => (h t y h0 hy).1
  have h2 := isCurveFunction_inner hZ hZΩ hw hw' fun t y h0 hy => .inl (h t y h0 hy).2
  exact h1.of_eq_zero h2 (h1.1.sub h2.1) fun t y h h' => by rw [h, h', sub_zero]

include hn hn1 hv hvl hv1 hσ hd hc

/-- The integral over the curve of a sum of functions of both signs. -/
theorem curveIntegral_sum {ι : Type*} [Fintype ι] {f : ι → ℝ → Y → ℝ}
    (hf : ∀ j, IsCurveFunction σ Ω (f j)) {g : ℝ → Y → ℝ}
    (hg : ∀ t y, σ t y = 0 → g t y = ∑ j, f j t y) :
    curveIntegral e σ foot g = ∑ j, curveIntegral e σ foot (f j) := by
  have h (j : ι) := (hf j).tendsto_curveIntegral hn hn1 hv hvl hv1 hσ hd hc
  refine ((tendsto_finsetSum Finset.univ fun j _ => (h j).2).congr' ?_).limUnder_eq
  have hd0 := hd.pos
  filter_upwards [Ioo_mem_nhdsGT (show 0 < d / 3 by positivity)] with r hr
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun j _ => (h j).1 r hr.2.le]
  congr 1
  refine setIntegral_congr_fun (measurableSet_lt hσ.contMDiff.continuous.norm.measurable
    measurable_const) fun p (hp : ‖σ p.1 p.2‖ < r) => ?_
  exact (hg _ _ (hd.eq_zero p (by linarith [hr.2]))).symm

/-- **Adjoint equations on a cover** of the curve. -/
theorem isNearlyDualSolvable_of_cover {ι : Type*} [Fintype ι] {Ω₀ Z : Set (ℝ × Y)}
    {Z₀ Z' : ι → Set (ℝ × Y)} {χ : ι → ℝ × Y → ℝ}
    (hZ : ∀ j, IsClosed (Z₀ j) ∧ IsClosed (Z' j) ∧ Z' j ⊆ interior Ω)
    (hχ : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (χ j) ∧ ∀ p, χ j p ∈ Icc (0 : ℝ) 1)
    (hχZ : ∀ p ∈ Z, σ p.1 p.2 = 0 → ∑ j, χ j p = 1 ∧ ∀ j, χ j p ≠ 0 → p ∈ Z₀ j)
    (hZΩ : IsClosed Z ∧ Z ⊆ interior Ω) {K δ : ι → ℝ} {S : ι → Set (ℝ → Y → ℍ[ℝ])}
    (hK : ∀ j, 0 ≤ K j)
    (hS : ∀ j, ∀ s ∈ S j, IsTestField univ s ∧ ∀ t y, σ t y = 0 → s t y ≠ 0 → (t, y) ∈ Z' j)
    (h : ∀ j, IsNearlyDualSolvable he u v σ P B d foot Ω₀ (curveRegion σ d foot (Z₀ j))
      (curveRegion σ d foot (Z' j)) (K j) (δ j) (S j)) :
    IsNearlyDualSolvable he u v σ P B d foot Ω₀ (curveRegion σ d foot Z)
      (curveRegion σ d foot (⋃ j, Z' j)) (∑ j, K j) (∑ j, δ j)
        {s | ∃ f : ι → ℝ → Y → ℍ[ℝ], (∀ j, f j ∈ S j) ∧ ∀ t y, s t y = ∑ j, f j t y} := by
  intro g hg hgs hgv hg1
  have hgZ (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : g t y ≠ 0) : (t, y) ∈ Z :=
    mem_of_isTestField_spread hd hgs h0 hy
  have hgj (j : ι) := isTestField_cutoff hn hn1 hv hvl hv1 hσ hd hc hZΩ (hZ j).1 (hχ j).1 (hχ j).2
    (fun p hp h0 => (hχZ p hp h0).2 j) hg hgs
  have hw (j : ι) := h j (fun t y => χ j (t, y) • g t y) (hgj j).1 (hgj j).2.1
    (fun t y => by rw [mul_smul_comm, hgv, smul_mul_assoc]) ((hgj j).2.2.trans hg1)
  choose s hs w h1 h2 h3 h4 h5 using hw
  have hwZ (j : ι) (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : w j t y ≠ 0) : (t, y) ∈ Z' j :=
    mem_of_isTestField_spread hd (h2 j) h0 hy
  have hZ' : IsClosed (⋃ j, Z' j) := isClosed_iUnion_of_finite fun j => (hZ j).2.1
  have hZ'Ω : ⋃ j, Z' j ⊆ Ω := iUnion_subset fun j => (hZ j).2.2.trans interior_subset
  refine ⟨fun t y => ∑ j, s j t y, ⟨s, hs, fun _ _ => rfl⟩, fun t y => ∑ j, w j t y, .sum h1, ?_,
    fun t y h0 a b ha hb => ?_, ?_, fun η w' e1 e2 e3 e4 e5 => ?_⟩
  · have h8 : spread σ d foot (fun t y => ∑ j, w j t y) =
        fun t y => ∑ j, spread σ d foot (w j) t y := by
      funext t y
      simp only [spread, Finset.smul_sum]
    rw [h8]
    exact .sum fun j => ⟨(h2 j).1, (h2 j).2.1,
      (h2 j).2.2.trans fun p hp hpd => mem_iUnion.2 ⟨j, hp hpd⟩⟩
  · rw [sum_inner]
    exact Finset.sum_eq_zero fun j _ => h3 j t y h0 a b ha hb
  · refine (Real.sqrt_le_left (Finset.sum_nonneg fun j _ => hK j)).1 ?_
    exact (sqrt_curveIntegral_le_sum hn hn1 hv hvl hv1 hσ hd hc hZ' hZ'Ω
      (fun j => (h1 j).isCompactPath) (IsTestField.sum h1).isCompactPath
        (fun j t y h0 hy => mem_iUnion.2 ⟨j, hwZ j t y h0 hy⟩) fun t y _ => norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => (Real.sqrt_le_left (hK j)).2 (h4 j))
  · have h6 (j : ι) : IsCurveFunction σ Ω fun t y =>
        ⟪χ j (t, y) • g t y + s j t y, η t y⟫ - ⟪w j t y, w' t y⟫ := by
      refine isCurveFunction_inner_sub (hZΩ.1.union (hZ j).2.1)
        ((union_subset hZΩ.2 (hZ j).2.2).trans interior_subset)
        (x := fun t y => χ j (t, y) • g t y + s j t y)
        ((hgj j).1.1.continuous.add (hS j _ (hs j)).1.1.continuous) e1.isCompactPath
        (h1 j).1.continuous e4.isCompactPath fun t y h0 hp => ?_
      rw [mem_union, not_or] at hp
      rw [not_imp_comm.1 (hgZ t y h0) hp.1, not_imp_comm.1 ((hS j _ (hs j)).2 t y h0) hp.2,
        not_imp_comm.1 (hwZ j t y h0) hp.2, smul_zero, add_zero]
      exact ⟨.inl rfl, rfl⟩
    rw [curveIntegral_sum hn hn1 hv hvl hv1 hσ hd hc h6 fun t y h0 => ?_, Finset.sum_mul]
    · exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => h5 j η w' e1 e2 e3 e4 e5)
    · have h8 : g t y = ∑ j, χ j (t, y) • g t y := by
        by_cases hy : g t y = 0
        · simp [hy]
        · rw [← Finset.sum_smul, (hχZ _ (hgZ t y h0 hy) h0).1, one_smul]
      beta_reduce
      conv_lhs => rw [h8, ← Finset.sum_add_distrib, sum_inner, sum_inner, ← Finset.sum_sub_distrib]

end SeibergWitten.VortexSurface
