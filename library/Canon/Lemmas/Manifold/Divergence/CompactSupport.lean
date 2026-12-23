/-
The divergence theorem for a frame on a manifold that need not be σ-compact.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.WeakFrameBilinear

/-!
# The divergence theorem for functions with compact support

A function with compact support is a finite sum of functions with support in charts, so the
divergence theorem for a frame needs no countability of the manifold.

## Main results

* `Manifold.integral_frameDeriv_add_frameDivergence_smul_of_hasCompactSupport`: the divergence
  theorem.
* `Manifold.integral_frameDeriv_mul_sub`: Stokes' formula for `du ∧ dw` on a surface.
-/

open MeasureTheory Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M]

/-- **The divergence theorem for a frame** on a Hausdorff manifold that need not be σ-compact. -/
theorem integral_frameDeriv_add_frameDivergence_smul_of_hasCompactSupport {ι : Type*} [Fintype ι]
    {e : ι → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ) (i : ι)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {h : M → V} (hh : ContMDiff I 𝓘(ℝ, V) 1 h)
    (hc : HasCompactSupport h) :
    ∫ x, (frameDeriv e i h x + frameDivergence he i x • h x) ∂frameVolume e = 0 := by
  set Λ : (M → V) → V := fun h =>
    ∫ x, (frameDeriv e i h x + frameDivergence he i x • h x) ∂frameVolume e with hΛ
  obtain ⟨φ, -, h1, h2⟩ : ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 φ ∧ (∀ x ∈ tsupport h, φ x = 1) ∧
      ∀ h : M → V, ContMDiff I 𝓘(ℝ, V) 1 h → HasCompactSupport h → Λ (fun x => φ x • h x) = 0 := by
    refine IsCompact.induction_on (p := fun s => ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 φ ∧
      (∀ x ∈ s, φ x = 1) ∧ ∀ h : M → V, ContMDiff I 𝓘(ℝ, V) 1 h → HasCompactSupport h →
        Λ (fun x => φ x • h x) = 0) hc ?_ ?_ ?_ ?_
    · refine ⟨fun _ => 0, contMDiff_const, fun _ hx => hx.elim, fun h _ _ => ?_⟩
      simp [hΛ, frameDeriv_fun_const]
    · exact fun s t hst ⟨φ, h1, h2, h3⟩ => ⟨φ, h1, fun x hx => h2 x (hst hx), h3⟩
    · rintro s t ⟨φ, h1, h2, h3⟩ ⟨ψ, g1, g2, g3⟩
      have h4 : ContMDiff I 𝓘(ℝ) 1 fun x => 1 - φ x := contMDiff_const.sub h1
      refine ⟨fun x => φ x + ψ x * (1 - φ x), h1.add (g1.mul h4), fun x hx => ?_, fun h hh hc => ?_⟩
      · obtain hx | hx := hx
        · simp [h2 x hx]
        · simp [g2 x hx]
      · have k1 : ContMDiff I 𝓘(ℝ, V) 1 fun x => (1 - φ x) • h x := h4.smul hh
        have k2 : ContMDiff I 𝓘(ℝ, V) 1 fun x => ψ x • (1 - φ x) • h x := g1.smul k1
        have k3 : ContMDiff I 𝓘(ℝ, V) 1 fun x => φ x • h x := h1.smul hh
        have k4 : HasCompactSupport fun x => (1 - φ x) • h x := hc.smul_left
        refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) ((integral_add
          (integrable_frameDeriv_add_frameDivergence_smul he i k3 hc.smul_left)
          (integrable_frameDeriv_add_frameDivergence_smul he i k2 k4.smul_left)).trans ?_)
        · have k5 : (fun x => (φ x + ψ x * (1 - φ x)) • h x) =
              fun x => φ x • h x + ψ x • (1 - φ x) • h x :=
            funext fun x => by rw [add_smul, mul_smul]
          have k6 := congrFun k5 x
          simp only [k5] at k6 ⊢
          rw [frameDeriv_fun_add e i ((k3 x).mdifferentiableAt one_ne_zero)
            ((k2 x).mdifferentiableAt one_ne_zero), k6, smul_add]
          abel
        · exact (congrArg₂ (· + ·) (h3 h hh hc) (g3 _ k1 k4)).trans (add_zero 0)
    · intro x hx
      obtain ⟨f⟩ : Nonempty (SmoothBumpFunction I x) := inferInstance
      refine ⟨{y | f y = 1}, mem_nhdsWithin_of_mem_nhds f.eventuallyEq_one, f,
        f.contMDiff.of_le (by simp), fun y hy => hy, fun h hh hc => ?_⟩
      exact integral_frameDeriv_add_frameDivergence_smul_of_tsupport_subset he i x
        ((f.contMDiff.of_le (by simp)).smul hh) hc.smul_left
        ((tsupport_smul_subset_left _ _).trans f.tsupport_subset_chartAt_source)
  have h3 : (fun x => φ x • h x) = h := funext fun x => by
    by_cases hx : x ∈ tsupport h
    · rw [h1 x hx, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  exact h3 ▸ h2 h hh hc

/-- **Stokes' formula** for `du ∧ dw` on a surface with a frame. -/
theorem integral_frameDeriv_mul_sub {e : Fin 2 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {u w : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hc : HasCompactSupport u) :
    ∫ x, (frameDeriv e 0 u x * frameDeriv e 1 w x - frameDeriv e 1 u x * frameDeriv e 0 w x)
      ∂frameVolume e = 0 := by
  have hE (i : Fin 2) : ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e i w) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hw
  have hp (j : Fin 2) : ContMDiff I 𝓘(ℝ) 1 fun y => u y * frameDeriv e j w y :=
    (hu.mul (hE j)).of_le (by simp)
  have h1 (i j : Fin 2) := integral_frameDeriv_add_frameDivergence_smul_of_hasCompactSupport he i
    (hp j) hc.mul_right
  have h2 := integral_sub
    (integrable_frameDeriv_add_frameDivergence_smul he 0 (hp 1) hc.mul_right)
    (integrable_frameDeriv_add_frameDivergence_smul he 1 (hp 0) hc.mul_right)
  rw [h1, h1, sub_zero] at h2
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) h2
  have h3 (i j : Fin 2) := frameDeriv_fun_mul e i ((hu x).mdifferentiableAt (by simp))
    ((hE j x).mdifferentiableAt (by simp))
  have h4 := frameDeriv_frameDeriv_sub he 0 1 hw x
  have h5 (i j k : Fin 2) : structureFunction he i j k x = -structureFunction he j i k x := by
    unfold structureFunction
    rw [VectorField.mlieBracket_swap]
    exact map_neg _ _
  simp only [frameDivergence, Fin.sum_univ_two, smul_eq_mul] at h4 ⊢
  rw [h3, h3]
  linear_combination u x * frameDeriv e 1 w x * (- h5 1 0 1 - h5 0 0 0 / 2) - u x * h4 +
    u x * frameDeriv e 0 w x * h5 1 1 1 / 2

end Manifold
