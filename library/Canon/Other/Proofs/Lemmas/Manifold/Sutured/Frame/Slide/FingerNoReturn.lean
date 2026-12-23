import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.ChartExists
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.NoReturn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.TopArcs

/-!
# No return in the finger and in its slide chart

If no component of the sheet on the discs joins two levels of a finger, none joins two levels of
a slide chart whose rays read as rays of the finger.

## Main results

* `Canon.Sutured.Frame.IsFingerChart.eq_of_slide_rays`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.IsFingerChart

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {i : Fin F.card} {M : Finset ℂ}
  {Lv : Finset ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} (he : F.IsFingerChart φ i M Lv e)
include he

variable {Λ : ℝ} {A : ℂ ≃L[ℝ] ℂ} {M' Lv' : Finset ℝ} {top r : ℝ} {C : Finset ℝ}
  {g : ℝ × ℝ → ℝ} {a L : ℝ → ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) N}

/-- A slide chart whose rays read as rays of a finger without return has no return either. -/
theorem eq_of_slide_rays (hf : F.IsSlideChart φ i Λ A M' Lv' top r C g a L f)
    (hret : ∀ v ∈ M, ∀ u ∈ M, ∀ x ∈ Lv, ∀ T ∈ Lv,
      e (u, x) ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, T)) → x = T)
    {v₀ : ℂ} {T₀ m₀ : ℝ} (hread : ∃ (c : ℝ) (μ : ℂ → ℝ), 0 < c ∧ top = T₀ / c ∧
      Lv' = Lv.image (· / c) ∧ M' = M.image μ ∧ m₀ = μ v₀ ∧
      ∀ w ∈ M, ∀ t ∈ Icc (2 : ℝ) 3, ∃ ρ ∈ Icc (1 : ℝ) 4, ∀ x ∈ Icc (0 : ℝ) 1, ∃ y,
        f (((-t * μ w : ℝ) : ℂ) + t * Complex.I, x) = e ((ρ : ℂ) * w, y) ∧
        (x ≤ top → y = c * x) ∧ (top < x → y ∈ Ioc T₀ 1))
    {m m' x x' : ℝ} (hm : m ∈ M') (hm' : m' ∈ M') (hx : x ∈ Lv') (hx' : x' ∈ Lv')
    (h : f (slidRay 0 m' (‖A ⟨-m', 1⟩‖⁻¹, x')) ∈
      connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
        (f (slidRay 0 m (‖A ⟨-m, 1⟩‖⁻¹, x)))) : x' = x := by
  obtain ⟨c, μ, hc, -, hLv, hM, -, hread⟩ := hread
  set S₀ := discSet P F.core F.disc ∩ φ ⁻¹' {1}
  have hkey : ∀ {n y : ℝ}, n ∈ M' → y ∈ Lv' → ∃ w ∈ M, c * y ∈ Lv ∧
      connectedComponentIn S₀ (f (slidRay 0 n (‖A ⟨-n, 1⟩‖⁻¹, y))) =
        connectedComponentIn S₀ (e (w, c * y)) := by
    intro n y hn hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (hM ▸ hn)
    obtain ⟨l, hl, hly⟩ := Finset.mem_image.1 (hLv ▸ hy)
    obtain rfl : l = c * y := by rw [← hly, mul_div_cancel₀ _ hc.ne']
    obtain ⟨hy0, hyt, htop⟩ := hf.top_mem.2 y hy
    obtain ⟨ρ, hρ, hread⟩ := hread w hw 2 ⟨le_rfl, by norm_num⟩
    obtain ⟨z, hz, hzc, -⟩ := hread y ⟨hy0.le, by linarith⟩
    rw [hzc hyt] at hz
    have hray : slidRay 0 (μ w) (2, y) =
        (((-2 * μ w : ℝ) : ℂ) + (2 : ℝ) * Complex.I, y) := by
      rw [slidRay_of_two_le le_rfl]
      exact Prod.ext (Complex.ext (by simp [mul_comm]) (by simp)) rfl
    have hn0 : ‖A ⟨-μ w, 1⟩‖⁻¹ < 1 := (hf.norm_ray_mem (m := μ w)).2.1
    refine ⟨w, hw, hl, (connectedComponentIn_eq (hf.ray_mem_component hn hy
      (t := ‖A ⟨-μ w, 1⟩‖⁻¹) (t' := 2) ⟨le_rfl, by linarith⟩
      ⟨by linarith, by norm_num⟩)).trans ?_⟩
    rw [hray, hz, ← connectedComponentIn_fingerRay he hw hl hρ Subset.rfl,
      connectedComponentIn_fingerRay he hw hl (left_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 4))
        Subset.rfl, Complex.ofReal_one, one_mul]
  obtain ⟨v, hv, hl, hcv⟩ := hkey hm hx
  obtain ⟨u, hu, hl', hcu⟩ := hkey hm' hx'
  have hu' : e (u, c * x') ∈ connectedComponentIn S₀ (e (v, c * x)) := by
    rw [← hcv, connectedComponentIn_eq h, hcu]
    refine mem_connectedComponentIn ⟨?_, ?_⟩
    · simpa using he.ray_mem_discSet hu (left_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 4))
        (he.level_mem_Icc hl')
    · have hbox := ray_mem_fingerBox (he.norm_ray u hu)
        (left_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 4)) (he.level_mem_Icc hl')
      rw [Complex.ofReal_one, one_mul] at hbox
      exact (he.sheet_iff _ hbox
        (he.levels hl').1.le).2 hl'
  exact mul_left_cancel₀ hc.ne' (hret v hv u hu _ hl' _ hl hu')

end Canon.Sutured.Frame.IsFingerChart

end
