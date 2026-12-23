/-
The gauge normal form of reducible connections over a perfect fundamental group.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.AbelianBounds

/-!
# Reducible connections as abelian coclosed forms

A reducible connection is a gauge trivial one plus a coclosed form along a parallel unit, and
the gauge transformation that trivialises it makes the unit constant.

* `FarTopology.InstantonClosed.exists_gaugeTransform_eq_smul_const`: the normal form.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory InstantonFloer.Closed
open Manifold.FrameHodge (codifferential)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {x₀ : M}

/-- **The normal form of reducible connections.**  Over a perfect fundamental group a reducible
connection is gauge equivalent to a coclosed one-form times a constant imaginary unit, bounded in
square mean by the curvature. -/
theorem exists_gaugeTransform_eq_smul_const (e : OrientedFrame o)
    (hπ : _root_.commutator (FundamentalGroup M x₀) = ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A, IsConnection A → ¬ InstantonFloer.Closed.IsIrreducible e A →
      ∃ g ∈ gaugeGroup M, ∃ (c : ℍ[ℝ]) (t : M → Fin 3 → ℝ), c.re = 0 ∧ ‖c‖ = 1 ∧
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ t ∧
        (∀ x, codifferential e.isFrame (fun i y => t y i) x = 0) ∧
        gaugeTransform e g A = (fun k x => t x k • c) ∧
        ∫ x, ∑ k, t x k ^ 2 ∂Manifold.frameVolume e.toFun ≤
          C * l2Inner e (starCurvature e A) (starCurvature e A) := by
  obtain ⟨C, hC0, hC⟩ := exists_trivial_add_parallel e hπ
  refine ⟨C, hC0, fun A hA hirr => ?_⟩
  obtain ⟨g', hg', n, t, hns, hn, hnd, ht, hco, hAt, hbound⟩ := hC A hA hirr
  set B := gaugeTransform e g' 0
  set g : M → ℍ[ℝ] := fun x => star (g' x)
  have hg : g ∈ gaugeGroup M := star_mem_gaugeGroup hg'
  have hgs : ∀ x, star (g x) = g' x := fun x => star_star _
  have hg'0 : ∀ k x, B k x = star (g' x) * e.deriv k g' x := fun k x => by
    simp [B, gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg']
  have hg'B : ∀ k x, g' x * B k x = e.deriv k g' x := fun k x => by
    rw [hg'0, ← mul_assoc, mul_star_of_mem_gaugeGroup hg', one_mul]
  -- the unit is constant in the new gauge
  set m : M → ℍ[ℝ] := fun x => g' x * n x * star (g' x) with hm_def
  have hdm : ∀ k x, e.deriv k m x = 0 := fun k x => by
    have hgd := mdifferentiableAt_of_mem_gaugeGroup hg' x
    have hsd := mdifferentiableAt_of_mem_gaugeGroup hg x
    have hnm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) n x := (hns x).mdifferentiableAt (by simp)
    rw [hm_def, e.deriv_fun_mul k (p := fun y => g' y * n y) (q := g) (hgd.mul hnm) hsd,
      e.deriv_fun_mul k hgd hnm,
      deriv_star_of_mem_gaugeGroup e hg', hnd,
      hAt k x,
      ← hg'B k x]
    have h1 : star (g' x) * g' x = 1 := star_mul_of_mem_gaugeGroup hg' x
    have h2 : ∀ w : ℍ[ℝ], star (g' x) * (g' x * w) = w := fun w => by
      rw [← mul_assoc, h1, one_mul]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, mul_assoc, h2, smul_mul_assoc,
      mul_smul_comm]
    abel
  have hms : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ m :=
    contDiff_mul.comp_contMDiff
      ((contDiff_mul.comp_contMDiff (hg'.1.prodMk_space hns)).prodMk_space hg.1)
  obtain ⟨x₁⟩ : Nonempty M := inferInstance
  have hconst : ∀ x, m x = m x₁ := fun x =>
    Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected isOpen_univ isPreconnected_univ
      (fun y _ => (hms y).mdifferentiableAt (by simp))
      (fun y _ => by
        refine ContinuousLinearMap.ext fun v => ?_
        rw [(Module.Basis.sum_repr (e.isFrame.toBasisAt (mem_univ y)) v).symm, map_sum]
        refine (Finset.sum_eq_zero fun k _ => ?_).trans rfl
        rw [map_smul, e.isFrame.toBasisAt_coe]
        have h0 : mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) m y (e.toFun k y) = 0 := hdm k y
        rw [h0]
        exact smul_zero _) (mem_univ x) (mem_univ x₁)
  refine ⟨g, hg, m x₁, t, ?_, ?_, ht, hco, ?_, hbound⟩
  · have h := re_star_mul_mul (p := star (g' x₁))
      (by rw [star_star]; exact mul_star_of_mem_gaugeGroup hg' x₁) (n x₁)
    rw [star_star, (hn x₁).1] at h
    exact h
  · simp [m, norm_mul, hg'.2 x₁, (hn x₁).2]
  · funext k x
    rw [← hconst x, gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg, hgs,
      deriv_star_of_mem_gaugeGroup e hg', hAt k x,
      ← hg'B k x]
    have h2 : ∀ w : ℍ[ℝ], star (g' x) * (g' x * w) = w := fun w => by
      rw [← mul_assoc, star_mul_of_mem_gaugeGroup hg', one_mul]
    simp only [g, m, mul_add, add_mul, mul_neg, mul_assoc, h2, mul_smul_comm, smul_mul_assoc]
    abel

end FarTopology.InstantonClosed

end
