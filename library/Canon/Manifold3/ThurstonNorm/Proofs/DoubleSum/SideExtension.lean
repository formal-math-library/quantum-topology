/-
Smooth maps on a compact side extend to the manifold.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extension of smooth maps from a compact side

A map into a finite-dimensional vector space that is smooth within a compact side extends to a
smooth map of the manifold: near an edge point by Seeley's extension in a chart in which the side
is a half-space, and then by a partition of unity.

## Main results

* `Manifold3.DoubleSum.exists_contMDiff_extension`
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Manifold3.DoubleSum

open Canon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {f : N → V}

/-- Coordinates of space with the height last. -/
private def heightLast : ((Fin 2 → ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.2, p.1 0, p.1 1]
      invFun := fun z => (![z 1, z 2], z 0)
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      left_inv := fun p => Prod.ext (by funext i; fin_cases i <;> simp) (by simp)
      right_inv := fun z => by ext i; fin_cases i <;> simp }

/-- The height is the first coordinate. -/
private theorem heightLast_symm_snd (z : EuclideanSpace ℝ (Fin 3)) :
    (heightLast.symm z).2 = z 0 := rfl

/-- A map smooth within a compact side extends smoothly near each point. -/
theorem exists_local_extension (hh : Chartwise.IsCompactSide h)
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, V) ∞ f {x | 0 ≤ h x}) (x : N) :
    ∃ U ∈ 𝓝 x, ∃ g : N → V, ContMDiffOn (𝓡 3) 𝓘(ℝ, V) ∞ g U ∧
      ∀ y ∈ U, 0 ≤ h y → g y = f y := by
  rcases lt_trichotomy (h x) 0 with hx | hx | hx
  · exact ⟨{y | h y < 0}, (isOpen_lt hh.contMDiff.continuous continuous_const).mem_nhds hx,
      fun _ => 0, contMDiffOn_const, fun y (hy : h y < 0) hy' => absurd hy' hy.not_ge⟩
  · obtain ⟨e, hxe, he, he', hside⟩ := hh.exists_halfChart hx.ge
    set q₀ := heightLast.symm (e x)
    have hq0 : q₀.2 = 0 := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) ((hside x hxe).1 hx.ge)
      have hnhds : {y | 0 ≤ h y} ∈ 𝓝 x := by
        have hc : ContinuousAt (fun y => (heightLast.symm (e y)).2) x :=
          continuous_snd.continuousAt.comp (heightLast.symm.continuous.continuousAt.comp
            (e.continuousAt hxe))
        filter_upwards [hc.eventually_const_lt hlt, e.open_source.mem_nhds hxe] with y hy hye
        exact (hside y hye).2 hy.le
      have hint : x ∈ interior {y | 0 ≤ h y} := mem_interior_iff_mem_nhds.2 hnhds
      rw [hh.interior_eq] at hint
      exact hint.ne' hx
    obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > (0 : ℝ), closedBall q₀ ρ ⊆ heightLast ⁻¹' e.target := by
      refine nhds_basis_closedBall.mem_iff.1 ((e.open_target.preimage
        heightLast.continuous).mem_nhds ?_)
      show heightLast (heightLast.symm (e x)) ∈ e.target
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact e.map_source hxe
    have hsub : closedBall q₀.1 ρ ×ˢ Icc (0 : ℝ) ρ ⊆
        {q | heightLast q ∈ e.target ∧ 0 ≤ h (e.symm (heightLast q))} := fun q hq => by
      have hmem : q ∈ closedBall q₀ ρ := by
        rw [mem_closedBall, Prod.dist_eq, max_le_iff, hq0, Real.dist_eq, sub_zero,
          abs_of_nonneg hq.2.1]
        exact ⟨hq.1, hq.2.2⟩
      refine ⟨hball hmem, (hside _ (e.map_target (hball hmem))).2 ?_⟩
      rw [e.right_inv (hball hmem), ← heightLast_symm_snd, ContinuousLinearEquiv.symm_apply_apply]
      exact hq.2.1
    have hc : ContDiffOn ℝ ∞ (fun q => f (e.symm (heightLast q)))
        (closedBall q₀.1 ρ ×ˢ Icc (0 : ℝ) ρ) :=
      (hf.comp (he'.comp heightLast.contDiff.contMDiff.contMDiffOn fun q hq => (hsub hq).1)
        fun q hq => (hsub hq).2).contDiffOn
    obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
      (convex_closedBall _ _) (Nonempty.mono (interior_maximal ball_subset_closedBall isOpen_ball)
        (nonempty_ball.2 hρ)) isClosed_closedBall hρ hc
    refine ⟨e.source ∩ e ⁻¹' (heightLast.symm ⁻¹' ball q₀ ρ),
      (e.isOpen_inter_preimage (isOpen_ball.preimage heightLast.symm.continuous)).mem_nhds
        ⟨hxe, mem_ball_self hρ⟩, fun y => g (heightLast.symm (e y)), ?_, fun y hy hy0 => ?_⟩
    · exact hg.contMDiffOn.comp (heightLast.symm.contDiff.contMDiff.comp_contMDiffOn
        (he.mono inter_subset_left)) fun y hy => ⟨by
          have := (le_of_lt (mem_ball.1 hy.2))
          rw [Prod.dist_eq, max_le_iff] at this
          exact this.1, mem_univ _⟩
    · have hd := le_of_lt (mem_ball.1 hy.2)
      rw [Prod.dist_eq, max_le_iff, hq0, Real.dist_eq, sub_zero] at hd
      have ht : 0 ≤ (heightLast.symm (e y)).2 := (hside y hy.1).1 hy0
      have := hgf _ hd.1 _ ⟨ht, (abs_of_nonneg ht).ge.trans hd.2⟩
      simpa [e.left_inv hy.1] using this
  · exact ⟨{y | 0 < h y}, hh.isOpen_pos.mem_nhds hx, f,
      hf.mono fun y (hy : 0 < h y) => hy.le, fun _ _ _ => rfl⟩

/-- **Extension from a compact side.**  A map smooth within the side is the restriction of a
smooth map of the manifold. -/
theorem exists_contMDiff_extension [T2Space N] [SigmaCompactSpace N]
    (hh : Chartwise.IsCompactSide h) (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, V) ∞ f {x | 0 ≤ h x}) :
    ∃ g : N → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g ∧ ∀ x, 0 ≤ h x → g x = f x := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) (𝓡 3)
    (t := fun x => {v : V | 0 ≤ h x → v = f x})
    (fun x u hu v hv a b _ _ hab hx => by rw [hu hx, hv hx, ← add_smul, hab, one_smul])
    fun x => exists_local_extension hh hf x
  exact ⟨g, g.contMDiff, hg⟩

end Manifold3.DoubleSum

end
