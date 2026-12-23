/-
Families of vertical arcs with all states `+` over given arcs with prescribed end heights.
-/
import Canon.Lemmas.QuantumTrace.Lead.ArcHeights
import Canon.Lemmas.QuantumTrace.Lead.NormalParam

/-!
# Families of vertical arcs with prescribed end heights

Over the arcs of a family of vertical arcs with all states `+` (`Skein.IsPlusArcFamily`) there
is such a family with any prescribed heights of the ends, provided that different ends over one
connected component of the boundary get different heights: the heights are affine along each
arc, and the bands are thin.

## Main results

* `Skein.exists_pos_forall_le_abs_sub`: finitely many pairs of different numbers are apart by a
  common positive bound.
* `Skein.IsPlusArcFamily.exists_affine`: a family over the same arcs with prescribed end heights.
-/

open scoped Manifold ContDiff
open Set

universe u

namespace Skein

/-- For a function `g` on a finite type and a relation `P` whose related points have different
values, the values at related points are apart by a common positive bound. -/
theorem exists_pos_forall_le_abs_sub {ι : Type*} [Finite ι] (g : ι → ℝ) (P : ι → ι → Prop)
    (hg : ∀ p q, P p q → g p ≠ g q) : ∃ ε : ℝ, 0 < ε ∧ ∀ p q, P p q → ε ≤ |g p - g q| := by
  rcases isEmpty_or_nonempty {x : ι × ι // P x.1 x.2} with he | hne
  · exact ⟨1, one_pos, fun p q hpq => (he.false ⟨(p, q), hpq⟩).elim⟩
  · obtain ⟨x₀, hx₀⟩ := Finite.exists_min fun x : {x : ι × ι // P x.1 x.2} => |g x.1.1 - g x.1.2|
    exact ⟨_, abs_pos.2 (sub_ne_zero.2 (hg _ _ x₀.2)), fun p q hpq => hx₀ ⟨(p, q), hpq⟩⟩

namespace IsPlusArcFamily

variable {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {m : ℕ} {T : StatedSurfaceTangle (𝓡∂ 2) D} {α : Fin m → ℝ → D}
  {η : Fin m → ℝ → ℝ} {r : ℝ}

/-- **A family of vertical arcs with prescribed end heights.**  Over the arcs of a family of
vertical arcs there is a family with any prescribed end heights which are different for
different ends over one connected component of the boundary; its heights are affine in the
parameter of each arc, and its half-width is at most `1`. -/
theorem exists_affine (hT : IsPlusArcFamily T α η r) (g : Fin m × Bool → ℝ)
    (hg : ∀ p q : Fin m × Bool, p ≠ q →
      connectedComponentIn ((𝓡∂ 2).boundary D) (α p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary D) (α q.1 (endParam q.2)) → g p ≠ g q) :
    ∃ (T' : StatedSurfaceTangle (𝓡∂ 2) D) (r' : ℝ), r' ≤ 1 ∧
      IsPlusArcFamily T' α (fun j τ => (1 - τ) * g (j, false) + τ * g (j, true)) r' := by
  obtain ⟨-, hα, hα', -, hinj, h, -⟩ := hT
  obtain ⟨ε, hε, hgap⟩ := exists_pos_forall_le_abs_sub g
    (fun p q => p ≠ q ∧ connectedComponentIn ((𝓡∂ 2).boundary D) (α p.1 (endParam p.2)) =
      connectedComponentIn ((𝓡∂ 2).boundary D) (α q.1 (endParam q.2)))
    fun p q hpq => hg p q hpq.1 hpq.2
  have hr' : 0 < min 1 (ε / 3) := lt_min one_pos (by positivity)
  have hη' : ∀ j : Fin m, ContDiffOn ℝ ∞
      (fun τ : ℝ => (1 - τ) * g (j, false) + τ * g (j, true)) (Icc 0 1) := fun j =>
    (((contDiff_const.sub contDiff_id).mul contDiff_const).add
      (contDiff_id.mul contDiff_const)).contDiffOn
  have hend : ∀ p : Fin m × Bool,
      (1 - endParam p.2) * g (p.1, false) + endParam p.2 * g (p.1, true) = g p := by
    rintro ⟨j, b⟩
    cases b <;> simp [endParam]
  have hpar : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary D) (fun i : Fin 0 => i.elim0) fun j =>
      verticalBand (α j) (fun τ => (1 - τ) * g (j, false) + τ * g (j, true))
        (min 1 (ε / 3)) := by
    refine isTangleParam_verticalBand_of_ends hr' hα hα' hη' hinj
      (fun j t ht => h.verticalBand_mem_boundary_iff j ht) h.verticalBand_end_mem ?_
    intro p q hpq hc
    rw [hend p, hend q]
    have h1 := hgap p q ⟨hpq, hc⟩
    have h2 : min 1 (ε / 3) ≤ ε / 3 := min_le_right _ _
    linarith
  exact ⟨StatedTangle.ofParam hpar fun _ _ => 1, _, min_le_left _ _, hr', hα, hα', hη', hinj,
    hpar, rfl⟩

end IsPlusArcFamily

end Skein
