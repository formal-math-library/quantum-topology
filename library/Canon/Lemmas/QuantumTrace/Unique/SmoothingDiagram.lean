/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.DiagramCurves
import Canon.Lemmas.QuantumTrace.Unique.DiagramVertical
import Canon.Lemmas.QuantumTrace.Unique.SmoothingCrossings
import Canon.Lemmas.Skein.MarkedEnds
import Canon.Lemmas.Skein.RibbonSurgery.SmoothingVertical
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Skein.Wall.EndWindow
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# A smoothing of a crossing of a diagram is the tangle of a diagram

The tangle over a diagram of a triangulated surface with one face is made of vertical bands.
Let a chart at a crossing of the diagram give a ball of the thickened surface in which the
tangle is the standard crossing of two ribbons.  A parametrisation of a tangle which sweeps out
a smoothing of this crossing (`Skein.RibbonSurgery.IsSmoothingParam`) is then again made of
vertical bands of the same half-width; their cores lie over the curves of a diagram, which has
fewer crossings than the given one, and the tangle of the smoothing is the tangle over this
diagram.

## Main statement

* `Skein.IsCrossingChart.exists_diagram_of_isSmoothingParam`: the recognition of a smoothing as
  the tangle of a diagram with fewer crossings.
-/

open scoped Manifold ContDiff Topology
open Set

universe u v t

noncomputable section

namespace Skein

open KRel

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : Surface.IdealTriangulation S F E} {n m : ℕ}
  {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}
  {ηc : Fin n → ℝ → ℝ} {ηa : Fin m → ℝ → ℝ}
  {κ : ℝ × ℝ → Fin 3 → ℝ} {k₁ k₂ : Fin n ⊕ Fin m} {τ₁ τ₂ c₁ c₂ h₀ : ℝ}

/-- **Recognition of a smoothing.**  A parametrisation of a tangle which sweeps out a
smoothing, in the ball of a chart at a crossing, of the tangle of a diagram with the heights of
the standard crossing is the tangle of a diagram with fewer crossings, with heights admissible
with the same half-width. -/
theorem IsCrossingChart.exists_diagram_of_isSmoothingParam [Subsingleton F]
    (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hd : IsTangleDiagram lam g y f x) {ρ : ℝ}
    (hp : IsDiagramParam lam g y f x ηc ηa (ρ / 4))
    (hκ : IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂)
    (hhill : IsHillAt ηc ηa k₁ k₂ τ₁ τ₂ c₁ c₂ h₀ ρ)
    {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hφ' : ∀ q ∈ standardBall, φ q =
      (lam.arcCurve (diagramFace g f k₁) (fun _ => κ (q 0, q 1)) 0, h₀ + ρ * q 2))
    {Q : Set (EuclideanSpace ℝ (Fin 3))} {n' m' : ℕ}
    {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}
    (hp' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c' a') (σ' : Fin m' → Bool → ℤˣ)
    (hs : RibbonSurgery.IsSmoothingParam (𝓡∂ 2) (loopBands lam g y ηc (ρ / 4))
      (arcBands lam f x ηa (ρ / 4)) φ 1 Q c' a') :
    ∃ (g₁ : Fin n' → F) (y₁ : Fin n' → ℝ → Fin 3 → ℝ) (f₁ : Fin m' → F)
      (x₁ : Fin m' → ℝ → Fin 3 → ℝ) (ηc₁ : Fin n' → ℝ → ℝ) (ηa₁ : Fin m' → ℝ → ℝ)
      (_ : IsTangleDiagram lam g₁ y₁ f₁ x₁)
      (hp₁ : IsDiagramParam lam g₁ y₁ f₁ x₁ ηc₁ ηa₁ (ρ / 4)),
      (diagramCrossings g₁ y₁ f₁ x₁).ncard < (diagramCrossings g y f x).ncard ∧
      faceDiagramTangle hp₁ σ' = StatedTangle.ofParam hp' σ' := by
  have : T2Space S := lam.t2Space
  have hr : 0 < ρ / 4 := hp.2.2.2.1
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set f₀ : F := diagramFace g f k₁ with hf₀
  -- the bands of the diagram are vertical, and so is the ball
  have hvold : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim (loopBands lam g y ηc (ρ / 4)) (arcBands lam f x ηa (ρ / 4)) k (s, t) =
        ((core (loopBands lam g y ηc (ρ / 4)) (arcBands lam f x ηa (ρ / 4)) k s).1,
          (core (loopBands lam g y ηc (ρ / 4)) (arcBands lam f x ηa (ρ / 4)) k s).2 +
            ρ / 4 * t) := by
    intro k s _ t _
    rw [KRel.core_eq_elim, elim_loopBands_arcBands, elim_loopBands_arcBands, mul_zero, add_zero]
  have hφv : ∀ q ∈ standardBall, q 2 = 0 → ∀ t ∈ Icc (-1 : ℝ) 1,
      φ !₂[q 0, q 1, 1 * t / 4] = ((φ q).1, (φ q).2 + ρ / 4 * t) := by
    intro q hq hq2 t ht
    have hmem : !₂[q 0, q 1, 1 * t / 4] ∈ standardBall := by
      intro l
      fin_cases l
      · exact hq 0
      · exact hq 1
      · change |1 * t / 4| ≤ 3
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2]
    rw [hφ' _ hmem, hφ' q hq, hq2]
    refine Prod.ext rfl ?_
    change h₀ + ρ * (1 * t / 4) = h₀ + ρ * 0 + ρ / 4 * t
    ring
  have hv := hs.eq_vertical hp' hvold hφv
  -- the ends of the new rectangles are ends of the old ones
  have hK : IsClosed (φ '' standardBall) := (isCompact_standardBall.image hφ.1.continuous).isClosed
  have hKb : ∀ p ∈ φ '' standardBall, p.1 ∉ (𝓡∂ 2).boundary S := by
    rintro _ ⟨q, -, rfl⟩ hb
    exact disjoint_left.1 hφ.disjoint_boundary (mem_range_self q) (mem_boundary_of_fst_mem hb)
  have hwin : ∀ (j : Fin m') (b : Bool), ∃ (j₀ : Fin m) (b₀ : Bool) (v δ : ℝ), 0 < δ ∧ v ≠ 0 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, |s - endParam b| ≤ δ →
        endParam b₀ + v * (s - endParam b) ∈ Icc (0 : ℝ) 1 ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, a' j (s, t) =
          arcBands lam f x ηa (ρ / 4) j₀ (endParam b₀ + v * (s - endParam b), t) := by
    intro j b
    obtain ⟨j₀, b₀, v, δ, hv0, -, hδ, hall⟩ :=
      KRel.exists_end_window_of_runsAlongAt hp.2.2.2.2.1 hp'.1 hK hKb hs.runsAlong j b
    exact ⟨j₀, b₀, v, δ, hδ, hv0, hall⟩
  -- near its ends the core of a new rectangle lies over a collar line
  have hend : ∀ (j : Fin m') (b : Bool), ∃ (ξ : ℝ → Fin 3 → ℝ) (ζ : ℝ → ℝ) (k : Fin 3)
      (t c δ : ℝ), (∀ l, ContDiff ℝ ∞ fun s => ξ s l) ∧ (∀ s, ξ s 0 + ξ s 1 + ξ s 2 = 1) ∧
        ContDiff ℝ ∞ ζ ∧ 0 < c ∧ 0 < δ ∧ ∀ s ∈ Icc (0 : ℝ) 1, |s - endParam b| ≤ δ →
          ξ s = Surface.collarPoint k t (c * |s - endParam b|) ∧
          ξ s ∈ Surface.idealTriangle ∧ a' j (s, 0) = (lam.arcCurve f₀ ξ s, ζ s) := by
    intro j b
    obtain ⟨j₀, b₀, v, δ, hδ, hv0, hall⟩ := hwin j b
    obtain ⟨k, t, c, δ₀, hc, hδ₀, hcol⟩ := hd.collar j₀ b₀
    have hv' : 0 < |v| := abs_pos.2 hv0
    have haff : ContDiff ℝ ∞ fun s : ℝ => endParam b₀ + v * (s - endParam b) := by fun_prop
    refine ⟨fun s => x j₀ (endParam b₀ + v * (s - endParam b)),
      fun s => ηa j₀ (endParam b₀ + v * (s - endParam b)), k, t, c * |v|, min δ (δ₀ / |v|),
      fun l => ((hd.isFaceStrand j₀).contDiff l).comp haff,
      fun s => (hd.isFaceStrand j₀).sum_eq _, (hp.2.2.1 j₀).comp haff, mul_pos hc hv',
      lt_min hδ (div_pos hδ₀ hv'), fun s hs hle => ?_⟩
    obtain ⟨hmem, heq⟩ := hall s hs (hle.trans (min_le_left _ _))
    have hdist : |endParam b₀ + v * (s - endParam b) - endParam b₀| = |v| * |s - endParam b| := by
      rw [add_sub_cancel_left, abs_mul]
    refine ⟨?_, (hd.isFaceStrand j₀).mem _ hmem, ?_⟩
    · change x j₀ (endParam b₀ + v * (s - endParam b)) = _
      rw [hcol _ hmem, hdist, mul_assoc]
      rw [hdist]
      calc |v| * |s - endParam b| ≤ |v| * (δ₀ / |v|) :=
            mul_le_mul_of_nonneg_left (hle.trans (min_le_right _ _)) hv'.le
        _ = δ₀ := mul_div_cancel₀ _ hv'.ne'
    · rw [heq 0 h0]
      change (lam.arcCurve (f j₀) (x j₀) (endParam b₀ + v * (s - endParam b)),
        ηa j₀ (endParam b₀ + v * (s - endParam b)) + ρ / 4 * 0) = _
      rw [mul_zero, add_zero]
      exact Prod.ext (lam.arcCurve_congr (Subsingleton.elim _ _) rfl) rfl
  -- the cores lie over the curves of a diagram
  obtain ⟨y₁, x₁, ηc₁, ηa₁, hloop₁, hstrand₁, hcollar₁, hηc₁, -, hηa₁, hc₁, ha₁⟩ :=
    exists_diagramCurves_of_vertical h hside f₀ hp' hr.ne' hv hend
  obtain ⟨hd₁, hlt⟩ := hκ.isTangleDiagram_of_isSmoothingParam hside hd hp hhill hφ' hp' hs hwin
    (g₁ := fun _ => f₀) (f₁ := fun _ => f₀) hloop₁ hstrand₁ hcollar₁ hc₁ ha₁
  -- the new bands are the vertical bands over these curves
  have hc : ∀ i τ s, |s| ≤ 1 →
      c' i (τ, s) = (lam.arcCurve f₀ (y₁ i) τ, ηc₁ i τ + ρ / 4 * s) := by
    intro i τ s hs
    have e := hv (Sum.inl i) τ (mem_univ _) s (abs_le.1 hs)
    change c' i (τ, s) = ((c' i (τ, 0)).1, (c' i (τ, 0)).2 + ρ / 4 * s) at e
    rw [e, hc₁ i τ]
  have ha : ∀ j, ∀ p ∈ bandRect,
      a' j p = (lam.arcCurve f₀ (x₁ j) p.1, ηa₁ j p.1 + ρ / 4 * p.2) := by
    intro j p hp
    have e := hv (Sum.inr j) p.1 hp.1 p.2 hp.2
    change a' j (p.1, p.2) = ((a' j (p.1, 0)).1, (a' j (p.1, 0)).2 + ρ / 4 * p.2) at e
    rw [show p = (p.1, p.2) from rfl, e, ha₁ j p.1 hp.1]
  have hp₁ : IsDiagramParam lam (fun _ : Fin n' => f₀) y₁ (fun _ : Fin m' => f₀) x₁ ηc₁ ηa₁
      (ρ / 4) := isDiagramParam_of_vertical hp' hηc₁ hηa₁ hr hc ha
  exact ⟨_, y₁, _, x₁, ηc₁, ηa₁, hd₁, hp₁, hlt,
    (ofParam_eq_faceDiagramTangle_of_vertical hp' hc ha hp₁ σ').symm⟩

end Skein
