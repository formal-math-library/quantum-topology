import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CappedComponents

/-!
# The rim of a capped sheet

The rim of a capped sheet consists of the circles of the rim of the sheet that are not parallel to
filled sutures, with the same signs: the others are in the handles, where the filling has them
inside.

## Main results

* `Canon.Sutured.IsCappedSheet.rim_eq`, `Canon.Sutured.IsCappedSheet.sign_rim`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.IsCappedSheet

variable {N M : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {φ : N → ℂ} {Q : Piece M} {ψ : M → ℂ}

/-- The rim of a capped sheet is the moved rim without the circles parallel to filled sutures. -/
theorem rim_eq (h : IsCappedSheet ι γ P φ Q ψ) :
    Q.rim ψ = ι '' {y ∈ P.rim φ | ¬ P.IsParallelToFilled φ y} := by
  obtain ⟨e, τ, θ, hd, hconst, -, hcover, hpar⟩ := h.exists_charts
  obtain ⟨U, hU, hPU, hιo, -, -⟩ := h.isFilling.exists_nhds
  -- a point of the sheet in a handle is inside the filling
  have hin : ∀ x ∈ P.filled, ∀ p ∈ handleBox, ‖p.1‖ ≤ 1 → ψ (e x p) = 1 →
      0 < Q.height (e x p) := fun x hx p hp hp1 h1 => by
    obtain ⟨he, hθ, hψ⟩ := hd x hx
    have hlt := (hθ.level p.2 hp.2 (Subtype.ext (by rw [← hψ p hp hp1, h1, Circle.coe_one]))).1
    exact (he.height_pos_iff hp).2 (he.pos p ⟨mem_closedBall_zero_iff.2 hp1, abs_le.1 hlt.le⟩)
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨hy0, hy1⟩
    by_cases hyP : y ∈ ι '' P.side
    · obtain ⟨a, ha, rfl⟩ := hyP
      have hae : a ∈ P.edge := le_antisymm
        (not_lt.1 fun hpos => (h.isFilling.height_pos_image hpos).ne' hy0) ha
      have har : a ∈ P.rim φ := ⟨hae, (h.apply_image a ha).symm.trans hy1⟩
      refine mem_image_of_mem ι ⟨har, fun hp => ?_⟩
      obtain ⟨x, hx, p, hp, hpe⟩ := (hpar a har).1 hp
      exact (hin x hx p hp ((hd x hx).1.norm_eq_one_of_mem_edge hU hPU hιo hp hae hpe).le
        (hpe ▸ hy1)).ne' (hpe ▸ hy0)
    · obtain ⟨x, hx, p, hp, rfl⟩ := hcover y ⟨hy0.ge, hyP⟩
      exact absurd hy0 (hin x hx p hp
        (not_lt.1 fun hlt => hyP (((hd x hx).1.mem_side p hp).2 hlt.le)) hy1).ne'
  · rintro _ ⟨a, ⟨har, hap⟩, rfl⟩
    rcases h.isFilling.mem_edge_or_mem_band (fun x hx => (hd x hx).1)
      (fun x hx z hz => ⟨(hconst x hx z hz).1, (hconst x hx z hz).2.1⟩) hcover har.1 with hE | hbox
    · exact ⟨hE, (h.apply_image a har.1.ge).trans har.2⟩
    · obtain ⟨x, hx, p, hp, -, hpe, -⟩ := hbox
      exact absurd ((hpar a har).2 ⟨x, hx, p, hp, hpe⟩) hap

/-- On the rim of a capped sheet the two pieces have the same sign. -/
theorem sign_rim (h : IsCappedSheet ι γ P φ Q ψ) {a : N} (ha : a ∈ P.rim φ)
    (hap : ¬ P.IsParallelToFilled φ a) :
    (0 < P.sign a ↔ 0 < Q.sign (ι a)) ∧ (P.sign a = 0 ↔ Q.sign (ι a) = 0) :=
  h.isFilling.sign a ha.1 (h.rim_eq.ge (mem_image_of_mem ι ⟨ha, hap⟩)).1

end Canon.Sutured.IsCappedSheet

end
