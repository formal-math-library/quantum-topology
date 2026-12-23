import Canon.Other.Proofs.Lemmas.Manifold.Regular.PairArcs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic

/-!
# The curves of a regular level in a piece

A regular level meets the edge of a piece in finitely many circles, each in one face, so finitely
many faces are kept.

## Main results

* `Canon.Sutured.Piece.IsRegularLevel.finite_levelCurves`
* `Canon.Sutured.Piece.IsRegularLevel.exists_circle`
* `Canon.Sutured.Piece.IsRegularLevel.finite_keptFaces`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {P : Piece N} {z : N → ℝ} {r : ℝ} {c : Set N}

/-- The level meets the edge in a compact set. -/
theorem isCompact_edge_inter_level (P : Piece N) (hz : Continuous z) (r : ℝ) :
    IsCompact (P.edge ∩ z ⁻¹' {r}) :=
  P.isCompact_edge.inter_right (isClosed_singleton.preimage hz)

variable [IsManifold (𝓡 3) ∞ N]

/-- The curves of a regular level are arcwise lines. -/
theorem IsRegularLevel.hasArcs (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) : HasArcs ↥(P.edge ∩ z ⁻¹' {r}) := by
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => (P.height y, z y - r) :=
    P.isCompactSide.contMDiff.prodMk_space (hz.sub contMDiff_const)
  have he : {x | (fun y => (P.height y, z y - r)) x = 0} = P.edge ∩ z ⁻¹' {r} := by
    ext x
    simp [edge, sub_eq_zero]
  refine he ▸ hasArcs_zeros_of_surjective hF fun x hx => ?_
  obtain ⟨hh, hzr⟩ := (he.subset hx : x ∈ P.edge ∩ z ⁻¹' {r})
  have h1 := (P.isCompactSide.contMDiff x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h2 := (hz x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h3 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => z y - r) x (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z x) := by
    have h := h2.hasMFDerivAt.sub (hasMFDerivAt_const (I := 𝓡 3) r x)
    exact ⟨h.1, (sub_zero (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z x : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ▸ h.2⟩
  rw [(show HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, z y - r)) x
    ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x).prod (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z x)) from
    ⟨h1.hasMFDerivAt.1.prodMk h3.1, h1.hasMFDerivAt.2.prodMk h3.2⟩).mfderiv]
  have h := hl.transverse x hh hzr
  rwa [(show HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, z y)) x
    ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x).prod (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z x)) from
    ⟨h1.hasMFDerivAt.1.prodMk h2.hasMFDerivAt.1,
      h1.hasMFDerivAt.2.prodMk h2.hasMFDerivAt.2⟩).mfderiv] at h

variable [T2Space N]

/-- A regular level has finitely many curves. -/
theorem IsRegularLevel.finite_levelCurves (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) : (P.levelCurves z r).Finite :=
  finite_image_connectedComponentIn (P.isCompact_edge_inter_level hz.continuous r) (hl.hasArcs hz)

/-- A curve of a regular level is an embedded circle. -/
theorem IsRegularLevel.exists_circle (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) (hc : c ∈ P.levelCurves z r) :
    ∃ γ : C(Circle, N), Injective γ ∧ range γ = c := by
  obtain ⟨x, hx, rfl⟩ := hc
  exact exists_circle_range_eq (P.isCompact_edge_inter_level hz.continuous r) (hl.hasArcs hz) hx

/-- A regular level has finitely many essential curves. -/
theorem IsRegularLevel.finite_essentialCurves (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) : (P.essentialCurves z r).Finite :=
  (hl.finite_levelCurves hz).subset fun _ hc => hc.1

/-- A regular level has finitely many kept faces. -/
theorem IsRegularLevel.finite_keptFaces (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) : (P.pattern.kept (z ⁻¹' {r})).Finite := by
  refine ((hl.finite_essentialCurves hz).biUnion
    (t := fun c => {F ∈ P.pattern.faces (z ⁻¹' {r}) | c ⊆ F}) fun c hc => ?_).subset ?_
  · obtain ⟨γ, -, rfl⟩ := hl.exists_circle hz hc.1
    exact Subsingleton.finite fun F hF G hG =>
      Pattern.eq_of_mem_faces _ hF.1 hG.1 (hF.2 (mem_range_self 1)) (hG.2 (mem_range_self 1))
  · rintro F ⟨hF, c, hc, hcF⟩
    exact mem_biUnion hc ⟨hF, hcF⟩

end Canon.Sutured.Piece

end
