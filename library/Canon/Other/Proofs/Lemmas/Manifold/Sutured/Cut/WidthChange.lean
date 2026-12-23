import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Canon.Other.Proofs.Lemmas.Manifold.RegularBandFlow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width

/-!
# A change of width

Between two admissible widths the height of the cut is regular and the suture function is
transversal, so the cuts differ by a homeomorphism of the manifold.

## Main results

* `Canon.Sutured.Piece.IsAdmissibleWidth.exists_homeomorph`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {φ : N → ℂ}

/-- Cuts of admissible widths differ by a homeomorphism of the manifold that keeps both parts of
the edge and moves every suture inside its component of the film. -/
theorem IsAdmissibleWidth.exists_homeomorph {P : Piece N} {ε δ : ℝ}
    (hφ : P.IsSheet φ) (h : P.IsAdmissibleWidth φ ε) (hδ : δ ∈ Ioc 0 ε) :
    ∃ e : N ≃ₜ N, e '' {x | 0 ≤ P.cutHeight φ ε x} = {x | 0 ≤ P.cutHeight φ δ x} ∧
      e '' {x | P.cutHeight φ ε x = 0} = {x | P.cutHeight φ δ x = 0} ∧
      (∀ x, P.cutHeight φ ε x = 0 → (0 < P.cutSign φ (e x) ↔ 0 < P.cutSign φ x) ∧
        (P.cutSign φ (e x) = 0 ↔ P.cutSign φ x = 0)) ∧
      ∀ x, P.cutHeight φ ε x = 0 → P.cutSign φ x = 0 →
        e x ∈ connectedComponentIn (P.sutureFilm φ ε) x := by
  set u := P.cutHeight φ ε
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := (h.2 ε ⟨h.1, le_rfl⟩).1.contMDiff
  have hshift : ∀ c x, P.cutHeight φ c x = u x + (ε - c) := fun c x => by
    simp only [u, cutHeight]; ring
  have hC : IsCompact {x | u x ∈ Icc (δ - ε) 0} := by
    refine (h.2 δ hδ).1.isCompact.of_isClosed_subset (isClosed_Icc.preimage hu.continuous)
      fun x hx => ?_
    show 0 ≤ P.cutHeight φ δ x
    rw [hshift]
    linarith [hx.1]
  -- a point of the band lies on the edge of the cut of its own width
  have hown : ∀ x, u x ∈ Icc (δ - ε) 0 → ε + u x ∈ Ioc 0 ε ∧
      P.cutHeight φ (ε + u x) x = 0 ∧ ∀ y, P.cutHeight φ (ε + u x) y = u y + -u x :=
    fun x hx => ⟨⟨by linarith [hx.1, hδ.1], by linarith [hx.2]⟩, by rw [hshift]; ring,
      fun y => by rw [hshift]; ring⟩
  have hreg : ∀ x, u x ∈ Icc (δ - ε) 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0 := fun x hx hd => by
    obtain ⟨hw, h0, hsub⟩ := hown x hx
    refine (h.2 _ hw).1.regular x h0 ?_
    have h' := ((hu x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
    have h'' := ((hasFDerivAt_id (u x)).add_const (-u x)).hasMFDerivAt.comp x h'
    rw [show P.cutHeight φ (ε + u x) = fun y => u y + -u x from funext hsub]
    exact (h''.mfderiv.trans (ContinuousLinearMap.id_comp _)).trans hd
  have htr : ∀ x, u x ∈ Icc (δ - ε) 0 → P.cutSign φ x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (u y, P.cutSign φ y)) x) := fun x hx hs => by
    obtain ⟨hw, h0, hsub⟩ := hown x hx
    have := (h.2 _ hw).2 x h0 hs
    have h' := (((hu.prodMk_space (contMDiff_cutSign (P := P) hφ.contMDiff)) x).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
    have h'' := ((hasFDerivAt_id (u x, P.cutSign φ x)).add_const (-u x, (0 : ℝ))).hasMFDerivAt.comp
      x h'
    rw [show (fun y => (P.cutHeight φ (ε + u x) y, P.cutSign φ y)) =
        fun y => (u y, P.cutSign φ y) + (-u x, 0) from funext fun y => by simp [hsub]] at this
    rwa [show mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (u y, P.cutSign φ y) + (-u x, 0)) x =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (u y, P.cutSign φ y)) x from
        h''.mfderiv.trans (ContinuousLinearMap.id_comp _)] at this
  obtain ⟨e, hside, hedge, hsign⟩ := exists_homeomorph_bandLevels hu
    (contMDiff_cutSign (P := P) hφ.contMDiff) hC hreg htr (by linarith [hδ.2])
  refine ⟨e, ?_, ?_, fun x hx => ⟨(hsign x hx).1, (hsign x hx).2.1⟩, fun x hx hs => ?_⟩
  · rw [e.image_eq_preimage_symm]
    ext y
    simp only [mem_preimage, mem_ofPred_eq, hshift δ]
    rw [← hside (e.symm y), e.apply_symm_apply]
    constructor <;> intro hy <;> linarith
  · rw [e.image_eq_preimage_symm]
    ext y
    simp only [mem_preimage, mem_ofPred_eq, hshift δ]
    rw [← hedge (e.symm y), e.apply_symm_apply]
    constructor <;> intro hy <;> linarith
  · refine connectedComponentIn_mono x (fun y hy => ?_) ((hsign x hx).2.2 hs)
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hy
    simp only [u, cutHeight] at h₁ h₂
    exact ⟨⟨by linarith [hδ.1], by linarith⟩, h₃⟩

end Canon.Sutured.Piece

end
