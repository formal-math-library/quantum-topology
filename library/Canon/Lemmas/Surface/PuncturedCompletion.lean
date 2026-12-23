/-
A punctured surface determines the closed surface in which its punctures are filled.
-/
import Canon.Lemmas.Surface.GenusReduction
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.Punctured
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Completions of punctured surfaces

Two ways of filling the punctures of a surface differ by a homeomorphism which is the identity
on the surface.

## Main results

* `Surface.IsPuncturedSurface.exists_homeomorph_completion`: a compact space in which the surface
  is open and cofinite, and planar at the points added, is its completion.
-/

open Set Topology

noncomputable section

namespace Surface

/-- A compact Hausdorff space in which a punctured surface lies as an open set with finite
complement, and which has charts at the points of the complement, is the completion of the
surface by a homeomorphism over it. -/
theorem IsPuncturedSurface.exists_homeomorph_completion {S X Sbar : Type*} [TopologicalSpace S]
    [TopologicalSpace X] [TopologicalSpace Sbar] [CompactSpace X] [T2Space X] {j : S → X}
    {ι : S → Sbar} {g n : ℕ} (hS : IsPuncturedSurface ι g n) (hj : IsOpenEmbedding j)
    (hfin : (range j)ᶜ.Finite)
    (hX : ∀ x ∉ range j, ∃ h : OpenPartialHomeomorph X ℂ, x ∈ h.source) :
    ∃ H : X ≃ₜ Sbar, H ∘ j = ι := by
  have := hS.1.compactSpace
  have := hS.1.t2Space
  have hC : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  have hE : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp)
  obtain ⟨D, P, -, -, -, hP, ⟨k⟩⟩ := hS.1
  have hset : ((⋃ j : Fin 0, D j '' Metric.ball 0 1) ∪ (P : Set (standard g)))ᶜ = univ := by
    simp [Finset.card_eq_zero.1 hP]
  have hplanar : ∀ q : Sbar, ∃ e : OpenPartialHomeomorph Sbar (EuclideanSpace ℝ (Fin 2)),
      q ∈ e.source := fun q => by
    let k' : Sbar ≃ₜ standard g :=
      k.trans ((Homeomorph.setCongr hset).trans (Homeomorph.Set.univ _))
    obtain ⟨e, he⟩ := StandardModel.exists_chart g (k' q)
    exact ⟨k'.transOpenPartialHomeomorph e, he⟩
  let a : S ≃ₜ ↥((range j)ᶜᶜ) := hj.toHomeomorph.trans (Homeomorph.setCongr (compl_compl _).symm)
  let b : S ≃ₜ ↥((range ι)ᶜᶜ) :=
    hS.2.1.toHomeomorph.trans (Homeomorph.setCongr (compl_compl _).symm)
  obtain ⟨H, hH, -⟩ := PunctureExtension.exists_homeomorph_extending_of_charts hC hE hfin
    hS.2.2.1 (fun x hx => hX x hx) (fun q _ => hplanar q) (a.symm.trans b)
  refine ⟨H, funext fun x => ?_⟩
  refine (hH (a x)).trans ?_
  show (b (a.symm (a x)) : Sbar) = ι x
  rw [a.symm_apply_apply]
  rfl

end Surface

end
