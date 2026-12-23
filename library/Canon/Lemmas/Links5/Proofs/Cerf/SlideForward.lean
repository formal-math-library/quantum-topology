/-
An official handle slide is a slide of the proof.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.ShortWay
import Canon.Lemmas.Links5.Proofs.Cerf.SlideData
import Canon.Lemmas.Links5.Proofs.Cerf.StraightBand

/-!
# Handle slides are slides of the proof

Up to isotopies, the nodes of the proof which show two attaching links that differ by a handle slide
differ by a slide.

## Main results

* `Links5.Cerf.exists_isSlide`.
-/

open HandleCalculus.Cerf
open scoped Manifold ContDiff

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [CompactSpace M] {A B : Node M} {N N' : Published5.Cerf.AttachingLink M}

/-- **A handle slide of attaching links is a slide of the proof up to isotopies.** -/
theorem exists_isSlide (hA : Shows A N) (hB : Shows B N') (h : N.IsSlide N') :
    ∃ A₁ B₁ : Node M, Relation.EqvGen IsProofIsotopy A A₁ ∧ A₁.IsSlide B₁ ∧
      Relation.EqvGen IsProofIsotopy B₁ B := by
  obtain ⟨e, i, j, b, hb⟩ := h
  obtain ⟨T, U, β, δ, hT, hU, hAT, hUB, hk, hS⟩ := exists_isSlideChart hA hB hb
  obtain ⟨C, hC, hCN⟩ := exists_shows N
  have hreg : ∀ x, N.cut x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut x ≠ 0 :=
    hCN ▸ hC.isRegular.mfderiv_ne_zero
  have hV : IsTubeSystem {x | N.cut x = 0} fun _ : Fin 1 => U i :=
    ⟨fun _ => hU.contMDiff i, fun _ => hU.periodic i, fun _ => hU.mfderiv_injective i,
      fun _ _ s t w w' e => ⟨Subsingleton.elim _ _, (hU.injective i i s t w w' e).2⟩,
      fun _ => hU.mem i⟩
  obtain ⟨T', hT', h1, h2, A₁, B₁, hA₁, hAB, hB₁⟩ := exists_isSlide_of_short N.contMDiff_cut hreg hT
    hU hb.ne hk hS (half_pos hS.pos) (half_lt_self hS.pos)
  exact ⟨A₁, B₁, .trans _ _ _ hAT (.trans _ _ _ (eqvGen_isProofIsotopy_of_short N.contMDiff_cut hreg
    hT hT' hb.ne hV hS (half_pos hS.pos) (half_lt_self hS.pos) h1 h2) hA₁), hAB,
    .trans _ _ _ hB₁ hUB⟩

end Links5.Cerf
