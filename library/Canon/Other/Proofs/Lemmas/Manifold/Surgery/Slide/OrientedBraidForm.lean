import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.BraidedSlide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.CrossingSite
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.SiteBraiding
import Canon.Other.Proofs.Manifold.Surgery.KirbyMove

/-!
# A banded component on a closed braid, with directions

A banding of one component along another is, after some components are reversed and up to
isotopy, the passage from the closure of a word with a positive letter to the closure of its
block cable, two strands in the blocks of the component slid over, with one letter of the grid of
that letter deleted; the components correspond and the slid one gets one framing turn more. The
reversals are alike on both sides, save that of the banded component if it changes direction.

## Main results

* `Canon.SpatialFramedLink.IsBandedAlong.exists_word`
-/

noncomputable section

namespace Canon

open BraidGroup CableFormula BraidWord

/-- A banding, drawn by a closed word with a positive letter and the block cable of the word
without one letter of the grid of that letter, keeping components, and directions except perhaps
that of the banded component. -/
theorem SpatialFramedLink.IsBandedAlong.exists_word {A B : SpatialFramedLink}
    {e : Fin A.numComponents ≃ Fin B.numComponents} {i j : Fin A.numComponents} {ε : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : A.IsBandedAlong B e i j ε ψ) :
    ∃ (n : ℕ) (u w : BraidWord (n + 1)) (e₀ : Fin (n + 1 - 1)) (M : SpatialFramedLink)
      (f : Fin (n + 1) → Fin M.numComponents) (s : Fin (n + 1) → ℕ) (N d : ℕ)
      (C : SpatialFramedLink) (g : Fin (N + 1) → Fin C.numComponents)
      (φ : Fin C.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hφ : ∀ k, IsFraming (C.curve k) (φ k))
      (r : Fin A.numComponents → Bool) (e₁ : Fin A.numComponents ≃ Fin M.numComponents)
      (r' : Fin B.numComponents → Bool) (e₂ : Fin B.numComponents ≃ Fin C.numComponents)
      (χ : Fin M.numComponents ≃ Fin C.numComponents),
      (A.reverseComponents r).IsIsotopicVia M e₁ ∧
      (B.reverseComponents r').IsIsotopicVia ⟨C.toLink, φ, hφ⟩ e₂ ∧
      (∀ k, e₂ (e k) = χ (e₁ k)) ∧ (∀ k, k ≠ i → r' (e k) = r k) ∧
      (KeepsFraming (ψ '' bandCube) (A.curve i) (deriv (A.curve i))
          (B.curve (e i)) (deriv (B.curve (e i))) → r' (e i) = r i) ∧
      IsLabelledClosure (ofWord (u ++ (e₀, true) :: w : BraidWord (n + 1))) M f ∧
      f (toPerm (ofWord u) (left e₀)) = e₁ j ∧ f (toPerm (ofWord u) (right e₀)) = e₁ i ∧
      (∀ q, s q = if f q = e₁ j then 2 else 1) ∧ ∑ q, s q = N + 1 ∧ (d = 0 ∨ d = 1) ∧
      IsLabelledClosure (ofWord (toWord (N + 1) (blockLetters u s ++
        ((blockGrid (s ∘ toPerm (ofWord u)) (e₀, true)).eraseIdx d ++
          blockLetters w (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e₀) (right e₀)))))) C g ∧
      (∀ (P : Fin (N + 1)) (p : Fin (n + 1)) (a : ℕ), a < s p →
        (P : ℕ) = blockStart s p + a →
          g P = χ (if f p = e₁ j ∧ a + d = 1 then e₁ i else f p)) ∧
      ∀ k, (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber (χ k) =
        C.framingNumber (χ k) + if k = e₁ i then 1 else 0 := by
  obtain ⟨r, r', A₁, eA, ρ, hA, ⟨hs⟩, hB, hk, hi⟩ := h.exists_isOrientedSlideAt
  obtain ⟨M, eM, p, ρ', hb, hg, hbb, ⟨hM⟩, hm⟩ := hs.exists_braided_blackboard
  obtain ⟨n, u, w, e₀, f, s, N, d, C, g, φ, hφ, χ, hiso, hcl, hfj, hfi, hs', hN, hd, hC, hlab,
    hfr⟩ := hM.exists_word_of_isOrientedSlideAt hb hg hbb (hm.isOrientedSlideAt hs hM hB)
  have hmove : A₁.IsIsotopicVia M eM :=
    let ⟨ψ, _, _, hc, hf, _⟩ := hm
    ⟨ψ, fun _ => .id, hc, hf⟩
  refine ⟨n, u, w, e₀, M, f, s, N, d, C, g, φ, hφ, r, eA.trans eM, r',
    ((eM.symm.trans (eA.symm.trans e)).symm.trans χ), χ, hA.trans hmove, hiso, fun k => ?_,
    hk, hi, hcl, hfj, hfi, hs', hN, hd, hC, hlab, hfr⟩
  show χ (eM (eA (e.symm (e k)))) = χ (eM (eA k))
  rw [e.symm_apply_apply]

end Canon
