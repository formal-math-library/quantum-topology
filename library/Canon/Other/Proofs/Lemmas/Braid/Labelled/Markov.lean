import Canon.Other.Proofs.Lemmas.Braid.Traced.LabelledClosure
import Canon.Other.Proofs.Lemmas.Braid.Traced.LabelledMoves
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Recolouring
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureColours
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedClosure

/-!
# Markov's theorem for labelled closures

Two braids that close, with labels at the tops of their strands, to one link with numbered
components differ by Markov moves that carry the labels along, whatever their framings.

## Main results

* `Canon.BraidGroup.IsLabelledClosure.labelEquiv`
* `Canon.BraidGroup.IsLabelledClosure.labelEquiv_of_plainIsotopic`: the same for two links whose
  numbered diagrams are plain isotopic, the numbers of the first renamed.
-/

noncomputable section

namespace Canon.BraidGroup.IsLabelledClosure

open SlicedTangle TracedBraid

variable {n m : ℕ} {β : BraidGroup n} {γ : BraidGroup m}

/-- Plain isotopic closed-up words give labelled braids that differ by labelled Markov moves. -/
private theorem labelEquiv_of_closeUp {κ : Type} {w : BraidWord (n + 1)} {v : BraidWord (m + 1)}
    {f : Fin (n + 1) → κ} {f' : Fin (m + 1) → κ}
    (hc : BraidWord.topColours (f ∘ Fin.rev)
      (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) = f ∘ Fin.rev)
    (hc' : BraidWord.topColours (f' ∘ Fin.rev)
      (v.map (Prod.map Fin.rev _root_.id) : BraidWord (m + 1)) = f' ∘ Fin.rev)
    (e : PlainIsotopic [] []
      (closeUp (BraidWord.cutClosure (Coupon := NoCoupon κ) (f ∘ Fin.rev) _ hc)).slices
      (closeUp (BraidWord.cutClosure (Coupon := NoCoupon κ) (f' ∘ Fin.rev) _ hc')).slices)
    {g g' : ℕ → κ} (hg : ∀ p : Fin (n + 1), g p = f p) (hg' : ∀ p : Fin (m + 1), g' p = f' p) :
    LabelEquiv 0 ((⟨n + 1, ofWord w⟩ : Σ n, BraidGroup n), g) (⟨m + 1, ofWord v⟩, g') := by
  have hx : Fits (downLabels ([] : List (TangleEnd κ))) (upLabels [])
      ((⟨0, 1⟩ : Σ n, BraidGroup n), g) :=
    ⟨le_rfl, rfl, rfl, fun q _ hq => absurd hq q.not_lt_zero⟩
  -- the labels of the empty braid are immaterial
  have h₀ := LabelEquiv.evalLabelled (SlicedTangle.isPath (closeUp
    (BraidWord.cutClosure (Coupon := NoCoupon _) (f' ∘ Fin.rev) _ hc'))) hx
      (z := ((⟨0, 1⟩ : Σ n, BraidGroup n), g')) (.mk_congr rfl fun q hq => absurd hq q.not_lt_zero)
  exact (labelEquiv_evalLabelled_closeUp w f hc hg).symm.trans
    ((labelEquiv_evalLabelled_of_plainIsotopic e g).trans
      (h₀.trans (labelEquiv_evalLabelled_closeUp v f' hc' hg')))

/-- Labelled closures of one link differ by labelled Markov moves, whatever the framings. -/
theorem labelEquiv {M : Link} {φ φ' : Fin M.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ i, IsFraming (M.curve i) (φ i)} {hφ' : ∀ i, IsFraming (M.curve i) (φ' i)}
    {f : Fin n → Fin M.numComponents} {f' : Fin m → Fin M.numComponents}
    (h : β.IsLabelledClosure ⟨M, φ, hφ⟩ f) (h' : γ.IsLabelledClosure ⟨M, φ', hφ'⟩ f')
    {g g' : ℕ → Fin M.numComponents} (hg : ∀ p : Fin n, g p = f p)
    (hg' : ∀ p : Fin m, g' p = f' p) :
    LabelEquiv 0 ((⟨n, β⟩ : Σ n, BraidGroup n), g) (⟨m, γ⟩, g') := by
  rcases n with _ | n
  · exact (h.surjective (g 0)).choose.elim0
  rcases m with _ | m
  · exact (h'.surjective (g 0)).choose.elim0
  obtain ⟨w, rfl, hc, hd⟩ := h.exists_isNumberedDiagram
  obtain ⟨v, rfl, hc', hd'⟩ := h'.exists_isNumberedDiagram
  exact labelEquiv_of_closeUp hc hc' (plainIsotopic_of_isNumberedDiagram hd hd') hg hg'

/-- Labelled closures of two links differ by labelled Markov moves when numbered diagrams of the
links, the numbers of the first renamed by `σ`, are plain isotopic. -/
theorem labelEquiv_of_plainIsotopic {F G : SpatialFramedLink}
    {f : Fin n → Fin F.numComponents} {f' : Fin m → Fin G.numComponents}
    (h : β.IsLabelledClosure F f) (h' : γ.IsLabelledClosure G f')
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    {d' : SlicedTangle (Fin G.numComponents) (NoCoupon (Fin G.numComponents)) [] []}
    (hd : d.IsNumberedDiagram) (hd' : d'.IsNumberedDiagram)
    (σ : Fin F.numComponents ≃ Fin G.numComponents)
    (e : PlainIsotopic [] [] (d.slices.map (Slice.colourStrands σ)) d'.slices)
    {g g' : ℕ → Fin G.numComponents} (hg : ∀ p : Fin n, g p = σ (f p))
    (hg' : ∀ p : Fin m, g' p = f' p) :
    LabelEquiv 0 ((⟨n, β⟩ : Σ n, BraidGroup n), g) (⟨m, γ⟩, g') := by
  rcases n with _ | n
  · exact (h.surjective (σ.symm (g 0))).choose.elim0
  rcases m with _ | m
  · exact (h'.surjective (g 0)).choose.elim0
  obtain ⟨w, rfl, hc, hw⟩ := h.exists_isNumberedDiagram
  obtain ⟨v, rfl, hc', hv⟩ := h'.exists_isNumberedDiagram
  have hσ : BraidWord.topColours ((σ ∘ f) ∘ Fin.rev)
      (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) = (σ ∘ f) ∘ Fin.rev := by
    rw [Function.comp_assoc, BraidWord.topColours_comp, hc]
  refine labelEquiv_of_closeUp hσ hc' ?_ hg hg'
  have e₁ := (plainIsotopic_of_isNumberedDiagram (M := F.toLink) (φ := F.framing)
    (φ' := F.framing) hw hd).recolour ⇑σ
  rw [funext (Slice.redirect_false ⇑σ)] at e₁
  refine PlainIsotopic.trans ?_ (e.trans (plainIsotopic_of_isNumberedDiagram (M := G.toLink)
    (φ := G.framing) (φ' := G.framing) hd' hv))
  show PlainIsotopic [] [] (closeUp (BraidWord.cutClosure (Coupon := NoCoupon _)
    (⇑σ ∘ f ∘ Fin.rev) (w.map (Prod.map Fin.rev _root_.id)) hσ)).slices _
  rwa [← BraidWord.colourStrands_closeUp_cutClosure σ _ _ hc]

end Canon.BraidGroup.IsLabelledClosure
