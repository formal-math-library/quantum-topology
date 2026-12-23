import Canon.Other.Proofs.Lemmas.Knot.BottomTanglePresentation
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Matched

/-!
# Changing the framings of two presentations of one framed link

When the closures of two bottom tangles with framings draw one oriented framed link, their
components correspond, and equal changes of corresponding framings again give closures that draw
one oriented framed link. For bottom tangles with zero linking matrix corresponding components
have equal framings.

## Main results

* `Canon.BottomTangleDiagram.exists_equiv_representsFramed`
-/

noncomputable section

namespace Canon.BottomTangleDiagram

variable {n n' : ℕ} {T : BottomTangleDiagram n} {T' : BottomTangleDiagram n'}

/-- With zero linking matrix, the framing numbers of a link drawn by the closure with curls are
the numbers of curls. -/
theorem exists_numbering_framingNumber (h : T.HasZeroLinkingMatrix) {g : Fin n → ℤ}
    {G : SpatialFramedLink} (hG : (T.framedClosure g).linkDiagram.RepresentsFramed G) :
    ∃ τ : Fin n ≃ Fin G.numComponents, ∀ (f : Fin n → ℤ) (F : SpatialFramedLink),
      (T.framedClosure f).linkDiagram.RepresentsFramed F →
      ∃ σ : Fin n ≃ Fin F.numComponents, F.toLink.IsIsotopicMatching G.toLink σ τ ∧
        (∀ i, F.framingNumber (σ i) = f i) ∧ ∀ i, G.framingNumber (τ i) = g i := by
  obtain ⟨L₀, h0, hL₀⟩ := h
  obtain ⟨r₀, hG₀⟩ := SlicedTangle.exists_representsFramed_reverseComponents hL₀
  obtain ⟨τ, hτ⟩ := T.exists_numbering_framedClosure hG
  obtain ⟨σ₀, -, hn₀⟩ := hτ 0 _ hG₀
  have hfix : ∀ i, G.framingNumber (τ i) = g i := fun i => by
    have hz : (L₀.reverseComponents r₀).framingNumber (σ₀ i) = 0 :=
      (L₀.framingNumber_reverseComponents r₀ _).trans
        ((dif_pos rfl).symm.trans (congrFun₂ h0 _ _))
    exact sub_eq_zero.1 ((hn₀ i).symm.trans (by rw [hz]; simp))
  refine ⟨τ, fun f F hF => ?_⟩
  obtain ⟨σ, hm, hn⟩ := hτ f F hF
  exact ⟨σ, hm, fun i => sub_eq_zero.1 ((hn i).trans (sub_eq_zero.2 (hfix i))), hfix⟩

/-- Two bottom tangles with zero linking matrix whose closures with some framings draw one
oriented framed link: their components correspond, with equal framings, and the closures with any
corresponding framings draw one oriented framed link. -/
theorem exists_equiv_representsFramed (hT : T.HasZeroLinkingMatrix)
    (hT' : T'.HasZeroLinkingMatrix) {g : Fin n → ℤ} {g' : Fin n' → ℤ} {G : SpatialFramedLink}
    (hG : (T.framedClosure g).linkDiagram.RepresentsFramed G)
    (hG' : (T'.framedClosure g').linkDiagram.RepresentsFramed G) :
    ∃ π : Fin n ≃ Fin n', (∀ i, g' (π i) = g i) ∧ ∀ f : Fin n → ℤ, ∃ F : SpatialFramedLink,
      (T.framedClosure f).linkDiagram.RepresentsFramed F ∧
        (T'.framedClosure (f ∘ π.symm)).linkDiagram.RepresentsFramed F := by
  obtain ⟨τ, hτ⟩ := exists_numbering_framingNumber hT hG
  obtain ⟨τ', hτ'⟩ := exists_numbering_framingNumber hT' hG'
  obtain ⟨-, -, -, hg⟩ := hτ g G hG
  obtain ⟨-, -, -, hg'⟩ := hτ' g' G hG'
  refine ⟨τ.trans τ'.symm, fun i => ?_, fun f => ?_⟩
  · rw [← hg', ← hg, Equiv.trans_apply, Equiv.apply_symm_apply]
  obtain ⟨N, M, -, hM⟩ := LinkDiagram.IsPlanar.exists_represents
    (SlicedTangle.isPlanar_linkDiagram (T.framedClosure f))
  obtain ⟨N', M', -, hM'⟩ := LinkDiagram.IsPlanar.exists_represents
    (SlicedTangle.isPlanar_linkDiagram (T'.framedClosure (f ∘ (τ.trans τ'.symm).symm)))
  have hF : (T.framedClosure f).linkDiagram.RepresentsFramed (M.blackboard hM.1.immersed) :=
    ⟨M, hM, SpatialFramedLink.isIsotopic_refl _⟩
  have hF' : (T'.framedClosure (f ∘ (τ.trans τ'.symm).symm)).linkDiagram.RepresentsFramed
      (M'.blackboard hM'.1.immersed) := ⟨M', hM', SpatialFramedLink.isIsotopic_refl _⟩
  obtain ⟨σ, hm, hn, -⟩ := hτ f _ hF
  obtain ⟨σ', hm', hn', -⟩ := hτ' _ _ hF'
  refine ⟨_, hF, ?_⟩
  -- the two links are isotopic by components with equal framing numbers
  obtain ⟨e, ψ, c, hc, he⟩ := (hm'.comp (τ.trans τ'.symm)).trans
    (show Link.IsIsotopicMatching G.toLink _ (τ' ∘ τ.trans τ'.symm) σ from by
      rw [show (τ' ∘ τ.trans τ'.symm : Fin n → Fin G.numComponents) = τ from
        funext fun i => by simp]
      exact hm.symm)
  refine hF'.of_isIsotopic
    (SpatialFramedLink.isIsotopicVia_of_framingNumber_eq e ψ c hc fun j => ?_).isIsotopic
  obtain ⟨i, rfl⟩ := ((τ.trans τ'.symm).trans σ').surjective j
  rw [show e (((τ.trans τ'.symm).trans σ') i) = σ i from he i, hn]
  exact ((hn' _).trans (congrArg f ((τ.trans τ'.symm).symm_apply_apply i))).symm

end Canon.BottomTangleDiagram

end
