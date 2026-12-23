import Canon.Other.Proofs.Lemmas.Braid.Labelled.Alexander
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Isotopy

/-!
# Plain isotopic numbered diagrams draw isotopic links

If numbered diagrams of two links become plain isotopic when the numbers of the first are renamed,
an isotopy carries each component to the one of the new number.

## Main results

* `Canon.SlicedTangle.IsNumberedDiagram.isIsotopicMatching_of_plainIsotopic`
-/

noncomputable section

namespace Canon.SlicedTangle.IsNumberedDiagram

open BraidGroup BraidWord TracedBraid Function

variable {F G : SpatialFramedLink}
  {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
  {d' : SlicedTangle (Fin G.numComponents) (NoCoupon (Fin G.numComponents)) [] []}

/-- Numbered diagrams that are plain isotopic up to renaming the numbers draw links with an isotopy
that follows the renaming. -/
theorem isIsotopicMatching_of_plainIsotopic (hd : d.IsNumberedDiagram)
    (hd' : d'.IsNumberedDiagram) (σ : Fin F.numComponents ≃ Fin G.numComponents)
    (h : PlainIsotopic [] [] (d.slices.map (Slice.colourStrands σ)) d'.slices) :
    F.toLink.IsIsotopicMatching G.toLink _root_.id σ := by
  obtain ⟨n, β, f, hf⟩ := exists_isLabelledClosure F
  obtain ⟨m, γ, f', hf'⟩ := exists_isLabelledClosure G
  rcases n with _ | n
  · exact ⟨σ, .refl, fun _ => .id, fun i _ => (hf.surjective i).choose.elim0, fun _ => rfl⟩
  rcases m with _ | m
  · exact (hf'.surjective (σ (f 0))).choose.elim0
  obtain ⟨u, rfl⟩ := ofWord_surjective β
  obtain ⟨v, rfl⟩ := ofWord_surjective γ
  -- the numbers, read on the closed links of the two words
  have hu := u.componentAt_surjective
  have hv := v.componentAt_surjective
  have hfu : ∀ p, f p = f (surjInv hu (u.componentAt p)) := fun p =>
    (hf.apply_eq_iff _ _).2 ((u.componentAt_eq_iff _ _).1 (surjInv_eq hu _).symm)
  have hfv : ∀ q, f' q = f' (surjInv hv (v.componentAt q)) := fun q =>
    (hf'.apply_eq_iff _ _).2 ((v.componentAt_eq_iff _ _).1 (surjInv_eq hv _).symm)
  let g : ℕ → Fin G.numComponents := fun q => σ (f (Fin.ofNat (n + 1) q))
  let g' : ℕ → Fin G.numComponents := fun q => f' (Fin.ofNat (m + 1) q)
  have hle := hf.labelEquiv_of_plainIsotopic hf' hd hd' σ h (g := g) (g' := g')
    (fun p => by simp [g]) fun q => by simp [g']
  obtain ⟨e, he, hFG⟩ := exists_isIsotopicMatching_of_labelEquiv (v := u) (w := v)
    (F := fun i => σ (f (surjInv hu i))) (G := fun j => f' (surjInv hv j))
    (fun p => by simp [g, ← hfu]) (fun q => by simp [g', ← hfv]) hle
  obtain ⟨e₁, ψ₁, c₁, hc₁, he₁⟩ := hf.isIsotopicMatching_closedLink (v := u) rfl
  obtain ⟨e₂, ψ₂, c₂, hc₂, he₂⟩ := (hf'.isIsotopicMatching_closedLink (v := v) rfl).symm
  have h₁ : F.toLink.IsIsotopicMatching u.closedLink _root_.id e₁ := ⟨e₁, ψ₁, c₁, hc₁, fun _ => rfl⟩
  have h₂ : v.closedLink.IsIsotopicMatching G.toLink _root_.id e₂ := ⟨e₂, ψ₂, c₂, hc₂, fun _ => rfl⟩
  convert (h₁.trans (he.comp e₁)).trans (h₂.comp (e ∘ e₁)) using 1
  funext i
  obtain ⟨p, rfl⟩ := hf.surjective i
  show σ (f p) = e₂ (e (e₁ (f p)))
  obtain ⟨q, hq⟩ := hv (e (e₁ (f p)))
  rw [← hq, he₂, hfv, hq, show e₁ (f p) = u.componentAt p from he₁ p]
  exact (congrArg σ (hfu p)).trans (congrFun hFG _)

end Canon.SlicedTangle.IsNumberedDiagram
