import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Linking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AlgebraicallySplit

/-!
# Handle slides realise transvections

Windings add with positive signs along a band sum, so the slide of component `j` over component
`i` carries the linking matrix by the transvection `1 + E_ij`. Hence slides, blow-ups and reversals
lead from a framed link with unimodular linking matrix to an algebraically split one framed `±1`.

## Main results

* `Canon.SpatialFramedLink.exists_isHandleSlide_transvection`
* `Canon.SpatialFramedLink.exists_isKirbyEquivalent_diagonal`
-/

noncomputable section

open Matrix
open scoped ContDiff

namespace Canon.SpatialFramedLink

open Skein.Slide

/-- Component `j` slides over component `i` so that column `i` is added to column `j` of the
linking matrix, and row `i` to row `j`. -/
theorem exists_isHandleSlide_transvection (L : SpatialFramedLink) {i j : Fin L.numComponents}
    (hij : i ≠ j) :
    ∃ (L' : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin L'.numComponents),
      L.IsHandleSlide L' ∧ L'.linkingMatrix.submatrix e e =
        (transvection i j (1 : ℤ))ᵀ * L.linkingMatrix * transvection i j (1 : ℤ) := by
  obtain ⟨L₂, B, e, f, φ, S, D, hiso, hB, ha, hb, hBc, hφ⟩ :=
    L.exists_isIsotopicVia_bandSum hij.symm
  have hab : AddsWindings φ (L₂.curve (e j)) (L₂.pushOff (e i) D.width) (B.curve (f (e j)))
      1 1 := by
    rw [← ha, ← hb, hBc]
    intro h h0 hc
    refine D.addsWindings_sumCurve isBandCap_bandCap isBandCap_bandCap h0 ?_
    have hflat : (fun q => h (φ (clampSquare q))) = fun q => h (D.φ (clampSquare q)) :=
      funext fun q => congrArg h (hφ _ (clampSquare_mem q).2)
    exact hflat ▸ hc
  obtain ⟨h₀, h₁, h₂⟩ := linkingMatrix_of_addsWindings hB hab
  simp only [Units.val_one, one_mul, mul_one] at h₁ h₂
  refine ⟨B, e.trans f, ⟨L₂, B, IsIsotopic.isIsotopicUnoriented ⟨e, hiso⟩,
    ⟨f, _, _, _, φ, hB⟩, (isIsotopic_refl B).isIsotopicUnoriented⟩, ?_⟩
  have hL : ∀ a b, L₂.linkingMatrix (e a) (e b) = L.linkingMatrix a b := hiso.linkingMatrix_eq
  have ht : (transvection i j (1 : ℤ))ᵀ = transvection j i 1 := by
    simp [transvection, transpose_single]
  ext a b
  simp only [submatrix_apply, Equiv.trans_apply, ht]
  rcases eq_or_ne a j with rfl | ha' <;> rcases eq_or_ne b a with rfl | hb'
  · rw [h₂, mul_transvection_apply_same, transvection_mul_apply_same, transvection_mul_apply_same]
    simp only [hL, L.isSymm_linkingMatrix.apply i b]
    ring
  · rw [mul_transvection_apply_of_ne _ _ _ _ hb', transvection_mul_apply_same,
      ← B.isSymm_linkingMatrix.apply, h₁ _ (e.injective.ne hb')]
    simp only [hL, L.isSymm_linkingMatrix.apply, one_mul]
  · rw [mul_transvection_apply_of_ne _ _ _ _ ha', transvection_mul_apply_of_ne _ _ _ _ ha',
      h₀ _ _ (e.injective.ne ha') (e.injective.ne ha'), hL]
  · rcases eq_or_ne b j with rfl | hbj
    · rw [mul_transvection_apply_same, transvection_mul_apply_of_ne _ _ _ _ ha',
        transvection_mul_apply_of_ne _ _ _ _ ha', h₁ _ (e.injective.ne ha')]
      simp only [hL]
      ring
    · rw [mul_transvection_apply_of_ne _ _ _ _ hbj, transvection_mul_apply_of_ne _ _ _ _ ha',
        h₀ _ _ (e.injective.ne ha') (e.injective.ne hbj), hL]

/-- A framed link with unimodular linking matrix is Kirby equivalent to an algebraically split
one with every framing `±1`. -/
theorem exists_isKirbyEquivalent_diagonal (L : SpatialFramedLink)
    (hu : IsUnit L.linkingMatrix.det) :
    ∃ (L' : SpatialFramedLink) (g : Fin L'.numComponents → ℤ),
      L.IsKirbyEquivalent L' ∧ (∀ i, IsUnit (g i)) ∧ L'.linkingMatrix = diagonal g :=
  exists_related_diagonal (R := IsKirbyEquivalent) (fun h h' => .trans _ _ _ h h')
    (fun h => .rel _ _ (.inl h)) (fun h => .rel _ _ (.inr (.inl h)))
    (fun L i j hij => by
      obtain ⟨L', e, h, hm⟩ := L.exists_isHandleSlide_transvection hij
      exact ⟨L', e, .rel _ _ (.inr (.inr (.inr h))), hm⟩)
    L hu

end Canon.SpatialFramedLink

end
