import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Kernel
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.Images
import Canon.Other.Proofs.FiniteType.Clasper.AkEquivalence

/-!
# Congruent tangles have equivalent images

If inserting trees heavy enough changes images by `A_k`-moves only, so does congruence modulo
box moves of that weight.

## Main results

* `Canon.SlabMap.isAkEquivalent_of_isCongruent`
-/

noncomputable section

open scoped Manifold ContDiff
open Set
open Canon.BraidWord (IsTreeWord invWord)

namespace Canon.SlabMap

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n h : ℕ}
  {o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)} {x : Fin n → S}

open SlabTangle in
/-- If every insertion of the braid of a tree of weight at least `w` changes images by
`A_k`-moves only, tangles congruent modulo box moves of weight at least `w` have `A_k`-equivalent
images. -/
theorem isAkEquivalent_of_isCongruent (F : SlabMap o x h) {k w : ℕ}
    (htree : ∀ (N : ℕ) (t : BraidWord (N + 2)) (obst : Finset (Fin (N + 2)))
      (X : Fin (N + 2) → Set V) (e : V → V) (γ γ' : SlabTangle n h) (L L' : SurfaceStringLink I x),
      IsTreeWord N t → obst ≠ Finset.univ → w ≤ N + (N + 2 - obst.card) →
      IsInsertion obst (BraidGroup.ofWord t) X → IsInserted e obst X γ γ' →
      F.IsImage γ L → F.IsImage γ' L' → L.toProperLink.IsAkEquivalent o k L'.toProperLink)
    {γ γ' : SlabTangle n h} (hc : IsCongruent w γ γ') {L L' : SurfaceStringLink I x}
    (hL : F.IsImage γ L) (hL' : F.IsImage γ' L') :
    L.toProperLink.IsAkEquivalent o k L'.toProperLink := by
  induction hc generalizing L L' with
  | rel a b hab =>
    rcases hab with ⟨N, t, obst, X, e, ht, hobst, hw, hX, hI⟩ | hj
    · rcases ht with ht | ht
      · exact htree N t obst X e _ _ L L' ht hobst hw hX hI hL hL'
      -- the inverse tree takes the moved tangle back to one isotopic to the first
      have hp := toPerm_treeWord (Or.inr ht)
      have hY := hX.mirror hp
      obtain ⟨e', δ, hδ, hiso⟩ := hI.exists_back hX hp hY
      obtain ⟨M, hM⟩ := F.exists_isImage δ
      rw [← BraidWord.braid_invWord] at hY
      exact .symm _ _ (.trans _ _ _ (htree N _ obst _ e' _ _ L' M ht hobst hw hY hδ hL' hM)
        (.rel _ _ (Or.inr (F.isIsotopic_of_isImage hiso hM hL))))
    · exact .rel _ _ (Or.inr (F.isIsotopic_of_isImage (.rel _ _ hj) hL hL'))
  | refl a => exact .rel _ _ (Or.inr (F.isIsotopic_of_isImage (.refl _) hL hL'))
  | symm a b _ ih => exact .symm _ _ (ih hL' hL)
  | trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨M, hM⟩ := F.exists_isImage b
    exact .trans _ _ _ (ih₁ hL hM) (ih₂ hM hL')

end Canon.SlabMap
