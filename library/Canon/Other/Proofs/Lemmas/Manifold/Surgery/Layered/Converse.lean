import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Assembly
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CurveWord
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.Systems
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.SideIsotopy

/-!
# Every splitting is presented by a word

In every setting of the genus of a middle surface, a word presents it: a diffeomorphism of the
surfaces carries the upper system to the cores of the saddles of index two, and the lower system
differs from the pull back of the cores of the saddles of index one by a word and an isotopy.

## Main results

* `SplittingNode.exists_word_isPresentedBy`: in a given setting;
* `SplittingNode.exists_isPresentedBy`: some setting and word.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.SplittingNode

variable {M : ClosedOrientedManifold 3} (N : SplittingNode M)

/-- In every setting of its genus a node is presented by a word. -/
theorem exists_word_isPresentedBy {g : ℕ} (s : LayeredSetting g) (hN : N.genus = g) :
    ∃ w, N.IsPresentedBy s w := by
  set m := N.middle
  have := s.connectedSpace
  have := m.connectedSpace
  obtain ⟨B⟩ := m.nonempty_saddleBands
  obtain ⟨B'⟩ := m.reverse.nonempty_saddleBands
  have h2 : (N.flow.reverse.zeros 1).card = g := by
    rw [show N.flow.reverse.zeros 1 = N.flow.zeros 2 from
      N.flow.toLinearZeroFlow.reverse_zeros (by norm_num),
      m.card_zeros_two_eq fun n x y hx hy => ?_, ← hN, genus]
    obtain ⟨T, hT, h⟩ := exists_isTwistGenerated_image_eq m.surface.orientation hx hy
    exact ⟨T, hT.contMDiff.continuous, hT.bijective, h⟩
  let i₁ : Fin g ≃ N.flow.zeros 1 :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hN)).symm
  let i₂ : Fin g ≃ N.flow.reverse.zeros 1 :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h2)).symm
  obtain ⟨e, he, hhigh⟩ := s.high.exists_diffeomorph_image_eq (S' := m.surface) (B'.cutVertex i₂)
  obtain ⟨w, h, hw, hh, hlow⟩ := exists_word_image_eq s.surface.orientation
    s.low.isCutSystem ((B.isCutSystem_core i₁ i₁.injective).mapDiffeomorph e.symm)
  obtain ⟨g', hg', hleft, -⟩ := hh.isIsotopicToIdIn_univ.exists_inverse
  refine ⟨w, hN, hw, m.collar ∘ e.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞), m.isSideCollar_comp e,
    m.isOrientationPreserving_comp he, ?_, ?_⟩
  · have hl := ((m.isSideCollar_comp (Diffeomorph.refl (𝓡 2) _ ∞)).boundDisjointDiscsIn_isotopy
      (hg'.isCompactlyIsotopicToId.conj e) _).1 (B.boundDisjointDiscsIn_lowSide i₁.injective)
    refine (congrArg (BoundDisjointDiscsIn m.lowSide) (funext fun i => ?_)).mp hl
    have hi := hlow i
    rw [SimpleClosedCurve.range_mapDiffeomorph] at hi
    have hT : g' '' (e.symm '' (B.core (i₁ i)).range) =
        TwistWord.toDiffeomorph w '' (s.low.curve i).range := by
      rw [← hi, hleft.image_image]
    rw [← hT]
    simp only [image_image]
    rfl
  · rw [m.closure_lowSide.2]
    refine (congrArg (BoundDisjointDiscsIn m.highSide) (funext fun i => ?_)).mp
      (m.boundDisjointDiscsIn_highSide B' i₂.injective)
    rw [show (B'.core (i₂ i)).range = e '' (s.high.curve i).range from (hhigh i).symm, image_image]
    rfl

/-- Every node is presented by a word in some setting. -/
theorem exists_isPresentedBy :
    ∃ (s : LayeredSetting N.genus) (w : List (SignedBand s.surface.carrier)),
      N.IsPresentedBy s w := by
  obtain ⟨s⟩ := exists_layeredSetting N.genus
  exact ⟨s, N.exists_word_isPresentedBy s rfl⟩

end Canon.SplittingNode
