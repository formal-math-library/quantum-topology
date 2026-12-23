/-
The frames of two turns are exchanged near the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SwapMatrix
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnWay

/-!
# The frames of two turns

On the way of a full turn about a handle the frames move. If two copies of the plug turn about two
handles, then the frames of both copies are exchanged at each time near the handles, and the handles
of both turns change their places.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.isFrameIdentification_turns`: **the frames of two turns**
  are exchanged.
-/

open HeegaardFloer Manifold Metric FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- The exchange of two indices has one entry in each row. -/
private theorem eq_swap_of_ne_zero {I : Type*} [DecidableEq I] {i h k l : I}
    (hkl : swapMatrix i h k l ≠ 0) : l = Equiv.swap i h k := by
  by_cases h1 : i = h
  · subst h1
    have h2 : k = l := by
      by_contra h2
      exact hkl (by simp [swapMatrix, h2])
    rw [← h2, Equiv.swap_self]
    rfl
  by_cases h2 : k = h ∧ l = i
  · rw [h2.1, h2.2, Equiv.swap_apply_right]
  by_cases h3 : k = i ∧ l = h
  · rw [h3.1, h3.2, Equiv.swap_apply_left]
  by_cases h4 : k = l ∧ k ≠ i ∧ k ≠ h
  · rw [Equiv.swap_apply_of_ne_of_ne h4.2.1 h4.2.2, h4.1]
  exact (hkl (by simp only [swapMatrix, if_neg h1, if_neg h2, if_neg h3, if_neg h4])).elim

/-- **The frames of two turns** about the handles `j 0` and `j 1` are exchanged near the handles. -/
theorem AlignedField.isFrameIdentification_turns (hμ : 0 < μ) (hB : H.radius 0 < B)
    {y : Fin 2 → SymmetricProductSpace S g} {x : Fin 2 → Fin g ⊕ Fin g → ℝ}
    {j : Fin 2 → Fin g ⊕ Fin g} {ζ : ℝ} {G : ExactField o} {G₀ G₁ : Fin 2 → ExactField o}
    {Θ : Fin 2 → Fin 3 → ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K K' : Fin 2 → ℝ × ℝ → ExactField o}
    (hG : ∀ i, (G₁ i).frame = N.frame)
    (h : ∀ i, N.IsTurnWay (y i) (x i) (j i) ζ G (G₀ i) (G₁ i) (Θ i) (K i) (K' i)) (i : Fin 2)
    {k k' : Fin g ⊕ Fin g}
    (hk : (![swapMatrix (j 0) (j 1), (swapMatrix (j 0) (j 1))ᵀ] i : Matrix _ _ ℝ) k k' ≠ 0)
    (t : ℝ) :
    IsFrameIdentification (K i (t, 0)).frame (K i.rev (t, 0)).frame
      (N.exchange k k' (H.radius 0)) := by
  have hs (k) : ball 0 (H.radius 0) ⊆ (N.handle k).source :=
    (ball_subset_ball hB.le).trans (N.isScaled k).source_eq.ge
  have hL (i k) : N.handle k '' ball 0 (H.radius 0) ⊆
      N.calm (y i) (Function.update (x i) (j i) (x i (j i) + w)) (j i) := by
    obtain rfl | h := eq_or_ne k (j i)
    · exact (image_mono ball_subset_closedBall).trans
        (subset_union_right.trans subset_union_left)
    · rintro _ ⟨q, hq, rfl⟩
      exact .inr fun h2 => disjoint_left.1 (N.disjoint h) (.inl ((N.handle k).map_source (hs k hq)))
        (.inl h2)
  have key (h1 : k' = Equiv.swap (j i) (j i.rev) k) : IsFrameIdentification (K i (t, 0)).frame
      (K i.rev (t, 0)).frame (N.exchange k k' (H.radius 0)) := by
    subst h1
    exact N.isFrameIdentification_exchange hμ.ne' fun p hp =>
      (h i).isCopyWay.frameMatrix_swap N hμ.ne' hB.le (h i.rev).isCopyWay (hG i) (hG i.rev)
        (fun k => subset_inter (hL i k) (hL i.rev k)) (h i).isFullTurn (h i.rev).isFullTurn t k hp
  refine key ?_
  fin_cases i
  · exact eq_swap_of_ne_zero hk
  · have h1 : k = Equiv.swap (j 0) (j 1) k' := eq_swap_of_ne_zero hk
    show k' = Equiv.swap (j 1) (j 0) k
    rw [h1, Equiv.swap_comm, Equiv.swap_apply_self]

end SeibergWitten.HeegaardPlug
