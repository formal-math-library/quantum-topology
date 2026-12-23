/-
Two copies of fine fields whose frames agree in the handles can be exchanged.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineExchange

/-!
# The exchange of two copies with different frames

Two copies of a fine field in different frames can be exchanged, if the frames agree in all handles
that the exchange mixes.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.holds_exists_isExchange_of_frames`: **the exchange**
  exists.
-/

open Manifold Metric FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug.IsAligning

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **The exchange of two copies in different frames.** The bases `G` and `G'` have the one-form of
the fine field, and their frames and the direction `n` agree in the handles where the matrix `m` is
not zero. -/
theorem holds_exists_isExchange_of_frames (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) :
    HoldsWithScale F w A P ν ε δ fun {_ _ H _ B} s _ N => ∀ {Z : StripSize g}, N.IsStripSize s Z →
      ∀ {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}, m ∈ Matrix.orthogonalGroup _ ℝ →
      ∀ {G G' : ExactField o}, G.form = N.form → G'.form = N.form → ∀ {n : M → Fin 3 → ℝ},
      (∀ i j, m i j ≠ 0 → i.isLeft = j.isLeft ∧
        IsFrameIdentification G.frame G'.frame (N.exchange i j (H.radius 0)) ∧
          ∀ p ∈ ball 0 B, n (N.handle j p) = n (N.handle i p)) →
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q Q' : DataPath M V} {v : V},
        Q.direction = n → Q'.direction = n → (Q.frame v = fun k y => -G.frame k y) →
        (Q'.frame v = fun k y => -G'.frame k y) →
      ∃ J C, N.IsExchange s Z G G' m (Q.datum v).massTerm (Q'.datum v).massTerm J C := by
  refine (hA.holds_areSides hw).mono ?_
  intro i d H μ B s η N h Z hZ m hm G G' hG hG' n hn V _ _ Q Q' v hQ hQ' hGQ hGQ'
  refine AlignedField.exists_isExchange (h hZ hm (fun i j hij => (hn i j hij).1) (fun i j hij => ?_)
    (fun i j hij p hp => ?_) hG hG' hGQ hGQ') (Q.isInvertible_massTerm v)
      (Q'.isInvertible_massTerm v)
  · obtain ⟨h1, h2, h3⟩ := (hn i j hij).2.1
    rw [hGQ, hGQ']
    exact ⟨h1, h2, fun x hx k => (map_neg _ _).trans (congrArg Neg.neg (h3 x hx k))⟩
  · rw [hQ, hQ']
    exact (hn i j hij).2.2 p hp

end SeibergWitten.HeegaardPlug.IsAligning
