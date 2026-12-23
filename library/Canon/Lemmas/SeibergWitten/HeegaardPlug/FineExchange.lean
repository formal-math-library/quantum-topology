/-
Two copies of fine fields can be exchanged.
-/
import Canon.Lemmas.MonopoleFloer.Signs.MassTerm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BarrierPlace
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSides

/-!
# The exchange of two copies of fine fields

For fine fields the barriers of all handles end at the same place of the wide strip. So two copies
of such a field can be exchanged.

## Main results

* `SeibergWitten.HeegaardPlug.IsAligning.holds_areSides`: **two copies can be exchanged.**
* `SeibergWitten.HeegaardPlug.IsAligning.holds_exists_isExchange`: the exchange of two copies with
  the same data exists.
-/

open Filter Manifold Metric FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug.IsAligning

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **Two copies of fine fields can be exchanged**, if the frames and the directions of their data
agree in the handles where the matrix `m` is not zero. -/
theorem holds_areSides (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) :
    HoldsWithScale F w A P ν ε δ fun {_ _ H _ B} s _ N => ∀ {Z : StripSize g}, N.IsStripSize s Z →
      ∀ {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}, m ∈ Matrix.orthogonalGroup _ ℝ →
      (∀ i j, m i j ≠ 0 → i.isLeft = j.isLeft) → ∀ {V V' : Type} [NormedAddCommGroup V]
        [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {Q : DataPath M V}
        {Q' : DataPath M V'} {z : V} {z' : V'},
      (∀ i j, m i j ≠ 0 → IsFrameIdentification (Q.frame z) (Q'.frame z')
        (N.exchange i j (H.radius 0))) →
      (∀ i j, m i j ≠ 0 → ∀ p ∈ ball 0 B,
        Q'.direction (N.handle j p) = Q.direction (N.handle i p)) →
      ∀ {G G' : ExactField o}, G.form = N.form → G'.form = N.form →
      (Q.frame z = fun k y => -G.frame k y) → (Q'.frame z' = fun k y => -G'.frame k y) →
      ∀ {A₁ φ₁ A₂ φ₂ : ℝ → ℝ → M → ℍ[ℝ]}, ExchangeSide.AreSides (Q.datum z) (Q'.datum z') Z
        (fun e i j => m (edgeHandle i e) (edgeHandle j e)) (N.exchangeSide s m (-1) G A₁ φ₁)
          (N.exchangeSide s m 1 G' A₂ φ₂) := by
  refine .of_isFlat ⟨156, 3, 1, one_pos, fun l d H a₀ a₁ b₁ hl hd hH _ _ => ?_⟩
  filter_upwards [hA.tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hε
  refine .of_forall fun _ => .of_forall fun _ H' hr _ => ?_
  filter_upwards [eventually_gt_atTop H'.core] with B hB
  refine .of_forall fun _ => ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ N _ Z hZ m hm hm' V V' _ _ _ _ Q Q' z z' hQ hQ' G
    G' hG hG' hGQ hGQ' A₁ φ₁ A₂ φ₂
  exact AlignedField.areSides hZ hl hw (by linarith) hε hμ
    (hA.barrierPlace_spec N _ hl hw (by linarith) hε hμ) hr hB hm hm' hQ hQ' hG hG' hGQ hGQ'

/-- **The exchange of two copies with the same data** exists for fine fields. -/
theorem holds_exists_isExchange (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) :
    HoldsWithScale F w A P ν ε δ fun {_ _ _ _ _} s _ N => ∀ {Z : StripSize g}, N.IsStripSize s Z →
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath M V} {v : V}
        {G : ExactField o}, G.form = N.form → (Q.frame v = fun k y => -G.frame k y) →
      ∃ J C, N.IsExchange s Z G G 1 (Q.datum v).massTerm (Q.datum v).massTerm J C := by
  have h0 : HoldsWithScale F w A P ν ε δ fun {_ _ _ μ _} _ _ _ => 0 < μ :=
    .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => .of_forall fun _ =>
      .of_forall fun _ => .of_forall fun _ _ _ _ => .of_forall fun _ => .of_forall fun _ =>
        eventually_nhdsWithin_of_forall fun μ hμ N _ => hμ⟩
  refine (h0.and (hA.holds_areSides hw)).mono ?_
  intro n d H μ B s η N ⟨hμ, h⟩ Z hZ V _ _ Q v G hG hGQ
  have h1 {i j : Fin g ⊕ Fin g} (h : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) i j ≠ 0) :
      i = j := by
    by_contra h2
    exact h (Matrix.one_apply_ne h2)
  refine AlignedField.exists_isExchange (h hZ (one_mem _) (fun i j h => by rw [h1 h])
    (fun i j h => ?_) (fun i j h p _ => by rw [h1 h]) hG hG hGQ hGQ)
      (Q.isInvertible_massTerm v) (Q.isInvertible_massTerm v)
  obtain rfl := h1 h
  exact N.isFrameIdentification_exchange hμ.ne' fun _ _ => rfl

end SeibergWitten.HeegaardPlug.IsAligning
