/-
Two copies of the plug can be exchanged for all fine fields.
-/
import Canon.Lemmas.MonopoleFloer.Signs.MassTerm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BarrierPlace
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSides

/-!
# Exchanges for fine fields

Two copies of the plug with the frame of a fine field have a complex structure which exchanges them.
It may mix the cores of all handles of one kind.

## Main result

* `SeibergWitten.HeegaardPlug.holdsWithScale_exists_isExchange`: **exchanges for fine fields.**
-/

open Filter Manifold Metric FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **Two copies of the plug can be exchanged**, for all fine fields. The exchange may mix the cores
of all handles of one kind. -/
theorem holdsWithScale_exists_isExchange (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) :
    HoldsWithScale F w A P ν ε δ fun {_ _ _ _ _} s _ N => ∀ {Z : StripSize g}, N.IsStripSize s Z →
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath M V} {v : V},
        (Q.frame v = fun k y => -N.frame k y) →
        ∀ {n : Fin 3 → ℝ}, (∀ i, ∀ y ∈ (N.handle i).target, Q.direction y = n) →
          ∀ {m}, m ∈ Matrix.orthogonalGroup (Fin g ⊕ Fin g) ℝ →
            (∀ i j, m i j ≠ 0 → i.isLeft = j.isLeft) → ∃ J C, N.IsExchange s Z N.toExactField
              N.toExactField m (Q.datum v).massTerm (Q.datum v).massTerm J C := by
  refine .of_isFlat ⟨156, 3, 1, one_pos, fun l d H a₀ a₁ b₁ hl hd hH _ _ => ?_⟩
  filter_upwards [hA.tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hε
  refine .of_forall fun K => .of_forall fun α H' hH' _ => ?_
  filter_upwards [eventually_gt_atTop H'.core] with B hB
  refine .of_forall fun _ => ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ N _ Z hZ V _ _ Q v hQ n₀ hn m hm hm'
  have h1 (j) (p) (hp : p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B) :
      N.handle j p ∈ (N.handle j).target :=
    (N.handle j).map_source ((N.isScaled j).source_eq.symm ▸ hp)
  refine AlignedField.exists_isExchange (AlignedField.areSides hZ hl hw (by linarith) hε hμ
    (hA.barrierPlace_spec N _ hl hw (by linarith) hε hμ) hH' hB hm hm' (fun i j _ => ?_)
      (fun i j _ p hp => ?_) rfl rfl hQ hQ) (Q.isInvertible_massTerm v) (Q.isInvertible_massTerm v)
  · refine N.isFrameIdentification_exchange hμ.ne' fun p hp => ?_
    have h2 (x : M) : frameMatrix N.isFrame (Q.frame v) x = -1 :=
      frameMatrix_eq_of_forall_eq_sum_smul N.isFrame fun k => by simp [hQ, Matrix.one_apply]
    rw [h2, h2]
  · rw [hn _ _ (h1 _ _ hp), hn _ _ (h1 _ _ hp)]

end SeibergWitten.HeegaardPlug
