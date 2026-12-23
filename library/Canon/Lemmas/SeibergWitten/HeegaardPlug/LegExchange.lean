/-
Signs over the disc of two turns about handles of one kind.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DiscSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldsInFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SwappedHandles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnDiscs
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The exchange over a disc of frames

Two turns about handles of one kind run through a disc of frames. Over the whole disc the two copies
of the plug can be exchanged, and so there are signs for both copies together.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.holds_exists_areSignsOver`
-/

open Filter Manifold Metric FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.VortexSurface FloerAnalysis
open scoped ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

private theorem eq_swap_of_swapMatrix_ne_zero {ι : Type*} [DecidableEq ι] {i h k l : ι}
    (hkl : swapMatrix i h k l ≠ 0) : l = Equiv.swap i h k := by
  unfold swapMatrix at hkl
  rw [Equiv.swap_apply_def]
  split_ifs at hkl ⊢ <;> aesop

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

section Plug

variable {thin₁ : Set (S × ℝ)} {d ε₁ δ₁ μ B : ℝ} {F₁ : PlugField o ι a b c thin₁ T L} {A₁ : Set M}
  {H : Handle w d} {N : AlignedField F₁ A₁ H P ν ε₁ δ₁ μ B} {s : FineScale w d} {Z : StripSize g}

set_option maxHeartbeats 1000000 in -- the types of both copies are compared
omit [RiemannSurface S] in
/-- Signs over a disc of data whose copies can be exchanged. -/
private theorem exists_areSignsOver_of_areSides (hr : s.right + s.room < B) (hB : H.core < B)
    {Q Q' : DataPath M ℂ} {G G' : ℂ → ExactField o} {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    (hG : ∀ z, (G z).form = N.form ∧ Q.frame z = fun k y => -(G z).frame k y)
    (hG' : ∀ z, (G' z).form = N.form ∧ Q'.frame z = fun k y => -(G' z).frame k y)
    (h : ∀ z, ExchangeSide.AreSides (Q.datum z) (Q'.datum z) Z
      (fun e i j => m (edgeHandle i e) (edgeHandle j e)) (N.exchangeSide s m (-1) (G z) 0 0)
        (N.exchangeSide s m 1 (G' z) 0 0)) :
    ∃ t t' u u' J C f, Q.AreSignsOver Q' (closedBall 0 1) Z.green t t' u u' J C f ∧
      ∀ z : closedBall (0 : ℂ) 1, ∃ G G' : ExactField o, G.form = N.form ∧ G'.form = N.form ∧
        (Q.frame z = fun k y => -G.frame k y) ∧ (Q'.frame z = fun k y => -G'.frame k y) ∧
          N.IsExchange s Z G G' m (t z).term (t' z).term (J z) (C z) := by
  have h4 : IsStatic (1 / Z.c) Z.green :=
    IsStatic.dilatedOperator ⟨intervalInverse Z.α Z.β, isSymmetric_intervalInverse (h 0).lt
      subset_rfl, isCompactOperator_intervalInverse _ _, injective_intervalInverse (h 0).lt,
        (one_smul ℝ _).symm⟩ Z.c_pos
  have h5 := DataPath.exists_areSignsOver (H := IntervalFunctions g Z.α Z.β) (R := Z.green) Q Q'
    (isCompact_closedBall 0 1) (convex_closedBall 0 1) ⟨0, mem_closedBall_self zero_le_one⟩
    (one_div_pos.2 Z.c_pos).ne' h4 (Φ := fun t t' J C => ∀ z : closedBall (0 : ℂ) 1,
      N.IsExchange s Z (G z) (G' z) m (t z).term (t' z).term (J z) (C z))
    fun {t t'} ht ht' _ _ =>
      have h1 := AlignedField.exists_forall_isExchange_of_frame hr hB (fun z => (hG z).1)
        (fun z => (hG' z).1) (fun z => (hG z).2) (fun z => (hG' z).2)
        (z := fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) continuous_subtype_val 0
        (fun z => h z) ht ht' (fun z => (t z).isInvertible_line) fun z => (t' z).isInvertible_line
      h1.imp fun _ h1 => h1.imp fun _ h1 => ⟨h1.2, h1.1⟩
  obtain ⟨t, t', u, u', J, C, f, h5, h6⟩ := h5
  exact ⟨t, t', u, u', J, C, f, h6, fun z =>
    ⟨G z, G' z, (hG z).1, (hG' z).1, (hG z).2, (hG' z).2, h5 z⟩⟩

end Plug

/-- **Signs over the disc of two turns** about handles of one kind, and the complex structures which
exchange the two copies. The spinors have the same direction in all handles. -/
theorem IsAligning.holds_exists_areSignsOver (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) :
    HoldsWithScale F w A P ν ε δ fun {_ _ _ _ _} s _ N => ∀ {Z : StripSize g}, N.IsStripSize s Z →
      ∀ {m : M → Fin 3 → ℝ} {j : Fin 2 → Fin g ⊕ Fin g} {K : Fin 2 → ℝ × ℝ → ExactField o}
        {Q : Fin 2 → DataPath M ℂ} {p : Fin 3 → closedBall (0 : ℂ) 1}, N.IsLegDisc m j K Q p →
      ∀ {n : Fin 3 → ℝ}, (∀ i, ∀ y ∈ (N.handle i).target, m y = n) → (j 0).isLeft = (j 1).isLeft →
      ∃ t t' u u' J C f, (Q 0).AreSignsOver (Q 1) (closedBall 0 1) Z.green t t' u u' J C f ∧
        ∀ z : closedBall (0 : ℂ) 1, ∃ G G' : ExactField o, G.form = N.form ∧ G'.form = N.form ∧
          ((Q 0).frame z = fun k y => -G.frame k y) ∧ ((Q 1).frame z = fun k y => -G'.frame k y) ∧
          N.IsExchange s Z G G' (swapMatrix (j 0) (j 1)) (t z).term (t' z).term (J z) (C z) := by
  have h0 : HoldsWithScale F w A P ν ε δ fun {_ _ H _ B} s _ _ => s.right + s.room < B ∧
      H.core < B := by
    refine .of_isFlat ⟨0, 0, 1, one_pos, fun l d H a₀ a₁ b₁ _ _ _ _ _ => .of_forall fun n =>
      .of_forall fun _ => .of_forall fun _ H' hr _ => ?_⟩
    filter_upwards [eventually_gt_atTop H'.core, eventually_gt_atTop (b₁ + l)] with B hB hr
    exact .of_forall fun _ => .of_forall fun μ N _ => ⟨hr, hB⟩
  refine (h0.and (hA.holds_areSides hw)).mono ?_
  intro i d H μ B s η N ⟨⟨hr, hB⟩, h⟩ Z hZ m j K Q p hQ n hm hj
  have hG := N.exists_forall_frame_eq (hQ.frame_eq 0)
  have hG' := N.exists_forall_frame_eq (hQ.frame_eq 1)
  have h1 := exists_continuous_swapMatrix (j 0) (j 1)
  obtain ⟨G, hG⟩ := hG
  obtain ⟨G', hG'⟩ := hG'
  obtain ⟨C₀, -, -, h1, h2⟩ := h1
  have h3 (z : ℂ) := h hZ (h1 ▸ (h2 1).1)
    (fun k l hkl => (AlignedField.eq_of_swapMatrix_ne_zero hm hj 0 hkl le_rfl).1)
    (Q := Q 0) (Q' := Q 1) (z := z) (z' := z)
    (fun k l hkl => eq_swap_of_swapMatrix_ne_zero hkl ▸ hQ.isFrameIdentification z k)
    (fun k l hkl => by
      rw [hQ.direction_eq, hQ.direction_eq]
      exact (AlignedField.eq_of_swapMatrix_ne_zero hm hj 0 hkl le_rfl).2)
    (hG z).1 (hG' z).1 (hG z).2 (hG' z).2 (A₁ := 0) (φ₁ := 0) (A₂ := 0) (φ₂ := 0)
  exact exists_areSignsOver_of_areSides hr hB hG hG' h3

end SeibergWitten.HeegaardPlug
