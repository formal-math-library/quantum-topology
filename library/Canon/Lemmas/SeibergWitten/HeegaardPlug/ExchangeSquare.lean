/-
Exchanges of two copies of the plug in turned boxes.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DiscSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscExchange

/-!
# Squares of exchanges

The frames of two copies of the plug move along a path, and one handle of each copy is turned on the
way, once or not at all. Then the exchange of both copies may be carried along, and it leads through
exchanges in turned boxes. They belong to a square of complex structures, together with the
exchanges in the boxes that rest.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_turnedSquare`: **the square.**
-/

open FloerAnalysis Function Manifold Metric FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface Set
open scoped ContDiff Real

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {w d : ℝ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}
  {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The side of one copy** whose handle `j` has a turned box. -/
abbrev turnedSide (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d)
    (m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (τ : ℝ) (G : ExactField o) (j : Fin g ⊕ Fin g)
    (q : ℝ × ℝ) : ExchangeSide M g :=
  N.boxSide s m τ G (update (fun _ => s.exchangeBox) j (turnedBox s.exchangeBox q)) 0 0

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] [RiemannSurface S] in
private theorem turnedSide_eq {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} {τ : ℝ}
    {G : ExactField o} {j : Fin g ⊕ Fin g} {q : ℝ × ℝ} (hq : q.1 = 0 ∨ q.1 = 2 * π ∨ q.2 = 0) :
    N.turnedSide s m τ G j q = N.exchangeSide s m τ G 0 0 := by
  rw [turnedSide, turnedBox_eq_self hq, Function.update_eq_self j fun _ => s.exchangeBox]
  rfl

private theorem contDiff_update_turnedBox (s : FineScale w d) (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] (j k : Fin g ⊕ Fin g) :
    ContDiff ℝ ∞ fun x : (V × (ℝ × ℝ)) × EuclideanSpace ℝ (Fin 3) =>
      update (fun _ => s.exchangeBox) j (turnedBox s.exchangeBox x.1.2) k x.2 := by
  obtain rfl | hk := eq_or_ne k j
  · simp only [update_self]
    exact (contDiff_turnedBox s.contDiff_exchangeBox).comp
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  · simp only [update_of_ne hk]
    exact s.contDiff_exchangeBox.comp contDiff_snd

private theorem exists_update_turnedBox_eq_zero (s : FineScale w d) (j : Fin g ⊕ Fin g) :
    ∃ r < s.right + s.room, ∀ (q : ℝ × ℝ) (k : Fin g ⊕ Fin g), ∀ p ∉ ball 0 r,
      update (fun _ => s.exchangeBox) j (turnedBox s.exchangeBox q) k p = 0 := by
  obtain ⟨r, hr, h0⟩ := s.isBox_exchangeBox.exists_turnedBox_eq_zero
  refine ⟨r, hr, fun q k p hp => ?_⟩
  obtain rfl | hk := eq_or_ne k j
  · rw [update_self, h0 q p hp]
  · rw [update_of_ne hk, ← turnedBox_eq_self (f := s.exchangeBox) (q := 0) (.inl rfl), h0 _ p hp]

omit [ConnectedSpace M] [RiemannSurface S] in
/-- The sides move smoothly. -/
private theorem isMoving_turnedSide (hr : s.right + s.room < B) (hH : H.core < B) {Q : DataPath M V}
    {G : V → ExactField o} (hG : ∀ z, (G z).form = N.form)
    (hGQ : ∀ z, Q.frame z = fun k y => -(G z).frame k y)
    (m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (τ : ℝ) (j : Fin g ⊕ Fin g) :
    ExchangeSide.IsMoving fun u : V × (ℝ × ℝ) => N.turnedSide s m τ (G u.1) j u.2 := by
  obtain ⟨r, hr₀, h0⟩ := exists_update_turnedBox_eq_zero s j
  have h1 : ContMDiff (𝓘(ℝ, V × (ℝ × ℝ)).prod (𝓡 3)) (𝓘(ℝ, V).prod (𝓡 3)) ∞
      fun p : (V × (ℝ × ℝ)) × M => (p.1.1, p.2) :=
    (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h2 : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : V × M => N.exchangeUnit (G p.1).field p.2 :=
    contMDiff_exchangeUnit_frames (by linarith [s.right_pos, s.nine_le_room]) hH hG hGQ
  have h3 := h2.comp h1
  rw [Function.comp_def] at h3
  exact isMoving_boxSide (G := fun u : V × (ℝ × ℝ) => G u.1) h3
    (f := fun u => update (fun _ => s.exchangeBox) j (turnedBox s.exchangeBox u.2))
      (contDiff_update_turnedBox s V j) (hr₀.trans hr) (fun u => h0 u.2) m τ 0 0

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] in
private theorem exchange_congr {D D' : SliceDatum} {B : Bool → Matrix (Fin g) (Fin g) ℝ}
    {E₁ E₂ : ExchangeSide D.Slice g} {E₁' E₂' : ExchangeSide D'.Slice g}
    (h₁ : ExchangeSide.AreSides D D' Z B E₁ E₁') (h₂ : ExchangeSide.AreSides D D' Z B E₂ E₂')
    (h : E₁ = E₂) (h' : E₁' = E₂') : h₁.exchange = h₂.exchange := by
  subst h h'
  rfl

/-- **The exchange with turned boxes** in the handles `i` and `j` of two copies. -/
def IsTurnedExchange (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d) (Z : StripSize g)
    (G G' : ExactField o) (i j : Fin g ⊕ Fin g) (q : ℝ × ℝ) {Q Q' : DataPath M V} {z : V}
    (J : DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) Q Q' z →L[ℝ]
      DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) Q Q' z) : Prop :=
  ∃ h : ExchangeSide.AreSides (Q.datum z) (Q'.datum z) Z
    (fun e k l => swapMatrix i j (edgeHandle k e) (edgeHandle l e))
      (N.turnedSide s (swapMatrix i j) (-1) G i q) (N.turnedSide s (swapMatrix i j) 1 G' j q),
    J = h.exchange

set_option maxHeartbeats 800000 in -- the types of the complex structures are long
/-- **A square of exchanges.** The frames of two copies of the plug move along `γ`, and the handles
`i` and `j` are turned by the angle `α`. The boxes rest on one side of the square, and on the
opposite side they are turned. On the other two sides nothing changes. -/
theorem exists_turnedSquare (hZ : N.IsStripSize s Z) (h : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d)
    (hε : ε < 1 / 2) (hμ : 0 < μ) (hx₀ : (∀ j, N.rayPlace s s.right j = N.barrierPlace s) ∧
      μ * s.room ≤ -((1 - 2 * ε) * N.barrierPlace s))
    (hs : s.handle.IsRaised H s.left s.right) (hH : H.core < B) {i j : Fin g ⊕ Fin g}
    (hij : i.isLeft = j.isLeft) {Q Q' : DataPath M V}
    (hQ : ∀ z k l, swapMatrix i j k l ≠ 0 → IsFrameIdentification (Q.frame z) (Q'.frame z)
      (N.exchange k l (H.radius 0)))
    (hQ' : ∀ k l, swapMatrix i j k l ≠ 0 → ∀ p ∈ ball 0 B,
      Q'.direction (N.handle l p) = Q.direction (N.handle k p)) {G G' : V → ExactField o}
    (hG : ∀ z, (G z).form = N.form) (hG' : ∀ z, (G' z).form = N.form)
    (hGQ : ∀ z, Q.frame z = fun k y => -(G z).frame k y)
    (hGQ' : ∀ z, Q'.frame z = fun k y => -(G' z).frame k y) {γ : unitInterval → V}
    (hγ : Continuous γ) (t : V) {α : unitInterval → ℝ} (hα : Continuous α)
    (hα0 : α 0 = 0 ∨ α 0 = 2 * π) (hα1 : α 1 = 0 ∨ α 1 = 2 * π)
    {β : ∀ v, (Q.datum (γ v)).ZeroTerm} {β' : ∀ v, (Q'.datum (γ v)).ZeroTerm}
    (hβ : Continuous fun v => (Q.sliceChange (γ v) t).arrowCongr (Q.sliceChange (γ v) t) (β v))
    (hβ' : Continuous fun v => (Q'.sliceChange (γ v) t).arrowCongr (Q'.sliceChange (γ v) t) (β' v))
    (hi : ∀ v, ((Q.datum (γ v)).line (.const ℝ (β v))).IsInvertible)
    (hi' : ∀ v, ((Q'.datum (γ v)).line (.const ℝ (β' v))).IsInvertible)
    {J C : ∀ v, DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) Q Q' (γ v) →L[ℝ]
      DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) Q Q' (γ v)}
    (hJ : ∀ v, N.IsExchange s Z (G (γ v)) (G' (γ v)) (swapMatrix i j) (β v) (β' v) (J v) (C v)) :
    ∃ J₁ C₁ : ∀ y : unitInterval × unitInterval,
        DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) Q Q' (γ y.1) →L[ℝ]
          DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) Q Q' (γ y.1),
      AreCopiesStructures (fun y : unitInterval × unitInterval => Q.sliceChange (γ y.1) t)
        (fun y => Q'.sliceChange (γ y.1) t) Z.green (fun y => -(Q.datum (γ y.1)).green (β y.1))
          Z.green (fun y => -(Q'.datum (γ y.1)).green (β' y.1)) J₁ C₁ ∧
      (∀ y, N.IsTurnedExchange s Z (G (γ y.1)) (G' (γ y.1)) i j (α y.1, y.2) (J₁ y)) ∧
      (∀ v, J₁ (v, 0) = J v) ∧ (∀ u, J₁ (0, u) = J 0) ∧ ∀ u, J₁ (1, u) = J 1 := by
  have hr : s.right + s.room < B := by
    have h1 := hs.core_eq
    linarith [s.hasLongRay.add_le_tubeLength, s.handle.tubeLength_le_core]
  obtain ⟨R, -, -, hR, h1⟩ := exists_continuous_swapMatrix i j
  have hm := hR ▸ (h1 1).1
  have hm' (k l) (hkl : swapMatrix i j k l ≠ 0) : k.isLeft = l.isLeft := by
    obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (h1 1).2 k l (hR ▸ hkl)
    exacts [rfl, hij, hij.symm]
  have h0 (l : Fin g ⊕ Fin g) (q : ℝ × ℝ) (k : Fin g ⊕ Fin g) :
      s.IsBox (update (fun _ => s.exchangeBox) l (turnedBox s.exchangeBox q) k) := by
    obtain rfl | hk := eq_or_ne k l
    · rw [update_self]
      exact s.isBox_exchangeBox.turnedBox q
    · rw [update_of_ne hk]
      exact s.isBox_exchangeBox
  have h1 (y : unitInterval × unitInterval) : ExchangeSide.AreSides (Q.datum (γ y.1))
      (Q'.datum (γ y.1)) Z (fun e k l => swapMatrix i j (edgeHandle k e) (edgeHandle l e))
        (N.turnedSide s (swapMatrix i j) (-1) (G (γ y.1)) i (α y.1, y.2))
          (N.turnedSide s (swapMatrix i j) 1 (G' (γ y.1)) j (α y.1, y.2)) :=
    areSides_boxSide hZ h hw hd hε hμ hx₀ hs hH hm hm' (hQ _) hQ' (hG _) (hG' _) (hGQ _) (hGQ' _)
      (h0 i _) (h0 j _) fun _ _ hkl => update_box_eq hkl _ _
  have h2 (y : unitInterval × unitInterval) (hy : α y.1 = 0 ∨ α y.1 = 2 * π ∨ (y.2 : ℝ) = 0) :
      (h1 y).exchange = J y.1 := by
    obtain ⟨h3, h4, -⟩ := hJ y.1
    rw [h4]
    exact exchange_congr _ _ (turnedSide_eq hy) (turnedSide_eq hy)
  obtain ⟨C₁, hC₁⟩ := ExchangeSide.exists_areCopiesStructures_of_isMoving
    (Q.comp contDiff_fst) (Q'.comp contDiff_fst)
    (s := fun y : unitInterval × unitInterval => (γ y.1, (α y.1, (y.2 : ℝ)))) (by fun_prop)
    (t, (0 : ℝ × ℝ)) (isMoving_turnedSide hr hH hG hGQ _ _ i)
    (isMoving_turnedSide hr hH hG' hGQ' _ _ j) h1 (β := fun y => β y.1) (β' := fun y => β' y.1)
    (hβ.comp continuous_fst) (hβ'.comp continuous_fst) (fun y => hi y.1) fun y => hi' y.1
  exact ⟨_, C₁, hC₁, fun y => ⟨h1 y, rfl⟩, fun v => h2 (v, 0) (.inr (.inr rfl)),
    fun u => h2 (0, u) (hα0.imp_right .inl), fun u => h2 (1, u) (hα1.imp_right .inl)⟩

end SeibergWitten.HeegaardPlug.AlignedField
