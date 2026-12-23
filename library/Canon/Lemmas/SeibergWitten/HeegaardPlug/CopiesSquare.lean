/-
The square of complex structures for two copies of the plug which turn.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CarriedSquares
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldsInFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedSquares

/-!
# The square of complex structures along copies

One handle of each copy of the plug makes a full turn, while the frames move along one side of a
disc of data. The complex structures which exchange both copies lead from the given ones over those
in turned boxes to those which are carried by the turns of the sections.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_square`: **the square.**
-/

open FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface Set UniformSpace
open scoped ContDiff Manifold Matrix Quaternion Real

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

open private swap_eq from Canon.Lemmas.SeibergWitten.HeegaardPlug.CopiedHandles

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {S : Type*} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {ι : S → Y} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {A : Set Y} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

set_option maxHeartbeats 1600000 in -- the types of the complex structures are long
/-- **The square of complex structures** for both copies. -/
theorem AlignedField.exists_square (N : AlignedField F A H P ν ε δ μ B) {s : FineScale w d}
    {Z : StripSize g} (hZ : N.IsStripSize s Z) (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d)
    (hε : ε < 1 / 2) (hμ : 0 < μ) (hx₀ : (∀ j, N.rayPlace s s.right j = N.barrierPlace s) ∧
      μ * s.room ≤ -((1 - 2 * ε) * N.barrierPlace s)) (hsH : s.handle.IsRaised H s.left s.right)
    (hHB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hH : H.core < B) {thin₀ : Set (S × ℝ)} {F₀ : PlugField o ι a b c thin₀ T L}
    (hF₀ : N.IsFlat F₀.scale (Sum.elim F₀.lower F₀.upper)) (hF : F₀.form = F.form)
    {m : Y → Fin 3 → ℝ} (hmN : ∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0])
    {j : Fin 2 → Fin g ⊕ Fin g} (hj : (j 0).isLeft = (j 1).isLeft)
    {y : Fin 2 → SymmetricProductSpace S g} {x : Fin 2 → Fin g ⊕ Fin g → ℝ} {ζ : ℝ}
    {G₀ : ExactField o} {Z₀ Z₁ : Fin 2 → ExactField o}
    {Θ : Fin 2 → Fin 3 → ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {K K' : Fin 2 → ℝ × ℝ → ExactField o}
    (hK : ∀ i, N.IsTurnWay (y i) (x i) (j i) ζ G₀ (Z₀ i) (Z₁ i) (Θ i) (K i) (K' i))
    (hZ₁ : ∀ i, N.HasBentNecks (Z₁ i))
    {Q : Fin 2 → DataPath Y ℂ} {p : Fin 3 → closedBall (0 : ℂ) 1} (hL : N.IsLegDisc m j K Q p)
    {t : ∀ z : closedBall (0 : ℂ) 1, ((Q 0).datum z).Limit}
    {t' : ∀ z : closedBall (0 : ℂ) 1, ((Q 1).datum z).Limit}
    (ht : (Q 0).IsMovingLimit (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) t)
    (ht' : (Q 1).IsMovingLimit (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) t')
    {J C : ∀ z : closedBall (0 : ℂ) 1,
      DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) (Q 0) (Q 1) z →L[ℝ]
        DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) (Q 0) (Q 1) z}
    (hJ : ∀ z : closedBall (0 : ℂ) 1, ∃ G G' : ExactField o, G.form = N.form ∧ G'.form = N.form ∧
      ((Q 0).frame z = fun k y => -G.frame k y) ∧ ((Q 1).frame z = fun k y => -G'.frame k y) ∧
        N.IsExchange s Z G G' (swapMatrix (j 0) (j 1)) (t z).term (t' z).term (J z) (C z))
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (hγ1 : ∀ v, γ v ∈ closedBall (0 : ℂ) 1) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ01 : ∀ v, ψ v ∈ Icc (0 : ℝ) 1) (hψ0 : ψ 0 = 0) (hψ1 : ψ 1 = 1)
    (hγK : ∀ v i, (Q i).frame (γ v) = fun l x => -(K i (3 + ψ v, 0)).frame l x)
    {φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {ξ ξ' : ℝ → Y → ℝ} {I I' : ℝ → PairIso Y Y}
    (hξ : ∀ v k, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (H.radius 0),
      ξ v (N.handle k p) = if k = j 0 then φ v p else 0)
    (hξ' : ∀ v k, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (H.radius 0),
      ξ' v (N.handle k p) = if k = j 1 then φ v p else 0)
    (hI : IsPhasedFamily m (fun v => (Q 0).frame (γ v)) (copyTurn (Θ 0 0) ψ) ξ I)
    (hI' : IsPhasedFamily m (fun v => (Q 1).frame (γ v)) (copyTurn (Θ 1 0) ψ) ξ' I')
    {V : ∀ v : unitInterval, Completion (SmoothSection ((Q 0).datum (γ 0)).pairs) ≃L[ℝ]
      Completion (SmoothSection ((Q 0).datum (γ v)).pairs)}
    {V' : ∀ v : unitInterval, Completion (SmoothSection ((Q 1).datum (γ 0)).pairs) ≃L[ℝ]
      Completion (SmoothSection ((Q 1).datum (γ v)).pairs)}
    (hV : ∀ v : unitInterval, N.IsCopiedTurn (K 0 (3, 0)) (K 0 (3 + ψ v, 0)) (I v)
      (V v : Completion (SmoothSection ((Q 0).datum (γ 0)).pairs) →L[ℝ]
        Completion (SmoothSection ((Q 0).datum (γ v)).pairs)))
    (hV' : ∀ v : unitInterval, N.IsCopiedTurn (K 1 (3, 0)) (K 1 (3 + ψ v, 0)) (I' v)
      (V' v : Completion (SmoothSection ((Q 1).datum (γ 0)).pairs) →L[ℝ]
        Completion (SmoothSection ((Q 1).datum (γ v)).pairs))) :
    HasCopiesSquare Z.green Z.green (fun z : closedBall (0 : ℂ) 1 => (Q 0).sliceChange z 0)
      (fun z : closedBall (0 : ℂ) 1 => (Q 1).sliceChange z 0)
      (fun z => -((Q 0).datum z).green (t z).term) (fun z => -((Q 1).datum z).green (t' z).term)
      (fun v : unitInterval => ⟨γ v, hγ1 v⟩) J V V' := by
  obtain ⟨G, hG⟩ := N.exists_forall_frame_eq (hL.frame_eq 0)
  obtain ⟨G', hG'⟩ := N.exists_forall_frame_eq (hL.frame_eq 1)
  have h0 {i : Fin 2} {G E : ExactField o} {z : ℂ} (hG : G.form = N.form)
      (hE : E.form = N.form) (hGQ : (Q i).frame z = fun k y => -G.frame k y)
      (hEQ : (Q i).frame z = fun k y => -E.frame k y) : G = E :=
    ExactField.eq_of_form_eq (funext₂ fun k y => neg_injective
      ((congrFun₂ hGQ k y).symm.trans (congrFun₂ hEQ k y))) (hG.trans hE.symm)
  have hJG (z : closedBall (0 : ℂ) 1) : N.IsExchange s Z (G z) (G' z) (swapMatrix (j 0) (j 1))
      (t z).term (t' z).term (J z) (C z) := by
    obtain ⟨G₁, G₁', h1, h1', h2, h2', h3⟩ := hJ z
    rwa [h0 h1 (hG z).1 h2 (hG z).2, h0 h1' (hG' z).1 h2' (hG' z).2] at h3
  have hGK (v : ℝ) : G (γ v) = N.inFrame (K 0 (3 + ψ v, 0)) :=
    h0 (hG _).1 rfl (hG _).2 (hγK v 0)
  have hGK' (v : ℝ) : G' (γ v) = N.inFrame (K 1 (3 + ψ v, 0)) :=
    h0 (hG' _).1 rfl (hG' _).2 (hγK v 1)
  have hγ2 : Continuous fun v : unitInterval => γ v := hγ.continuous.comp continuous_subtype_val
  have hγ3 : Continuous fun v : unitInterval => (⟨γ v, hγ1 v⟩ : closedBall (0 : ℂ) 1) :=
    hγ2.subtype_mk _
  have hψ2 : Continuous fun v : unitInterval => 2 * π * Real.smoothTransition (ψ v) := by
    have h1 := Real.smoothTransition.continuous.comp hψ.continuous
    exact continuous_const.mul (h1.comp continuous_subtype_val)
  have hβ := ht.comp hγ3
  have hβ' := ht'.comp hγ3
  rw [Function.comp_def] at hβ hβ'
  have hJγ (v : unitInterval) : N.IsExchange (Q := Q 0) (Q' := Q 1) (z := γ v) (z' := γ v) s Z
      (G (γ v)) (G' (γ v)) (swapMatrix (j 0) (j 1)) (t ⟨γ v, hγ1 v⟩).term (t' ⟨γ v, hγ1 v⟩).term
        (J ⟨γ v, hγ1 v⟩) (C ⟨γ v, hγ1 v⟩) := hJG ⟨γ v, hγ1 v⟩
  have hdir (k l : Fin g ⊕ Fin g) (_ : swapMatrix (j 0) (j 1) k l ≠ 0)
      (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ ball 0 B) :
      (Q 1).direction (N.handle l p) = (Q 0).direction (N.handle k p) := by
    have h1 (k : Fin g ⊕ Fin g) : N.handle k p ∈ (N.handle k).target :=
      (N.handle k).map_source ((N.isScaled k).source_eq ▸ hp)
    rw [hL.direction_eq, hL.direction_eq, hmN l _ (h1 l), hmN k _ (h1 k)]
  have h1 := exists_turnedSquare hZ hs hw hd hε hμ hx₀ hsH hH hj (Q := Q 0) (Q' := Q 1)
    (fun z k l hkl => (swap_eq hkl).1 ▸ hL.isFrameIdentification z k) hdir (fun z => (hG z).1)
    (fun z => (hG' z).1) (fun z => (hG z).2) (fun z => (hG' z).2) (γ := fun v => γ v) hγ2 0
    (α := fun v => 2 * π * Real.smoothTransition (ψ v)) hψ2
    (.inl (by simp [hψ0])) (.inr (by simp [hψ1]))
    (β := fun v => (t ⟨γ v, hγ1 v⟩).term) (β' := fun v => (t' ⟨γ v, hγ1 v⟩).term) hβ hβ'
    (fun v => (t ⟨γ v, hγ1 v⟩).isInvertible_line)
    (fun v => (t' ⟨γ v, hγ1 v⟩).isInvertible_line) (J := fun v => J ⟨γ v, hγ1 v⟩)
    (C := fun v => C ⟨γ v, hγ1 v⟩) hJγ
  obtain ⟨J₁, C₁, h1, h2, h3, h4, h5⟩ := h1
  refine ⟨J₁, C₁, h1, h3, h4, h5, fun v => ?_⟩
  have h6 := hJG ⟨γ 0, hγ1 0⟩
  have h7 := h2 (v, 1)
  have h8 := hGK 0
  have h8' := hGK' 0
  rw [hψ0, add_zero] at h8 h8'
  replace h6 : N.IsExchange (Q := Q 0) (Q' := Q 1) (z := γ 0) (z' := γ 0) s Z
      (N.inFrame (K 0 (3, 0))) (N.inFrame (K 1 (3, 0))) (swapMatrix (j 0) (j 1))
        (t ⟨γ 0, hγ1 0⟩).term (t' ⟨γ 0, hγ1 0⟩).term (J ⟨γ 0, hγ1 0⟩) (C ⟨γ 0, hγ1 0⟩) := by
    rw [← h8, ← h8']
    exact h6
  replace h7 : N.IsTurnedExchange (Q := Q 0) (Q' := Q 1) (z := γ v) s Z
      (N.inFrame (K 0 (3 + ψ v, 0))) (N.inFrame (K 1 (3 + ψ v, 0))) (j 0) (j 1)
        (2 * π * Real.smoothTransition (ψ v), 1) (J₁ (v, 1)) := by
    rw [← hGK, ← hGK']
    exact h7
  have h9 := AlignedField.IsTurnedExchange.comp_copiesEquiv hsH hHB hH hμ.ne' hF₀ hF hmN hj hK hZ₁
    hL hψ01 hψ0 hγK hξ hξ' hI hI' (hV v) (hV' v) h6 h7
  exact h9

end SeibergWitten.HeegaardPlug
