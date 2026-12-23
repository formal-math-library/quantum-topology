/-
Exchanges of two copies of the plug, along turns of a handle in each copy.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopiedEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopiedForms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OtherFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnDiscs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WayTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.PerturbedSides

/-!
# Exchanges along copies

While two copies of the plug turn one handle each, the sections are turned, too: from the direction
of the first field to that of the aligned field, then along the copies, and then back over the
direction of the plug. We show that these turns carry the exchange of both copies at the beginning
to that in the turned boxes.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnedExchange.comp_copiesEquiv`: **the exchange in the
  turned boxes.**
-/

open FloerAnalysis Function HeegaardFloer Manifold Metric MonopoleFloer
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface Set
open UniformSpace
open scoped ContDiff Matrix Quaternion Real

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug.AlignedField

open private zeroCutoff_eq_one_of_box from Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSides
open private IsTurnWay.eq_zero from Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugDirections
open private swap_eq from Canon.Lemmas.SeibergWitten.HeegaardPlug.CopiedHandles

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {S : Type*} [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {ι : S → Y} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {A : Set Y} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {Z : StripSize g} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The turn of one-forms from the direction of `K` to that of `N`. -/
def baseTurn (N : AlignedField F A H P ν ε δ μ B) (K : ExactField o) (z : Y) : ℍ[ℝ] :=
  VortexSurface.turnPath (N.exchangeUnit K.field z) (N.exchangeUnit (N.inFrame K).field z) 1

/-- The turn of one-forms from the direction of `N` to that of `K`, over that of the plug. -/
def plugTurn (N : AlignedField F A H P ν ε δ μ B) (K : ExactField o) (z : Y) : ℍ[ℝ] :=
  star (VortexSurface.turnPath (N.exchangeUnit (F.inFrame K).field z)
    (N.exchangeUnit (N.inFrame K).field z) 1 * VortexSurface.turnPath (N.exchangeUnit K.field z)
      (N.exchangeUnit (F.inFrame K).field z) 1)

/-- **The turn of the sections** along the copies, for the sides with any boxes. -/
theorem IsCopiedTurn.isTurnedAlong {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ}
    {j : Fin g ⊕ Fin g} {ζ : ℝ} {G₀ Z₀ Z₁ : ExactField o} {Θ : Fin 3 → ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    {K K' : ℝ × ℝ → ExactField o} (hK : N.IsTurnWay y x j ζ G₀ Z₀ Z₁ Θ K K')
    (hZ₁ : N.HasBentNecks Z₁) (hr : s.right + s.room ≤ B)
    (hHB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hH : H.core < B) {Q : DataPath Y V} {v₀ v₁ : V} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 6)
    {I : PairIso Y Y} {U : Completion (SmoothSection (Q.datum v₀).pairs) →L[ℝ]
      Completion (SmoothSection (Q.datum v₁).pairs)}
    (hU : N.IsCopiedTurn (K (3, 0)) (K (u, 0)) I U)
    {f f' : Fin g ⊕ Fin g → EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ∀ j, s.IsBox (f j))
    (hf' : ∀ j, s.IsBox (f' j)) (m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (τ : ℝ) :
    ExchangeSide.IsTurnedAlong (D := Q.datum v₀) (M := Q.datum v₁)
      (N.boxSide s m τ (N.inFrame (K (3, 0))) f 0 0) (N.exchangeUnit (K (3, 0)).field)
      (N.boxSide s m τ (N.inFrame (K (u, 0))) f' 0 0) (N.exchangeUnit (K (u, 0)).field) I
      (N.baseTurn (K (3, 0))) (N.plugTurn (K (u, 0))) U := by
  have h10 : 1 / 10 < B := by linarith [s.right_pos, s.nine_le_room]
  have h0 {G : ExactField o} {f : Fin g ⊕ Fin g → EuclideanSpace ℝ (Fin 3) → ℝ}
      (hf : ∀ j, s.IsBox (f j)) {z : Y} (hz : (N.boxSide s m τ G f 0 0).sine z ≠ 0) :
      N.zeroCutoff z = 1 := zeroCutoff_eq_one_of_box N hr hf fun h => hz <| by
    change τ * Real.sin (π / 2 * (1 - N.coreFunction f z)) = 0
    rw [h, sub_self, mul_zero, Real.sin_zero, mul_zero]
  refine hU.imp fun q₀ h => h.imp fun q₁ h => h.imp fun t₀ h => h.imp fun t₁ h => h.imp fun hI h =>
    h.imp fun hi h => h.imp fun M₀ h => h.imp fun M₁ h => ⟨?_, ?_, h.2.2⟩
  · exact hK.isTurnedBy_base (h0 (G := N.inFrame (K (3, 0))) hf) hZ₁ h10 hH hHB (.inl rfl) h.1
  · exact hK.isTurnedBy_plug (h0 (G := N.inFrame (K (u, 0))) hf') h10 hH hu h.2.1

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- Frames that agree up to the sign. -/
private theorem isFrameIdentification_of_neg {E : OpenPartialHomeomorph Y Y}
    {e e' f f' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (h : IsFrameIdentification e e' E)
    (he : e = fun k y => -f k y) (he' : e' = fun k y => -f' k y) :
    IsFrameIdentification f f' E := by
  subst he he'
  exact ⟨h.contMDiffOn, h.contMDiffOn_symm, fun x hx k => neg_injective
    ((map_neg (mfderiv (𝓡 3) (𝓡 3) E x) _).symm.trans (h.mfderiv_eq x hx k))⟩

/-- Linear maps which correspond to each other, by other names. -/
private theorem comp_eq_of_eq {H H' : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup H'] [NormedSpace ℝ H'] {J J' : H →L[ℝ] H} {J₁ J₁' : H' →L[ℝ] H'}
    {X : H →L[ℝ] H'} (h : J₁' ∘L X = X ∘L J') (hJ : J = J') (hJ₁ : J₁ = J₁') :
    J₁ ∘L X = X ∘L J := by
  rw [hJ, hJ₁, h]

set_option maxHeartbeats 400000 in -- the types of the sections are long
/-- **The turns of the sections** carry the exchange of both copies at the time `3` to the exchange
in the turned boxes. -/
theorem IsTurnedExchange.comp_copiesEquiv [RiemannSurface S]
    (hsH : s.handle.IsRaised H s.left s.right)
    (hHB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hH : H.core < B) (hμ : μ ≠ 0) {thin₀ : Set (S × ℝ)} {F₀ : PlugField o ι a b c thin₀ T L}
    (hF₀ : N.IsFlat F₀.scale (Sum.elim F₀.lower F₀.upper)) (hF : F₀.form = F.form)
    {m : Y → Fin 3 → ℝ} (hmN : ∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0])
    {j : Fin 2 → Fin g ⊕ Fin g} (hj : (j 0).isLeft = (j 1).isLeft)
    {y : Fin 2 → SymmetricProductSpace S g} {x : Fin 2 → Fin g ⊕ Fin g → ℝ} {ζ : ℝ}
    {G₀ : ExactField o} {Z₀ Z₁ : Fin 2 → ExactField o}
    {Θ : Fin 2 → Fin 3 → ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {K K' : Fin 2 → ℝ × ℝ → ExactField o}
    (hK : ∀ i, N.IsTurnWay (y i) (x i) (j i) ζ G₀ (Z₀ i) (Z₁ i) (Θ i) (K i) (K' i))
    (hZ₁ : ∀ i, N.HasBentNecks (Z₁ i)) {Q : Fin 2 → DataPath Y ℂ}
    {p : Fin 3 → closedBall (0 : ℂ) 1} (hL : N.IsLegDisc m j K Q p) {γ : ℝ → ℂ} {ψ : ℝ → ℝ}
    (hψ01 : ∀ v, ψ v ∈ Icc (0 : ℝ) 1) (hψ0 : ψ 0 = 0)
    (hγK : ∀ v i, (Q i).frame (γ v) = fun l x => -(K i (3 + ψ v, 0)).frame l x)
    {φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {ξ ξ' : ℝ → Y → ℝ} {I I' : ℝ → PairIso Y Y}
    (hξ : ∀ v k, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (H.radius 0),
      ξ v (N.handle k p) = if k = j 0 then φ v p else 0)
    (hξ' : ∀ v k, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (H.radius 0),
      ξ' v (N.handle k p) = if k = j 1 then φ v p else 0)
    (hI : IsPhasedFamily m (fun v => (Q 0).frame (γ v)) (copyTurn (Θ 0 0) ψ) ξ I)
    (hI' : IsPhasedFamily m (fun v => (Q 1).frame (γ v)) (copyTurn (Θ 1 0) ψ) ξ' I')
    {v : ℝ} {V : Completion (SmoothSection ((Q 0).datum (γ 0)).pairs) ≃L[ℝ]
      Completion (SmoothSection ((Q 0).datum (γ v)).pairs)}
    {V' : Completion (SmoothSection ((Q 1).datum (γ 0)).pairs) ≃L[ℝ]
      Completion (SmoothSection ((Q 1).datum (γ v)).pairs)}
    (hV : N.IsCopiedTurn (K 0 (3, 0)) (K 0 (3 + ψ v, 0)) (I v)
      (V : Completion (SmoothSection ((Q 0).datum (γ 0)).pairs) →L[ℝ]
        Completion (SmoothSection ((Q 0).datum (γ v)).pairs)))
    (hV' : N.IsCopiedTurn (K 1 (3, 0)) (K 1 (3 + ψ v, 0)) (I' v)
      (V' : Completion (SmoothSection ((Q 1).datum (γ 0)).pairs) →L[ℝ]
        Completion (SmoothSection ((Q 1).datum (γ v)).pairs)))
    {β : ((Q 0).datum (γ 0)).ZeroTerm} {β' : ((Q 1).datum (γ 0)).ZeroTerm}
    {J C : DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) (Q 0) (Q 1) (γ 0) →L[ℝ]
      DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) (Q 0) (Q 1) (γ 0)}
    (h₀ : N.IsExchange s Z (N.inFrame (K 0 (3, 0))) (N.inFrame (K 1 (3, 0)))
      (swapMatrix (j 0) (j 1)) β β' J C)
    {J₁ : DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) (Q 0) (Q 1) (γ v) →L[ℝ]
      DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) (Q 0) (Q 1) (γ v)}
    (h₁ : N.IsTurnedExchange s Z (N.inFrame (K 0 (3 + ψ v, 0))) (N.inFrame (K 1 (3 + ψ v, 0)))
      (j 0) (j 1) (2 * π * Real.smoothTransition (ψ v), 1) J₁) :
    let X := copiesEquiv (IntervalFunctions g Z.α Z.β) (IntervalFunctions g Z.α Z.β) V V'
    J₁ ∘L X.toContinuousLinearMap = X.toContinuousLinearMap ∘L J := by
  have hr : s.right + s.room ≤ H.core := by
    rw [hsH.core_eq]
    linarith [s.hasLongRay.add_le_tubeLength, s.handle.tubeLength_le_core]
  have hr0 := hr.trans (H.le_radius 0 le_rfl)
  have hE₀ := (hK 0).isSlide_out.isFlat
  have hB : H.radius 0 < B := (H.radius_le_norm_neckPoint 0 le_rfl).trans_lt
    (hHB (0, 0) (by simp) ⟨le_rfl, by linarith [hE₀.one_le, hE₀.lt, hE₀.le_sub]⟩)
  have h34 : 3 + ψ v ∈ Icc (3 : ℝ) 4 := ⟨by linarith [(hψ01 v).1], by linarith [(hψ01 v).2]⟩
  have h06 : 3 + ψ v ∈ Icc (0 : ℝ) 6 := ⟨by linarith [h34.1], by linarith [h34.2]⟩
  have h30 (i : Fin 2) : (Q i).frame (γ 0) = fun l x => -(K i (3, 0)).frame l x := by
    have h1 := hγK 0 i
    rwa [hψ0, add_zero] at h1
  have hz (i : Fin 2) (u : ℝ) (q : Y) (hq : (K i (u, 0)).field q = 0) : N.field q = 0 :=
    IsTurnWay.eq_zero (hK i) hH u q hq
  have hs {k l : Fin g ⊕ Fin g} (hkl : swapMatrix (j 0) (j 1) k l ≠ 0) : k.isLeft = l.isLeft := by
    rw [← (swap_eq hkl).1, Equiv.swap_apply_def]
    split_ifs with h1 h2
    exacts [h1 ▸ hj, h2 ▸ hj.symm, rfl]
  -- the directions agree in the handles that are exchanged
  have hf {u : ℝ} {z : ℂ} (hzK : ∀ i, (Q i).frame z = fun l x => -(K i (u, 0)).frame l x)
      {k l : Fin g ⊕ Fin g} (hkl : swapMatrix (j 0) (j 1) k l ≠ 0) :
      IsFrameIdentification (K 0 (u, 0)).frame (K 1 (u, 0)).frame (N.exchange k l (H.radius 0)) :=
    isFrameIdentification_of_neg ((swap_eq hkl).1 ▸ hL.isFrameIdentification z k) (hzK 0) (hzK 1)
  have hk {u : ℝ} (hu : u ∈ Icc (3 : ℝ) 4) {z : ℂ}
      (hzK : ∀ i, (Q i).frame z = fun l x => -(K i (u, 0)).frame l x) {k l : Fin g ⊕ Fin g}
      (hkl : swapMatrix (j 0) (j 1) k l ≠ 0) {p : EuclideanSpace ℝ (Fin 3)}
      (hp : p ∈ ball 0 (H.radius 0)) :
      (K 1 (u, 0)).field (N.handle l p) = (K 0 (u, 0)).field (N.handle k p) :=
    (hK 0).field_handle_eq (hK 1) (hZ₁ 0) (hZ₁ 1) hμ hHB (swap_eq hkl).2 (hs hkl) hu (hf hzK hkl) hp
  have hbox (l : Fin g ⊕ Fin g) (q : ℝ × ℝ) (k : Fin g ⊕ Fin g) :
      s.IsBox (update (fun _ => s.exchangeBox) l (turnedBox s.exchangeBox q) k) := by
    obtain rfl | hk := eq_or_ne k l
    · rw [update_self]
      exact s.isBox_exchangeBox.turnedBox q
    · rw [update_of_ne hk]
      exact s.isBox_exchangeBox
  have hcopy (i : Fin 2) : (K i (3, 0)).IsCopy (K i (3 + ψ v, 0)) (copyTurn (Θ i 0) ψ v) := by
    have h1 := (hK i).isCopyWay.isCopy 3 ⟨le_rfl, by norm_num⟩
    have h2 := (hK i).isCopyWay.isCopy _ h34
    rw [show (4 : ℝ) - 3 = 1 by norm_num] at h1
    rw [show 4 - (3 + ψ v) = 1 - ψ v by ring] at h2
    exact h1.symm.trans h2
  have hv (i : Fin 2) := hγK v i
  have h33 : (3 : ℝ) ∈ Icc (3 : ℝ) 4 := ⟨le_rfl, by norm_num⟩
  -- the turns agree in the cores
  have hq {u : ℝ} (hu : u ∈ Icc (3 : ℝ) 4) {z : ℂ}
      (hzK : ∀ i, (Q i).frame z = fun l x => -(K i (u, 0)).frame l x) {k l : Fin g ⊕ Fin g}
      (hkl : swapMatrix (j 0) (j 1) k l ≠ 0) {p : EuclideanSpace ℝ (Fin 3)}
      (hp : p ∈ ball 0 (s.right + s.room)) :
      N.baseTurn (K 1 (u, 0)) (N.handle l p) = N.baseTurn (K 0 (u, 0)) (N.handle k p) ∧
        N.plugTurn (K 1 (u, 0)) (N.handle l p) = N.plugTurn (K 0 (u, 0)) (N.handle k p) := by
    have h1 := ball_subset_ball hr0 hp
    obtain ⟨h2, h3, h4⟩ := hF₀.exchangeUnit_handle_eq hF hμ (hs hkl) (hf hzK hkl)
      (ball_subset_ball hB.le h1) h1 (hk hu hzK hkl h1)
    exact ⟨by rw [baseTurn, baseTurn, h2, h4], by rw [plugTurn, plugTurn, h2, h3, h4]⟩
  have hmap := exists_motion hB.le (fun i => (hK i).isFullTurn) hmN
    (e := fun i v => (Q i).frame (γ v)) ((Q 1).isLocalFrameOn _)
    (fun v k => hL.isFrameIdentification (γ v) k) (ξ := ![ξ, ξ']) (Fin.forall_fin_two.2 ⟨hξ, hξ'⟩)
    (I := ![I, I']) (Fin.forall_fin_two.2 ⟨hI, hI'⟩) v
  have hE := (hK 0).isFullTurn.isCarried hr0 hB.le hI (hcopy 0) (h30 0) (hv 0)
    (swapMatrix (j 0) (j 1)) (-1) (N.inFrame (K 0 (3, 0))) (N.inFrame (K 0 (3 + ψ v, 0)))
  have hE' := (hK 1).isFullTurn.isCarried hr0 hB.le hI' (hcopy 1) (h30 1) (hv 1)
    (swapMatrix (j 0) (j 1)) 1 (N.inFrame (K 1 (3, 0))) (N.inFrame (K 1 (3 + ψ v, 0)))
  have hV := hV.isTurnedAlong (hK 0) (hZ₁ 0) (hr0.trans hB.le) hHB hH h06
    (fun _ => s.isBox_exchangeBox) (hbox (j 0) (2 * π * Real.smoothTransition (ψ v), 1))
      (swapMatrix (j 0) (j 1)) (-1)
  have hV' := hV'.isTurnedAlong (hK 1) (hZ₁ 1) (hr0.trans hB.le) hHB hH h06
    (fun _ => s.isBox_exchangeBox) (hbox (j 1) (2 * π * Real.smoothTransition (ψ v), 1))
      (swapMatrix (j 0) (j 1)) 1
  refine h₀.elim fun h h2 => h₁.elim fun k h3 => ?_
  have h4 := areSides_boxSide_withUnit hr hH (fun _ => s.isBox_exchangeBox)
    (fun _ => s.isBox_exchangeBox) h (hz 0 3) (hz 1 3) fun k l hkl p hp => hk h33 h30 hkl hp
  have h5 := areSides_boxSide_withUnit hr hH (hbox _ _) (hbox _ _) k (hz 0 _) (hz 1 _)
    fun k l hkl p hp => hk h34 hv hkl hp
  refine comp_eq_of_eq (h.exchange_comp_of_isTurnedAlong h4 k h5 hE hE' ⟨rfl, rfl, rfl⟩
    (fun e i p hp _ => ?_) (fun {e i l} hil {p} hp _ => ?_) (fun {e i l} hil {p} hp _ => ?_) hV hV')
      h2.1 h3
  · obtain ⟨q, h6, h7, h8⟩ := hmap (edgeHandle i e) (ball_subset_ball hr0 ((N.source_core
      (hr0.trans hB.le) _).le hp))
    refine ⟨q, (N.source_core (hr0.trans hB.le) _).ge ?_, h7, fun l hl => h8 _ hl⟩
    rw [mem_ball_zero_iff, h6, ← mem_ball_zero_iff]
    exact (N.source_core (hr0.trans hB.le) _).le hp
  · exact (hq h33 h30 hil ((N.source_core (hr0.trans hB.le) _).le hp)).1
  · exact (hq h34 hv hil ((N.source_core (hr0.trans hB.le) _).le hp)).2

end SeibergWitten.HeegaardPlug.AlignedField
