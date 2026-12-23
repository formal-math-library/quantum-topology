/-
Ends which are carried along the copies of one turn about a handle.
-/
import Canon.Lemmas.MonopoleFloer.Copies.UniqueBase
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopiedWayEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnPhase
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnTimes

/-!
# Ends along the copies of one turn

One handle of a Heegaard plug makes a full turn, and the field of the way is copied by this turn.
The ends of the monopoles are carried along the copies. The phase of the isometries which carry them
is a function of the handle, the same one for all turns, and the last isometry is a turn of the
frames which is trivial where two copies of the plug are exchanged.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_carriesEnds`: **the carried ends.**
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open HeegaardFloer Metric
open SeibergWitten.VortexSurface Set UniformSpace
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {ι : S → Y} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ}
  {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ}
  {j : Fin g ⊕ Fin g} {ζ : ℝ} {G₀ Z₀ Z₁ : ExactField o} {Θ : Fin 3 → ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {K K' : ℝ × ℝ → ExactField o}

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
private theorem carriesGradient_of_eq {e₁ e₂ e₃ e₄ : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {h₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₁ univ}
    {h₂ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₂ univ}
    {h₃ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₃ univ}
    {h₄ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₄ univ}
    {u₁ u₂ u₃ u₄ : (y : Y) → TangentSpace (𝓡 3) y}
    {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {I : PairIso Y Y} (h : I.CarriesGradient h₁ u₁ q h₃ u₃ q') (h12 : e₁ = e₂) (h34 : e₃ = e₄)
    (hu : u₁ = u₂) (hu' : u₃ = u₄) : I.CarriesGradient h₂ u₂ q h₄ u₄ q' := by
  subst h12 h34 hu hu'
  exact h

/-- **The turn of the frames** from the copy at the stop 3 to that at the stop 4. -/
private theorem AlignedField.IsTurnWay.exists_turn (h : N.IsTurnWay y x j ζ G₀ Z₀ Z₁ Θ K K')
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ q, m q ⬝ᵥ m q = 1)
    {ξ : ℝ → Y → ℝ} (hξ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y => ξ p.1 p.2)
    (hξ0 : ∀ q, ξ 0 q = 0) : ∃ (R : FrameTurn Y) (I : ℝ → PairIso Y Y),
      IsPhasedFamily m (fun v k q => -(K (3 + Real.smoothTransition v, 0)).frame k q)
        (copyTurn (Θ 0) Real.smoothTransition) ξ I ∧
      (∀ q, (I 1).map q = q → (∀ a, (I 1).form q a = a) → (∀ p, (I 1).spinor q p = p) →
        R.map q = q ∧ R.matrix q = 1 ∧ R.unit q = 1) ∧ R.map = Θ 0 1 ∧
      R.Carries (K (3, 0)).isFrame (fun q => (K (3, 0)).vector (m q) q) (K (4, 0)).isFrame
        (fun q => (K (4, 0)).vector (m q) q) ∧
      (∀ V r, R.pair V r = fun q => (I 1).value q (V r ((I 1).map q))) ∧
      (∀ (z : MonopoleFloer.Field Y) q,
        imQ ((oppositeField ((I 1).pair z)).1 q) =
          R.form (fun _ q => imQ ((oppositeField z).1 q)) 0 q ∧
        (oppositeField ((I 1).pair z)).2 q = R.spinor (fun _ => (oppositeField z).2) 0 q) ∧
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} (_ : Q.direction = m)
        {v v' : V} (_ : Q.frame v = fun k q => -(K (3, 0)).frame k q)
        (_ : Q.frame v' = fun k q => -(K (4, 0)).frame k q)
        {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (_ : ∀ z, (q z).2 = 0)
        (_ : ∀ z, (q' z).2 = 0) {I' : PairIso Y Y} (_ : I'.CarriesGradient (Q.isLocalFrameOn v)
          (Q.datum v).field q (Q.isLocalFrameOn v') (Q.datum v').field q')
        (_ : I'.map = (I 1).map) (_ : I'.form = (I 1).form) (_ : I'.spinor = (I 1).spinor),
        I' = I 1 := by
  have hψ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hψ₁ (v : ℝ) : Real.smoothTransition v ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  have hm0 (y : Y) : m y ≠ 0 := fun h => by simpa [h] using hm1 y
  obtain ⟨X, rfl, hX, hXc⟩ := h.isCopyWay.exists_isCopied h.isVariantFamily hm hm0 hψ
    Real.smoothTransition.zero hψ₁ 0
  obtain ⟨I, hg, -, R, hI, hd, hf, hs, -, -, -, -, hR, hn⟩ := hXc.exists_sectionIso hm1 hξ hξ0
  have h0 : X.frame 0 = fun k q => -(K (3, 0)).frame k q := by
    simpa [Real.smoothTransition.zero] using (hX 0).1
  have h1 : X.frame 1 = fun k q => -(K (4, 0)).frame k q := by
    have h2 := (hX 1).1
    rwa [Real.smoothTransition.one, show (3 + 1 : ℝ) = 4 by norm_num] at h2
  have h2 (q : Y) : (copyTurn (Θ 0) Real.smoothTransition 1).symm q = Θ 0 1 q := by
    have h3 : Θ 0 0 = Diffeomorph.refl (𝓡 3) Y ∞ := (h.isCopyWay.isIsotopy _ (.inl rfl)).2.1
    rw [copyTurn, Real.smoothTransition.one, sub_self, h3]
    rfl
  have h3 := exists_frameTurn (he := (K (3, 0)).isFrame) (he' := (K (4, 0)).isFrame) (hg 1)
    (j := Θ 0 1) ?_ (fun q => (hR 1 q).1) ?_ (hf 1) (hn 1) h0 h1
  · obtain ⟨T, hT, hTR, hTc, hTp, hTz⟩ := h3
    have h4 : X.frame = fun v k q => -(K (3 + Real.smoothTransition v, 0)).frame k q :=
      funext fun v => (hX v).1
    have h5 : IsPhasedFamily X.direction X.frame (copyTurn (Θ 0) Real.smoothTransition) ξ I :=
      ⟨hI, R, hR, hd, hf, hs⟩
    have h6 (q : Y) (hq : (I 1).map q = q) (hq' : ∀ a, (I 1).form q a = a)
        (hq₁ : ∀ p, (I 1).spinor q p = p) : T.map q = q ∧ T.matrix q = 1 ∧ T.unit q = 1 := by
      have h7 : T.matrix q = 1 := hTR ▸ Matrix.ext_of_mulVec_single fun i =>
        ((hf 1 q _).symm.trans (hq' _)).trans (Matrix.one_mulVec _).symm
      have h8 : rotQ (T.matrix q) 1 * T.unit q = (I 1).spinor q 1 :=
        congrArg WithLp.snd (congrFun (hTp (fun _ _ => .toLp 2 (0, 1)) 0) q)
      rw [h7, rotQ_one, one_mul, hq₁] at h8
      refine ⟨?_, h7, h8⟩
      rw [hT, ← h2]
      exact (congrFun (congrArg _ (hI 1)) q).symm.trans hq
    refine ⟨T, I, h4 ▸ h5, h6, hT, hTc, hTp, hTz,
      fun {V _ _ Q} hQ {v v'} hv hv' {q q'} hq hq' {I'} hI' h6 h7 h8 => ?_⟩
    have h9 {v : V} {s : ℝ} (h : Q.frame v = X.frame s) :
        (Q.datum v).field = (X.datum s).field := by
      change (fun y => ∑ k, Q.direction y k • Q.frame v k y) =
        fun y => ∑ k, X.direction y k • X.frame s k y
      rw [hQ, h]
    have h10 := hv.trans h0.symm
    have h11 := hv'.trans h1.symm
    exact (carriesGradient_of_eq hI' h10 h11 (h9 h10) (h9 h11)).eq_of_variation (hg 1) hq hq'
      (fun _ => rfl) (fun _ => rfl) (X.datum 1).field_ne_zero h6 h7 h8
  · exact (hI 1).trans (Equiv.ext h2)
  · have h4 : ⇑(copyTurn (Θ 0) Real.smoothTransition 1).symm = Θ 0 1 := funext h2
    have h5 := hd 1
    change ∀ y i, mfderiv (𝓡 3) (𝓡 3) (copyTurn (Θ 0) Real.smoothTransition 1).symm y _ =
      ∑ k, _ • X.frame 0 k ((copyTurn (Θ 0) Real.smoothTransition 1).symm y) at h5
    rwa [h4] at h5

/-- **(COPY)** One copy alone. The phase `φ` is a function of the handle, the same for all turns. -/
theorem AlignedField.exists_carriesEnds (N : AlignedField F A H P ν ε δ μ B) {s : FineScale w d}
    (hμ : μ ≠ 0) (hd : 0 ≤ d) (hsH : s.handle.IsRaised H s.left s.right)
    (hHB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hH : H.core < B) {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hm1 : ∀ y, m y ⬝ᵥ m y = 1) (hmN : ∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ,
    ∀ {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g} {ζ : ℝ}
      {G₀ Z₀ Z₁ : ExactField o} {Θ : Fin 3 → ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {K K' : ℝ × ℝ → ExactField o}
      (_ : N.IsTurnWay y x j ζ G₀ Z₀ Z₁ Θ K K') (_ : N.HasBentNecks Z₁)
      (_ : Z₁.frame = N.frame),
    ∃ R : FrameTurn Y, R.map = Θ 0 1 ∧
      R.Carries (K (3, 0)).isFrame (fun q => (K (3, 0)).vector (m q) q) (K (4, 0)).isFrame
        (fun q => (K (4, 0)).vector (m q) q) ∧
      (∀ y ∈ N.exchangeRoom s, R.map y = y ∧ R.matrix y = 1 ∧ R.unit y = 1) ∧
    ∀ {Q : DataPath Y ℂ} (_ : Q.direction = m) (_ : ∀ z, Q.form z = 0)
      {t : ∀ z : closedBall (0 : ℂ) 1, (Q.datum z).Limit}
      (_ : Q.IsMovingLimit (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) t)
      (_ : ∀ z, (t z).term.toLinearMap.IsSymmetric) {γ : ℝ → ℂ} (_ : ContDiff ℝ ∞ γ)
      (hγ1 : ∀ v, γ v ∈ closedBall (0 : ℂ) 1) {ψ : ℝ → ℝ} (_ : ContDiff ℝ ∞ ψ)
      (_ : ∀ v, ψ v ∈ Icc (0 : ℝ) 1) (_ : ψ 0 = 0) (_ : ψ 1 = 1)
      (_ : ∀ v, Q.frame (γ v) = fun l x => -(K (3 + ψ v, 0)).frame l x) {r : ℝ} (_ : 0 < r)
      {z₀ : MonopoleFloer.Field Y} {x₀ : (Q.datum (γ 0)).Limit} {H₁ : Type} [NormedAddCommGroup H₁]
      [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
      {a₀ : MovedEnd H₁ (Completion (SmoothSection (Q.datum (γ 0)).pairs))}
      (_ : N.IsOwnEnd m r (K (3, 0)) (t ⟨γ 0, hγ1 0⟩).term z₀ x₀ a₀),
    ∃ (z : ℝ → MonopoleFloer.Field Y) (x : ∀ v : unitInterval, (Q.datum (γ v)).Limit)
      (e : ∀ v : unitInterval, MovedEnd H₁ (Completion (SmoothSection (Q.datum (γ v)).pairs)))
      (V : ∀ v : unitInterval, unitInterval → Completion (SmoothSection (Q.datum (γ 0)).pairs) ≃L[ℝ]
        Completion (SmoothSection (Q.datum (γ v)).pairs)) (ξ : ℝ → Y → ℝ) (I : ℝ → PairIso Y Y),
      z 0 = reverseField (fun _ => z₀) 0 ∧ x 0 = x₀ ∧ e 0 = a₀ ∧
      N.IsCarriedEnd m r R (fun v => K (3 + ψ v, 0)) (γ := fun v => γ v)
        (fun v => (t ⟨γ v, hγ1 v⟩).term) z x a₀ (e 1) ∧
      (∀ v, (e v).start = (t ⟨γ v, hγ1 v⟩).term - (x v).term) ∧
      CarriesEnds (fun z : closedBall (0 : ℂ) 1 => Q.sliceChange z 0)
        (fun z => -(Q.datum z).green (t z).term) (fun v : unitInterval => ⟨γ v, hγ1 v⟩) V e ∧
      (∀ v k, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (H.radius 0),
        ξ v (N.handle k p) = if k = j then φ v p else 0) ∧
      IsPhasedFamily m (fun v => Q.frame (γ v)) (copyTurn (Θ 0) ψ) ξ I ∧
      ∀ v : unitInterval, N.IsCopiedTurn (K (3, 0)) (K (3 + ψ v, 0)) (I v)
        (V v 1 : Completion (SmoothSection (Q.datum (γ 0)).pairs) →L[ℝ]
          Completion (SmoothSection (Q.datum (γ v)).pairs)) := by
  have hr : s.right + s.room ≤ H.core := by
    rw [hsH.core_eq]
    linarith [s.hasLongRay.add_le_tubeLength, s.handle.tubeLength_le_core]
  have hB : 1 / 10 < B := by linarith [s.right_pos, s.nine_le_room]
  have hB0 : H.radius 0 ≤ B := (H.radius_le_norm_neckPoint 0 le_rfl).trans
    (hHB (0, 0) (by simp) ⟨le_rfl, hd⟩).le
  refine (exists_turnPhase (N := N) hB0 hmN hm1 hμ (hr.trans (H.le_radius 0 le_rfl)) hm).elim
    fun φ hφ => ⟨φ, ?_⟩
  intro y x j ζ G₀ Z₀ Z₁ Θ K K' h h₁ hZ₁
  have hξ := hφ h hZ₁
  refine hξ.elim fun ξ hξ => ?_
  have h2 := h.exists_turn hm hm1 hξ.1 hξ.2.1
  refine h2.elim fun R h2 => h2.elim fun I₀ h2 => ?_
  refine ⟨R, h2.2.2.1, h2.2.2.2.1, fun q hq => ?_, ?_⟩
  · have h3 := hξ.2.2.2 Real.smoothTransition.contDiff
      Real.smoothTransition.zero Real.smoothTransition.one h2.1 q hq
    exact h2.2.1 q h3.1 h3.2.1 h3.2.2
  intro Q hQ _ t ht hts γ hγ hγ1 ψ hψ hψ01 hψ0 hψ1 hγK r hr z₀ x₀ H₁ _ _ _ a₀ h₀
  have h4 : Q.IsMovingLimit (fun v : unitInterval => γ v)
      fun v : unitInterval => t ⟨γ v, hγ1 v⟩ := by
    exact ht.comp (f := fun v : unitInterval => (⟨γ v, hγ1 v⟩ : closedBall (0 : ℂ) 1)) (by fun_prop)
  have h3 := h.exists_isCarriedEnd h₁ hHB hH hB hm hm1 hQ hγ h4 (fun v => hts _) hψ hψ01 hψ0
      hψ1 hγK hξ.1 hξ.2.1 r
  refine h3.elim fun I h3 => ?_
  have h5 : I 1 = I₀ 1 := by
    have h6 : (fun v => Q.frame (γ v)) = fun v k q => -(K (3 + ψ v, 0)).frame k q := funext hγK
    have h7 := h.eq_of_isPhasedFamily hm hψ Real.smoothTransition.contDiff hψ0
      Real.smoothTransition.zero (hψ1.trans Real.smoothTransition.one.symm) rfl (h6 ▸ h3.1) h2.1
    have h8 := hγK 0
    have h9 := hγK 1
    rw [hψ0, add_zero] at h8
    rw [hψ1, show (3 + 1 : ℝ) = 4 by norm_num] at h9
    obtain ⟨q, q', hq, hq', h10⟩ := h3.2.1
    exact h2.2.2.2.2.2.2 hQ h8 h9 hq hq' h10 h7.1 h7.2.1 h7.2.2
  have h6 := h3.2.2 (R := R) (by rw [h5]; exact h2.2.2.2.2.1) (by rw [h5]; exact h2.2.2.2.2.2.1) h₀
  refine h6.elim fun z h6 => h6.elim fun x h6 => h6.elim fun e h6 => h6.elim fun U h6 => ?_
  refine ⟨z, x, e, U, ξ, I, h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, ?_, hξ.2.2.1, h3.1,
    h6.2.2.2.2.2.2⟩
  exact ⟨h6.2.2.2.2.2.1.1, h6.2.2.2.2.2.1.2, h6.2.2.2.2.2.1.3, h6.2.2.2.2.2.1.4⟩

end SeibergWitten.HeegaardPlug
