/-
Partners over two copies of a plug, along a way of data which rest near the exchange.
-/
import Canon.Lemmas.MonopoleFloer.Lines.CarriedPartners
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripGreen

/-!
# Partners along a way of data in a plug

Two copies of a plug exchange the fields near the rays of the handles, and operators over them are
coupled to operators on a wide strip.  The data move along a way, but not near the rays.  If the
operators have a large mass elsewhere, then the coupled operators stay partners.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_forall_areCarriedEnds`: **they stay partners.**
-/

open FloerAnalysis Manifold Metric FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface Set UniformSpace
open scoped ContDiff Matrix Quaternion
open private ExchangeSide.strip_congr copiesExchange_congr from
  Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedSides
open private isSmooth_boxSide from Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSides

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug.AlignedField

/-- The parts of the exchange which are on the strip depend on the functions there only. -/
private theorem exchange_eq {D D' D₀ D₀' : SliceDatum} {g : ℕ} {Z : StripSize g}
    {B : Bool → Matrix (Fin g) (Fin g) ℝ} {E : ExchangeSide D.Slice g}
    {E' : ExchangeSide D'.Slice g}
    {E₀ : ExchangeSide D₀.Slice g} {E₀' : ExchangeSide D₀'.Slice g}
    (h : ExchangeSide.AreSides D D' Z B E E') (h₀ : ExchangeSide.AreSides D₀ D₀' Z B E₀ E₀')
    (hυ : E.unit = E₀.unit) (hc : E.cosine₁ = E₀.cosine₁) (hs : E.sine₁ = E₀.sine₁) {k k'}
    (hk : h.isSmooth.turn = k) (hk' : h.isSmooth'.turn = k') :
    h.exchange = copiesExchange (h₀.isStripExchange.turnTerm Z.α Z.β)
      (-h₀.isStripExchange.turnTerm Z.α Z.β) (h₀.isStripExchange.mixTerm Z.α Z.β) (D.fieldTerm k)
        (D'.fieldTerm k') h.areCores.coreTerm := by
  have h1 := ExchangeSide.strip_congr h.isStripExchange h₀.isStripExchange hυ hc hs (α := Z.α)
    (β := Z.β)
  exact copiesExchange_congr h1.1 h1.2 (congrArg D.fieldTerm hk) (congrArg D'.fieldTerm hk') rfl

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The own fields of one copy are turned by the directions of `N` in its frames. -/
private theorem exists_turn_exchangeSide (hB : s.right + s.room ≤ B) (hH : H.core < B)
    (m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) {τ : ℝ} (hτ : τ ^ 2 = 1) {Q : DataPath M V}
    {G : V → ExactField o} (hG : ∀ z, (G z).form = N.form)
    (hGQ : ∀ z, Q.frame z = fun k y => -(G z).frame k y)
    (hQ : ∀ y, Q.direction y ⬝ᵥ Q.direction y = 1) :
    ∃ I : V → C(M, SpinorPair →L[ℝ] SpinorPair),
      (∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {P : DataPath M W},
        P.direction = Q.direction → ∀ u z (h : (N.exchangeSide s m τ (G z) 0 0).IsSmooth),
          h.turn (D := P.datum u) = I z) ∧
      ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ (fun p : V × M =>
        I p.1 p.2) ∧
      (∀ z i y p, I z y (FurtherProofs.MonopoleKnot.sliceSymbol i p) =
        FurtherProofs.MonopoleKnot.sliceSymbol i (I z y p)) ∧
      (∀ z y, y ∉ N.exchangeRoom s → (N.exchangeSide s m τ (G 0) 0 0).cosine y = 0 ∧ ∀ p,
        I z y p = τ • turnPair (N.exchangeUnit (G z).field y) (Q.direction y) p ∧
          I z y (I z y p) = -p) ∧
      ∀ z t y, (∀ k, Q.frame z k y = Q.frame t k y) → I z y = I t y := by
  have h1 : 1 / 10 < B := by linarith [s.right_pos, s.nine_le_room]
  obtain ⟨r, hr, h2⟩ := exists_lt_subset_ball (isClosed_tsupport s.exchangeBox)
    s.tsupport_exchangeBox_subset
  have h3 (j : Fin g ⊕ Fin g) (p) (hp : p ∉ ball 0 r) : s.exchangeBox p = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hp (h2 h)
  obtain ⟨I, hI, hIs, hIσ, -, hI2⟩ := ExchangeSide.exists_turn Q
    (isMoving_boxSide (contMDiff_exchangeUnit_frames h1 hH hG hGQ) (f := fun _ _ => s.exchangeBox)
      (fun _ => s.contDiff_exchangeBox.comp contDiff_snd) (hr.trans_le hB) (fun _ => h3) m τ 0 0)
  have hS (z : V) : (N.exchangeSide s m τ (G z) 0 0).IsSmooth :=
    isSmooth_boxSide N hB (fun _ => s.isBox_exchangeBox) hH hτ fun x =>
      (ExactField.field_eq_zero_iff (by rw [hG])).1
  have hn {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {P : DataPath M W}
      (hP : P.direction = Q.direction) (u : W) (y : M) :
      direction (P.isLocalFrameOn u) (P.datum u).field y = Q.direction y := by
    have h5 : ∑ j, P.direction y j ^ 2 = 1 := by
      rw [hP, ← hQ y]
      exact Finset.sum_congr rfl fun _ _ => sq _
    rw [P.direction_datum, h5, Real.sqrt_one, inv_one, one_smul, hP]
  have h4 (z y p) : I z y p = (τ * Real.sin (N.exchangeAngle s y)) •
      VortexSurface.turnPair (N.exchangeUnit (G z).field y) (Q.direction y) p :=
    (DFunLike.congr_fun (DFunLike.congr_fun (hI z z (hS z)) y) p).symm.trans
      (congrArg (fun n => (τ * Real.sin (N.exchangeAngle s y)) •
        VortexSurface.turnPair (N.exchangeUnit (G z).field y) n p) (hn rfl z y))
  refine ⟨I, fun {W} _ _ P hP u z h => ContinuousMap.ext fun y => ContinuousLinearMap.ext fun p =>
      (congrArg (fun n => (τ * Real.sin (N.exchangeAngle s y)) •
        VortexSurface.turnPair (N.exchangeUnit (G z).field y) n p)
          (hn hP u y)).trans (h4 z y p).symm,
    hIs, hIσ, fun z y hy => ?_, fun z t y h => ?_⟩
  · have h5 : Real.cos (N.exchangeAngle s y) = 0 := by
      by_contra h5
      exact hy (N.tsupport_subset_exchangeRoom s hB (subset_tsupport _ h5))
    have h6 : (N.exchangeSide s m τ (G z) 0 0).cosine y = 0 :=
      (congrArg (τ * ·) h5).trans (mul_zero τ)
    have h7 : Real.sin (N.exchangeAngle s y) = 1 := by
      have h8 := N.exchangeAngle_mem_Icc s y
      have h9 := Real.sin_nonneg_of_nonneg_of_le_pi h8.1 (by linarith [h8.2, Real.pi_pos])
      have h10 := Real.sin_sq_add_cos_sq (N.exchangeAngle s y)
      rw [h5] at h10
      nlinarith
    refine ⟨h6, fun p => ⟨by rw [h4, h7, mul_one], ?_⟩⟩
    refine (hI2 z (hS z) y p).trans ?_
    have h8 : (N.boxSide s m τ (G z) (fun _ => s.exchangeBox) 0 0).cosine y = 0 := h6
    rw [h8, zero_pow two_ne_zero, zero_sub, neg_one_smul]
  · refine ContinuousLinearMap.ext fun p => ?_
    have h5 : (G z).field y = (G t).field y := by
      have h5 (k : Fin 3) : (G z).frame k y = (G t).frame k y := by
        have h6 := h k
        rw [hGQ, hGQ] at h6
        exact neg_injective h6
      funext k
      rw [(G z).field_apply, (G t).field_apply, h5, h5, hG, hG]
    rw [h4, h4, exchangeUnit, exchangeUnit, h5]

/-- **Partners stay partners** along a way of data which rest near the exchange of two copies. The
bounds belong to a family of data through which the way leads. -/
theorem exists_forall_areCarriedEnds (hB : s.right + s.room ≤ B) (hH : H.core < B)
    (m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) {R R' : DataPath M V} {G G' : V → ExactField o}
    (hG : ∀ z, (G z).form = N.form) (hG' : ∀ z, (G' z).form = N.form)
    (hGR : ∀ z, R.frame z = fun k y => -(G z).frame k y)
    (hGR' : ∀ z, R'.frame z = fun k y => -(G' z).frame k y)
    (hR : ∀ y, R.direction y ⬝ᵥ R.direction y = 1)
    (hR' : ∀ y, R'.direction y ⬝ᵥ R'.direction y = 1) {K : Set V} (hK : IsCompact K)
    {U O U' O' : Set M} (hU : IsClosed U) (hO : IsOpen O) (hUO : U ⊆ O) (hU' : IsClosed U')
    (hO' : IsOpen O') (hUO' : U' ⊆ O') {ϕ θ ϕ' θ' : C(M, ℝ)} (hϕ : DataPath.AreCutoffs U O ϕ θ)
    (hϕ' : DataPath.AreCutoffs U' O' ϕ' θ') (hN : N.exchangeRoom s ⊆ U)
    (hN' : N.exchangeRoom s ⊆ U') {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ I I' : V → C(M, SpinorPair →L[ℝ] SpinorPair),
      (∀ z, ∀ y ∉ U, ∀ p, I z y p =
        (-1 : ℝ) • turnPair (N.exchangeUnit (G z).field y) (R.direction y) p) ∧
      (∀ z, ∀ y ∉ U', ∀ p, I' z y p =
        (1 : ℝ) • turnPair (N.exchangeUnit (G' z).field y) (R'.direction y) p) ∧
      (∀ z t y, (∀ k, R.frame z k y = R.frame t k y) → I z y = I t y) ∧
      (∀ z t y, (∀ k, R'.frame z k y = R'.frame t k y) → I' z y = I' t y) ∧
      ∃ δ > 0, ∀ ε m₀, 0 ≤ ε → 0 ≤ m₀ → ε ≤ δ → ε * m₀ ≤ δ → ∀ {W : Type} [NormedAddCommGroup W]
      [NormedSpace ℝ W] {Q Q' : DataPath M W} {D : Set W} {γ : ℝ → D} {ψ : ℝ → V}
      (hγ : ContDiff ℝ ∞ fun v => (γ v : W)) (hψ : ContDiff ℝ ∞ ψ), Q.comp hγ = R.comp hψ →
      Q'.comp hγ = R'.comp hψ → (∀ v : unitInterval, ψ v ∈ K) →
      ∀ {Z : StripSize g} {t : ∀ z : D, (Q.datum z).Limit} {t' : ∀ z : D, (Q'.datum z).Limit}
      {J C : ∀ z : D, DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) Q Q' z →L[ℝ]
        DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) Q Q' z}
      {x : ∀ v : unitInterval, (Q.datum (γ v)).Limit}
      {x' : ∀ v : unitInterval, (Q'.datum (γ v)).Limit}
      {T₀ T₁ T₀' T₁' : unitInterval → C(M, SpinorPair →L[ℝ] SpinorPair)}
      {T : ∀ v, Path (T₀ v) (T₁ v)} {T' : ∀ v, Path (T₀' v) (T₁' v)}
      {X X' : unitInterval → C(M, SpinorPair →L[ℝ] SpinorPair)} {v₀ : unitInterval}
      {b : unitInterval → (Q.datum (γ v₀)).ZeroTerm}
      {b' : unitInterval → (Q'.datum (γ v₀)).ZeroTerm}
      {e : CoupledEnd (IntervalFunctions g Z.α Z.β)
        (Completion (SmoothSection (Q.datum (γ v₀)).pairs))}
      {e' : CoupledEnd (IntervalFunctions g Z.α Z.β)
        (Completion (SmoothSection (Q'.datum (γ v₀)).pairs))} {κ : ℝ},
      Q.IsMovingLimit (fun z : D => (z : W)) t → Q'.IsMovingLimit (fun z : D => (z : W)) t' →
      (∀ v : unitInterval, N.IsExchange s Z (G (ψ v)) (G' (ψ v)) m (t (γ v)).term (t' (γ v)).term
        (J (γ v)) (C (γ v))) →
      Q.IsCarriedCoupling (fun v => γ v) (fun v => I (ψ v)) U O θ ε m₀ (fun v => t (γ v)) x T X b
        e →
      Q'.IsCarriedCoupling (fun v => γ v) (fun v => I' (ψ v)) U' O' θ' ε m₀ (fun v => t' (γ v)) x'
        T' X' b' e' →
      (greenOperator Z.green (.const ℝ e.β₁)).IsInvertible →
      (greenOperator Z.green (.const ℝ e'.β₁)).IsInvertible →
      |κ| ≤ C₀ → (∀ v : unitInterval, AreBoundedEnds C₀ Z.green
        (-(Q.datum (γ v₀)).green (t (γ v₀)).term) Z.green
        (-(Q'.datum (γ v₀)).green (t' (γ v₀)).term) (J (γ v₀)) (C (γ v₀)) κ { e with β₂ := b v }
          { e' with β₂ := b' v }) →
      DataPath.AreCarriedEnds Z.green t t' J C (fun v => γ v) e.β₁ e'.β₁ x x'
        (fun v => (Q.carriedEnd (fun v => t (γ v)) T e v).path κ)
        fun v => (Q'.carriedEnd (fun v => t' (γ v)) T' e' v).path κ := by
  refine (exists_turn_exchangeSide hB hH m (τ := -1) (by norm_num) hG hGR hR).elim fun I hI =>
    (exists_turn_exchangeSide hB hH m (τ := 1) (by norm_num) hG' hGR' hR').elim fun I' hI' => ?_
  have h1 (z : V) (y : M) (hy : y ∉ U) := hI.2.2.2.1 z y fun h => hy (hN h)
  have h1' (z : V) (y : M) (hy : y ∉ U') := hI'.2.2.2.1 z y fun h => hy (hN' h)
  refine ⟨I, I', fun z y hy p => ((h1 z y hy).2 p).1, fun z y hy p => ((h1' z y hy).2 p).1,
    hI.2.2.2.2, hI'.2.2.2.2, ?_⟩
  refine (DataPath.exists_forall_areCarriedEnds (P := R) (P' := R')
    (c := fun i : Fin g × Bool => (N.exchangeSide s m (-1) (G 0) 0 0).handle i.1 i.2)
    (c' := fun i : Fin g × Bool => (N.exchangeSide s m 1 (G' 0) 0 0).handle i.1 i.2)
    (χ := (N.exchangeSide s m (-1) (G 0) 0 0).cosine)
    (χ' := -(N.exchangeSide s m 1 (G' 0) 0 0).cosine) hK hU hO hUO hU' hO' hUO' hϕ hϕ' hI.2.1
    hI'.2.1 hI.2.2.1 hI'.2.2.1 (fun z _ y hy p => ⟨(h1 z y hy).1, ((h1 z y hy).2 p).2⟩)
    (fun z _ y hy p => ⟨neg_eq_zero.2 (h1' z y hy).1, ((h1' z y hy).2 p).2⟩) hC₀).imp
      fun η h3 => ⟨h3.1, ?_⟩
  intro ε m₀ hε hm₀ h4 h5 W _ _ Q Q' D γ ψ hγ hψ hQ hQ' hψK Z t t' J C x x' T₀ T₁ T₀' T₁' T T' X X'
    v₀ b b' e e' κ ht ht' hJ he he' hi hi' hκ hM
  have h7 := (hJ v₀).isStatic_green
  choose h hJh hC using hJ
  have h6 : Q.direction = R.direction := congrArg DataPath.direction hQ
  have h6' : Q'.direction = R'.direction := congrArg DataPath.direction hQ'
  refine h3.2 ε m₀ hε hm₀ h4 h5 hγ hψ hQ hQ' hψK (fun v => (h v).areCores)
    (w := (h v₀).isStripExchange.turnTerm Z.α Z.β)
    (w' := -(h v₀).isStripExchange.turnTerm Z.α Z.β)
    (A := (h v₀).isStripExchange.mixTerm Z.α Z.β) (one_div_ne_zero Z.c_pos.ne')
    h7 ht ht' (fun v => ?_) hC he he' hi hi' hκ hM
  exact (hJh v).trans (exchange_eq (h v) (h v₀) rfl rfl rfl (hI.1 h6 (γ v) (ψ v) (h v).isSmooth)
    (hI'.1 h6' (γ v) (ψ v) (h v).isSmooth'))

end SeibergWitten.HeegaardPlug.AlignedField
