/-
The zeros of lines that stay at a generator.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorRoom
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedZeros
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentPart

/-!
# The zeros of lines that stay at a generator

The limit currents of solutions that stay at a generator vanish off the room of this generator and
the short orbit. If all positive currents near this room live on a set that moves in the time, then
the zeros of the solutions tend to this set and to the short orbit.

## Main definition and result

* `SeibergWitten.HeegaardPlug.PlugField.LivesOn`: sets on which the currents near a room live.
* `SeibergWitten.HeegaardPlug.exists_forall_hasZeroLimit_of_livesOn`: the zeros.
-/

open Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer Set SymmetricProductSpace Topology
open Uniformity
open FurtherProofs.MonopoleKnot SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section MovingField

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {F : ℝ → ExactField o} {A : Set M} {G G' : ExactField o}

/-- On a compact set without zeros a moving field is bounded from below, at all times. -/
theorem IsMovingField.exists_le_dotProduct (h : IsMovingField F A G G') {K : Set M}
    (hK : IsCompact K)
    (h0 : ∀ x ∈ K, G.field x ≠ 0 ∧ G'.field x ≠ 0 ∧ ∀ t, (F t).field x ≠ 0) :
    ∃ c > 0, ∀ x ∈ K, c ≤ G.field x ⬝ᵥ G.field x ∧ c ≤ G'.field x ⬝ᵥ G'.field x ∧
      ∀ t, c ≤ (F t).field x ⬝ᵥ (F t).field x := by
  have hle {v : Fin 3 → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : c ≤ ‖v‖) : c ^ 2 ≤ v ⬝ᵥ v := by
    refine (pow_le_pow_left₀ hc (h.trans ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg (v ⬝ᵥ v))).2
      fun k => Real.abs_le_sqrt ?_)) 2).trans_eq
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
    rw [sq]
    exact Finset.single_le_sum (f := fun k => v k * v k) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  obtain ⟨C, δ, hδ, h1⟩ := h.exists_norm_sub_le
  obtain ⟨c₁, hc₁, h2⟩ := hK.exists_forall_le' (f := fun x => min ‖G.field x‖ ‖G'.field x‖) (a := 0)
    (G.contMDiff.continuous.norm.min G'.contMDiff.continuous.norm).continuousOn fun x hx =>
      lt_min (norm_pos_iff.2 (h0 x hx).1) (norm_pos_iff.2 (h0 x hx).2.1)
  have h3 : Tendsto (fun t => C * Real.exp (-(δ * t))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).const_mul C
  rw [mul_zero] at h3
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((h3.eventually_le_const (half_pos hc₁)).and
    (eventually_ge_atTop 0))
  obtain ⟨c₂, hc₂, h4⟩ := ((isCompact_Icc (a := -R) (b := R)).prod hK).exists_forall_le'
    (f := fun p : ℝ × M => ‖(F p.1).field p.2‖) (a := 0)
    h.isSteady.1.contMDiff.continuous.norm.continuousOn fun p hp =>
      norm_pos_iff.2 ((h0 p.2 hp.2).2.2 p.1)
  have h5 : 0 < min (c₁ / 2) c₂ := lt_min (half_pos hc₁) hc₂
  have h6 {v : Fin 3 → ℝ} (h : c₁ / 2 ≤ ‖v‖) : min (c₁ / 2) c₂ ^ 2 ≤ v ⬝ᵥ v :=
    hle h5.le ((min_le_left _ _).trans h)
  refine ⟨_, pow_pos h5 2, fun x hx => ?_⟩
  have h7 := le_min_iff.1 (h2 x hx)
  refine ⟨h6 (by linarith), h6 (by linarith), fun t => ?_⟩
  obtain ht | ht := le_or_gt |t| R
  · exact hle h5.le ((min_le_right _ _).trans (h4 (t, x) ⟨abs_le.1 ht, hx⟩))
  · refine h6 ?_
    obtain ⟨h8, h9⟩ := hR |t| ht.le
    obtain ⟨h10, h11⟩ := h1 |t| h9 x
    obtain h12 | h12 := abs_cases t
    · rw [h12.1] at h11 h8
      linarith [norm_le_norm_add_norm_sub' (G'.field x) ((F t).field x)]
    · rw [h12.1, neg_neg] at h10
      rw [h12.1] at h8
      linarith [norm_le_norm_add_norm_sub' (G.field x) ((F t).field x)]

end MovingField

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- **Currents that lie near the room** `R` of a generator and perhaps on the short orbit lie on the
set `X`, if this holds for those in a neighbourhood `V` of the room. -/
theorem PlugField.vanishesOn_of_room [T2Space M] [CompactSpace M] {thin : Set (S × ℝ)}
    (F : PlugField o ι a b c thin T L) {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {v : ℝ → M → Fin 3 → ℝ}
    {Λ : PathForm M →ₗ[ℝ] ℝ} (hΛ : IsPositiveCurrent e v Λ) {R V Z : Set M} (hV : IsOpen V)
    (hRV : R ⊆ V) (hR : ∀ y ∈ R, 1 / 2 < ‖F.winding y‖) {K₀ : Prop}
    (hRΛ : ∀ y ∉ R, (K₀ → ∀ t, F.short (t, 0) ≠ y) → ∃ W ∈ 𝓝 y, VanishesOn v Λ (univ ×ˢ W))
    (hZ : IsClosed Z) (hZR : Z ⊆ R) (hZv : ∃ c > 0, ∀ t, ∀ y ∉ Z, c ≤ v t y ⬝ᵥ v t y)
    {X : Set (ℝ × M)} (hX : ∀ (T' : PathForm M →ₗ[ℝ] ℝ) (K : Set M), IsPositiveCurrent e v T' →
      IsClosed K → K ⊆ V → (∀ y ∈ K, 1 / 2 < ‖F.winding y‖) → VanishesOn v T' (univ ×ˢ Kᶜ) →
        VanishesOn v T' Xᶜ) :
    VanishesOn v Λ (X ∪ {p | K₀ ∧ ∃ t, F.short (t, 0) = p.2})ᶜ := by
  let V' : Set M := V ∩ {y | 1 / 2 < ‖F.winding y‖}
  have hV' : IsOpen V' :=
    hV.inter (isOpen_lt continuous_const F.contMDiff_winding.continuous.norm)
  have hRV' : R ⊆ V' := fun y hy => ⟨hRV hy, hR y hy⟩
  obtain ⟨T', K, hT', hK, hKV, hT'K, hT'X⟩ := hΛ.exists_part he hV' hZ (hZR.trans hRV') hZv
    fun y hy => hRΛ y (fun h => hy.2 (hV'.interior_eq.symm ▸ hRV' h)) fun _ t ht => by
      have h1 : 1 / 2 ≤ ‖F.winding y‖ := closure_minimal (fun x hx => le_of_lt hx.2)
        (isClosed_le continuous_const F.contMDiff_winding.continuous.norm) hy.1
      rw [(F.winding_eq_zero_iff y).2 ⟨t, ht.symm⟩, norm_zero] at h1
      norm_num at h1
  have h1 := hT'X X ((hX T' K hT' hK (fun y hy => (hKV hy).1) (fun y hy => (hKV hy).2) hT'K).mono
    fun p hp => hp.2)
  refine vanishesOn_of_forall fun p hp => ?_
  by_cases hpV : p.2 ∈ V'
  · exact ⟨_, (isOpen_univ.prod hV').mem_nhds ⟨trivial, hpV⟩, h1.mono fun q hq =>
      ⟨hq.2, fun h => hq.1 (.inl h)⟩⟩
  · obtain ⟨W, hW, h2⟩ := hRΛ p.2 (fun h => hpV (hRV' h)) fun h t ht => hp (.inr ⟨h, t, ht⟩)
    exact ⟨_, continuous_snd.continuousAt.preimage_mem_nhds hW, h2.mono fun q hq => ⟨trivial, hq.2⟩⟩

/-- Positive currents for the moving field `G` with the ends `G'` that live near the points of `W`
live on the set `X`, and on the sets `X' i` of the ends. -/
structure PlugField.LivesOn {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L)
    (G : ℝ → ExactField o) (G' : Fin 2 → ExactField o) (W : Set M) (X : Set (ℝ × M))
    (X' : Fin 2 → Set M) : Prop where
  vanishesOn (Λ : PathForm M →ₗ[ℝ] ℝ) (K : Set M)
    (h : IsPositiveCurrent (G' 0).frame (fun t => (G t).field) Λ) (hK : IsClosed K) (hKW : K ⊆ W)
    (hKF : ∀ y ∈ K, 1 / 2 < ‖F.winding y‖)
    (hΛ : VanishesOn (fun t => (G t).field) Λ (univ ×ˢ Kᶜ)) : VanishesOn (fun t => (G t).field) Λ Xᶜ
  vanishesOn_end (i : Fin 2) (Λ : PathForm M →ₗ[ℝ] ℝ) (K : Set M)
    (h : IsPositiveCurrent (G' 0).frame (fun _ => (G' i).field) Λ) (hK : IsClosed K) (hKW : K ⊆ W)
    (hKF : ∀ y ∈ K, 1 / 2 < ‖F.winding y‖)
    (hΛ : VanishesOn (fun _ => (G' i).field) Λ (univ ×ˢ Kᶜ)) :
    VanishesOn (fun _ => (G' i).field) Λ (univ ×ˢ X' i)ᶜ
  exists_tendsto (i : Fin 2) (y : M) (hy : y ∈ X' i) : ∃ γ : ℝ → M,
    Tendsto γ (![atBot, atTop] i) (𝓝 y) ∧ ∀ᶠ t in ![atBot, atTop] i, (t, γ t) ∈ X

variable {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {w δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {J : Type*}
  {q : J → SymmetricProductSpace S g} [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (hw : 0 < w)
  (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
  (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
  (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
  (ht : (F 0).HasTime)
  (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
include hD hF hw hA hd hd1 hqT ht hshort

/-- **The zeros of lines that stay at a generator** tend to a set `X`, if the positive currents near
the generator live on this set. -/
theorem exists_forall_hasZeroLimit_of_livesOn (x : J) (C₀ : PageFunction c → ℝ) :
    ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ c₀ D₀ : ℝ,
      (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ δ₁ in 𝓝[>] 0, ∀ U : Set S, IsOpen U → (∀ p ∈ points (q x), p ∈ U) →
    ∀ ε' > 0, ∀ s₁ > 0, ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ),
      HoldsInBalls F w A P ν ε δ ρ δ₁ fun {n _ _ _ _} _ N =>
        let R := N.room (ρ / 2) ε' s₁ U (Sum.elim (F 0).lower (F 0).upper)
        (∀ y ∈ R, 1 / 2 < ‖(F n).winding y‖) →
        ∀ (G : ℝ → ExactField o) (G' : Fin 2 → ExactField o) (v : (y : M) → TangentSpace (𝓡 3) y)
          (W Z : Set M) (X : Set (ℝ × M)) (X' : Fin 2 → Set M),
          IsMovingField G (A n) (G' 0) (G' 1) → (∀ y ∉ A n, (G' 0).form y = (F n).form y ∧
            ∀ k, (G' 0).frame k y = (F n).frame k y) → direction (G' 0).isFrame v = d →
          IsOpen W → R ⊆ W → IsClosed Z → Z ⊆ R →
          (∀ y ∉ interior Z, (∀ i, (G' i).field y ≠ 0) ∧ ∀ t, (G t).field y ≠ 0) →
          (F n).LivesOn G G' W X X' →
          ∀ (k : ℕ) (E : ℝ → SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ)
            (Q : PathSequence o),
            (F n).FollowDisc (A n) d ε₀ c₀ D₀ E q C₀ V (.const _ (q x)) (x, k) (x, k) Q →
          ∀ z : ℕ → ℝ → MonopoleFloer.Field M,
            (∀ i, Q.path i = scaledPath (Q.strength i) (z i)) →
          let W' (i : ℕ) (t : ℝ) := Q.strength i •
            stoppedField G (G' 0) (G' 1) (Real.log (Q.strength i) ^ 2) t
          (∀ i, IsFlowOn (G' 0).isFrame v (fun t _ => (W' i t, 0)) univ (z i)) →
          (∀ i s t, s ≤ t → ∫ t in s..t, fieldNorm (G' 0).frame 0 (timeDeriv 1 (z i) t) ^ 2 ≤
            D₀ * Q.strength i) →
          (∃ C, ∀ᶠ i in atTop, ∀ s, ∫ p in Icc s (s + 1) ×ˢ univ, MovingPath.energyDensity
            (G' 0).isFrame v (W' i) (z i) p.1 p.2 ∂(volume.prod (frameVolume (G' 0).frame)) ≤
              C * Q.strength i) →
          ∀ σ : ℝ → M → ℍ[ℝ], HasBoundedDerivs (G' 0).frame σ → (∀ p ∈ X, σ p.1 p.2 = 0) →
            (k ≠ 0 → ∀ s t, σ s ((F n).short (t, 0)) = 0) →
              HasZeroLimit (G' 0).isFrame v D₀ Q.strength W' σ z := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_exists_vanishesOn hD hF hw hA hd hd1 hqT ht hshort x C₀
  refine ⟨ε₁, hε₁, fun ε₀ hε₀ hfine c₀ D₀ hc => ?_⟩
  filter_upwards [h1 ε₀ hε₀ hfine c₀ D₀ hc] with ρ h1
  filter_upwards [h1] with δ₁ h1 U hU hxU ε' hε' s₁ hs₁
  obtain ⟨V, hV, h1⟩ := h1 U hU hxU ε' hε' s₁ hs₁
  refine ⟨V, hV, h1.mono fun {n _ _ _ _} _ N _ h1 => ?_⟩
  intro R hRF G G' v W Z X X' hG hGF hv hW hRW hZ hZR h0 hX k E Q hQ z hz W' hzW hE hC σ hσ hX' hk'
  obtain ⟨C, hC⟩ := hC
  obtain ⟨c₁, hc₁, h2⟩ := hG.exists_le_dotProduct isOpen_interior.isClosed_compl.isCompact
    fun y hy => ⟨(h0 y hy).1 0, (h0 y hy).1 1, (h0 y hy).2⟩
  have h2' (y) (hy : y ∉ Z) := h2 y fun h => hy (interior_subset h)
  let X₁ : Set (ℝ × M) := {p | k ≠ 0 ∧ ∃ t, (F n).short (t, 0) = p.2}
  refine hG.hasZeroLimit rfl (by rwa [hv]) (by rwa [hv]) Q.tendsto_strength hzW hC hE
    (X := X ∪ X₁) (fun s φ F₀ hφ hs => ?_) hσ fun p hp => ?_
  · have hGA (t : ℝ) (y : M) (hy : y ∉ A n) : (G t).field y = (F n).field y := by
      refine ExactField.field_eq_of_eventually (G := (F n).toExactField) ?_ fun k => ?_
      · filter_upwards [(hA.isClosed n).isOpen_compl.mem_nhds hy] with x hx
        rw [hG.form_eq t x hx, (hGF x hx).1]
      · rw [hG.frame_eq, (hGF y hy).2]
    have hGA' (i : Fin 2) (y : M) (hy : y ∉ A n) : (G' i).field y = (F n).field y := by
      have h3 := hG.isSteady.2 y
      simp only [hGA _ y hy] at h3
      fin_cases i
      exacts [tendsto_nhds_unique h3.1 tendsto_const_nhds,
        tendsto_nhds_unique h3.2 tendsto_const_nhds]
    have hF₀ (t : ℝ) (y : M) (hy : y ∉ A n) : F₀ t y = (F n).field y := by
      rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [hGA t y hy, hGA' 0 y hy, hGA' 1 y hy]
    obtain ⟨ψ, hψ, h3⟩ := h1 G (G' 0) (G' 1) v hG hGF hv k E Q hQ z
      (fun i => Real.log (Q.strength i) ^ 2) hz (fun i => sq_nonneg _) s φ F₀ hφ
      (hs.imp And.left (Or.imp And.left And.left)) hF₀
    rcases hs with ⟨rfl, rfl⟩ | hs
    · refine ⟨ψ, X ∪ X₁, hψ, fun p hp => ⟨fun _ => p, tendsto_const_nhds, .of_forall fun i => by
        simpa using hp⟩, fun l τ Λ hl hτ hΛ hΛp => ?_⟩
      exact (F n).vanishesOn_of_room (G' 0).isFrame hΛp hW hRW hRF
        (h3 l τ Λ hl hτ hΛ hΛp) hZ hZR ⟨c₁, hc₁, fun t y hy => (h2' y hy).2.2 t⟩ hX.vanishesOn
    · obtain ⟨i, hsi, rfl⟩ : ∃ i : Fin 2, Tendsto s atTop (![atBot, atTop] i) ∧
          F₀ = fun _ => (G' i).field := by
        rcases hs with hs | hs
        exacts [⟨0, hs⟩, ⟨1, hs⟩]
      refine ⟨ψ, univ ×ˢ X' i ∪ X₁, hψ, fun p hp => ?_, fun l τ Λ hl hτ hΛ hΛp => ?_⟩
      · obtain hp | hp := hp
        · obtain ⟨γ, hγ, hγX⟩ := hX.exists_tendsto i p.2 hp.2
          have h4 : Tendsto (fun j => p.1 + s (ψ j)) atTop (![atBot, atTop] i) := by
            have h5 := hsi.comp hψ.tendsto_atTop
            fin_cases i
            exacts [tendsto_atBot_add_const_left _ p.1 h5, tendsto_atTop_add_const_left _ p.1 h5]
          exact ⟨fun j => (p.1, γ (p.1 + s (ψ j))), tendsto_const_nhds.prodMk_nhds (hγ.comp h4),
            (h4.eventually hγX).mono fun j hj => .inl hj⟩
        · exact ⟨fun _ => p, tendsto_const_nhds, .of_forall fun j => .inr hp⟩
      · refine (F n).vanishesOn_of_room (G' 0).isFrame hΛp hW hRW hRF
          (h3 l τ Λ hl hτ hΛ hΛp) hZ hZR ⟨c₁, hc₁, fun t y hy => ?_⟩ (hX.vanishesOn_end i)
        fin_cases i
        exacts [(h2' y hy).1, (h2' y hy).2.1]
  · obtain hp | ⟨hk, t, ht⟩ := hp
    · exact hX' p hp
    · rw [← ht]
      exact hk' hk p.1 t

end SeibergWitten.HeegaardPlug
