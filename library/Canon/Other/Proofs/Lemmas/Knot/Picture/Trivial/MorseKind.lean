import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.MorseData
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.SaddlePieces
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Window

/-!
# Morse windows from what is over small discs

A small disc about the place of a non-degenerate critical point whose rim is clean at the nearby
times, with no other critical point over it, and over which the slices just beside the critical
time have their pieces in layers between given levels, with the circle of an extremum on its
side, gives a layered Morse window. The two diagonals of a saddle give its branches.

## Main results

* `LinkCobordism.MorseData.exists_saddleBranches`;
* `LinkCobordism.MorseData.isLocalExtrOn_of_eq`, `LinkCobordism.MorseData.not_isLocalExtrOn_of_ne`:
  the signs decide whether the time has an extremum at the point;
* `LinkCobordism.MorseData.exists_isLayeredWindow_of_steady`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.LinkCobordism.MorseData

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {p : SpaceTime} (D : T.MorseData p)

/-- Where the projection collapses neither diagonal of a saddle, the two give branches that cover
the slice at the critical time near the point and meet only there. -/
theorem exists_saddleBranches (hρ : D.ρ = -D.σ)
    (hdir : ∀ e : ℝ, e = 1 ∨ e = -1 →
      (fderiv ℝ D.map 0 (e, 1) 0, fderiv ℝ D.map 0 (e, 1) 1) ≠ (0 : ℝ × ℝ))
    {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝 0) (hinj : InjOn D.map V) :
    ∃ (B : Bool → T.Branch (shadowPoint p) p.2) (W : Set (ℝ × ℝ)), W ∈ 𝓝 0 ∧
      (∀ w ∈ W, D.σ * w.1 ^ 2 + D.ρ * w.2 ^ 2 = 0 →
        ∃ b, ∃ s ∈ Icc (-(B b).width) (B b).width, (B b).curve s = D.map w) ∧
      (∀ b, ∀ s ∈ Icc (-(B b).width) (B b).width, ∃ w ∈ V, (B b).curve s = D.map w) ∧
      ∀ i j, ∀ s ∈ Icc (-(B i).width) (B i).width, ∀ u ∈ Icc (-(B j).width) (B j).width,
        (B i).curve s = (B j).curve u → i = j ∨ s = 0 := by
  have hσ0 : D.σ ≠ 0 := by rcases D.sign_σ with a | a <;> simp [a]
  have hx0 : (D.map 0 0, D.map 0 1) = shadowPoint p := by rw [D.map_apply_zero]; rfl
  obtain ⟨B₁, hB₁, hB₁c⟩ := T.exists_diagonalBranch D.smooth D.injective D.local_spec hσ0 hρ
    (ε := 1) (.inl rfl) (hdir 1 (.inl rfl)) hx0 hV
  obtain ⟨B₂, hB₂, hB₂c⟩ := T.exists_diagonalBranch D.smooth D.injective D.local_spec hσ0 hρ
    (ε := -1) (.inr rfl) (hdir (-1) (.inr rfl)) hx0 hV
  refine ⟨fun b => if b then B₁ else B₂, {w | |w.2| ≤ min B₁.width B₂.width},
    (continuous_snd.abs.tendsto' (0 : ℝ × ℝ) 0 (by simp)).eventually
      (Iic_mem_nhds (lt_min B₁.pos B₂.pos)), fun w hw hq => ?_, ?_, ?_⟩
  · have hw2 := le_min_iff.1 (show |w.2| ≤ _ from hw)
    rw [hρ] at hq
    have : (w.1 - w.2) * (w.1 + w.2) = 0 := mul_left_cancel₀ hσ0 (by linarith)
    rcases mul_eq_zero.1 this with h | h
    · exact ⟨true, w.2, abs_le.1 hw2.1, (hB₁c _).trans (congrArg D.map
        (Prod.ext (by linarith) rfl))⟩
    · exact ⟨false, w.2, abs_le.1 hw2.2, (hB₂c _).trans (congrArg D.map
        (Prod.ext (by linarith) rfl))⟩
  · rintro (_ | _) s hs
    exacts [⟨_, hB₂ s hs, hB₂c s⟩, ⟨_, hB₁ s hs, hB₁c s⟩]
  · rintro (_ | _) (_ | _) s hs u hu h
    · exact .inl rfl
    · have := hinj (hB₂ s hs) (hB₁ u hu) (by simpa [hB₂c, hB₁c] using h)
      simp at this
      exact .inr (by linarith [this.1, this.2])
    · have := hinj (hB₁ s hs) (hB₂ u hu) (by simpa [hB₂c, hB₁c] using h)
      simp at this
      exact .inr (by linarith [this.1, this.2])
    · exact .inl rfl

/-- The coordinates of an extremum have the time on one side of its value at the point. -/
theorem isLocalExtrOn_of_eq (hρ : D.ρ = D.σ) :
    (D.σ = 1 → IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p) ∧
      (D.σ = -1 → IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) := by
  have hlocal : ∀ᶠ q in 𝓝[T.carrier] p, 0 ≤ D.σ * (q.2 - p.2) := by
    filter_upwards [D.cover univ univ_mem] with q hq
    obtain ⟨w, -, rfl⟩ := hq
    calc (0 : ℝ) ≤ (D.σ * w.1) ^ 2 + (D.σ * w.2) ^ 2 := by positivity
      _ = D.σ * (p.2 + D.σ * w.1 ^ 2 + D.ρ * w.2 ^ 2 - p.2) := by rw [hρ]; ring
  exact ⟨fun hs => hlocal.mono fun q hq => by rw [hs] at hq; show p.2 ≤ q.2; linarith,
    fun hs => hlocal.mono fun q hq => by rw [hs] at hq; show q.2 ≤ p.2; linarith⟩

/-- The coordinates of a saddle have later and earlier times next to the point. -/
theorem not_isLocalExtrOn_of_ne (hρ : D.ρ ≠ D.σ) :
    ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
      ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p := by
  have hρ' : D.ρ = -D.σ := by
    rcases D.sign_σ with a | a <;> rcases D.sign_ρ with b | b <;>
      simp [a, b] at hρ ⊢
  have hlim : ∀ L : ℝ →L[ℝ] ℝ × ℝ,
      Tendsto (fun s => D.point (L s)) (𝓝[≠] (0 : ℝ)) (𝓝[T.carrier] p) := fun L => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.filter_mono nhdsWithin_le_nhds
      (((L.continuous.tendsto' 0 0 (map_zero L)).eventually D.local_spec).mono
        fun s hs => hs.1)⟩
    have hc : ContinuousAt (fun s => D.point (L s)) 0 := by
      have : ContinuousAt D.point 0 :=
        D.smooth.self_of_nhds.continuousAt.prodMk (by fun_prop)
      exact ContinuousAt.comp (by rw [map_zero]; exact this) L.continuous.continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨fun hmin => ?_, fun hmax => ?_⟩
  · obtain ⟨s, hs, hs0⟩ := (((hlim (if D.σ = 1 then ContinuousLinearMap.inr ℝ ℝ ℝ
      else ContinuousLinearMap.inl ℝ ℝ ℝ)).eventually hmin).and self_mem_nhdsWithin).exists
    have hs2 : 0 < s ^ 2 := pow_two_pos_of_ne_zero hs0
    simp only [MorseData.point, hρ'] at hs
    rcases D.sign_σ with e | e <;> simp [e] at hs <;> norm_num at hs <;>
      first | linarith | exact hs0 hs
  · obtain ⟨s, hs, hs0⟩ := (((hlim (if D.σ = 1 then ContinuousLinearMap.inl ℝ ℝ ℝ
      else ContinuousLinearMap.inr ℝ ℝ ℝ)).eventually hmax).and self_mem_nhdsWithin).exists
    have hs2 : 0 < s ^ 2 := pow_two_pos_of_ne_zero hs0
    simp only [MorseData.point, hρ'] at hs
    rcases D.sign_σ with e | e <;> simp [e] at hs <;> norm_num at hs <;>
      first | linarith | exact hs0 hs

/-- A small disc with clean rim, no other critical point, levels between the sheets and, just
beside the critical time, pieces in their layers gives a layered window. -/
theorem exists_isLayeredWindow_of_steady (hp : T.IsNondegenerateCriticalPoint p) {δ : ℝ}
    (hδ : 0 < δ) (h : ∃ᶠ r in 𝓝[>] (0 : ℝ),
      (∀ᶠ τ in 𝓝 p.2,
        (∀ q ∈ T.carrier, q.2 = τ →
            (q.1 0 - (shadowPoint p).1) ^ 2 + (q.1 1 - (shadowPoint p).2) ^ 2 = r ^ 2 →
            ∀ v ∈ tangentSpan T.carrier q, v.2 = 0 →
              (q.1 0 - (shadowPoint p).1) * v.1 0 + (q.1 1 - (shadowPoint p).2) * v.1 1 = 0 →
                v = 0) ∧
          (∀ q ∈ T.carrier, ∀ q' ∈ T.carrier, q.2 = τ →
            (q.1 0 - (shadowPoint p).1) ^ 2 + (q.1 1 - (shadowPoint p).2) ^ 2 = r ^ 2 →
            q.2 = q'.2 → shadowPoint q = shadowPoint q' → q = q') ∧
          ∀ q ∈ T.carrier, q.2 = τ → shadowPoint q ∈ roundDisc (shadowPoint p) r →
            T.IsCriticalPoint q → q = p) ∧
      ∃ ℓ : Finset ℝ,
        (∀ᶠ τ in 𝓝 p.2, ∀ q ∈ T.carrier, q.2 = τ → shadowPoint q ∈ roundDisc (shadowPoint p) r →
          q.1 2 ∉ ℓ) ∧
        ∀ᶠ θ in 𝓝[>] (0 : ℝ),
          D.ρ = D.σ ∧ T.HasSeparateLayers (p.2 + D.σ * θ) (shadowPoint p) r 1 ℓ ∧
              T.HasSeparateLayers (p.2 - D.σ * θ) (shadowPoint p) r 0 ℓ ∨
            D.ρ ≠ D.σ ∧ T.HasPairLayers (shadowPoint p) r (p.2 - θ) (p.2 + θ) ℓ) :
    ∃ r a b : ℝ, r < δ ∧ p.2 - δ < a ∧ a < p.2 ∧ p.2 < b ∧ b < p.2 + δ ∧
      T.IsLayeredWindow (shadowPoint p) r a b := by
  have ht : p.2 ∈ Ioo (0 : ℝ) 1 := hp.2.1
  obtain ⟨r, ⟨hnear, ℓ, hfree, hside⟩, hr⟩ := (h.and_eventually (Ioo_mem_nhdsGT hδ)).exists
  have hslab : ∀ᶠ τ in 𝓝 p.2, τ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds ht.1 ht.2
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hnear.and hfree).and hslab)
  obtain ⟨θ, hlayers, hθ⟩ := (hside.and
    (Ioo_mem_nhdsGT (lt_min hη hδ) : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Ioo 0 (min η δ))).exists
  have hθη := hθ.2.trans_le (min_le_left η δ)
  have hθδ := hθ.2.trans_le (min_le_right η δ)
  have hin : ∀ τ ∈ Icc (p.2 - θ) (p.2 + θ), τ ∈ Metric.ball p.2 η := fun τ hτ => by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hτ.1, hθ.1], by linarith [hτ.2, hθ.1]⟩
  have honly : ∀ q ∈ T.carrier, q.2 ∈ Icc (p.2 - θ) (p.2 + θ) →
      shadowPoint q ∈ roundDisc (shadowPoint p) r → T.IsCriticalPoint q → q = p :=
    fun q hq hqt => (hball _ (hin _ hqt)).1.1.2.2 q hq rfl
  have hkind : IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
        T.HasSeparateLayers (p.2 - θ) (shadowPoint p) r 0 ℓ ∧
          T.HasSeparateLayers (p.2 + θ) (shadowPoint p) r 1 ℓ ∨
      IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p ∧
        T.HasSeparateLayers (p.2 - θ) (shadowPoint p) r 1 ℓ ∧
          T.HasSeparateLayers (p.2 + θ) (shadowPoint p) r 0 ℓ ∨
      ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
        ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p ∧
        T.HasPairLayers (shadowPoint p) r (p.2 - θ) (p.2 + θ) ℓ := by
    rcases hlayers with ⟨hρ, hplus, hminus⟩ | ⟨hρ, hpair⟩
    · rcases D.sign_σ with hs | hs <;> rw [hs] at hplus hminus
      · exact .inl ⟨(D.isLocalExtrOn_of_eq hρ).1 hs, by simpa using hminus, by simpa using hplus⟩
      · exact .inr (.inl ⟨(D.isLocalExtrOn_of_eq hρ).2 hs,
          by simpa [sub_eq_add_neg] using hplus, by simpa [sub_eq_add_neg] using hminus⟩)
    · exact .inr (.inr ⟨(D.not_isLocalExtrOn_of_ne hρ).1, (D.not_isLocalExtrOn_of_ne hρ).2, hpair⟩)
  refine ⟨r, p.2 - θ, p.2 + θ, hr.2, by linarith, by linarith [hθ.1], by linarith [hθ.1],
    by linarith,
    { radius_pos := hr.1
      lt := by linarith [hθ.1]
      subset := fun τ hτ => Ioo_subset_Icc_self (hball τ (hin τ hτ)).2
      regular_start := fun q hq hqa hd hc => ?_
      regular_end := fun q hq hqb hd hc => ?_
      rim_transverse := fun q hq hqt h => (hball _ (hin _ hqt)).1.1.1 q hq rfl h
      rim_injective := fun q hq q' hq' hqt h => (hball _ (hin _ hqt)).1.1.2.1 q hq q' hq' rfl h
      exists_critical := ⟨p, ⟨hp.1.1, ?_, by constructor <;> linarith [hθ.1]⟩, hp,
        fun q hq hc => honly q hq.1 hq.2.2 hq.2.1 hc, ?_⟩
      exists_layers := ⟨ℓ, fun q hq => (hball _ (hin _ hq.2.2)).1.2 q hq.1 rfl hq.2.1,
        fun q hq hc => honly q hq.1 hq.2.2 hq.2.1 hc ▸ hkind⟩ }⟩
  · have := honly q hq (hqa ▸ left_mem_Icc.2 (by linarith [hθ.1])) hd hc
    rw [this] at hqa
    linarith [hθ.1]
  · have := honly q hq (hqb ▸ right_mem_Icc.2 (by linarith [hθ.1])) hd hc
    rw [this] at hqb
    linarith [hθ.1]
  · show (p.1 0 - p.1 0) ^ 2 + (p.1 1 - p.1 1) ^ 2 ≤ r ^ 2
    simp [sq_nonneg]
  rcases hkind with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  exacts [.inl ⟨h₁, h₂.isSteadilyDescendingOver, h₃.isSteadilyDescendingOver⟩,
    .inr (.inl ⟨h₁, h₂.isSteadilyDescendingOver, h₃.isSteadilyDescendingOver⟩),
    .inr (.inr ⟨h₁, h₂, h₃.isSteadilyDescendingOver⟩)]

end Canon.LinkCobordism.MorseData
