import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.EventWindows
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.StableGeneric

/-!
# Morse position survives small horizontal shifts

A shift that keeps the times keeps the critical points and their times; a small one also keeps
the surface in Morse position.

## Main results

* `LinkCobordism.IsMorsePosition.exists_stable`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T T' : LinkCobordism L₀ L₁} {w : SpaceTime → SpaceTime} {ε : ℝ}

/-- A shift that keeps the times keeps the critical points. -/
theorem isCriticalPoint_shift_iff (hw : IsSmallShift ε w) (hε : ε ≤ 1 / 2)
    (hkeep : ∀ q, (w q).2 = 0) (hT' : T'.carrier = (fun q => q + w q) '' T.carrier)
    {p : SpaceTime} : T'.IsCriticalPoint (p + w p) ↔ T.IsCriticalPoint p := by
  have htime : ∀ u, (fderiv ℝ w p u).2 = 0 := fun u => by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ) (p := w p)).comp p
      (hw.contDiff.differentiable (by simp) p).hasFDerivAt
    have := h.unique ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
      (Eventually.of_forall fun q => hkeep q))
    exact congrArg (fun L : SpaceTime →L[ℝ] ℝ => L u) this
  have hmem : p + w p ∈ T'.carrier ↔ p ∈ T.carrier := by
    rw [hT']
    exact (hw.injective hε).mem_set_image (f := fun q => q + w q)
  constructor
  · rintro ⟨hp, hc⟩
    refine ⟨hmem.1 hp, fun u hu => ?_⟩
    have := hc (u + fderiv ℝ w p u) (hT' ▸ (hw.mem_tangentSpan_image_iff hε).2 ⟨u, hu, rfl⟩)
    simpa [htime] using this
  · rintro ⟨hp, hc⟩
    refine ⟨hmem.2 hp, fun v hv => ?_⟩
    rw [hT'] at hv
    obtain ⟨u, hu, rfl⟩ := (hw.mem_tangentSpan_image_iff hε).1 hv
    simp [htime, hc u hu]

/-- A shift that keeps the times keeps non-degeneracy. -/
theorem IsNondegenerateCriticalPoint.shift (hw : IsSmallShift ε w) (hε : ε ≤ 1 / 2)
    (hkeep : ∀ q, (w q).2 = 0) (hT' : T'.carrier = (fun q => q + w q) '' T.carrier)
    {p : SpaceTime} (h : T.IsNondegenerateCriticalPoint p) :
    T'.IsNondegenerateCriticalPoint (p + w p) := by
  obtain ⟨hc, hi, f, hf, hf0, hfi, hfT, hnd⟩ := h
  obtain ⟨e, he, hs, hs'⟩ := hw.exists_equiv hε
  refine ⟨(isCriticalPoint_shift_iff hw hε hkeep hT').2 hc, by simpa [hkeep] using hi,
    fun y => f y + w (f y), hf.add (hw.contDiff.contDiffAt.comp 0 hf), by simp [hf0], ?_,
    hfT.mono fun y hy => hT' ▸ ⟨f y, hy, rfl⟩, ?_⟩
  · rw [show (fun y => f y + w (f y)) = e ∘ f by rw [he]; rfl,
      fderiv_comp (0 : ℝ × ℝ) (hs.differentiable (by simp) _) (hf.differentiableAt (by simp))]
    intro a b hab
    refine hfi ?_
    have := congrArg (fderiv ℝ e.symm (e (f 0))) hab
    simpa [EndFixed.fderiv_symm_fderiv (hs.differentiable (by simp))
      (hs'.differentiable (by simp))] using this
  · simpa [hkeep] using hnd

/-- Near a critical point of a surface in Morse position small horizontal shifts keep the picture
in general position at its time, off the moved point, and keep this point alone and unbent. -/
theorem IsMorsePosition.exists_stable_at (h : T.IsMorsePosition) {m : SpaceTime}
    (hm : T.IsCriticalPoint m) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → (∀ q, (w q).2 = 0) → ∀ T' : LinkCobordism L₀ L₁,
      T'.carrier = (fun q => q + w q) '' T.carrier → T'.HasNoVerticalTangent (m + w m) ∧
        T'.IsAloneInFibre (m + w m) ∧ T'.IsGenericOver m.2 {shadowPoint (m + w m)}ᶜ := by
  have hv : ∀ v ∈ tangentSpan T.carrier m, shadowTime v = 0 → v = 0 :=
    (hasNoVerticalTangent_iff T).1 (h.noVertical m hm)
  obtain ⟨ε₁, hε₁, hvert⟩ := T.exists_size_forall (A := {m}) isClosed_singleton
    (P := fun w x => ∀ v ∈ tangentSpan ((fun q => q + w q) '' T.carrier) (x + w x),
      shadowTime v = 0 → v = 0) fun δ w x p hw hδ hx hxp hp =>
    T.eventually_forall_eq_zero (f := fun _ => shadowTime) continuous_const hw hδ hx hxp
      (mem_singleton_iff.1 hp ▸ hv)
  obtain ⟨ε₂, hε₂, honly⟩ := T.exists_size_forall (A := {m}) isClosed_singleton
    (P := fun w x => ∀ y ∈ T.carrier, shadowTime (x + w x) = shadowTime (y + w y) → x = y)
    fun δ w x p hw hδ hx hxp hp => by
      obtain rfl := mem_singleton_iff.1 hp
      exact T.eventually_forall_eq shadowTime hw hδ hx hxp hv fun q hq hqm =>
        h.alone _ hm q hq (by simpa using congrArg Prod.snd hqm)
          (by simpa using congrArg Prod.fst hqm)
  set η := min ε₁ ε₂ with hη
  have hη0 : 0 < η := lt_min hε₁ hε₂
  -- what lies over a small disc about the point at its time is near it
  have hclosed : IsClosed (shadowTime '' (T.carrier \ ball m (η / 2))) :=
    ((T.isCompact.diff isOpen_ball).image shadowTime.continuous).isClosed
  have hnot : shadowTime m ∉ shadowTime '' (T.carrier \ ball m (η / 2)) := by
    rintro ⟨q, ⟨hq, hqm⟩, e⟩
    obtain rfl := h.alone m hm q hq (by simpa using congrArg Prod.snd e)
      (by simpa using congrArg Prod.fst e)
    exact hqm (mem_ball_self (half_pos hη0))
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl _ hnot
  obtain ⟨ε₃, hε₃, hout⟩ := IsGenericOver.exists_stable (U := (ball (shadowPoint m) (ρ / 2))ᶜ)
    isOpen_ball.isClosed_compl ((h.generic_off m hm).mono fun v hv e => hv <| by
      rw [mem_singleton_iff.1 e]; exact mem_ball_self (half_pos hρ))
  refine ⟨min (min ε₃ (1 / 2)) (min (η / 2) (ρ / 2)), by positivity,
    fun w hw hkeep T' hT' => ?_⟩
  have hw₃ := hw.mono ((min_le_left _ _).trans (min_le_left ε₃ _))
  have hwh := hw.mono ((min_le_left _ _).trans (min_le_right ε₃ (1 / 2)))
  have hwη : ∀ q, ‖w q‖ ≤ η / 2 := fun q =>
    (hw.norm_le q).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hwρ : ∀ q, ‖w q‖ ≤ ρ / 2 := fun q =>
    (hw.norm_le q).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hwi : ∀ {ε'}, η ≤ ε' → IsSmallShift ε' w := fun hle =>
    hw.mono (((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith))
  have hnear : ∀ x, x ∈ ball m (η / 2) → ‖x + w x - m‖ ≤ η := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx
    have := norm_add_le (x - m) (w x)
    rw [show x + w x - m = x - m + w x by abel]
    linarith [hwη x]
  have hv' : ∀ x ∈ T.carrier, x ∈ ball m (η / 2) → T'.HasNoVerticalTangent (x + w x) :=
    fun x hx hxm => (hasNoVerticalTangent_iff T').2 fun v hv => by
      rw [hT'] at hv
      exact hvert w (hwi (min_le_left _ _)) x hx
        ⟨m, rfl, (hnear x hxm).trans (min_le_left _ _)⟩ v hv
  have hone : ∀ x ∈ T.carrier, x ∈ ball m (η / 2) → ∀ p ∈ T'.carrier, p.2 = (x + w x).2 →
      shadowPoint p = shadowPoint (x + w x) → p = x + w x := by
    intro x hx hxm p hp hpt hps
    rw [hT'] at hp
    obtain ⟨y, hy, rfl⟩ := hp
    show y + w y = x + w x
    rw [honly w (hwi (min_le_right _ _)) x hx
      ⟨m, rfl, (hnear x hxm).trans (min_le_right _ _)⟩ y hy (Prod.ext hps.symm hpt.symm)]
  have hmm : m ∈ ball m (η / 2) := mem_ball_self (half_pos hη0)
  refine ⟨hv' m hm.1 hmm, hone m hm.1 hmm, ?_⟩
  have hin : T'.IsGenericOver m.2 (ball (shadowPoint m) (ρ / 2) ∩ {shadowPoint (m + w m)}ᶜ) := by
    have hpre : ∀ p ∈ T'.carrier, p.2 = m.2 → shadowPoint p ∈ ball (shadowPoint m) (ρ / 2) →
        ∃ x ∈ T.carrier, x ∈ ball m (η / 2) ∧ x + w x = p := by
      intro p hp hpt hpb
      rw [hT'] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      refine ⟨x, hx, by_contra fun hxm => hball ?_ ⟨x, ⟨hx, hxm⟩, rfl⟩, rfl⟩
      have hx2 : x.2 = m.2 := by simpa [hkeep] using hpt
      rw [mem_ball, Prod.dist_eq]
      refine max_lt ?_ (by simp [hx2, hρ])
      rw [mem_ball] at hpb
      have h1 : dist (shadowTime x).1 (shadowPoint (x + w x)) ≤ ρ / 2 := by
        rw [dist_eq_norm]
        refine le_trans ?_ (hwρ x)
        refine (max_le ?_ ?_).trans (norm_fst_le (w x))
        · simpa [shadowPoint] using PiLp.norm_apply_le (w x).1 0
        · simpa [shadowPoint] using PiLp.norm_apply_le (w x).1 1
      calc dist (shadowTime x).1 (shadowTime m).1
          ≤ dist (shadowTime x).1 (shadowPoint (x + w x)) +
              dist (shadowPoint (x + w x)) (shadowTime m).1 := dist_triangle _ _ _
        _ < ρ / 2 + ρ / 2 := add_lt_add_of_le_of_lt h1 (by simpa using hpb)
        _ = ρ := by ring
    refine ⟨fun p ⟨hp, hpt, hpb, hpne⟩ => ?_, fun p ⟨hp, hpt, hpb, _⟩ q ⟨hq, hqt, _⟩ hs hne => ?_,
      fun p ⟨hp, hpt, hpb, _⟩ q ⟨hq, hqt, _⟩ r _ hs _ => ?_⟩
    · obtain ⟨x, hx, hxm, rfl⟩ := hpre p hp hpt hpb
      refine ⟨fun hc => hpne ?_, hv' x hx hxm⟩
      have := h.eq_of_time x m ((isCriticalPoint_shift_iff hwh le_rfl hkeep hT').1 hc) hm
        (by simpa [hkeep] using hpt)
      rw [this]
      rfl
    · obtain ⟨x, hx, hxm, rfl⟩ := hpre p hp hpt hpb
      exact absurd (hone x hx hxm q hq (hqt.trans hpt.symm) hs.symm).symm hne
    · obtain ⟨x, hx, hxm, rfl⟩ := hpre p hp hpt hpb
      exact Or.inl (hone x hx hxm q hq (hqt.trans hpt.symm) hs.symm).symm
  refine ((hout w hw₃ T' hT' m.2 (by simp [hε₃.le])).union hin).mono fun v hv => ?_
  by_cases hb : v ∈ ball (shadowPoint m) (ρ / 2)
  · exact Or.inr ⟨hb, hv⟩
  · exact Or.inl hb

/-- Morse position survives small shifts that keep the times. -/
theorem IsMorsePosition.exists_stable (h : T.IsMorsePosition) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → (∀ q, (w q).2 = 0) → ∀ T' : LinkCobordism L₀ L₁,
      T'.carrier = (fun q => q + w q) '' T.carrier → T'.IsMorsePosition := by
  choose ε hε hstab using fun m : {p | T.IsCriticalPoint p} => h.exists_stable_at m.2
  obtain ⟨ε₀, hε₀, hs₀⟩ := h.generic_zero.exists_stable isClosed_univ
  obtain ⟨ε₁, hε₁, hs₁⟩ := h.generic_one.exists_stable isClosed_univ
  have := h.finite_critical.to_subtype
  have := Fintype.ofFinite {p | T.IsCriticalPoint p}
  obtain ⟨δ, hδ, hδe⟩ : ∃ δ > 0, ∀ m, δ ≤ ε m := by
    rcases isEmpty_or_nonempty {p | T.IsCriticalPoint p} with he | he
    · exact ⟨1, one_pos, fun m => he.elim m⟩
    · obtain ⟨m₀, hm₀⟩ := Finite.exists_min ε
      exact ⟨ε m₀, hε m₀, hm₀⟩
  refine ⟨min δ (min (min ε₀ ε₁) (1 / 2)), by positivity, fun w hw hkeep T' hT' => ?_⟩
  have hwh : IsSmallShift (1 / 2) w := hw.mono ((min_le_right _ _).trans (min_le_right _ _))
  have hw₀ := hw.mono ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left ε₀ ε₁)))
  have hw₁ := hw.mono ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right ε₀ ε₁)))
  have hcrit : ∀ p, T'.IsCriticalPoint p → ∃ m, T.IsCriticalPoint m ∧ m + w m = p := fun p hp => by
    obtain ⟨m, -, rfl⟩ := hT'.subset hp.1
    exact ⟨m, (isCriticalPoint_shift_iff hwh le_rfl hkeep hT').1 hp, rfl⟩
  have hat : ∀ m, T.IsCriticalPoint m → T'.HasNoVerticalTangent (m + w m) ∧
      T'.IsAloneInFibre (m + w m) ∧ T'.IsGenericOver m.2 {shadowPoint (m + w m)}ᶜ := fun m hm =>
    hstab ⟨m, hm⟩ w (hw.mono ((min_le_left _ _).trans (hδe _))) hkeep T' hT'
  refine ⟨hs₀ w hw₀ T' hT' 0 (by simp [hε₀.le]), hs₁ w hw₁ T' hT' 1 (by simp [hε₁.le]),
    (h.finite_critical.image fun m => m + w m).subset fun p hp => hcrit p hp,
    fun p hp => ?_, fun p hp => ?_, fun p q hp hq hpq => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := hcrit p hp
    exact (h.nondegenerate m hm).shift hwh le_rfl hkeep hT'
  · obtain ⟨m, hm, rfl⟩ := hcrit p hp
    exact (hat m hm).1
  · obtain ⟨m, hm, rfl⟩ := hcrit p hp
    obtain ⟨m', hm', rfl⟩ := hcrit q hq
    rw [h.eq_of_time m m' hm hm' (by simpa [hkeep] using hpq)]
  · obtain ⟨m, hm, rfl⟩ := hcrit p hp
    exact (hat m hm).2.1
  · obtain ⟨m, hm, rfl⟩ := hcrit p hp
    simpa [hkeep] using (hat m hm).2.2

end Canon.LinkCobordism
