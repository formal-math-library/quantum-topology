import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.FlatIndex
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableDescending
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableWindow

/-!
# Isotopy and flat windows stay of their kind

Under a small shift and a small change of times, an isotopy window stays one and a flat window
stays one: the arcs at its two times move along and it bends in the same sense.

## Main statements

* `LinkCobordism.IsIsotopyWindow.exists_stable`, `LinkCobordism.IsFlatWindow.exists_stable`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}

/-- At the first time of a window the slice is crossed transversally at the rim. -/
theorem IsWindow.radialTime_eq_zero (h : T.IsWindow centre radius a b) {p : SpaceTime}
    (hp : p ∈ T.carrier) (hpt : p.2 ∈ Icc a b)
    (hr : (p.1 0 - centre.1) ^ 2 + (p.1 1 - centre.2) ^ 2 = radius ^ 2) {v : SpaceTime}
    (hv : v ∈ tangentSpan T.carrier p) (h0 : radialTime centre p v = 0) : v = 0 := by
  simp only [radialTime_apply, Prod.mk_eq_zero] at h0
  exact h.rim_transverse p hp hpt hr v hv h0.2 h0.1

/-- A steadily descending tangle at an end of a window stays one. -/
theorem IsWindow.exists_stable_descending (h : T.IsWindow centre radius a b) {t : ℝ}
    (ht : t = a ∨ t = b) {n : ℕ} (hd : T.IsSteadilyDescendingOver t centre radius n) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ t', |t' - t| ≤ ε →
        (t ∈ ({0, 1} : Set ℝ) → t' = t) → S.IsSteadilyDescendingOver t' centre radius n := by
  have hmem : t ∈ Icc a b := by
    rcases ht with rfl | rfl
    exacts [left_mem_Icc.2 h.lt.le, right_mem_Icc.2 h.lt.le]
  refine hd.exists_stable (h.subset hmem) (fun p hp hpt => ?_)
    fun p hp hpt hr v => h.radialTime_eq_zero hp (hpt ▸ hmem) hr
  rcases ht with rfl | rfl
  exacts [h.regular_start p hp hpt, h.regular_end p hp hpt]

/-- An isotopy window stays one under small shifts and small changes of its times. -/
theorem IsIsotopyWindow.exists_stable (h : T.IsIsotopyWindow centre radius a b) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ a' b', Icc a' b' ⊆ Icc 0 1 →
        |a' - a| ≤ ε → |b' - b| ≤ ε → (a = 0 → a' = 0) → (b = 1 → b' = 1) →
          S.IsIsotopyWindow centre radius a' b' := by
  obtain ⟨ε₁, hε₁, hwin⟩ := h.toIsWindow.exists_stable
  obtain ⟨ε₂, hε₂, hreg⟩ := exists_stable_regular (T := T) (centre := centre) (radius := radius)
    h.lt.le fun p hp hpt hpd => h.regular p ⟨hp, hpd, hpt⟩
  obtain ⟨ε₃, hε₃, hst⟩ := h.toIsWindow.exists_stable_descending (Or.inl rfl) h.descending_start
  obtain ⟨ε₄, hε₄, hen⟩ := h.toIsWindow.exists_stable_descending (Or.inr rfl) h.descending_end
  refine ⟨min (min ε₁ ε₂) (min ε₃ ε₄), lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄),
    fun w hw S hS a' b' hsub ha hb ha0 hb1 => ?_⟩
  simp only [le_min_iff] at ha hb
  have hw' := fun {e : ℝ} (he : min (min ε₁ ε₂) (min ε₃ ε₄) ≤ e) => hw.mono he
  refine ⟨hwin w (hw' (by simp)) S hS a' b' hsub ha.1.1 hb.1.1,
    fun q hq => hreg w (hw' (by simp)) S hS a' b' ha.1.2 hb.1.2 q hq.1 hq.2.2 hq.2.1,
    hst w (hw' (by simp)) S hS a' ha.2.1 fun h' => ?_,
    hen w (hw' (by simp)) S hS b' hb.2.2 fun h' => ?_⟩
  · rcases h' with h' | h'
    · rw [h', ha0 h']
    · exact absurd h' (by
        rw [mem_singleton_iff]
        linarith [(h.subset (right_mem_Icc.2 h.lt.le)).2, h.lt])
  · rcases h' with h' | h'
    · linarith [(h.subset (left_mem_Icc.2 h.lt.le)).1, h.lt]
    · rw [mem_singleton_iff.1 h', hb1 h']

/-- An arc at a regular time of a window stays an arc at nearby times after a small shift. -/
theorem exists_stable_arc {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ p ∈ T.carrier, p.2 = t → shadowPoint p ∈ roundDisc centre radius →
      ¬ T.IsCriticalPoint p)
    (hrim : ∀ p ∈ T.carrier, p.2 = t →
      (p.1 0 - centre.1) ^ 2 + (p.1 1 - centre.2) ^ 2 = radius ^ 2 →
      ∀ v ∈ tangentSpan T.carrier p, radialTime centre p v = 0 → v = 0)
    (h : Nonempty ({p ∈ T.carrier | p.2 = t ∧ shadowPoint p ∈ roundDisc centre radius} ≃ₜ
      Icc (0 : ℝ) 1)) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ t', |t' - t| ≤ ε →
        Nonempty ({p ∈ S.carrier | p.2 = t' ∧ shadowPoint p ∈ roundDisc centre radius} ≃ₜ
          Icc (0 : ℝ) 1) := by
  obtain ⟨e⟩ := h
  obtain ⟨ε, hε, hH⟩ := T.exists_moved_slice ht hreg hrim one_pos
  refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun w hw S hS t' ht' => ?_⟩
  obtain ⟨H, hHc, hHinj, hHimage, -⟩ :=
    hH w (hw.mono (min_le_left _ _)) t' (ht'.trans (min_le_left _ _))
  set A := {p ∈ T.carrier | p.2 = t ∧ shadowPoint p ∈ roundDisc centre radius}
  have hG : (fun p => H p + w (H p)) '' A =
      {p ∈ S.carrier | p.2 = t' ∧ shadowPoint p ∈ roundDisc centre radius} := by
    rw [← image_image (fun q => q + w q) H, hHimage]
    ext q
    simp only [hS, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, hy'⟩
    · rintro ⟨⟨y, hy, rfl⟩, hy'⟩; exact ⟨y, ⟨hy, hy'⟩, rfl⟩
  have hGinj : InjOn (fun p => H p + w (H p)) A :=
    ((hw.injective (min_le_right _ _)).injOn).comp hHinj (mapsTo_univ _ _)
  have : CompactSpace A := e.symm.compactSpace
  exact ⟨(((Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn _ _ hGinj)
    (((hHc.add (hw.contDiff.continuous.comp hHc)).comp continuous_subtype_val).subtype_mk
      _)).trans (Homeomorph.setCongr hG)).symm).trans e⟩

/-- A flat window stays one under small shifts and small changes of its times. -/
theorem IsFlatWindow.exists_stable (h : T.IsFlatWindow centre radius a b) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ a' b',
        |a' - a| ≤ ε → |b' - b| ≤ ε → S.IsFlatWindow centre radius a' b' := by
  obtain ⟨ε₁, hε₁, hwin⟩ := h.toIsWindow.exists_stable
  obtain ⟨ε₂, hε₂, harcA⟩ := exists_stable_arc (h.inner (left_mem_Icc.2 h.lt.le))
    h.regular_start (fun p hp hpt hr v => h.radialTime_eq_zero hp
      (hpt.symm ▸ (⟨le_rfl, h.lt.le⟩ : a ∈ Icc a b)) hr) (h.arc a (mem_insert _ _))
  obtain ⟨ε₅, hε₅, harcB⟩ := exists_stable_arc (h.inner (right_mem_Icc.2 h.lt.le))
    h.regular_end (fun p hp hpt hr v => h.radialTime_eq_zero hp
      (hpt.symm ▸ (⟨h.lt.le, le_rfl⟩ : b ∈ Icc a b)) hr) (h.arc b (mem_insert_of_mem _ rfl))
  obtain ⟨σ, hσ, hbend⟩ := h.bends
  obtain ⟨ε₄, hε₄, hbends⟩ := exists_stable_bends h.lt.le hbend
  set A : Set SpaceTime := {p | shadowPoint p ∈ roundDisc centre radius ∧ p.2 ∈ Icc a b}
  have hA : IsClosed A := (isClosed_le (by fun_prop [shadowPoint]) continuous_const).inter
    (isClosed_Icc.preimage continuous_snd)
  obtain ⟨ε₃, hε₃, hP⟩ := T.exists_size_forall hA (P := fun w x =>
    (∀ v ∈ tangentSpan ((fun q => q + w q) '' T.carrier) (x + w x),
      shadowTime v = 0 → v = 0) ∧
    ∀ y ∈ T.carrier, shadowTime (x + w x) = shadowTime (y + w y) → x = y)
    fun δ w x p hw hδ hx hxp hp => by
      have hpS := T.isCompact.isClosed.mem_of_tendsto hxp (Eventually.of_forall hx)
      have himm : ∀ v ∈ tangentSpan T.carrier p, shadowTime v = 0 → v = 0 := fun v hv h0 => by
        simp only [shadowTime_apply, Prod.mk_eq_zero] at h0
        exact h.immersed p ⟨hpS, hp.1, hp.2⟩ v hv h0.1 h0.2
      refine (T.eventually_forall_eq_zero (f := fun _ => shadowTime) continuous_const hw hδ hx hxp
        himm).and (T.eventually_forall_eq shadowTime hw hδ hx hxp himm fun q hq e => ?_)
      simp only [shadowTime_apply, Prod.mk.injEq] at e
      exact h.injOn ⟨hq, e.1 ▸ hp.1, e.2 ▸ hp.2⟩ ⟨hpS, hp.1, hp.2⟩ (Prod.ext e.1 e.2)
  obtain ⟨μ, hμ, hinner⟩ : ∃ μ > 0, ∀ a' b', |a' - a| ≤ μ → |b' - b| ≤ μ →
      Icc a' b' ⊆ Ioo (0 : ℝ) 1 := by
    have h0 := (h.inner (left_mem_Icc.2 h.lt.le)).1
    have h1 := (h.inner (right_mem_Icc.2 h.lt.le)).2
    refine ⟨min a (1 - b) / 2, by have := lt_min h0 (sub_pos.2 h1); linarith,
      fun a' b' ha hb t ht => ?_⟩
    rw [abs_le] at ha hb
    constructor <;> linarith [ha.1, hb.2, ht.1, ht.2, min_le_left a (1 - b), min_le_right a (1 - b)]
  refine ⟨min (min ε₄ ε₅) (min (min ε₁ ε₂) (min ε₃ μ)),
    lt_min (lt_min hε₄ hε₅) (lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hμ)),
    fun w hw S hS a' b' ha hb => ?_⟩
  simp only [le_min_iff] at ha hb
  obtain ⟨⟨ha₄, -⟩, ha⟩ := ha
  obtain ⟨⟨hb₄, hb₅⟩, hb⟩ := hb
  have hw' := fun {e : ℝ} (he : min (min ε₁ ε₂) (min ε₃ μ) ≤ e) =>
    hw.mono ((min_le_right _ _).trans he)
  have hin := hinner a' b' ha.2.2 hb.2.2
  have hnear : ∀ q ∈ S.columnPiece centre radius a' b', ∃ x ∈ T.carrier, x + w x = q ∧
      (∀ v ∈ tangentSpan S.carrier q, shadowTime v = 0 → v = 0) ∧
        ∀ y ∈ T.carrier, shadowTime q = shadowTime (y + w y) → x = y := by
    rintro q ⟨hq, hqd, hqt⟩
    rw [hS] at hq ⊢
    obtain ⟨x, hx, rfl⟩ := hq
    obtain ⟨t, ht, hdist⟩ := exists_time h.lt.le ha.2.1 hb.2.1 hqt
    exact ⟨x, hx, rfl, hP w (hw' (by simp)) x hx ⟨((x + w x).1, t), ⟨hqd, ht⟩, hdist⟩⟩
  refine ⟨hwin w (hw' (by simp)) S hS a' b' (hin.trans Ioo_subset_Icc_self) ha.1.1 hb.1.1, hin,
    fun q hq q' hq' e => ?_, fun q hq v hv h1 h2 => ?_, ?_,
    σ, hσ, hbends w (hw.mono ((min_le_left _ _).trans (min_le_left _ _))) S hS a' b' ha₄ hb₄⟩
  · obtain ⟨x, hx, rfl, -, honly⟩ := hnear q hq
    obtain ⟨y, hy, rfl, -⟩ := hnear q' hq'
    rw [honly y hy (by simpa only [shadowTime_apply] using e)]
  · obtain ⟨x, hx, -, himm, -⟩ := hnear q hq
    exact himm v hv (by simp [h1, h2])
  · rintro τ (rfl | rfl)
    exacts [harcA w (hw.mono (by simp)) S hS _ ha.1.2, harcB w (hw.mono (by simp)) S hS _ hb₅]

end Canon.LinkCobordism
