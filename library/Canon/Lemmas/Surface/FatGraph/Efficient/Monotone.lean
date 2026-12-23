/-
The order of the images of chords without crossings.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Turn

/-!
# Images of noncrossing chords

* `Surface.FatGraph.FatMap.Before`: the order of chord ends of the source over one dart of the
  target.
* `Surface.FatGraph.FatMap.imageKey_le_of_before`: the keys of the images decrease in this order,
  and within one chord of the target the other ends are in the opposite order.
* `Surface.FatGraph.FatMap.isNoncrossing_endImage`: the images of noncrossing chords do not cross.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-- The steps to the dart reached by a number of steps within one turn. -/
private theorem steps_σ_pow {a : G.Dart} {r : ℕ} (h₀ : 0 < r) (h₁ : r ≤ G.valence a) :
    G.steps a ((G.σ ^ r) a) = r :=
  steps_pow h₀ h₁

namespace FatMap

variable (g : FatMap G H) {x y z : g.Strands}

theorem arcLen_eq_zero_iff (h : H.SameVertex x.over y.over) : g.arcLen x y = 0 ↔ g.lt x y := by
  refine ⟨fun h0 => by_contra fun hl => ?_, g.arcLen_of_lt⟩
  rw [g.arcLen_of_not_lt hl] at h0
  exact (steps_pos h).ne' h0

/-- A strand which is nearer than another one lies on the way to it. -/
theorem cycBtw_of_arcLen_lt (hy : H.SameVertex x.over y.over) (hz : H.SameVertex x.over z.over)
    (hzx : z ≠ x) (hyx : y ≠ x) (h : g.arcLen x z < g.arcLen x y) : CycBtw g.lt x z y := by
  refine (g.cycBtw_or_cycBtw hz hy (Ne.symm hzx) (Ne.symm hyx) fun e => ?_).resolve_right
    fun hb => ?_
  · subst e
    exact _root_.lt_irrefl _ h
  · have := g.arcLen_add hb
    omega

/-- The order of chord ends of the source over one dart of the target: by the strands, and at one
strand by decreasing key. -/
def Before (e e' : G.Dart × ℕ) : Prop :=
  g.lt (g.first e.1) (g.first e'.1) ∨ (e.1 = e'.1 ∧ e'.2 < e.2)

/-- A chord end which goes to a forward one. -/
private def IsForward (e : G.Dart × ℕ) : Prop :=
  G.IsChordEnd e ∧ g.imageKey e ≠ 0 ∧ g.imageKey e ≤ H.valence (g.first e.1).over

variable {g} {e e' : G.Dart × ℕ}

private theorem IsForward.key_eq (h : g.IsForward e) :
    g.imageKey e = g.arcLen (g.first e.1) (g.first (G.mateDart e)) :=
  (g.imageKey_eq_arcLen h.2.1 h.2.2).1

private theorem IsForward.le_valence (h : g.IsForward e) : e.2 ≤ G.valence e.1 := by
  by_cases ha : e.1 ∈ G.marked
  · exact (g.imageKey_eq_arcLen h.2.1 h.2.2).2.1 ha
  · exact h.1.le_valence_of_notMem ha

private theorem IsForward.mateDart_eq (h : g.IsForward e) :
    G.mateDart e = (G.σ ^ e.2) e.1 :=
  mateDart_of_le h.le_valence

private theorem IsForward.isFree (h : g.IsForward e) (ha : e.1 ∉ G.marked) :
    g.IsFree (g.first e.1) (g.first (G.mateDart e)) :=
  (g.imageKey_eq_arcLen h.2.1 h.2.2).2.2 ha

private theorem IsForward.mateDart_ne (h : g.IsForward e) (ha : e.1 ∉ G.marked) :
    G.mateDart e ≠ e.1 := by
  intro he
  have h₁ : e.2 < G.valence e.1 := keyBound_of_notMem ha ▸ h.1.2
  have hs := steps_σ_pow h.1.1 h₁.le
  rw [← h.mateDart_eq, he] at hs
  exact h₁.ne hs.symm

private theorem IsForward.eq_valence (h : g.IsForward e) (he : G.mateDart e = e.1) :
    e.2 = G.valence e.1 := by
  have hs := steps_σ_pow h.1.1 h.le_valence
  rw [← h.mateDart_eq, he] at hs
  exact hs.symm

private theorem sameVertex_first_over {a b : G.Dart} (h : G.SameVertex a b) :
    H.SameVertex (g.first a).over (g.first b).over :=
  g.sameVertex_over (g.first_sameVertex h)

/-- Over a marked vertex a chord starting inside the free arc of a chord of an unmarked vertex
does not end behind it. -/
private theorem false_of_behind (he : g.IsForward e) (he' : g.IsForward e')
    (ha : e.1 ∉ G.marked) (hm : (g.first e.1).over ∈ H.marked)
    (hc : CycBtw g.lt (g.first e.1) (g.first e'.1) (g.first (G.mateDart e)))
    (hd : G.mateDart e' = e.1 ∨
      CycBtw g.lt (g.first e.1) (g.first (G.mateDart e')) (g.first e'.1)) : False := by
  obtain ⟨m, hmm, hmv⟩ := g.exists_isMarked_over hm
  have hB := g.isCyclicOrder
  have hsv := sameVertex_mateDart e
  have hab : CycBtw g.lt (g.first e.1) (g.first (G.mateDart e)) m := by
    refine (g.cycBtw_or_cycBtw (sameVertex_first_over hsv) hmv.symm
      (fun h => he.mateDart_ne ha (g.first_injective h).symm)
      (fun h => ha (h ▸ hmm : (g.first e.1).IsMarked).2) fun h => ?_).resolve_right
      fun hb => he.isFree ha m hmm hb
    exact ha (hsv.mem_marked.2 (h ▸ hmm : (g.first (G.mateDart e)).IsMarked).2)
  have hcm : CycBtw g.lt (g.first e'.1) m (g.first e.1) := hB.rotate (hB.trans hc hab)
  have hc' : e'.1 ∉ G.marked := fun h => he.isFree ha _ (g.isMarked_first h) hc
  rcases hd with hd | hd
  · exact he'.isFree hc' m hmm (hd ▸ hcm)
  · exact he'.isFree hc' m hmm (hB.trans hcm (hB.rotate (hB.rotate hd)))

/-- A chord starting inside the free arc of another one ends inside it, after its start. -/
private theorem end_mem {E : Set (G.Dart × ℕ)} (hE : G.IsNoncrossing E) (heE : e ∈ E)
    (he'E : e' ∈ E) (he : g.IsForward e) (he' : g.IsForward e') (hca : e'.1 ≠ e.1)
    (hv : H.SameVertex (g.first e.1).over (g.first e'.1).over)
    (hin : G.mateDart e = e.1 ∨
      CycBtw g.lt (g.first e.1) (g.first e'.1) (g.first (G.mateDart e))) :
    G.mateDart e' = G.mateDart e ∨
      CycBtw g.lt (g.first e'.1) (g.first (G.mateDart e')) (g.first (G.mateDart e)) ∨
      ((g.first e.1).over ∉ H.marked ∧ (G.mateDart e' = e.1 ∨
        CycBtw g.lt (g.first e.1) (g.first (G.mateDart e')) (g.first e'.1))) := by
  obtain ⟨a, r⟩ := e
  obtain ⟨c, s⟩ := e'
  simp only at hca hv hin ⊢
  have hab := sameVertex_mateDart (a, r)
  have hcd := sameVertex_mateDart (c, s)
  have hB := g.isCyclicOrder
  have hvb : H.SameVertex (g.first a).over (g.first (G.mateDart (a, r))).over :=
    sameVertex_first_over hab
  have hvd : H.SameVertex (g.first c).over (g.first (G.mateDart (c, s))).over :=
    sameVertex_first_over hcd
  by_cases hac : G.SameVertex a c
  · have hrN : r ≤ G.valence a := he.le_valence
    have hbr : G.mateDart (a, r) = (G.σ ^ r) a := he.mateDart_eq
    obtain ⟨i, hi₀, hir, hic⟩ : ∃ i, 0 < i ∧ i < r ∧ (G.σ ^ i) a = c := by
      refine ⟨G.steps a c, steps_pos hac, ?_, pow_steps hac⟩
      rcases hin with hin | hin
      · rw [show r = G.valence a from he.eq_valence hin]
        exact steps_lt_self hac hca.symm
      · have hne := g.ne_of_cycBtw hin
        have hbtw : G.Btw a c (G.mateDart (a, r)) := by
          refine (btw_or_btw hac hab hca.symm (fun h => hne.2.2 (by rw [← h]))
            fun h => hne.2.1 (by rw [← h])).resolve_right fun hb => ?_
          exact g.cycBtw_asymm hin (g.ordered _ _ _ rfl rfl rfl hb)
        have := hbtw.2.2.2.2
        rw [hbr, steps_σ_pow he.1.1 hrN] at this
        exact this
    subst hic
    have hsN : s ≤ G.valence a := valence_σ_pow a i ▸ he'.le_valence
    have hdd : G.mateDart ((G.σ ^ i) a, s) = (G.σ ^ (i + s)) a := by
      rw [he'.mateDart_eq, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm]
    have hs₀ : 0 < s := he'.1.1
    rcases hE a r i s heE he'E hrN hsN hi₀ hir with h | ⟨hau, h⟩
    · rcases h.eq_or_lt with h | h
      · exact Or.inl (by rw [hdd, hbr, h])
      · refine Or.inr (Or.inl (g.ordered _ _ _ rfl rfl rfl ?_))
        have hb := btw_pow (a := (G.σ ^ i) a) (i := s) (j := r - i) hs₀ (by omega)
          (show r - i < G.valence ((G.σ ^ i) a) by rw [valence_σ_pow]; omega)
        rwa [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm, ← hdd, ← Equiv.Perm.mul_apply,
          ← pow_add, Nat.sub_add_cancel hir.le, ← hbr] at hb
    · have hsN' : s < G.valence a := by
        have := he'.1.2
        rw [keyBound_eq_of_sameVertex hac, keyBound_of_notMem hau] at this
        exact this
      have hd : G.mateDart ((G.σ ^ i) a, s) = (G.σ ^ (i + s - G.valence a)) a := by
        conv_rhs => rw [← σ_pow_add_valence, Nat.sub_add_cancel h]
        exact hdd
      have hback : G.mateDart ((G.σ ^ i) a, s) = a ∨ CycBtw g.lt (g.first a)
          (g.first (G.mateDart ((G.σ ^ i) a, s))) (g.first ((G.σ ^ i) a)) := by
        rcases h.eq_or_lt with h | h
        · exact Or.inl (by rw [hdd, ← h, σ_pow_valence])
        · refine Or.inr (g.ordered _ _ _ rfl rfl rfl ?_)
          rw [hd]
          exact btw_pow (by omega) (by omega) (show i < G.valence a by omega)
      by_cases hm : (g.first a).over ∈ H.marked
      · exact (false_of_behind he he' hau hm (hin.resolve_left (he.mateDart_ne hau)) hback).elim
      · exact Or.inr (Or.inr ⟨hm, hback⟩)
  · -- the two chords belong to different vertices
    have hdist : ∀ p q : G.Dart, G.SameVertex a p → G.SameVertex c q → g.first p ≠ g.first q :=
      fun p q hp hq h => hac (hp.trans (g.first_injective h ▸ hq.symm))
    have haa : G.SameVertex a a := SameVertex.refl G a
    have hcc : G.SameVertex c c := SameVertex.refl G c
    rcases hin with hin | hin
    · -- a loop round the puncture
      have ha : a ∈ G.marked := by_contra fun ha => he.mateDart_ne ha hin
      have hc : c ∉ G.marked := fun hc => hac (g.marked_injective a ha c hc (by
        rw [← g.over_first, ← g.over_first]
        exact hv))
      refine Or.inr (Or.inl ?_)
      rw [hin]
      refine (g.cycBtw_or_cycBtw hvd hv.symm
        (fun h => he'.mateDart_ne hc (g.first_injective h).symm) (hdist a c haa hcc).symm
        (hdist a _ haa hcd).symm).resolve_right fun hb => ?_
      exact he'.isFree hc _ (g.isMarked_first ha) hb
    · have hne := g.ne_of_cycBtw hin
      have hd : CycBtw g.lt (g.first a) (g.first (G.mateDart (c, s)))
          (g.first (G.mateDart (a, r))) := by
        refine (g.cycBtw_or_cycBtw (hv.trans hvd) hvb (hdist a _ haa hcd) hne.2.2
          (hdist _ _ hab hcd).symm).resolve_right fun hb => ?_
        exact g.noncrossing _ _ _ _ (g.first_sameVertex hab) (g.first_sameVertex hcd)
          (fun h => hac (sameVertex_first_iff.1 h).2) hin (g.cycBtw_rotate hb)
      by_cases hdc : G.mateDart (c, s) = c
      · -- a loop inside a free arc
        have hc : c ∈ G.marked := by_contra fun hc => he'.mateDart_ne hc hdc
        have ha : a ∉ G.marked := fun ha => hac (g.marked_injective a ha c hc (by
          rw [← g.over_first, ← g.over_first]
          exact hv))
        exact (he.isFree ha _ (g.isMarked_first hc) hin).elim
      rcases g.cycBtw_or_cycBtw hvd (hv.symm.trans hvb) (fun h => hdc (g.first_injective h).symm)
        hne.2.1 (hdist _ _ hab hcd).symm with h | h
      · exact Or.inr (Or.inl h)
      -- the end is behind the start
      have hda : CycBtw g.lt (g.first a) (g.first (G.mateDart (c, s))) (g.first c) := by
        refine (g.cycBtw_or_cycBtw (hv.trans hvd) hv (hdist a _ haa hcd) (hdist a c haa hcc)
          fun e => hdc (g.first_injective e)).resolve_right fun hb => ?_
        have h₁ := hB.trans (hB.rotate (hB.rotate h)) (hB.rotate hd)
        exact g.cycBtw_asymm h₁ (g.cycBtw_rotate (g.cycBtw_rotate hb))
      by_cases hm : (g.first a).over ∈ H.marked
      · exfalso
        by_cases ha : a ∈ G.marked
        · have hc : c ∉ G.marked := fun hc => hac (g.marked_injective a ha c hc (by
            rw [← g.over_first, ← g.over_first]
            exact hv))
          exact he'.isFree hc _ (g.isMarked_first (hab.mem_marked.1 ha)) h
        · exact false_of_behind he he' ha hm hin (Or.inr hda)
      · exact Or.inr (Or.inr ⟨hm, Or.inr hda⟩)

/-- A chord ending inside the free arc of another one starts inside it, before its end. -/
private theorem start_mem {E : Set (G.Dart × ℕ)} (hE : G.IsNoncrossing E) (heE : e ∈ E)
    (he'E : e' ∈ E) (he : g.IsForward e) (he' : g.IsForward e')
    (hdb : G.mateDart e' ≠ G.mateDart e)
    (hv : H.SameVertex (g.first e.1).over (g.first e'.1).over)
    (hin : G.mateDart e = e.1 ∨
      CycBtw g.lt (g.first e.1) (g.first (G.mateDart e')) (g.first (G.mateDart e))) :
    e'.1 = e.1 ∨ CycBtw g.lt (g.first e.1) (g.first e'.1) (g.first (G.mateDart e')) ∨
      ((g.first e.1).over ∉ H.marked ∧ (e'.1 = G.mateDart e ∨
        CycBtw g.lt (g.first (G.mateDart e')) (g.first e'.1) (g.first (G.mateDart e)))) := by
  by_cases hca : e'.1 = e.1
  · exact Or.inl hca
  have hB := g.isCyclicOrder
  rcases hin with hin | hin
  · rcases end_mem hE heE he'E he he' hca hv (Or.inl hin) with h | h | ⟨h, -⟩
    · exact absurd h hdb
    · exact Or.inr (Or.inl (hB.rotate (hB.rotate (hin ▸ h))))
    · have ha : e.1 ∈ G.marked := by_contra fun ha => he.mateDart_ne ha hin
      exact absurd (g.over_mem_marked (g.isMarked_first ha)) h
  have hne := g.ne_of_cycBtw hin
  have hab : g.first e.1 ≠ g.first (G.mateDart e) := hne.2.2
  by_cases hin' : CycBtw g.lt (g.first e.1) (g.first e'.1) (g.first (G.mateDart e))
  · rcases end_mem hE heE he'E he he' hca hv (Or.inr hin') with h | h | ⟨hm, h | h⟩
    · exact absurd h hdb
    · exact Or.inr (Or.inl (hB.rotate (hB.rotate (hB.trans h (hB.rotate hin')))))
    · exact absurd (by rw [h]) hne.1
    · exact Or.inr (Or.inr ⟨hm, Or.inr (hB.rotate (hB.rotate (hB.trans (hB.rotate hin')
        (hB.rotate (hB.rotate h)))))⟩)
  · -- then the first chord starts inside the free arc of the second one
    have hvb := sameVertex_first_over (g := g) (sameVertex_mateDart e)
    have hca' : CycBtw g.lt (g.first e'.1) (g.first e.1) (g.first (G.mateDart e')) := by
      by_cases hcb : e'.1 = G.mateDart e
      · rw [hcb]
        exact hB.rotate (hB.rotate hin)
      · have hb := (g.cycBtw_or_cycBtw hv hvb (fun h => hca (g.first_injective h).symm) hab
          fun h => hcb (g.first_injective h)).resolve_left hin'
        exact hB.rotate (hB.rotate (hB.trans hin hb))
    rcases end_mem hE he'E heE he' he (Ne.symm hca) hv.symm (Or.inr hca') with h | h | ⟨hm, h⟩
    · exact absurd h.symm hdb
    · exact absurd h (g.cycBtw_asymm hin)
    · refine Or.inr (Or.inr ⟨fun h' => hm (hv.mem_marked.1 h'), ?_⟩)
      rcases h with h | h
      · exact Or.inl h.symm
      · by_cases hcb : e'.1 = G.mateDart e
        · exact Or.inl hcb
        have hb := (g.cycBtw_or_cycBtw hv hvb (fun h => hca (g.first_injective h).symm) hab
          fun h => hcb (g.first_injective h)).resolve_left hin'
        exact absurd h (g.cycBtw_asymm (hB.rotate (hB.rotate hb)))

variable (g)

/-- The forward case of the decrease of keys. -/
private theorem forward_case {E : Set (G.Dart × ℕ)} (hE : G.IsNoncrossing E) (heE : e ∈ E)
    (he'E : e' ∈ E) (he : g.IsForward e) (he' : g.IsForward e') (hk' : H.IsChordEnd (g.endImage e'))
    (hlt : g.lt (g.first e.1) (g.first e'.1)) :
    g.imageKey e' ≤ g.imageKey e ∧
      (g.imageKey e' = g.imageKey e → g.Before (G.mate e') (G.mate e)) := by
  have hca : e'.1 ≠ e.1 := fun h => g.ne_of_lt hlt (by rw [h])
  have ho := g.lt_over _ _ hlt
  have hv : H.SameVertex (g.first e.1).over (g.first e'.1).over :=
    ho ▸ SameVertex.refl H _
  have hvb := sameVertex_first_over (g := g) (sameVertex_mateDart e)
  have hk := he.key_eq
  have hA0 := g.arcLen_of_lt hlt
  have hcb : G.mateDart e ≠ e'.1 := fun h => he.2.1 (by rw [hk, h, hA0])
  have hin : G.mateDart e = e.1 ∨
      CycBtw g.lt (g.first e.1) (g.first e'.1) (g.first (G.mateDart e)) := by
    refine or_iff_not_imp_left.2 fun hb => g.cycBtw_of_arcLen_lt hvb hv
      (fun h => hca (g.first_injective h)) (fun h => hb (g.first_injective h)) ?_
    rw [hA0, ← hk]
    exact Nat.pos_of_ne_zero he.2.1
  have hcb' : g.arcLen (g.first e'.1) (g.first (G.mateDart e)) = g.imageKey e := by
    rcases hin with hin | hin
    · rw [hk, hin, g.arcLen_of_not_lt (g.lt_asymm hlt), g.arcLen_self, ← ho]
    · have := g.arcLen_add hin
      omega
  rcases end_mem hE heE he'E he he' hca hv hin with h | h | ⟨hm, h⟩
  · refine ⟨(by rw [he'.key_eq, h, hcb']), fun _ => Or.inr ⟨h, ?_⟩⟩
    have hac : G.SameVertex e.1 e'.1 :=
      (sameVertex_mateDart e).trans (h ▸ (sameVertex_mateDart e').symm)
    have hkb : G.keyBound e'.1 = G.keyBound e.1 := keyBound_eq_of_sameVertex hac
    have hs : e'.2 < e.2 := by
      rcases hin with hin | hin
      · rw [he.eq_valence hin]
        refine lt_of_le_of_ne (valence_eq_of_sameVertex hac ▸ he'.le_valence) fun hs => hca ?_
        have := he'.mateDart_eq
        rw [hs, ← valence_eq_of_sameVertex hac, σ_pow_valence, h, hin] at this
        exact this.symm
      · have hne := g.ne_of_cycBtw hin
        have hb : G.Btw e.1 e'.1 (G.mateDart e) := by
          refine (btw_or_btw hac (sameVertex_mateDart e) hca.symm (fun h => hne.2.2 (by rw [← h]))
            hcb.symm).resolve_right fun hb => ?_
          exact g.cycBtw_asymm hin (g.ordered _ _ _ rfl rfl rfl hb)
        have := hb.steps_add
        have := steps_pos hac
        rw [he.mateDart_eq, steps_σ_pow he.1.1 he.le_valence, ← he.mateDart_eq, ← h,
          he'.mateDart_eq, steps_σ_pow he'.1.1 he'.le_valence] at *
        omega
    show (G.mate e).2 < (G.mate e').2
    have := he.1.2
    have := he'.1.2
    simp only [mate_snd]
    omega
  · have := g.arcLen_add h
    rw [← he'.key_eq, hcb'] at this
    refine ⟨by omega, fun heq => Or.inl ?_⟩
    exact (g.arcLen_eq_zero_iff ((g.sameVertex_over_of_cycBtw h).1.symm.trans
      (g.sameVertex_over_of_cycBtw h).2)).1 (by omega)
  · -- over an unmarked vertex the chord would degenerate
    exfalso
    have hm' : (g.first e'.1).over ∉ H.marked := ho ▸ hm
    have hM : g.imageKey e' < H.valence (g.first e'.1).over :=
      keyBound_of_notMem hm' ▸ hk'.2
    have hd : g.lt (g.first (G.mateDart e')) (g.first e'.1) ∨ G.mateDart e' = e.1 := by
      rcases h with h | h
      · exact Or.inr h
      · have := g.arcLen_add h
        exact Or.inl ((g.arcLen_eq_zero_iff ((g.sameVertex_over_of_cycBtw h).1.symm.trans hv)).1
          (by omega))
    have hnlt : ¬ g.lt (g.first e'.1) (g.first (G.mateDart e')) := by
      rcases hd with hd | hd
      · exact g.lt_asymm hd
      · exact hd ▸ g.lt_asymm hlt
    have hod : (g.first (G.mateDart e')).over = (g.first e'.1).over := by
      rcases hd with hd | hd
      · exact g.lt_over _ _ hd
      · rw [hd, ho]
    rw [he'.key_eq, g.arcLen_of_not_lt hnlt, hod] at hM
    exact _root_.lt_irrefl _ hM

/-- **The keys of the images decrease along each dart**, and at equal keys the other ends come in
the opposite order. -/
theorem imageKey_le_of_before {E : Set (G.Dart × ℕ)} (hE : G.IsNoncrossing E)
    (hEc : ∀ e ∈ E, G.IsChordEnd e) (hEm : ∀ e ∈ E, G.mate e ∈ E) (heE : e ∈ E) (he'E : e' ∈ E)
    (h0 : g.imageKey e ≠ 0) (h0' : g.imageKey e' ≠ 0) (hb : g.Before e e') :
    g.imageKey e' ≤ g.imageKey e ∧
      (g.imageKey e' = g.imageKey e → g.Before (G.mate e') (G.mate e)) := by
  have hie := (g.endImage_spec (hEc e heE)).2 h0
  have hie' := (g.endImage_spec (hEc e' he'E)).2 h0'
  -- a key above the valence belongs to a chord with a forward other end
  have hbar : ∀ p ∈ E, g.imageKey p ≠ 0 → H.valence (g.first p.1).over < g.imageKey p →
      (g.first p.1).over ∈ H.marked ∧ g.IsForward (G.mate p) ∧
        g.imageKey (G.mate p) = H.keyBound (g.first p.1).over - g.imageKey p := by
    intro p hp hp0 hpN
    obtain ⟨hc, hmate⟩ := (g.endImage_spec (hEc p hp)).2 hp0
    have hm : (g.first p.1).over ∈ H.marked := by_contra fun hm => by
      have : g.imageKey p < H.valence (g.first p.1).over := keyBound_of_notMem hm ▸ hc.2
      omega
    have hk : g.imageKey (G.mate p) = H.keyBound (g.first p.1).over - g.imageKey p :=
      congrArg Prod.snd hmate
    have : g.imageKey p < H.keyBound (g.first p.1).over := hc.2
    have hM := keyBound_of_mem hm
    have hv : H.valence (g.first (G.mate p).1).over = H.valence (g.first p.1).over :=
      valence_eq_of_sameVertex (sameVertex_first_over (sameVertex_mateDart p))
    exact ⟨hm, ⟨(hEc p hp).mate, by omega, by omega⟩, hk⟩
  have ho : (g.first e'.1).over = (g.first e.1).over := by
    rcases hb with hb | ⟨hb, -⟩
    · exact (g.lt_over _ _ hb).symm
    · rw [hb]
  have hN' : H.valence (g.first e'.1).over = H.valence (g.first e.1).over := by rw [ho]
  by_cases hf' : g.imageKey e' ≤ H.valence (g.first e'.1).over
  · -- the second end is forward
    by_cases hf : g.imageKey e ≤ H.valence (g.first e.1).over
    swap
    · exact ⟨by omega, fun h => absurd h (by omega)⟩
    have he : g.IsForward e := ⟨hEc e heE, h0, hf⟩
    have he' : g.IsForward e' := ⟨hEc e' he'E, h0', hf'⟩
    rcases hb with hb | ⟨hac, hs⟩
    · exact forward_case g hE heE he'E he he' hie'.1 hb
    · -- two chords from one strand
      have hrN := he.le_valence
      have hd : G.mateDart e' = (G.σ ^ e'.2) e.1 := by rw [he'.mateDart_eq, hac]
      have hcd : G.SameVertex e.1 (G.mateDart e') := hd ▸ sameVertex_σ_pow _ _
      have hs₀ := he'.1.1
      rw [he.key_eq, he'.key_eq, ← hac]
      by_cases hba : G.mateDart e = e.1
      · rw [hba, g.arcLen_self]
        refine ⟨g.arcLen_le_valence (sameVertex_first_over hcd), fun heq => Or.inl ?_⟩
        show g.lt (g.first (G.mateDart e')) (g.first (G.mateDart e))
        rw [hba]
        have hne : g.first e.1 ≠ g.first (G.mateDart e') := fun h => by
          have := he.eq_valence hba
          have hst := steps_σ_pow (a := e.1) hs₀ (by omega)
          rw [← hd, ← g.first_injective h] at hst
          exact hs.ne (hst.symm.trans this.symm)
        have := g.arcLen_add_arcLen (sameVertex_first_over hcd) hne
        exact (g.arcLen_eq_zero_iff (sameVertex_first_over hcd).symm).1 (by omega)
      · have hr : e.2 < G.valence e.1 := by
          refine lt_of_le_of_ne hrN fun h => hba ?_
          rw [he.mateDart_eq, h, σ_pow_valence]
        have hb' : CycBtw g.lt (g.first e.1) (g.first (G.mateDart e'))
            (g.first (G.mateDart e)) := g.ordered _ _ _ rfl rfl rfl (by
          rw [hd, he.mateDart_eq]
          exact btw_pow hs₀ hs hr)
        have := g.arcLen_add hb'
        refine ⟨by omega, fun heq => Or.inl ?_⟩
        exact (g.arcLen_eq_zero_iff ((sameVertex_first_over hcd).symm.trans
          (sameVertex_first_over (sameVertex_mateDart e)))).1 (by omega)
  · obtain ⟨hm', he', hk'⟩ := hbar e' he'E h0' (not_le.1 hf')
    have hd' : G.mateDart (G.mate e') = e'.1 := congrArg Prod.fst (mate_mate (hEc e' he'E))
    have hkey' := he'.key_eq
    rw [hd'] at hkey'
    by_cases hf : g.imageKey e ≤ H.valence (g.first e.1).over
    · -- forward before backward: impossible
      exfalso
      have he : g.IsForward e := ⟨hEc e heE, h0, hf⟩
      have hm : (g.first e.1).over ∈ H.marked := ho ▸ hm'
      rcases hb with hb | ⟨hac, hs⟩
      · have hA0 := g.arcLen_of_lt hb
        have hca : e'.1 ≠ e.1 := fun h => g.ne_of_lt hb (by rw [h])
        have hv : H.SameVertex (g.first e.1).over (g.first e'.1).over := by rw [ho]
        have hcb : G.mateDart e ≠ e'.1 := fun h => h0 (by rw [he.key_eq, h, hA0])
        have hin : G.mateDart e = e.1 ∨
            CycBtw g.lt (g.first e.1) (g.first e'.1) (g.first (G.mateDart e)) := by
          refine or_iff_not_imp_left.2 fun hba => g.cycBtw_of_arcLen_lt
            (sameVertex_first_over (sameVertex_mateDart e)) hv
            (fun h => hca (g.first_injective h)) (fun h => hba (g.first_injective h)) ?_
          rw [hA0, ← he.key_eq]
          exact Nat.pos_of_ne_zero h0
        have hv' : H.SameVertex (g.first e.1).over (g.first (G.mate e').1).over :=
          hv.trans (sameVertex_first_over (sameVertex_mateDart e'))
        rcases start_mem hE heE (hEm e' he'E) he he' (hd'.symm ▸ hcb.symm) hv' (hd'.symm ▸ hin)
          with h | h | ⟨h, -⟩
        · exact he'.2.1 (by rw [hkey', h, hA0])
        · have := g.arcLen_add h
          rw [hd', hA0, ← hkey'] at this
          exact he'.2.1 (by omega)
        · exact h hm
      · have ha : e.1 ∉ G.marked := fun ha => by
          have h₁ := (g.imageKey_le_valence_iff (e := e') (hac ▸ ha) h0')
          have h₂ := (g.imageKey_le_valence_iff ha h0).1 hf
          exact hf' (h₁.2 (by rw [← hac]; omega))
        have hrN : e.2 < G.valence e.1 := keyBound_of_notMem ha ▸ he.1.2
        have hd : G.mateDart e' = (G.σ ^ e'.2) e.1 := by
          rw [mateDart, if_neg fun h => ha (hac ▸ h.1), hac]
        have hsv' : G.SameVertex e.1 (G.mateDart e') := hd ▸ sameVertex_σ_pow _ _
        obtain ⟨m, hmm, hmv⟩ := g.exists_isMarked_over hm
        have hab : CycBtw g.lt (g.first e.1) (g.first (G.mateDart e)) m := by
          refine (g.cycBtw_or_cycBtw (sameVertex_first_over (sameVertex_mateDart e)) hmv.symm
            (fun h => he.mateDart_ne ha (g.first_injective h).symm)
            (fun h => ha (h ▸ hmm : (g.first e.1).IsMarked).2) fun h => ?_).resolve_right
            fun hb => he.isFree ha m hmm hb
          exact ha ((sameVertex_mateDart e).mem_marked.2
            (h ▸ hmm : (g.first (G.mateDart e)).IsMarked).2)
        have hadb : CycBtw g.lt (g.first e.1) (g.first (G.mateDart e'))
            (g.first (G.mateDart e)) := g.ordered _ _ _ rfl rfl rfl (by
          rw [hd, he.mateDart_eq]
          exact btw_pow (hEc e' he'E).1 hs hrN)
        have hda : (G.mate e').1 ∉ G.marked := fun h => ha (hsv'.mem_marked.2 h)
        refine he'.isFree hda m hmm ?_
        rw [hd', ← hac]
        exact g.isCyclicOrder.rotate (g.isCyclicOrder.trans hadb hab)
    · -- both backward
      obtain ⟨hm, he, hk⟩ := hbar e heE h0 (not_le.1 hf)
      have hd : G.mateDart (G.mate e) = e.1 := congrArg Prod.fst (mate_mate (hEc e heE))
      have hkey := he.key_eq
      rw [hd] at hkey
      have hkb : H.keyBound (g.first e'.1).over = H.keyBound (g.first e.1).over := by rw [ho]
      have := hie.1.2
      have := hie'.1.2
      simp only [endImage_fst] at *
      change g.imageKey e < _ at *
      suffices g.imageKey (G.mate e) ≤ g.imageKey (G.mate e') ∧
          (g.imageKey (G.mate e) = g.imageKey (G.mate e') → g.Before (G.mate e') (G.mate e)) from
        ⟨by omega, fun h => this.2 (by omega)⟩
      rw [hkey, hkey']
      have hva : H.SameVertex (g.first e.1).over (g.first e'.1).over := by rw [ho]
      have hvd : H.SameVertex (g.first (G.mate e').1).over (g.first e.1).over :=
        (sameVertex_first_over (sameVertex_mateDart e')).symm.trans hva.symm
      have hvbd : H.SameVertex (g.first (G.mate e').1).over (g.first (G.mate e).1).over :=
        hvd.trans (sameVertex_first_over (sameVertex_mateDart e))
      rcases hb with hb | ⟨hac, hs⟩
      · have hA0 := g.arcLen_of_lt hb
        have hca : e'.1 ≠ e.1 := fun h => g.ne_of_lt hb (by rw [h])
        have hda : (G.mate e').1 ≠ e.1 := fun h => he'.2.1 (by rw [hkey', h, hA0])
        have hin : G.mateDart (G.mate e') = (G.mate e').1 ∨ CycBtw g.lt (g.first (G.mate e').1)
            (g.first e.1) (g.first (G.mateDart (G.mate e'))) := by
          rw [hd']
          refine or_iff_not_imp_left.2 fun hne => ?_
          refine (g.cycBtw_or_cycBtw hvd (hvd.trans hva) (fun h => hda (g.first_injective h))
            (fun h => hne (g.first_injective h).symm)
            fun h => hca (g.first_injective h).symm).resolve_right fun hb' => he'.2.1 ?_
          have h₁ := g.arcLen_add hb'
          have h₂ := g.arcLen_le_valence hvd
          rw [g.arcLen_of_not_lt (g.lt_asymm hb), ho, ← hkey',
            valence_eq_of_sameVertex hvd.symm] at *
          exact Nat.eq_zero_of_le_zero (by change _ + H.valence _ = _ at h₁; omega)
        have hdc : g.arcLen (g.first (G.mate e').1) (g.first e.1) =
            g.arcLen (g.first (G.mate e').1) (g.first e'.1) := by
          rw [hd'] at hin
          rcases hin with hin | hin
          · rw [← hin, g.arcLen_self, g.arcLen_of_not_lt (g.lt_asymm hb), ← ho]
          · have := g.arcLen_add hin
            omega
        rcases start_mem hE (hEm e' he'E) (hEm e heE) he' he
          (by rw [hd, hd']; exact Ne.symm hca) hvbd (by rw [hd]; exact hin) with h | h | ⟨h, -⟩
        · refine ⟨by rw [h, hdc], fun _ => Or.inr ⟨h.symm, ?_⟩⟩
          have hbe : G.SameVertex (G.mate e').1 e.1 := h ▸ (sameVertex_mateDart e).symm
          have hse := steps_σ_pow he.1.1 he.le_valence
          have hse' := steps_σ_pow he'.1.1 he'.le_valence
          rw [← he.mateDart_eq, hd, h] at hse
          rw [← he'.mateDart_eq, hd'] at hse'
          rw [hd'] at hin
          rw [← hse, ← hse']
          rcases hin with hin | hin
          · rw [← hin] at hbe ⊢
            exact steps_lt_self hbe hca
          · have hne := g.ne_of_cycBtw hin
            refine ((btw_or_btw hbe (sameVertex_mateDart e').symm hda
              (fun h => hne.2.2 (by rw [← h])) hca.symm).resolve_right fun hb' => ?_).2.2.2.2
            exact g.cycBtw_asymm hin (g.ordered _ _ _ rfl rfl rfl hb')
        · rw [hd] at h
          have := g.arcLen_add h
          rw [hdc] at this
          exact ⟨by omega, fun heq => Or.inl ((g.arcLen_eq_zero_iff hvbd).1 (by omega))⟩
        · exact absurd ((hvd.mem_marked).2 hm) h
      · -- two chords ending at one strand
        have hs₀ : (G.mate e).2 < (G.mate e').2 := by
          have := (hEc e heE).2
          have := (hEc e' he'E).2
          simp only [mate_snd, ← hac] at *
          omega
        rw [← hac]
        by_cases hde : (G.mate e').1 = e.1
        · rw [hde, g.arcLen_self]
          have hvbe : H.SameVertex (g.first (G.mate e).1).over (g.first e.1).over :=
            (sameVertex_first_over (sameVertex_mateDart e)).symm
          have hvv : H.steps (g.first (G.mate e).1).over (g.first (G.mate e).1).over =
              H.steps (g.first e.1).over (g.first e.1).over :=
            valence_eq_of_sameVertex hvbe.symm
          refine ⟨hvv ▸ g.arcLen_le_valence hvbe, fun heq => Or.inl ?_⟩
          show g.lt (g.first (G.mate e').1) (g.first (G.mate e).1)
          rw [hde]
          have hne : g.first (G.mate e).1 ≠ g.first e.1 := fun h => by
            have h' := g.first_injective h
            have h₁ := he.eq_valence (hd.trans h'.symm)
            have h₂ := he'.le_valence
            rw [hde] at h₂
            rw [h'] at h₁
            omega
          have := g.arcLen_add_arcLen hvbe hne
          exact (g.arcLen_eq_zero_iff hvbe.symm).1 (by omega)
        · have hb' : CycBtw g.lt (g.first (G.mate e').1) (g.first (G.mate e).1) (g.first e.1) := by
            refine g.ordered _ _ _ rfl rfl rfl ?_
            have h₁ := he'.mateDart_eq
            have h₂ := he.mateDart_eq
            rw [hd', ← hac] at h₁
            rw [hd] at h₂
            have hlt' : (G.mate e').2 < G.valence (G.mate e').1 := by
              refine lt_of_le_of_ne he'.le_valence fun h => hde ?_
              rw [h₁, h, σ_pow_valence]
            have hbd : (G.mate e).1 =
                (G.σ ^ ((G.mate e').2 - (G.mate e).2)) (G.mate e').1 := by
              apply (G.σ ^ (G.mate e).2).injective
              rw [← h₂, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hs₀.le]
              exact h₁
            rw [hbd, h₁]
            exact btw_pow (by omega) (by have := he.1.1; omega) hlt'
          have := g.arcLen_add hb'
          exact ⟨by omega, fun heq => Or.inl ((g.arcLen_eq_zero_iff hvbd).1 (by omega))⟩

/-- **The images of chords without crossings do not cross.** -/
theorem isNoncrossing_endImage {E : Set (G.Dart × ℕ)} (hE : G.IsNoncrossing E)
    (hEc : ∀ e ∈ E, G.IsChordEnd e) :
    H.IsNoncrossing (g.endImage '' {e ∈ E | g.imageKey e ≠ 0}) := by
  rintro h r i s ⟨e, ⟨heE, h0⟩, he⟩ ⟨e', ⟨he'E, h0'⟩, he'⟩ hr hs hi hir
  simp only [endImage, Prod.mk.injEq] at he he'
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨hc, rfl⟩ := he'
  have he : g.IsForward e := ⟨hEc e heE, h0, hr⟩
  have he' : g.IsForward e' := ⟨hEc e' he'E, h0', by rw [hc, valence_σ_pow]; exact hs⟩
  have hv : H.SameVertex (g.first e.1).over (g.first e'.1).over := hc ▸ sameVertex_σ_pow _ _
  have hvb := sameVertex_first_over (g := g) (sameVertex_mateDart e)
  have hvd := sameVertex_first_over (g := g) (sameVertex_mateDart e')
  have hne : (g.first e.1).over ≠ (g.first e'.1).over := fun h' =>
    pow_ne_pow (a := (g.first e.1).over) (i := 0) hi
      (by change i < 0 + H.valence _; omega) (by simpa [hc] using h')
  have hi' : g.arcLen (g.first e.1) (g.first e'.1) = i := by
    rw [g.arcLen_of_over_ne hne, hc]
    exact steps_σ_pow hi (by omega)
  have hca : e'.1 ≠ e.1 := fun h' => hne (by rw [h'])
  have hin : G.mateDart e = e.1 ∨
      CycBtw g.lt (g.first e.1) (g.first e'.1) (g.first (G.mateDart e)) := by
    refine or_iff_not_imp_left.2 fun hb => g.cycBtw_of_arcLen_lt hvb hv
      (fun h' => hca (g.first_injective h')) (fun h' => hb (g.first_injective h')) ?_
    rw [hi', ← he.key_eq]
    exact hir
  have hcb : g.arcLen (g.first e'.1) (g.first (G.mateDart e)) + i = g.imageKey e := by
    rcases hin with hin | hin
    · rw [← hi', he.key_eq, hin, g.arcLen_self, Nat.add_comm]
      exact g.arcLen_add_arcLen hv fun h' => hca (g.first_injective h').symm
    · have := g.arcLen_add hin
      rw [he.key_eq]
      omega
  rcases end_mem hE heE he'E he he' hca hv hin with h' | h' | ⟨hm, h'⟩
  · exact Or.inl (by rw [he'.key_eq, h']; omega)
  · have := g.arcLen_add h'
    exact Or.inl (by rw [he'.key_eq]; omega)
  · refine Or.inr ⟨hm, ?_⟩
    have hvN : H.valence (g.first e.1).over = H.valence (g.first e'.1).over :=
      (valence_eq_of_sameVertex hv).symm
    rcases h' with h' | h'
    · have := g.arcLen_add_arcLen hv.symm fun e0 => hca (g.first_injective e0)
      change _ = H.valence _ at this
      rw [he'.key_eq, h']
      omega
    · have := g.arcLen_add h'
      have := g.arcLen_add_arcLen hvd (g.ne_of_cycBtw h').2.1.symm
      change _ = H.valence _ at this
      rw [he'.key_eq]
      omega

end FatMap

end FatGraph

end Surface

end
