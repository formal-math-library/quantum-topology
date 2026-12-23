/-
The invariants of a stage opened along glued regions.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Opened

/-!
# Ungluing regions of a stage

When glued regions of a stage that meet no cap become lakes, the new lakes meet old ones along
marked edges. So at every corner the marks go on as before, and the bridges that come into the
boundary end at lakes.

## Main results

* `PatternedComplex.IsUngluable.isUnglueMarked_iff`: the new marks are the new seams.
* `PatternedComplex.IsUngluable.isOpenedStage`: a stage unglued is an opened stage.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- A region off the gluing that is no cap is a lake. -/
theorem kind_eq_lake_of_ne {d : Fin C.size} (hg : C.kind d ≠ .glued) (hc : C.kind d ≠ .cap) :
    C.kind d = .lake := by
  cases h : C.kind d
  exacts [absurd h hg, rfl, absurd h hc]

/-- No corner has three darts in an ungluable set. -/
theorem IsVertexCapped.not_mem_all {W : Finset (Fin C.size)} (hc : C.IsVertexCapped)
    (hW : C.IsUngluable W) (d : Fin C.size) :
    ¬ (d ∈ W ∧ C.rot d ∈ W ∧ C.rot (C.rot d) ∈ W) := fun ⟨h1, h2, h3⟩ => by
  rcases hc d with h | h | h <;> exact h (hW.kind _ (by assumption))

/-- A region that is not glued after ungluing was unglued or not glued before. -/
theorem mem_or_kind_ne_glued {W : Finset (Fin C.size)} {d : Fin C.size}
    (h : C.unglueKind W d ≠ .glued) : d ∈ W ∨ C.kind d ≠ .glued := by
  by_cases hd : d ∈ W
  · exact Or.inl hd
  · exact Or.inr (by simpa [unglueKind, hd] using h)

namespace IsUngluable

variable {W : Finset (Fin C.size)} (hW : C.IsUngluable W)
include hW

/-- The flipped dart is in the set exactly when the rotated one is. -/
theorem flip_mem_iff_rot_mem (d : Fin C.size) : C.flip d ∈ W ↔ C.rot d ∈ W := by
  rw [← hW.next_mem_iff (C.flip d), next_flip]

/-- The darts of the set are glued ones. -/
theorem not_mem {d : Fin C.size} (h : C.kind d ≠ .glued) : d ∉ W :=
  fun hd => h (hW.kind d hd)

/-- **The new marks are the seams between new lakes and old ones.** -/
theorem isUnglueMarked_iff (hs : C.HasSteadyBridges) {d : Fin C.size} :
    hW.IsUnglueMarked d ↔ C.mark d = true ∨ (d ∈ W ∧ C.kind (C.flip d) = .lake) ∨
      (C.flip d ∈ W ∧ C.kind d = .lake) := by
  constructor
  · rintro (h | ⟨x, y, hdx, hdy, hx, hy, hk⟩)
    · exact Or.inl h
    refine Or.inr ?_
    have hgy : C.glue y = y := C.glue_eq_self (by simp [hk])
    by_cases hf : C.flip y ∈ W ∨ C.kind (C.flip y) ≠ .glued
    · have hS : ∀ z, (z = y ∨ z = C.flip y) = (C.flip z = y ∨ C.flip z = C.flip y) := fun z => by
        refine propext ⟨?_, ?_⟩
        · rintro (rfl | rfl)
          exacts [Or.inr rfl, Or.inl (C.flip_flip _)]
        · rintro (e | e)
          · exact Or.inr (by rw [← e, C.flip_flip])
          · exact Or.inl (C.flip.injective e)
      have hg : ∀ z, (z = y ∨ z = C.flip y) → hW.keptGlue z = z := by
        rintro z (rfl | rfl)
        · exact (hW.keptGlue_eq_self_iff _).2 (Or.inr (by simp [hk]))
        · exact (hW.keptGlue_eq_self_iff _).2 hf
      have hle := circleSetoid_le (α := C.flip) (τ := hW.keptGlue)
        (r := Setoid.ker fun z => z = y ∨ z = C.flip y) hS fun z => propext
        ⟨fun h => by rw [hg z h]; exact h,
          fun h => by have := hg _ h; rw [hW.keptGlue_keptGlue] at this; rwa [this]⟩
      have hd : d = y ∨ d = C.flip y := Iff.mpr (Iff.of_eq (hle hdy)) (Or.inl rfl)
      have hxy : x = y ∨ x = C.flip y := Iff.mp (Iff.of_eq (hle hdx)) hd
      have hfy : C.flip y ∈ W := by
        rcases hxy with rfl | rfl
        exacts [absurd hx hy, hx]
      rcases hd with rfl | rfl
      · exact Or.inr ⟨hfy, hk⟩
      · exact Or.inl ⟨hfy, by rw [C.flip_flip]; exact hk⟩
    · exfalso
      push Not at hf
      obtain ⟨haW, hag⟩ := hf
      set a := C.flip y with ha
      set b := C.glue a
      have hb : b ∉ W := fun h => haW ((hW.glue_mem_iff a).1 h)
      have hy' : C.kind (C.flip b) ≠ .glued := by
        rw [hs a hag, ha, C.flip_flip, hk]; decide
      have hy'W : C.flip b ∉ W := hW.not_mem hy'
      let S : Fin C.size → Prop := fun z => z = y ∨ z = a ∨ z = b ∨ z = C.flip b
      have hflip : ∀ z, S z → S (C.flip z) := by
        rintro z (rfl | rfl | rfl | rfl)
        exacts [Or.inr (Or.inl rfl), Or.inl (C.flip_flip _), Or.inr (Or.inr (Or.inr rfl)),
          Or.inr (Or.inr (Or.inl (C.flip_flip _)))]
      have hglue : ∀ z, S z → S (hW.keptGlue z) := by
        rintro z (rfl | rfl | rfl | rfl) <;> rw [keptGlue_apply]
        · rw [if_neg hy, hgy]; exact Or.inl rfl
        · rw [if_neg haW]; exact Or.inr (Or.inr (Or.inl rfl))
        · rw [if_neg hb, C.glue_glue]; exact Or.inr (Or.inl rfl)
        · rw [if_neg hy'W, C.glue_eq_self hy']; exact Or.inr (Or.inr (Or.inr rfl))
      have hle := circleSetoid_le (α := C.flip) (τ := hW.keptGlue) (r := Setoid.ker S)
        (fun z => propext ⟨hflip z, fun h => by simpa [C.flip_flip] using hflip _ h⟩)
        fun z => propext ⟨hglue z, fun h => by simpa [hW.keptGlue_keptGlue] using hglue _ h⟩
      have hxS : S x := Iff.mp (Iff.of_eq (hle (Setoid.trans' _ (Setoid.symm' _ hdy) hdx)))
        (Or.inl rfl)
      rcases hxS with rfl | rfl | rfl | rfl
      exacts [hy hx, haW hx, hb hx, hy'W hx]
  · rintro (h | ⟨hd, hk⟩ | ⟨hd, hk⟩)
    · exact Or.inl h
    · exact Or.inr ⟨d, C.flip d, Setoid.refl' _ _, circleSetoid_left _ _ d, hd,
        hW.not_mem (by simp [hk]), hk⟩
    · exact Or.inr ⟨C.flip d, d, circleSetoid_left _ _ d, Setoid.refl' _ _, hd,
        hW.not_mem (by simp [hk]), hk⟩

variable (hcap : ∀ d ∈ W, C.kind (C.flip d) ≠ .cap)
include hcap

/-- An edge at which the set begins or ends beside a region off the gluing is marked. -/
theorem mark_of_mem_iff_ne (hs : C.HasSteadyBridges) {d : Fin C.size}
    (hne : ¬ (d ∈ W ↔ C.rot d ∈ W)) (hd : d ∈ W ∨ C.kind d ≠ .glued)
    (hr : C.rot d ∈ W ∨ C.kind (C.rot d) ≠ .glued) : (C.unglue hW).mark d = true := by
  refine (mark_unglue hW d).2 ((hW.isUnglueMarked_iff hs).2 (Or.inr ?_))
  by_cases h : d ∈ W
  · have hg := hr.resolve_left fun h' => hne (iff_of_true h h')
    rw [kind_rot] at hg
    exact Or.inl ⟨h, kind_eq_lake_of_ne hg (hcap d h)⟩
  · have hr' : C.rot d ∈ W := by
      by_contra h'
      exact hne (iff_of_false h h')
    have hf := (hW.flip_mem_iff_rot_mem d).2 hr'
    have := hcap _ hf
    rw [C.flip_flip] at this
    exact Or.inr ⟨hf, kind_eq_lake_of_ne (hd.resolve_left h) this⟩

/-- The corner at a dart of the set has a lake beside it where it is not glued. -/
theorem kind_lake_of_mem {d : Fin C.size} (hd : C.rot d ∈ W) (hk : C.kind d ≠ .glued) :
    C.kind d = .lake := by
  have := hcap _ ((hW.flip_mem_iff_rot_mem d).2 hd)
  rw [C.flip_flip] at this
  exact kind_eq_lake_of_ne hk this

/-- An opened bridge ends at lakes. -/
theorem kind_third_unglue (hs : C.HasSteadyBridges) (hc : C.IsVertexCapped) {d : Fin C.size}
    (hd : (C.unglue hW).openBridge d = true) :
    (C.unglue hW).kind (C.rot (C.rot d)) = .lake := by
  obtain ⟨⟨⟨hd1, hd2⟩, -⟩, e, hde, hek⟩ : ((C.unglueKind W d = .glued ∧
      C.unglueKind W (C.flip d) = .glued) ∧ (C.unglue hW).mark d = false) ∧
      ∃ e, circleSetoid C.flip hW.keptGlue d e ∧ C.unglueKind W e ≠ .glued := by
    simp only [openBridge, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hd
    exact hd
  have hlift : ∀ z, C.unglueKind W z = .glued → C.kind z = .glued := fun z hz => by
    by_cases h : z ∈ W
    · exact hW.kind z h
    · simpa [unglueKind, h] using hz
  let S : Fin C.size → Prop := fun z => C.kind z = .glued ∧ C.kind (C.flip z) = .glued
  let Q : Fin C.size → Prop := fun z => S z ∧ C.kind (C.rot (C.rot z)) = .lake ∧
    C.kind (C.rot (C.rot (C.flip z))) = .lake
  have hthird : ∀ z, C.kind z = .glued →
      C.kind (C.rot (C.rot (C.flip (C.glue z)))) = C.kind (C.rot (C.rot z)) := fun z hz => by
    rw [← hs.kind_rot_next_glue hz, next_apply]
  have hS : ∀ z, S z → S (C.glue z) := fun z hz =>
    ⟨by rw [C.kind_glue]; exact hz.1, (hs z hz.1).trans hz.2⟩
  have hQ : ∀ z, Q z → Q (C.glue z) := fun z hz => by
    refine ⟨hS z hz.1, ?_, (hthird z hz.1.1).trans hz.2.1⟩
    have := hthird (C.glue z) (hS z hz.1).1
    rw [C.glue_glue] at this
    exact this.symm.trans hz.2.2
  have hSf : ∀ z, S z → S (C.flip z) := fun z hz => ⟨hz.2, by rw [C.flip_flip]; exact hz.1⟩
  have hQf : ∀ z, Q z → Q (C.flip z) := fun z hz =>
    ⟨hSf z hz.1, hz.2.2, by rw [C.flip_flip]; exact hz.2.1⟩
  have invol : ∀ {f : Fin C.size → Fin C.size} {P : Fin C.size → Prop},
      (∀ z, f (f z) = z) → (∀ z, P z → P (f z)) → ∀ z, P z = P (f z) :=
    fun hf hP z => propext ⟨hP z, fun h => hf z ▸ hP _ h⟩
  have hker : ∀ P : Fin C.size → Prop, (∀ z, P z → P (C.flip z)) → (∀ z, P z → P (C.glue z)) →
      P d = P e := fun P hf hg =>
    circleSetoid_le (α := C.flip) (τ := hW.keptGlue) (r := Setoid.ker P) (invol C.flip_flip hf)
      (fun z => by
        show P z = P (hW.keptGlue z)
        rw [keptGlue_apply]
        split_ifs
        exacts [rfl, invol C.glue_glue hg z]) hde
  have he : S e := Iff.mp (Iff.of_eq (hker S hSf hS)) ⟨hlift d hd1, hlift _ hd2⟩
  have heW : e ∈ W := by
    by_contra h
    exact hek (by simpa [unglueKind, h] using he.1)
  have lake : ∀ z, S z → z ∈ W ∨ C.rot z ∈ W → C.kind (C.rot (C.rot z)) = .lake := fun z hz hm => by
    have hr : C.kind (C.rot z) = .glued := (kind_rot z).trans hz.2
    have hng : C.kind (C.rot (C.rot z)) ≠ .glued :=
      ((hc z).resolve_left (not_not.2 hz.1)).resolve_left (not_not.2 hr)
    rcases hm with hm | hm
    · exact hW.kind_lake_of_mem hcap (by rwa [C.rot_rot_rot]) hng
    · refine kind_eq_lake_of_ne hng ?_
      rw [kind_rot]
      exact hcap _ hm
  have hQe : Q e := ⟨he, lake e he (Or.inl heW),
    lake _ (hSf e he) (Or.inr (by rw [← next_apply, hW.next_mem_iff]; exact heW))⟩
  have hlake := (Iff.mpr (Iff.of_eq (hker Q hQf hQ)) hQe).2.1
  exact (kind_unglue_of_not_mem hW (hW.not_mem (by simp [hlake]))).trans hlake

omit hcap in
/-- The truncation of the opened bridges will make them steady. -/
theorem kind_flip_glue_unglue (hs : C.HasSteadyBridges)
    (hseam : ∀ d, (C.unglue hW).mark d = true → (C.unglue hW).kind d = .lake ∧
      (C.unglue hW).kind ((C.unglue hW).flip d) = .lake)
    {d : Fin C.size} (hd : (C.unglue hW).kind d = .glued) :
    (if (C.unglue hW).openBridge ((C.unglue hW).glue d) = true then RegionKind.lake
      else (C.unglue hW).kind ((C.unglue hW).flip ((C.unglue hW).glue d))) =
    if (C.unglue hW).openBridge d = true then RegionKind.lake
      else (C.unglue hW).kind ((C.unglue hW).flip d) := by
  have hdW : d ∉ W := fun h => by simp [kind_unglue_of_mem hW h] at hd
  have hk : C.kind d = .glued := (kind_unglue_of_not_mem hW hdW).symm.trans hd
  have hgW : C.glue d ∉ W := fun h => hdW ((hW.glue_mem_iff d).1 h)
  have hglue : (C.unglue hW).glue d = C.glue d := by rw [glue_unglue, if_neg hdW]
  rw [hglue]
  change (if (C.unglue hW).openBridge (C.glue d) = true then RegionKind.lake
      else C.unglueKind W (C.flip (C.glue d))) =
    if (C.unglue hW).openBridge d = true then RegionKind.lake else C.unglueKind W (C.flip d)
  have hkg : C.unglueKind W (C.glue d) = .glued := by simp [unglueKind, hgW, C.kind_glue, hk]
  have hkd : C.unglueKind W d = .glued := hd
  have hm : ∀ z, C.unglueKind W z = .glued → (C.unglue hW).mark z = false := fun z hz => by
    refine Bool.eq_false_iff.2 fun h => ?_
    have := (hseam z h).1
    rw [show (C.unglue hW).kind z = C.unglueKind W z from rfl, hz] at this
    exact RegionKind.noConfusion this
  have hsame : circleSetoid C.flip hW.keptGlue d (C.glue d) := by
    have := circleSetoid_right C.flip hW.keptGlue d
    rwa [keptGlue_apply, if_neg hdW] at this
  have hopen : ∀ z, C.unglueKind W z = .glued → C.unglueKind W (C.flip z) = .glued →
      ((C.unglue hW).openBridge z = true ↔
        ∃ e, circleSetoid C.flip hW.keptGlue z e ∧ C.unglueKind W e ≠ .glued) := fun z h1 h2 => by
    simp only [openBridge, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    exact ⟨fun h => h.2, fun h => ⟨⟨⟨h1, h2⟩, hm z h1⟩, h⟩⟩
  have hclosed : ∀ z, C.unglueKind W (C.flip z) ≠ .glued →
      (C.unglue hW).openBridge z = false := fun z h => by
    refine Bool.eq_false_iff.2 fun ho => h ?_
    simp only [openBridge, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ho
    exact ho.1.1.2
  by_cases hf : C.kind (C.flip d) = .glued
  · have hfg : C.kind (C.flip (C.glue d)) = .glued := (hs d hk).trans hf
    have u1 : C.unglueKind W (C.flip d) = if C.flip d ∈ W then .lake else .glued := by
      rw [← hf]; rfl
    have u2 : C.unglueKind W (C.flip (C.glue d)) =
        if C.flip (C.glue d) ∈ W then .lake else .glued := by
      rw [← hfg]; rfl
    by_cases h1 : C.flip d ∈ W <;> by_cases h2 : C.flip (C.glue d) ∈ W <;>
      simp only [h1, h2, if_true, if_false] at u1 u2
    · rw [hclosed d (by simp [u1]), hclosed _ (by simp [u2]), u1, u2]
    · rw [hclosed d (by simp [u1]), if_pos ((hopen _ hkg u2).2
        ⟨C.flip d, Setoid.trans' _ (Setoid.symm' _ hsame) (circleSetoid_left _ _ d),
          by simp [u1]⟩), u1]
      rfl
    · rw [hclosed _ (by simp [u2]), if_pos ((hopen d hkd u1).2
        ⟨C.flip (C.glue d), Setoid.trans' _ hsame (circleSetoid_left _ _ _), by simp [u2]⟩), u2]
      rfl
    · have : ((C.unglue hW).openBridge d = true) ↔
          (C.unglue hW).openBridge (C.glue d) = true := by
        rw [hopen d hkd u1, hopen _ hkg u2]
        exact exists_congr fun z => and_congr_left fun _ =>
          ⟨Setoid.trans' _ (Setoid.symm' _ hsame), Setoid.trans' _ hsame⟩
      rw [u1, u2]
      simp only [this]
  · have hfg : C.kind (C.flip (C.glue d)) = C.kind (C.flip d) := hs d hk
    have u1 : C.unglueKind W (C.flip d) = C.kind (C.flip d) := by
      simp [unglueKind, hW.not_mem hf]
    have u2 : C.unglueKind W (C.flip (C.glue d)) = C.kind (C.flip d) := by
      simp [unglueKind, hW.not_mem (hfg.trans_ne hf), hfg]
    rw [hclosed d (u1.trans_ne hf), hclosed _ (u2.trans_ne hf), u1, u2]

/-- The seam values of a stage unglued go on across its glued regions. -/
theorem seamValue_unglue_next_glue (hc : C.IsVertexCapped) (hs : C.HasSteadyBridges)
    (hsep : C.HasSeparateCaps)
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (hm : C.HasClosedMarks) {d : Fin C.size} (hd : (C.unglue hW).kind d = .glued) :
    (C.unglue hW).seamValue ((C.unglue hW).next ((C.unglue hW).glue d)) =
      (C.unglue hW).seamValue d := by
  obtain ⟨-, htwo⟩ := (hs.hasClosedMarks_iff hseam fun d => hsep.kind_flip_ne_cap).1 hm
  change C.unglueKind W d = .glued at hd
  have hdW : d ∉ W := fun h => by simp [unglueKind, h] at hd
  have hk : C.kind d = .glued := by simpa [unglueKind, hdW] using hd
  rw [show (C.unglue hW).next ((C.unglue hW).glue d) = C.next (C.glue d) by
    rw [glue_unglue, if_neg hdW]; rfl]
  have hgW : C.next (C.glue d) ∉ W := by rwa [hW.next_mem_iff, hW.glue_mem_iff]
  have htrue : ∀ z, C.kind z = .glued → z ∉ W →
      (C.kind (C.rot z) = .glued ∨ C.kind (C.rot (C.rot z)) = .glued) →
      (C.unglue hW).seamValue z = true := fun z hz hzW hor => by
    change (decide (C.unglueKind W (C.rot z) = .glued) ||
      decide (C.unglueKind W (C.rot (C.rot z)) = .glued) ||
      (C.unglue hW).mark (C.rot z)) = true
    by_cases g1 : C.unglueKind W (C.rot z) = .glued
    · simp [g1]
    by_cases g2 : C.unglueKind W (C.rot (C.rot z)) = .glued
    · simp [g2]
    have hne : ¬ (C.rot z ∈ W ↔ C.rot (C.rot z) ∈ W) := fun hiff => by
      have hnot : C.rot z ∉ W := fun h => by
        rcases hc z with h' | h' | h'
        exacts [h' hz, h' (hW.kind _ h), h' (hW.kind _ (hiff.1 h))]
      have hnot' : C.rot (C.rot z) ∉ W := fun h => hnot (hiff.2 h)
      rcases hor with h | h
      · exact g1 (by simpa [unglueKind, hnot] using h)
      · exact g2 (by simpa [unglueKind, hnot'] using h)
    simp [g1, g2, hW.mark_of_mem_iff_ne hcap hs hne (mem_or_kind_ne_glued g1) (mem_or_kind_ne_glued g2)]
  by_cases hor : C.kind (C.rot d) = .glued ∨ C.kind (C.rot (C.rot d)) = .glued
  · rw [htrue d hk hdW hor, htrue _ (kind_next_glue hk) hgW
      (by rwa [hs.kind_rot_next_glue hk, hs.kind_rot_rot_next_glue hk, or_comm])]
  · push Not at hor
    have hold : ∀ z, C.kind (C.rot z) ≠ .glued → C.kind (C.rot (C.rot z)) ≠ .glued →
        (C.unglue hW).seamValue z = C.mark (C.rot z) := fun z g1 g2 => by
      change (decide (C.unglueKind W (C.rot z) = .glued) ||
        decide (C.unglueKind W (C.rot (C.rot z)) = .glued) ||
        (C.unglue hW).mark (C.rot z)) = _
      have hnot : C.flip (C.rot z) ∉ W := by
        rw [hW.flip_mem_iff_rot_mem]; exact hW.not_mem g2
      have hm' : (C.unglue hW).mark (C.rot z) = C.mark (C.rot z) :=
        Bool.eq_iff_iff.2 (((mark_unglue hW _).trans (hW.isUnglueMarked_iff hs)).trans
          ⟨fun h => h.elim id fun h => h.elim (fun h => absurd h.1 (hW.not_mem g1))
            fun h => absurd h.1 hnot, Or.inl⟩)
      simp [unglueKind, hW.not_mem g1, hW.not_mem g2, g1, g2, hm']
    have e1 : C.kind (C.rot (C.next (C.glue d))) ≠ .glued := by
      rw [hs.kind_rot_next_glue hk]; exact hor.2
    have e2 : C.kind (C.rot (C.rot (C.next (C.glue d)))) ≠ .glued := by
      rw [hs.kind_rot_rot_next_glue hk]; exact hor.1
    rw [hold d hor.1 hor.2, hold _ e1 e2]
    have hpair : ∀ z, C.kind z = .glued → C.mark (C.rot z) = true →
        C.mark (C.rot (C.next (C.glue z))) = true := fun z hz h => by
      obtain ⟨g1, g2⟩ := hseam _ h
      rw [← kind_rot] at g2
      exact htwo z hz ((kind_rot z).symm.trans g1) g2 h
    refine Bool.eq_iff_iff.2 ⟨fun h => ?_, hpair d hk⟩
    have := hpair _ (kind_next_glue hk) h
    rwa [next_glue_next_glue hk] at this

/-- **A stage unglued along regions that meet no cap is an opened stage.** -/
theorem isOpenedStage (hsph : C.IsSpherical) (hc : C.IsVertexCapped) (hb : C.IsBridgeless)
    (hs : C.HasSteadyBridges) (hsep : C.HasSeparateCaps)
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (hm : C.HasClosedMarks) : (C.unglue hW).IsOpenedStage := by
  have hlc : ∀ d, C.kind d = .lake → C.kind (C.flip d) ≠ .cap := fun d => hsep.kind_flip_ne_cap
  obtain ⟨hthree, -⟩ := (hs.hasClosedMarks_iff hseam hlc).1 hm
  have hlake : ∀ {d}, C.kind d = .lake → C.unglueKind W d = .lake := fun {d} h => by
    simp [unglueKind, hW.not_mem (show C.kind d ≠ .glued by simp [h]), h]
  have hseam' : ∀ d : Fin C.size, (C.unglue hW).mark d = true → C.unglueKind W d = .lake ∧
      C.unglueKind W (C.flip d) = .lake := fun d hd => by
    rcases (hW.isUnglueMarked_iff hs).1 ((mark_unglue hW d).1 hd) with h | ⟨h, hk⟩ | ⟨h, hk⟩
    · exact ⟨hlake (hseam d h).1, hlake (hseam d h).2⟩
    · exact ⟨if_pos h, hlake hk⟩
    · exact ⟨hlake hk, if_pos h⟩
  refine ⟨hsph, fun (d : Fin C.size) => ?_, hb, hseam', fun (d : Fin C.size) hd => ?_,
    fun (d : Fin C.size) hd => hW.kind_flip_glue_unglue hs hseam' hd,
    fun (d : Fin C.size) hd => hW.kind_third_unglue hcap hs hc hd,
    fun (d : Fin C.size) hd hk => ?_,
    fun (d : Fin C.size) hd => hW.seamValue_unglue_next_glue hcap hc hs hsep hseam hm hd⟩
  · change C.unglueKind W d ≠ .glued ∨ C.unglueKind W (C.rot d) ≠ .glued ∨
      C.unglueKind W (C.rot (C.rot d)) ≠ .glued
    have : ∀ z, C.kind z ≠ .glued → C.unglueKind W z ≠ .glued := fun z hz => by
      simpa [unglueKind, hW.not_mem hz] using hz
    exact (hc d).imp (this _) (Or.imp (this _) (this _))
  · change C.unglueKind W d = .lake at hd
    change C.unglueKind W (C.flip d) ≠ .cap
    by_cases hf : C.flip d ∈ W
    · simp [unglueKind, hf]
    · simp only [unglueKind, hf, if_false]
      intro h
      by_cases hdW : d ∈ W
      · exact hcap d hdW h
      · simp only [unglueKind, hdW, if_false] at hd
        have := hsep d hd
        rw [boundaryMate_eq_flip (by simp [hd]) (by simp [h]), h] at this
        exact RegionKind.noConfusion this
  · obtain ⟨h1, h2⟩ := hseam' d hd
    change C.unglueKind W (C.rot (C.rot d)) ≠ .glued at hk
    change (C.unglue hW).mark (C.rot d) = true ∨ (C.unglue hW).mark (C.rot (C.rot d)) = true
    have f0 : d ∈ W ∨ C.kind d ≠ .glued := mem_or_kind_ne_glued (by simp [h1])
    have f1 : C.rot d ∈ W ∨ C.kind (C.rot d) ≠ .glued := by
      rw [← hW.flip_mem_iff_rot_mem, kind_rot]
      exact mem_or_kind_ne_glued (by simp [h2])
    have f2 := mem_or_kind_ne_glued hk
    by_cases a : C.rot d ∈ W ↔ C.rot (C.rot d) ∈ W
    · by_cases b : C.rot (C.rot d) ∈ W ↔ d ∈ W
      · have hnot : d ∉ W := fun h => hc.not_mem_all hW d ⟨h, a.2 (b.2 h), b.2 h⟩
        have hr : C.rot d ∉ W := fun h => hnot (b.1 (a.1 h))
        have hold : C.mark d = true := by
          rcases (hW.isUnglueMarked_iff hs).1 ((mark_unglue hW d).1 hd) with h | ⟨h, -⟩ | ⟨h, -⟩
          exacts [h, absurd h hnot, absurd ((hW.flip_mem_iff_rot_mem d).1 h) hr]
        have hl := hlc (C.rot d) ((kind_rot d).trans (hseam d hold).2)
        rw [← kind_rot] at hl
        exact (hthree d hold (kind_eq_lake_of_ne (f2.resolve_left fun h => hnot (b.1 h)) hl)).imp
          (mark_unglue_of_mark hW) (mark_unglue_of_mark hW)
      · exact Or.inr (hW.mark_of_mem_iff_ne hcap hs (d := C.rot (C.rot d))
          (by rwa [C.rot_rot_rot]) f2 (by rwa [C.rot_rot_rot]))
    · exact Or.inl (hW.mark_of_mem_iff_ne hcap hs a f1 f2)

end IsUngluable

end NormalSurfaces.Knottedness.PatternedComplex
