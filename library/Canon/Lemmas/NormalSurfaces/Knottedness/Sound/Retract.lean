/-
From the complex cut open along sheets back to the complex, away from the sheets.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Shift
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Unglue

/-!
# Away from the surface

Crossings of lakes that miss the surface are the same in the open complex, and so are the vertices
round which no corner lies on the surface. Forgetting the corners on the surface retracts the
group of the faces of the open complex to that of the complex, and it carries trivial walks that
miss the surface to trivial walks.

## Main definitions

* `PatternedComplex.Sheets.IsOld`, `PatternedComplex.Sheets.retract`.

## Main results

* `PatternedComplex.Sheets.IsProper.isTrivialWalk_of_isOld`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

/-- Where a property changes along a cycle. -/
theorem exists_apply_change {α : Type*} [Finite α] {f : Perm α} {P : α → Prop} {a b : α}
    (ha : P a) (hb : ¬ P b) (h : f.SameCycle a b) : ∃ z, f.SameCycle a z ∧ P z ∧ ¬ P (f z) := by
  by_contra hno
  push Not at hno
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  have key : ∀ m, P ((f ^ m) a) := fun m => by
    induction m with
    | zero => exact ha
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply]
      exact hno _ ⟨m, by simp⟩ ih
  exact hb (key n)

/-- Marked corners round a vertex are among those linked by sectors. -/
theorem mark_mem_of_sectors {C : PatternedComplex} {M : Set (Fin C.size)}
    (hM : ∀ a ∈ M, ∃ b ∈ M, C.Sector a b) {a z : Fin C.size} (ha : a ∈ M)
    (hz : C.turn.SameCycle a z) (hm : C.mark z = true) : z ∈ M := by
  obtain ⟨m, rfl⟩ := hz.exists_nat_pow_eq
  induction m using Nat.strong_induction_on generalizing a with
  | _ m ih =>
    obtain ⟨b, hb, -, -, n, hn, rfl, hgap⟩ := hM a ha
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact ha
    rcases lt_or_ge m n with hlt | hge
    · rw [hgap m hpos hlt] at hm
      exact absurd hm Bool.false_ne_true
    · have e : (C.turn ^ m) a = (C.turn ^ (m - n)) ((C.turn ^ n) a) := by
        rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hge]
      rw [e] at hm ⊢
      exact ih (m - n) (by omega) hb ⟨(m - n : ℕ), by simp⟩ hm

namespace Sheets

variable {C : PatternedComplex} (S : C.Sheets)

/-- A dart of the boundary whose edge misses the surface. -/
def IsOld (d : Fin C.size) : Prop :=
  S.mem d = false ∧ S.mem (S.openMate d) = false ∧ C.kind d ≠ .glued

variable {S}

/-- Edges of the open complex are in edges of the complex. -/
theorem circleSetoid_le_of_unglue {d e : Fin C.size}
    (h : circleSetoid C.flip S.unglue.glue d e) : circleSetoid C.flip C.glue d e := by
  refine circleSetoid_le (circleSetoid_left C.flip C.glue) (fun x => ?_) h
  cases hx : S.mem x
  · exact (S.glue_of_not_mem hx).symm ▸ circleSetoid_right C.flip C.glue x
  · exact (glue_eq_self (C := S.unglue) (S.kind_unglue_ne_glued hx)).symm ▸ Setoid.refl' _ x

/-- The edge of an old dart is the same in the complex. -/
theorem IsOld.boundaryMate_eq {d : Fin C.size} (h : S.IsOld d) :
    C.boundaryMate d = S.openMate d := by
  obtain ⟨hd, he, hk⟩ := h
  have hDd : S.unglue.kind d ≠ .glued := by rwa [S.kind_of_not_mem hd]
  have hke : C.kind (S.openMate d) ≠ .glued := by
    rw [← S.kind_of_not_mem he]
    exact kind_boundaryMate_ne (C := S.unglue) hDd
  exact ((eq_or_eq_boundaryMate hk hke (circleSetoid_le_of_unglue
    (circleSetoid_boundaryMate (C := S.unglue) d))).resolve_left
      (boundaryMate_ne (C := S.unglue) hDd)).symm

/-- The other dart of an old edge is old. -/
theorem IsOld.openMate {d : Fin C.size} (h : S.IsOld d) : S.IsOld (S.openMate d) := by
  refine ⟨h.2.1, by rw [S.openMate_openMate]; exact h.1, ?_⟩
  rw [← h.boundaryMate_eq]
  exact kind_boundaryMate_ne h.2.2

/-- Being old is a property of the edge. -/
theorem isOld_openMate_iff {d : Fin C.size} : S.IsOld (S.openMate d) ↔ S.IsOld d :=
  ⟨fun h => S.openMate_openMate d ▸ h.openMate, IsOld.openMate⟩

/-- Turning at an old edge is the same in the complex. -/
theorem IsOld.turn_eq {d : Fin C.size} (h : S.IsOld d) : C.turn d = S.openTurn d := by
  rw [turn_apply, h.boundaryMate_eq, S.openTurn_apply]

/-- Old edges keep their marks. -/
theorem IsOld.mark_eq {d : Fin C.size} (h : S.IsOld d) : S.unglue.mark d = C.mark d :=
  mark_unglue_of_not_mem h.2.2 h.1 h.2.1

/-- Round a vertex that misses the surface all corners are old. -/
theorem isOld_of_orbit {d : Fin C.size} (hd : C.kind d ≠ .glued)
    (h : ∀ z, S.openTurn.SameCycle d z → S.mem z = false) :
    ∀ n : ℕ, S.IsOld ((S.openTurn ^ n) d) ∧ (C.turn ^ n) d = (S.openTurn ^ n) d := by
  intro n
  induction n with
  | zero =>
    exact ⟨⟨h d (Perm.SameCycle.refl _ _),
      S.mem_openTurn d ▸ h _ ⟨1, by simp⟩, hd⟩, rfl⟩
  | succ n ih =>
    have hn : ∀ k, S.mem ((S.openTurn ^ k) d) = false := fun k => h _ ⟨(k : ℕ), by simp⟩
    have hn₁ : S.openTurn ((S.openTurn ^ n) d) = (S.openTurn ^ (n + 1)) d := by
      rw [pow_succ', Perm.mul_apply]
    refine ⟨⟨hn _, ?_, ?_⟩, ?_⟩
    · rw [← S.mem_openTurn, ← Perm.mul_apply, ← pow_succ']
      exact hn _
    · rw [← hn₁, ← ih.1.turn_eq]
      exact (kind_turn_ne_iff _).2 ih.1.2.2
    · rw [pow_succ', Perm.mul_apply, ih.2, ih.1.turn_eq, hn₁]

/-- A sector away from the surface is one in the complex. -/
theorem sector_of_orbit {d x : Fin C.size} (hd : C.kind d ≠ .glued)
    (h : ∀ z, S.openTurn.SameCycle d z → S.mem z = false) (hs : S.unglue.Sector d x) :
    C.Sector d x := by
  obtain ⟨hmd, hmx, n, hn, rfl, hgap⟩ := hs
  have e := fun k => isOld_of_orbit hd h k
  refine ⟨(e 0).1.mark_eq ▸ hmd, (e n).1.mark_eq ▸ hmx, n, hn, (e n).2, fun i hi hin => ?_⟩
  rw [(e i).2, ← (e i).1.mark_eq]
  exact hgap i hi hin

namespace IsProper

variable (hS : S.IsProper)
include hS

/-- The boundary of the surface meets a vertex at two marks of the open complex, one each way. -/
theorem exists_exit_entry {y d : Fin C.size} (hy : S.mem y = true) (hd : S.mem d = false)
    (h : S.openTurn.SameCycle y d) :
    (∃ z, S.openTurn.SameCycle y z ∧ S.mem z = true ∧ S.mem (S.openMate z) = false ∧
      S.unglue.mark z = true) ∧
    ∃ w, S.openTurn.SameCycle y w ∧ S.mem w = false ∧ S.mem (S.openMate w) = true ∧
      S.unglue.mark w = true := by
  obtain ⟨z, hz, hzm, hzn⟩ := exists_apply_change (P := fun z => S.mem z = true) hy
    (by simp [hd]) h
  obtain ⟨w, hw, hwm, hwn⟩ := exists_apply_change (P := fun z => S.mem z = false) hd
    (by simp [hy]) h.symm
  rw [S.mem_openTurn, Bool.not_eq_true] at hzn
  rw [S.mem_openTurn, Bool.not_eq_false] at hwn
  refine ⟨⟨z, hz, hzm, hzn, hS.mark_open hzm hzn⟩, w, h.trans hw, hwm, hwn, ?_⟩
  rw [← S.mark_openMate]
  exact hS.mark_open hwn (by rw [S.openMate_openMate]; exact hwm)

/-- Round a vertex whose marks are old no corner is on the surface. -/
theorem mem_eq_false_of_marks {d : Fin C.size} (hd : S.IsOld d)
    (h : ∀ z, S.openTurn.SameCycle d z → S.unglue.mark z = true → S.mem z = false) :
    ∀ z, S.openTurn.SameCycle d z → S.mem z = false := by
  intro y hy
  cases hym : S.mem y
  · rfl
  · obtain ⟨⟨z, hz, hzm, -, hmz⟩, -⟩ := hS.exists_exit_entry hym hd.1 hy.symm
    rw [h z (hy.trans hz) hmz] at hzm
    exact absurd hzm Bool.false_ne_true

/-- A line of marks goes on away from the surface. -/
theorem orbit_of_line {d x : Fin C.size} (hd : S.IsOld d) (hdx : S.unglue.Sector d x)
    (hxd : S.unglue.Sector x d) :
    ∀ z, S.openTurn.SameCycle d z → S.mem z = false := by
  intro y hy
  cases hym : S.mem y
  · rfl
  obtain ⟨⟨z, hz, hzm, -, hmz⟩, w, hw, hwm, hwn, hmw⟩ :=
    hS.exists_exit_entry hym hd.1 hy.symm
  have hM : ∀ a ∈ ({d, x} : Set (Fin C.size)), ∃ b ∈ ({d, x} : Set (Fin C.size)),
      S.unglue.Sector a b := by
    rintro a (rfl | rfl)
    exacts [⟨x, Or.inr rfl, hdx⟩, ⟨d, Or.inl rfl, hxd⟩]
  rcases mark_mem_of_sectors hM (Or.inl rfl) (hy.trans hz) hmz with hzd | hzx
  · rw [hzd, hd.1] at hzm
    exact absurd hzm Bool.false_ne_true
  rcases mark_mem_of_sectors hM (Or.inl rfl) (hy.trans hw) hmw with hwd | hwx
  · rw [hwd, hd.2.1] at hwn
    exact absurd hwn Bool.false_ne_true
  have e : z = w := hzx.trans hwx.symm
  rw [e, hwm] at hzm
  exact absurd hzm Bool.false_ne_true

/-- The face cochain of the complex that forgets the corners on the surface. -/
noncomputable def retract : S.unglue.FaceCochain C.FacePi where
  corner d := if S.mem d then 1 else C.faceCorner d
  crossing_mate := by
    intro (d : Fin C.size) hd hm
    set q := fun z => if S.mem z then 1 else C.faceCorner z
    change q (S.openMate d) * (q (S.openTurn (S.openMate d)))⁻¹ *
      (q d * (q (S.openTurn d))⁻¹) = 1
    have h₁ : S.mem (S.openTurn d) = S.mem (S.openMate d) := S.mem_openTurn d
    have h₂ : S.mem (S.openTurn (S.openMate d)) = S.mem d := by
      rw [S.mem_openTurn, S.openMate_openMate]
    cases hdm : S.mem d <;> cases hem : S.mem (S.openMate d)
    · have hk : C.kind d ≠ .glued := by rwa [← S.kind_of_not_mem hdm]
      have hold : S.IsOld d := ⟨hdm, hem, hk⟩
      simp only [q, h₁, h₂, hdm, hem, Bool.false_eq_true, ↓reduceIte]
      rw [← hold.openMate.turn_eq, ← hold.turn_eq, ← hold.boundaryMate_eq]
      exact C.faceCochain.crossing_mate d hk (hold.mark_eq ▸ hm)
    · have := hS.mark_open hem (by rw [S.openMate_openMate, hdm])
      rw [S.mark_openMate, hm] at this
      exact absurd this Bool.false_ne_true
    · have := hS.mark_open hdm hem
      rw [hm] at this
      exact absurd this Bool.false_ne_true
    · simp [q, h₁, h₂, hdm, hem]

/-- The retraction keeps the corners off the surface. -/
theorem retract_faceCorner {d : Fin C.size} (hd : S.mem d = false) :
    hS.retract.hom (S.unglue.faceCorner d) = C.faceCorner d := by
  exact (hS.retract.hom_corner d).trans (if_neg (by simp [hd]))

/-- The retraction keeps the values of old walks. -/
theorem retract_faceValue {l : List (Fin C.size)} (hl : ∀ d ∈ l, S.IsOld d) :
    hS.retract.hom (S.unglue.faceValue l) = C.faceValue l := by
  rw [faceValue, map_walkValue]
  simp only [faceValue, walkValue]
  congr 1
  refine List.map_congr_left fun d hd => ?_
  change hS.retract.hom (S.unglue.faceCorner d) *
    (hS.retract.hom (S.unglue.faceCorner (S.openTurn d)))⁻¹ = _
  rw [hS.retract_faceCorner (hl d hd).1,
    hS.retract_faceCorner ((S.mem_openTurn d).trans (hl d hd).2.1), ← (hl d hd).turn_eq]
  rfl

/-- An old crossing slides along old lines. -/
theorem slide_of_isOld {d d' : Fin S.unglue.size} {a b : S.unglue.FacePi}
    (h : S.unglue.Slide d a d' b) :
    (S.IsOld d ↔ S.IsOld d') ∧
      (S.IsOld d → C.Slide d (hS.retract.hom a) d' (hS.retract.hom b)) := by
  induction h with
  | refl d => exact ⟨Iff.rfl, fun _ => by rw [map_one]; exact Slide.refl (C := C) d⟩
  | @vertex d x hdx hxd hne =>
    have hcyc : ∀ {u v}, S.unglue.Sector u v → S.openTurn.SameCycle u v := by
      rintro u v ⟨-, -, n, -, rfl, -⟩
      exact ⟨(n : ℕ), by rw [zpow_natCast]; rfl⟩
    have hright : ∀ {u v}, S.IsOld u → S.unglue.Sector u v → S.unglue.Sector v u →
        S.IsOld v := fun {u v} hu huv hvu => by
      obtain ⟨n, rfl⟩ := (hcyc huv).exists_nat_pow_eq
      exact (isOld_of_orbit hu.2.2 (hS.orbit_of_line hu huv hvu) n).1
    refine ⟨⟨fun hd => (hright hd hdx hxd).openMate,
      fun hx => hright (isOld_openMate_iff.1 hx) hxd hdx⟩, fun hd => ?_⟩
    have hx := hright hd hdx hxd
    have horb := hS.orbit_of_line hd hdx hxd
    have horb' := hS.orbit_of_line hx hxd hdx
    have hv := Slide.vertex (sector_of_orbit hd.2.2 horb hdx)
      (sector_of_orbit hx.2.2 horb' hxd) hne
    have e₁ := hS.retract_faceCorner hd.1
    have e₂ := hS.retract_faceCorner hx.1
    have e₃ := (hS.retract_faceCorner ((S.mem_openTurn x).trans hx.2.1)).trans
      (congrArg C.faceCorner hx.turn_eq.symm)
    have e₄ := (hS.retract_faceCorner ((S.mem_openTurn d).trans hd.2.1)).trans
      (congrArg C.faceCorner hd.turn_eq.symm)
    have ea : hS.retract.hom (S.unglue.faceCorner d * (S.unglue.faceCorner (S.openTurn x))⁻¹) =
        C.faceCorner d * (C.faceCorner (C.turn x))⁻¹ := by rw [map_mul, map_inv, e₁, e₃]
    have eb : hS.retract.hom (S.unglue.faceCorner x * (S.unglue.faceCorner (S.openTurn d))⁻¹) =
        C.faceCorner x * (C.faceCorner (C.turn d))⁻¹ := by rw [map_mul, map_inv, e₂, e₄]
    change C.Slide d
      (hS.retract.hom (S.unglue.faceCorner d * (S.unglue.faceCorner (S.openTurn x))⁻¹))
      (S.openMate x)
      (hS.retract.hom (S.unglue.faceCorner x * (S.unglue.faceCorner (S.openTurn d))⁻¹))
    rw [ea, eb, ← hx.boundaryMate_eq]
    exact hv
  | @reverse d d' a b _ ih =>
    change (S.IsOld (S.openMate d) ↔ S.IsOld (S.openMate d')) ∧
      (S.IsOld (S.openMate d) →
        C.Slide (S.openMate d) (hS.retract.hom b⁻¹) (S.openMate d') (hS.retract.hom a⁻¹))
    rw [isOld_openMate_iff, isOld_openMate_iff]
    refine ⟨ih.1, fun hd₀ => ?_⟩
    have := (ih.2 hd₀).reverse
    rw [map_inv, map_inv]
    rw [hd₀.boundaryMate_eq, (ih.1.1 hd₀).boundaryMate_eq] at this
    exact this
  | symm _ ih =>
    refine ⟨ih.1.symm, fun hd => ?_⟩
    rw [map_inv, map_inv]
    exact (ih.2 (ih.1.2 hd)).symm
  | trans _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hd => ?_⟩
    rw [map_mul, map_mul]
    exact (ih.2 hd).trans (ih'.2 (ih.1.1 hd))

/-- **Away from the surface** trivial walks of the open complex are trivial. -/
theorem isTrivialWalk_of_isOld {l : List (Fin C.size)} (hl : ∀ d ∈ l, S.IsOld d)
    (h : S.unglue.IsTrivialWalk l) : C.IsTrivialWalk l := by
  cases h with
  | null hm hv =>
    refine .null (fun d hd => (hl d hd).mark_eq ▸ hm d hd) ?_
    rw [← hS.retract_faceValue hl, hv, map_one]
  | @line n d x s t a b he hd hx hst hsl hb ha =>
    have hin : ∀ e : Fin S.unglue.size, e ∈ d :: s ++ S.unglue.boundaryMate x :: t → S.IsOld e :=
      fun e h => hl e ((List.mem_rotate (n := n)).1 (he ▸ h))
    simp only [List.cons_append, List.forall_mem_cons, List.forall_mem_append] at hin
    obtain ⟨hdo, hso, hxo, hto⟩ := hin
    have hxo' : S.IsOld x := isOld_openMate_iff.1 hxo
    refine .line n (x := x) (s := s) (t := t) ?_ (hdo.mark_eq ▸ hd) (hxo'.mark_eq ▸ hx) ?_
      ((hS.slide_of_isOld hsl).2 hdo) ?_ ?_
    · rw [hxo'.boundaryMate_eq]
      exact he
    · simp only [List.forall_mem_append]
      exact ⟨fun e he => (hso e he).mark_eq ▸ hst e (List.mem_append_left _ he),
        fun e he => (hto e he).mark_eq ▸ hst e (List.mem_append_right _ he)⟩
    · rw [← hS.retract_faceValue hso, ← map_mul, hb, map_one]
    · rw [← hS.retract_faceValue hto, ← map_mul, ha, map_one]
  | tripod n d x s a b he hd hs hinj hsec =>
    have hin : ∀ e : Fin S.unglue.size, e ∈ d 0 :: s 0 ++ d 1 :: s 1 ++ d 2 :: s 2 → S.IsOld e :=
      fun e h => hl e ((List.mem_rotate (n := n)).1 (he ▸ h))
    simp only [List.cons_append, List.forall_mem_cons, List.forall_mem_append] at hin
    obtain ⟨h₀, ⟨hs₀, h₁, hs₁⟩, h₂, hs₂⟩ := hin
    have hdo : ∀ i, S.IsOld (d i) := by intro i; fin_cases i <;> assumption
    have hso : ∀ i, ∀ e ∈ s i, S.IsOld e := by intro i; fin_cases i <;> assumption
    have hxo : ∀ i, S.IsOld (x i) := fun i => by
      rcases hsec with h | h
      · exact (hS.slide_of_isOld (h i).2.1).1.1 (hdo i)
      · exact isOld_openMate_iff.1 ((hS.slide_of_isOld (h i).2.1).1.1 (hdo i))
    have horb : ∀ i, ∀ z, S.openTurn.SameCycle (x i) z → S.mem z = false := fun i => by
      refine hS.mem_eq_false_of_marks (hxo i) fun z hz hm => ?_
      have hM : ∀ u ∈ Set.range x, ∃ v ∈ Set.range x, S.unglue.Sector u v := by
        rintro _ ⟨j, rfl⟩
        rcases hsec with h | h
        · exact ⟨_, ⟨j + 1, rfl⟩, (h j).1⟩
        · exact ⟨_, ⟨j - 1, rfl⟩, by simpa using (h (j - 1)).1⟩
      obtain ⟨j, rfl⟩ := mark_mem_of_sectors hM ⟨i, rfl⟩ hz hm
      exact (hxo j).1
    refine .tripod n d x s (fun i => hS.retract.hom (a i)) (fun i => hS.retract.hom (b i)) he
      (fun i => (hdo i).mark_eq ▸ hd i) (fun i e he => (hso i e he).mark_eq ▸ hs i e he) hinj ?_
    have hturn : ∀ i, hS.retract.hom (S.unglue.faceCorner (S.openTurn (x i))) =
        C.faceCorner (C.turn (x i)) := fun i => by
      rw [hS.retract_faceCorner ((S.mem_openTurn (x i)).trans (hxo i).2.1), (hxo i).turn_eq]
    have hx' := fun i => hS.retract_faceCorner (hxo i).1
    have hvals := fun i => hS.retract_faceValue (hso i)
    rcases hsec with h | h
    · refine Or.inl fun i => ⟨sector_of_orbit (hxo i).2.2 (horb i) (h i).1,
        (hS.slide_of_isOld (h i).2.1).2 (hdo i), ?_⟩
      have := congrArg hS.retract.hom (h i).2.2
      simp only [map_mul, map_inv] at this
      rw [hvals, hx'] at this
      exact this.trans (congrArg (· * _) (hturn i))
    · refine Or.inr fun i => ⟨sector_of_orbit (hxo (i + 1)).2.2 (horb (i + 1)) (h i).1, ?_, ?_⟩
      · rw [(hxo i).boundaryMate_eq]
        exact (hS.slide_of_isOld (h i).2.1).2 (hdo i)
      · have := congrArg hS.retract.hom (h i).2.2
        simp only [map_mul, map_inv] at this
        rw [hvals, hx'] at this
        exact this.trans (congrArg (fun u => _ * u⁻¹) (hturn (i + 1)))

end IsProper

end Sheets

end NormalSurfaces.Knottedness.PatternedComplex
