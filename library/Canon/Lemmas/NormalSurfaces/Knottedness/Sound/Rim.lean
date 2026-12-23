/-
Round the vertices on the boundary of the sheets.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Lift

/-!
# The boundary of the surface

At a vertex on the boundary of a surface in the complex the corners off the surface make one run of
lakes in each copy, and the vertex of the complex sees the two runs one after the other. So a
crossing of the new marks that slides along the boundary in one copy is carried by a walk in the
lakes beside the other copy, which misses the surface.

## Main definitions

* `PatternedComplex.Sheets.IsExit`, `PatternedComplex.Sheets.IsClearPath`,
  `PatternedComplex.Sheets.IsRimShift`.

## Main results

* `PatternedComplex.Sheets.IsProper.slide_rim`: sliding along the boundary of the surface.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

/-- In a run of a property along a cycle there is one first point. -/
theorem eq_of_run {α : Type*} {f : Perm α} {P : α → Prop} {a b : α}
    (h : Relation.EqvGen (fun x y => P x ∧ P y ∧ y = f x) a b) (ha : P a)
    (ha' : ¬ P (f.symm a)) (hb' : ¬ P (f.symm b)) : a = b := by
  have key : ∀ {u v}, Relation.EqvGen (fun x y => P x ∧ P y ∧ y = f x) u v → ∀ c, ¬ P (f.symm c) →
      ((∃ n, (f ^ n) c = u ∧ ∀ i ≤ n, P ((f ^ i) c)) ↔
        ∃ n, (f ^ n) c = v ∧ ∀ i ≤ n, P ((f ^ i) c)) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      obtain ⟨hu, hv, rfl⟩ := huv
      intro c hc
      constructor
      · rintro ⟨n, rfl, hn⟩
        refine ⟨n + 1, by rw [pow_succ', Perm.mul_apply], fun i hi => ?_⟩
        rcases Nat.lt_or_ge i (n + 1) with hlt | hge
        · exact hn i (by omega)
        · rw [show i = n + 1 by omega, pow_succ', Perm.mul_apply]
          exact hv
      · rintro ⟨n, hn, hall⟩
        cases n with
        | zero =>
          rw [pow_zero, Perm.one_apply] at hn
          rw [hn, Equiv.symm_apply_apply] at hc
          exact absurd hu hc
        | succ n =>
          rw [pow_succ', Perm.mul_apply] at hn
          exact ⟨n, f.injective hn, fun i hi => hall i (by omega)⟩
    | refl u => exact fun _ _ => Iff.rfl
    | symm _ _ _ ih => exact fun c hc => (ih c hc).symm
    | trans _ _ _ _ _ ih ih' => exact fun c hc => (ih c hc).trans (ih' c hc)
  obtain ⟨n, hn, hall⟩ := (key h a ha').1 ⟨0, rfl, fun i hi => by simpa [Nat.le_zero.1 hi] using ha⟩
  cases n with
  | zero => exact hn
  | succ n =>
    rw [← hn, pow_succ', Perm.mul_apply, Equiv.symm_apply_apply] at hb'
    exact absurd (hall n (by omega)) hb'

namespace Sheets

variable {C : PatternedComplex} (S : C.Sheets)

/-- A corner of the surface from which turning leaves it. -/
def IsExit (z : Fin C.size) : Prop :=
  S.mem z = true ∧ S.mem (S.openMate z) = false

/-- A path in old lakes that crosses no mark. -/
def IsClearPath (x : Fin C.size) (l : List (Fin C.size)) (y : Fin C.size) : Prop :=
  C.IsPath x l y ∧ ∀ e ∈ l, S.mem (S.openMate e) = false ∧ C.mark e = false ∧ C.kind e = .lake

/-- Moving by `b` beside the boundary of the surface is crossing it, moving in old lakes beside the
other copy and crossing back. -/
def IsRimShift (hS : S.IsProper) (z z' : Fin C.size) (b : S.unglue.FacePi) : Prop :=
  ∃ p, S.IsClearPath (S.openMate (C.glue z)) p (S.openMate (C.glue z')) ∧
    (hS.retract.hom b)⁻¹ = C.faceValue [S.openMate z] * C.faceValue p *
      C.faceValue [S.openMate (C.glue z')]

variable {S}

/-- A path backwards stays in old lakes. -/
theorem IsClearPath.reverse (hC : C.HasSeparateCaps) {x y : Fin C.size} {l : List (Fin C.size)}
    (hl : S.IsClearPath x l y) :
    S.IsClearPath y (C.revPath l) x ∧ C.faceValue (C.revPath l) = (C.faceValue l)⁻¹ := by
  refine ⟨⟨hl.1.reverse, fun e he => ?_⟩, walkValue_revPath _ fun e he =>
    C.faceCochain.crossing_mate e (by rw [(hl.2 e he).2.2]; exact RegionKind.noConfusion)
      (hl.2 e he).2.1⟩
  simp only [revPath, List.mem_reverse, List.mem_map] at he
  obtain ⟨d, hd, rfl⟩ := he
  obtain ⟨hd', hmark, hk⟩ := hl.2 d hd
  have hdm : S.mem d = false := by
    cases h : S.mem d
    · rfl
    · rw [S.kind_of_mem d h] at hk
      exact RegionKind.noConfusion hk
  have hold : S.IsOld d := ⟨hdm, hd', by rw [hk]; exact RegionKind.noConfusion⟩
  refine ⟨?_, by rw [mark_boundaryMate]; exact hmark, hC d hk⟩
  rw [hold.boundaryMate_eq, S.openMate_openMate]
  exact hdm

namespace IsProper

variable (hS : S.IsProper)
include hS

/-- The glued dart of an exit is an exit. -/
theorem isExit_glue {z : Fin C.size} (hz : S.IsExit z) : S.IsExit (C.glue z) :=
  ⟨(S.mem_glue z).trans hz.1, (hS.mem_openMate_glue z hz.1).trans hz.2⟩

/-- The old dart at an edge of the boundary of the surface is a lake. -/
theorem kind_openMate_exit {z : Fin C.size} (hz : S.IsExit z) :
    C.kind (S.openMate z) = .lake :=
  hS.kind_mate z hz.1 hz.2

/-- Across the boundary of the surface one comes to the old dart of the other copy. -/
theorem boundaryMate_exit {z : Fin C.size} (hz : S.IsExit z) :
    C.boundaryMate (S.openMate z) = S.openMate (C.glue z) := by
  rw [hS.boundaryMate_of_mem (by rw [hS.kind_openMate_exit hz]; exact RegionKind.noConfusion)
    (by rw [S.openMate_openMate]; exact hz.1), S.openMate_openMate]

/-- The boundary of the surface is unmarked in the complex. -/
theorem mark_exit {z : Fin C.size} (hz : S.IsExit z) : C.mark (S.openMate z) = false := by
  have e : C.mark (S.openMate z) = C.mark z := mark_eq_of_circleSetoid
    (circleSetoid_le_of_unglue (circleSetoid_boundaryMate (C := S.unglue) z))
  exact e.trans (hS.mark_rim z hz.1 hz.2)

/-- Old marks miss the surface and stay. -/
theorem of_mark {u : Fin C.size} (hu : C.mark u = true) :
    S.mem u = false ∧ S.mem (S.openMate u) = false ∧ S.unglue.mark u = true := by
  have hmate : C.mark (S.openMate u) = C.mark u := mark_eq_of_circleSetoid
    (circleSetoid_le_of_unglue (circleSetoid_boundaryMate (C := S.unglue) u))
  have hD : S.unglue.mark u = true := mark_unglue_of_mark _ hu
  have hkey : ∀ v, C.mark v = true → S.unglue.mark v = true → S.mem v = false := fun v hv hv' => by
    cases h : S.mem v
    · rfl
    cases h' : S.mem (S.openMate v)
    · rw [hS.mark_rim v h h'] at hv
      exact absurd hv Bool.false_ne_true
    · rw [hS.mark_inner v h h'] at hv'
      exact absurd hv' Bool.false_ne_true
  exact ⟨hkey u hu hD, hkey _ (hmate.trans hu) ((S.mark_openMate u).trans hD), hD⟩

/-- At a vertex the surface is left once. -/
theorem exit_unique {z z' : Fin C.size} (hz : S.IsExit z) (hz' : S.IsExit z')
    (h : S.openTurn.SameCycle z z') : z = z' := by
  have conv : ∀ {u v},
      Relation.EqvGen (fun x y => S.mem x = true ∧ S.mem y = true ∧ y = S.openTurn x) u v →
      Relation.EqvGen (fun x y => S.mem x = true ∧ S.mem y = true ∧ y = S.openTurn.symm x) u v := by
    intro u v huv
    induction huv with
    | rel a b hab =>
      exact .symm _ _ (.rel _ _ ⟨hab.2.1, hab.1, by rw [hab.2.2, Equiv.symm_apply_apply]⟩)
    | refl a => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  have hrun := conv (hS.one_run z z' hz.1 hz'.1 h)
  refine eq_of_run hrun hz.1 ?_ ?_ <;>
    simp [Equiv.symm_symm, S.mem_openTurn, hz.2, hz'.2]

/-- At a vertex the surface is entered once. -/
theorem entry_unique {w w' : Fin C.size} (hw : S.mem w = false) (hw₂ : S.mem (S.openMate w) = true)
    (hw' : S.mem w' = false) (hw'₂ : S.mem (S.openMate w') = true)
    (h : S.openTurn.SameCycle w w') : w = w' := by
  have h₁ : S.mem (S.openTurn w) = true := (S.mem_openTurn w).trans hw₂
  have h₂ : S.mem (S.openTurn w') = true := (S.mem_openTurn w').trans hw'₂
  refine S.openTurn.injective (eq_of_run (hS.one_run _ _ h₁ h₂ ?_) h₁ ?_ ?_)
  · exact (Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_left.2 h))
  · simp [hw]
  · simp [hw']

/-- After an exit come the lakes of one run, which are those corners round the vertex that are off
the surface. -/
theorem exists_run (hC : C.HasSeparateCaps) {z : Fin C.size} (hz : S.IsExit z) :
    ∃ n : ℕ, (∀ i ≤ n, S.mem ((S.openTurn ^ (i + 1)) z) = false ∧
        C.kind ((S.openTurn ^ (i + 1)) z) = .lake ∧
        (C.turn ^ i) (S.openTurn z) = (S.openTurn ^ (i + 1)) z) ∧
      (∀ i < n, S.mem (S.openMate ((S.openTurn ^ (i + 1)) z)) = false) ∧
      S.mem (S.openMate ((S.openTurn ^ (n + 1)) z)) = true ∧
      ∀ u, S.openTurn.SameCycle z u → S.mem u = false →
        ∃ i ≤ n, (S.openTurn ^ (i + 1)) z = u := by
  classical
  have hstep : ∀ i, S.openTurn ((S.openTurn ^ i) z) = (S.openTurn ^ (i + 1)) z := fun i => by
    rw [pow_succ', Perm.mul_apply]
  have hmate : ∀ i, S.mem (S.openMate ((S.openTurn ^ i) z)) =
      S.mem ((S.openTurn ^ (i + 1)) z) := fun i => by rw [← hstep, S.mem_openTurn]
  have hex : ∃ n, S.mem ((S.openTurn ^ (n + 2)) z) = true := by
    obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite S.openTurn)
    have h1 : S.mem ((S.openTurn ^ 1) z) = false := by
      rw [pow_one, S.mem_openTurn]; exact hz.2
    rcases Nat.lt_or_ge m 2 with h | h
    · rw [show m = 1 by omega] at hpow
      rw [hpow, Perm.one_apply, hz.1] at h1
      exact absurd h1.symm Bool.false_ne_true
    · exact ⟨m - 2, by rw [Nat.sub_add_cancel h, hpow, Perm.one_apply]; exact hz.1⟩
  refine ⟨Nat.find hex, ?_, fun i hi => ?_, (hmate _).trans (Nat.find_spec hex), ?_⟩
  · have hmem : ∀ i ≤ Nat.find hex, S.mem ((S.openTurn ^ (i + 1)) z) = false := fun i hi => by
      cases i with
      | zero => rw [zero_add, pow_one, S.mem_openTurn]; exact hz.2
      | succ i => exact Bool.not_eq_true _ ▸ Nat.find_min hex (show i < _ by omega)
    intro i hi
    refine ⟨hmem i hi, ?_⟩
    induction i with
    | zero =>
      refine ⟨?_, by simp⟩
      rw [zero_add, pow_one, S.openTurn_apply, next_apply, C.kind_next, hS.kind_openMate_exit hz]
    | succ i ih =>
      obtain ⟨hk, ht⟩ := ih (by omega)
      have hold : S.IsOld ((S.openTurn ^ (i + 1)) z) :=
        ⟨hmem i (by omega), (hmate _).trans (hmem (i + 1) hi),
          by rw [hk]; exact RegionKind.noConfusion⟩
      refine ⟨?_, by rw [pow_succ' C.turn, Perm.mul_apply, ht, hold.turn_eq, hstep]⟩
      rw [← hstep (i + 1), S.openTurn_apply, next_apply, C.kind_next, ← hold.boundaryMate_eq]
      exact hC _ hk
  · exact (hmate _).trans (Bool.not_eq_true _ ▸ Nat.find_min hex hi)
  · intro u hu hum
    obtain ⟨m, rfl⟩ := hu.exists_nat_pow_eq
    suffices ∀ m, S.mem ((S.openTurn ^ m) z) = true ∨
        ∃ i ≤ Nat.find hex, (S.openTurn ^ (i + 1)) z = (S.openTurn ^ m) z from
      (this m).resolve_left (by rw [hum]; exact Bool.false_ne_true)
    intro m
    induction m with
    | zero => exact Or.inl hz.1
    | succ m ih =>
      rcases ih with hm | ⟨i, hi, hiu⟩
      · cases hm' : S.mem ((S.openTurn ^ (m + 1)) z)
        · refine Or.inr ⟨0, Nat.zero_le _, ?_⟩
          have : S.IsExit ((S.openTurn ^ m) z) := ⟨hm, (hmate m).trans hm'⟩
          have e := hS.exit_unique hz this ⟨(m : ℕ), by simp⟩
          rw [← hstep m, ← e, zero_add, pow_one]
        · exact Or.inl rfl
      · rcases Nat.lt_or_ge i (Nat.find hex) with hlt | hge
        · exact Or.inr ⟨i + 1, hlt, by rw [← hstep, hiu, hstep]⟩
        · refine Or.inl ?_
          rw [← hstep m, ← hiu, hstep, show i = Nat.find hex by omega]
          exact Nat.find_spec hex

/-- At the mirrored vertex the surface is left and entered opposite to the entry and the exit. -/
theorem mirror_rim {z w : Fin C.size} (hz : S.IsExit z)
    (hw' : S.mem (S.openMate w) = true) (h : S.openTurn.SameCycle z w) :
    S.openTurn.SameCycle (mirrorDart z) (S.openMate (C.glue z)) ∧
      S.openTurn.SameCycle (mirrorDart z) (C.glue (S.openMate w)) := by
  refine ⟨(Perm.SameCycle.symm ⟨1, ?_⟩), ?_⟩
  · rw [zpow_one, S.openTurn_apply, S.openMate_openMate]
    rfl
  have hne : S.mem (S.openTurn w) = true := (S.mem_openTurn w).trans hw'
  have hrun := hS.one_run z (S.openTurn w) hz.1 hne (Perm.sameCycle_apply_right.2 h)
  have key : ∀ {u v}, Relation.EqvGen
      (fun x y => S.mem x = true ∧ S.mem y = true ∧ y = S.openTurn x) u v →
      S.openTurn.SameCycle (mirrorDart (C := C) u) (mirrorDart (C := C) v) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      obtain ⟨hu, hv, rfl⟩ := huv
      have hu' : S.mem (S.openMate u) = true := (S.mem_openTurn u).symm.trans hv
      refine Perm.SameCycle.symm ⟨1, ?_⟩
      rw [zpow_one, S.openTurn_apply u, S.mirrorDart_next hu', ← hS.mate_glue u hu hu',
        S.openTurn_apply, S.openMate_openMate]
      rfl
    | refl u => exact Perm.SameCycle.refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have := key hrun
  rw [S.openTurn_apply w, S.mirrorDart_next hw'] at this
  exact this

/-- Where a line of marks turns into the boundary of the surface, it leaves it. -/
theorem isExit_line {d x : Fin C.size} (hdx : S.unglue.Sector d x) (hxd : S.unglue.Sector x d)
    (hd : S.IsExit d) : S.mem x = false ∧ S.mem (S.openMate x) = true := by
  have hM : ∀ a ∈ ({d, x} : Set (Fin C.size)), ∃ b ∈ ({d, x} : Set (Fin C.size)),
      S.unglue.Sector a b := by
    rintro a (rfl | rfl)
    exacts [⟨x, Or.inr rfl, hdx⟩, ⟨d, Or.inl rfl, hxd⟩]
  obtain ⟨-, w, hw, hwm, hwn, hmw⟩ := hS.exists_exit_entry hd.1
    ((S.mem_openTurn d).trans hd.2) ⟨1, by simp⟩
  rcases mark_mem_of_sectors hM (Or.inl rfl) hw hmw with rfl | rfl
  · rw [hd.1] at hwm
    exact Bool.noConfusion hwm
  · exact ⟨hwm, hwn⟩

/-- Where a line of marks leaves the boundary of the surface, it came along it. -/
theorem isExit_line' {d x : Fin C.size} (hdx : S.unglue.Sector d x) (hxd : S.unglue.Sector x d)
    (hx : S.mem x = false) (hx' : S.mem (S.openMate x) = true) : S.IsExit d := by
  have hM : ∀ a ∈ ({d, x} : Set (Fin C.size)), ∃ b ∈ ({d, x} : Set (Fin C.size)),
      S.unglue.Sector a b := by
    rintro a (rfl | rfl)
    exacts [⟨x, Or.inr rfl, hdx⟩, ⟨d, Or.inl rfl, hxd⟩]
  obtain ⟨⟨z, hz, hzm, hzn, hmz⟩, -⟩ := hS.exists_exit_entry (y := S.openTurn x)
    ((S.mem_openTurn x).trans hx') hx (Perm.SameCycle.symm ⟨1, by simp⟩)
  rcases mark_mem_of_sectors hM (Or.inr rfl) (Perm.sameCycle_apply_left.1 hz) hmz with rfl | rfl
  · exact ⟨hzm, hzn⟩
  · rw [hx] at hzm
    exact Bool.noConfusion hzm

/-- The path beside the other copy at a vertex where only the boundary of the surface is marked. -/
theorem isRimShift_vertex (hC : C.HasSeparateCaps) {z w : Fin C.size}
    (hzw : S.unglue.Sector z w) (hwz : S.unglue.Sector w z) (hz : S.IsExit z) :
    S.IsRimShift hS z (S.openMate w)
      (S.unglue.faceCorner w * (S.unglue.faceCorner (S.openTurn z))⁻¹) := by
  obtain ⟨hw, hw'⟩ := hS.isExit_line hzw hwz hz
  have hwe : S.IsExit (S.openMate w) := ⟨hw', by rw [S.openMate_openMate]; exact hw⟩
  have hM : ∀ a ∈ ({z, w} : Set (Fin C.size)), ∃ b ∈ ({z, w} : Set (Fin C.size)),
      S.unglue.Sector a b := by
    rintro a (rfl | rfl)
    exacts [⟨w, Or.inr rfl, hzw⟩, ⟨z, Or.inl rfl, hwz⟩]
  have hcyc : S.openTurn.SameCycle z w := by
    obtain ⟨-, -, n, -, e, -⟩ := hzw
    exact ⟨(n : ℕ), by rw [zpow_natCast]; exact e⟩
  have hnone : {u | S.openTurn.SameCycle z u ∧ C.mark u = true} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun u ⟨hu, hum⟩ => ?_
    obtain ⟨h₁, h₂, h₃⟩ := hS.of_mark hum
    rcases mark_mem_of_sectors hM (Or.inl rfl) hu h₃ with rfl | rfl
    · rw [hz.1] at h₁
      exact Bool.noConfusion h₁
    · rw [hw'] at h₂
      exact Bool.noConfusion h₂
  have hnone' : ∀ u, S.openTurn.SameCycle (mirrorDart z) u → C.mark u = false := fun u hu => by
    cases hum : C.mark u
    · rfl
    have e := hS.rim_mark z hz.1 hz.2
    rw [hnone, Set.ncard_empty, eq_comm, Set.ncard_eq_zero] at e
    have hmem : u ∈ {v | S.openTurn.SameCycle (mirrorDart z) v ∧ C.mark v = true} := ⟨hu, hum⟩
    rw [e] at hmem
    exact absurd hmem (Set.notMem_empty u)
  obtain ⟨hA, he⟩ := hS.mirror_rim hz hw' hcyc
  set e₂ := C.glue (S.openMate w) with he₂
  have hexit₂ : S.IsExit e₂ := hS.isExit_glue hwe
  obtain ⟨n, hrun, hbefore, hlast, -⟩ := hS.exists_run hC hexit₂
  set T₂ := S.openTurn e₂ with hT₂
  have hcycle₂ : ∀ i, S.openTurn.SameCycle (mirrorDart z) ((S.openTurn ^ i) e₂) := fun i =>
    he.trans ⟨(i : ℕ), by simp⟩
  have hzg := hS.isExit_glue hz
  have hAe : (C.turn ^ n) T₂ = S.openMate (C.glue z) := by
    rw [(hrun n le_rfl).2.2]
    exact hS.entry_unique (hrun n le_rfl).1 hlast hzg.2
      (by rw [S.openMate_openMate]; exact hzg.1) ((hcycle₂ _).symm.trans hA)
  have hend : C.SameRegion T₂ (S.openMate e₂) := by
    refine Perm.SameCycle.symm ⟨1, ?_⟩
    rw [zpow_one]
    exact (S.openTurn_apply e₂).symm
  have hclear : S.IsClearPath T₂ (C.turnPath T₂ n) (S.openMate (C.glue z)) := by
    refine ⟨hAe ▸ isPath_turnPath T₂ n, fun u hu => ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_turnPath.1 hu
    rw [(hrun i hi.le).2.2]
    exact ⟨hbefore i hi, hnone' _ (hcycle₂ _), (hrun i hi.le).2.1⟩
  obtain ⟨hrev, hval⟩ := hclear.reverse hC
  refine ⟨C.revPath (C.turnPath T₂ n), ⟨hrev.1.congr_right hend, hrev.2⟩, ?_⟩
  rw [hval, show C.faceValue (C.turnPath T₂ n) =
    C.faceCorner T₂ * (C.faceCorner ((C.turn ^ n) T₂))⁻¹ from walkValue_turnPath _ _ _, hAe,
    map_mul, map_inv, hS.retract_faceCorner hw,
    hS.retract_faceCorner ((S.mem_openTurn z).trans hz.2)]
  have hval₁ : ∀ {u : Fin C.size}, S.IsExit u → C.faceValue [S.openMate u] =
      C.faceCorner (S.openTurn u) * (C.faceCorner (S.openMate (C.glue u)))⁻¹ := fun {u} hu => by
    have hu₂ := hS.isExit_glue hu
    have hk : C.kind (S.openMate (C.glue u)) ≠ .glued := by
      rw [hS.kind_openMate_exit hu₂]; exact RegionKind.noConfusion
    have hcm := C.faceCochain.crossing_mate _ hk (hS.mark_exit hu₂)
    rw [hS.boundaryMate_exit hu₂, C.glue_glue] at hcm
    have ht : C.turn (S.openMate (C.glue u)) = S.openTurn u := by
      rw [turn_apply, hS.boundaryMate_exit hu₂, C.glue_glue, S.openTurn_apply]
    rw [faceValue, walkValue_cons, walkValue_nil, mul_one, eq_inv_of_mul_eq_one_left hcm, crossing,
      ht, mul_inv_rev, inv_inv]
    rfl
  have hgw : S.openMate (C.glue (S.openMate w)) = S.openMate e₂ := rfl
  have hwmate : S.openMate (C.glue e₂) = w := by rw [he₂, C.glue_glue, S.openMate_openMate]
  rw [hgw, hval₁ hz, hval₁ hexit₂, hwmate, ← hT₂]
  simp only [mul_inv_rev, inv_inv]
  group

/-- A shift backwards. -/
theorem isRimShift_symm (hC : C.HasSeparateCaps) {z z' : Fin C.size} {b : S.unglue.FacePi}
    (hz : S.IsExit z) (hz' : S.IsExit z') (h : S.IsRimShift hS z z' b) :
    S.IsRimShift hS z' z b⁻¹ := by
  obtain ⟨p, hp, hv⟩ := h
  obtain ⟨hrev, hval⟩ := hp.reverse hC
  refine ⟨C.revPath p, hrev, ?_⟩
  have hinv : ∀ {u}, S.IsExit u →
      C.faceValue [S.openMate (C.glue u)] = (C.faceValue [S.openMate u])⁻¹ := fun {u} hu => by
    have hk : C.kind (S.openMate u) ≠ .glued := by
      rw [hS.kind_openMate_exit hu]; exact RegionKind.noConfusion
    have hcm := C.faceCochain.crossing_mate _ hk (hS.mark_exit hu)
    rw [hS.boundaryMate_exit hu] at hcm
    simp only [faceValue, walkValue_cons, walkValue_nil, mul_one]
    exact eq_inv_of_mul_eq_one_left hcm
  rw [map_inv, hval, inv_inv, hinv hz, ← inv_inj, hv, hinv hz']
  group

/-- The shift that does nothing. -/
theorem isRimShift_refl {z : Fin C.size} (hz : S.IsExit z) : S.IsRimShift hS z z 1 := by
  refine ⟨[], ⟨Perm.SameCycle.refl _ _, by simp⟩, ?_⟩
  have hk : C.kind (S.openMate z) ≠ .glued := by
    rw [hS.kind_openMate_exit hz]; exact RegionKind.noConfusion
  have hcm := C.faceCochain.crossing_mate _ hk (hS.mark_exit hz)
  rw [hS.boundaryMate_exit hz] at hcm
  rw [map_one, inv_one, faceValue_nil, mul_one]
  simp only [faceValue, walkValue_cons, walkValue_nil, mul_one]
  exact (mul_eq_one_comm.1 hcm).symm

/-- Shifts one after the other. -/
theorem isRimShift_trans {z z' z'' : Fin C.size} {b b' : S.unglue.FacePi} (hz' : S.IsExit z')
    (h : S.IsRimShift hS z z' b) (h' : S.IsRimShift hS z' z'' b') :
    S.IsRimShift hS z z'' (b' * b) := by
  obtain ⟨p, hp, hv⟩ := h
  obtain ⟨p', hp', hv'⟩ := h'
  refine ⟨p ++ p', ⟨hp.1.append hp'.1, fun e he =>
    (List.mem_append.1 he).elim (hp.2 e) (hp'.2 e)⟩, ?_⟩
  have hk : C.kind (S.openMate z') ≠ .glued := by
    rw [hS.kind_openMate_exit hz']; exact RegionKind.noConfusion
  have hcm := C.faceCochain.crossing_mate _ hk (hS.mark_exit hz')
  rw [hS.boundaryMate_exit hz'] at hcm
  have hc : C.faceValue [S.openMate (C.glue z')] * C.faceValue [S.openMate z'] = 1 := by
    simp only [faceValue, walkValue_cons, walkValue_nil, mul_one]
    exact hcm
  rw [map_mul, mul_inv_rev, hv, hv', faceValue_append]
  calc _ = C.faceValue [S.openMate z] * C.faceValue p *
        (C.faceValue [S.openMate (C.glue z')] * C.faceValue [S.openMate z']) * C.faceValue p' *
        C.faceValue [S.openMate (C.glue z'')] := by group
    _ = _ := by rw [hc]; group

/-- **Sliding along the boundary of the surface**: what stands on the boundary stays on it, and
the segment beside it is carried to the other copy. -/
theorem slide_rim (hC : C.HasSeparateCaps) {d d' : Fin S.unglue.size} {a b : S.unglue.FacePi}
    (h : S.unglue.Slide d a d' b) :
    (S.IsExit d ↔ S.IsExit d') ∧ (S.IsExit (S.openMate d) ↔ S.IsExit (S.openMate d')) ∧
      (S.IsExit d → S.IsRimShift hS d d' b) ∧
      (S.IsExit (S.openMate d) → S.IsRimShift hS (S.openMate d) (S.openMate d') a⁻¹) := by
  induction h with
  | refl d =>
    exact ⟨Iff.rfl, Iff.rfl, fun hd => hS.isRimShift_refl hd,
      fun hd => by rw [inv_one]; exact hS.isRimShift_refl hd⟩
  | @vertex d x hdx hxd hne =>
    change (S.IsExit d ↔ S.IsExit (S.openMate x)) ∧
      (S.IsExit (S.openMate d) ↔ S.IsExit (S.openMate (S.openMate x))) ∧
      (S.IsExit d → S.IsRimShift hS d (S.openMate x)
        (S.unglue.faceCorner x * (S.unglue.faceCorner (S.openTurn d))⁻¹)) ∧
      (S.IsExit (S.openMate d) → S.IsRimShift hS (S.openMate d) (S.openMate (S.openMate x))
        (S.unglue.faceCorner d * (S.unglue.faceCorner (S.openTurn x))⁻¹)⁻¹)
    have hiff : ∀ {u v}, S.unglue.Sector u v → S.unglue.Sector v u →
        (S.IsExit u ↔ S.IsExit (S.openMate v)) := fun {u v} huv hvu => by
      refine ⟨fun hu => ?_, fun hv => ?_⟩
      · obtain ⟨h₁, h₂⟩ := hS.isExit_line huv hvu hu
        exact ⟨h₂, by rw [S.openMate_openMate]; exact h₁⟩
      · refine hS.isExit_line' huv hvu ?_ hv.1
        rw [← S.openMate_openMate v]
        exact hv.2
    rw [S.openMate_openMate x]
    refine ⟨hiff hdx hxd, (hiff hxd hdx).symm, fun hd => hS.isRimShift_vertex hC hdx hxd hd,
      fun hd => ?_⟩
    have hx : S.IsExit x := (hiff hxd hdx).2 hd
    exact hS.isRimShift_symm hC hx hd (hS.isRimShift_vertex hC hxd hdx hx)
  | @reverse d d' a b _ ih =>
    change (S.IsExit (S.openMate d) ↔ S.IsExit (S.openMate d')) ∧
      (S.IsExit (S.openMate (S.openMate d)) ↔ S.IsExit (S.openMate (S.openMate d'))) ∧
      (S.IsExit (S.openMate d) → S.IsRimShift hS (S.openMate d) (S.openMate d') a⁻¹) ∧
      (S.IsExit (S.openMate (S.openMate d)) →
        S.IsRimShift hS (S.openMate (S.openMate d)) (S.openMate (S.openMate d')) b⁻¹⁻¹)
    rw [S.openMate_openMate, S.openMate_openMate, inv_inv]
    exact ⟨ih.2.1, ih.1, ih.2.2.2, ih.2.2.1⟩
  | symm _ ih =>
    refine ⟨ih.1.symm, ih.2.1.symm, fun hd => ?_, fun hd => ?_⟩
    · exact hS.isRimShift_symm hC (ih.1.2 hd) hd (ih.2.2.1 (ih.1.2 hd))
    · exact hS.isRimShift_symm hC (ih.2.1.2 hd) hd (ih.2.2.2 (ih.2.1.2 hd))
  | trans _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, ih.2.1.trans ih'.2.1, fun hd => ?_, fun hd => ?_⟩
    · exact hS.isRimShift_trans (ih.1.1 hd) (ih.2.2.1 hd) (ih'.2.2.1 (ih.1.1 hd))
    · rw [mul_inv_rev]
      exact hS.isRimShift_trans (ih.2.1.1 hd) (ih.2.2.2 hd) (ih'.2.2.2 (ih.2.1.1 hd))

end IsProper

end Sheets

end NormalSurfaces.Knottedness.PatternedComplex
