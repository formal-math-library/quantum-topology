/-
Useful after ungluing implies useful.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Forms
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Letters
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.RimVertex
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Stays

/-!
# Ungluing keeps uselessness

A walk that is null in the complex and crosses the marks at most three times is shifted step by
step off a proper surface: by Britton's lemma some stay in the open complex between two crossings
of the surface closes to a null walk with a path in the surface, so it is trivial there and can
pass beside the other copy. What is left misses the surface and is trivial by hypothesis.

## Main results

* `PatternedComplex.Sheets.IsProper.isPiUseful`: the open complex useful, so is the complex.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- Backwards twice is forwards. -/
theorem revPath_revPath (l : List (Fin C.size)) : C.revPath (C.revPath l) = l := by
  simp [revPath, List.map_reverse, Function.comp_def, boundaryMate_boundaryMate]

namespace Sheets

variable {S : C.Sheets}

/-- A lake off the boundary of the surface is old. -/
theorem isOld_of_lake {d : Fin C.size} (hk : C.kind d = .lake) (hv : S.IsVisit d = false) :
    S.IsOld d := by
  refine ⟨?_, hv, by rw [hk]; exact RegionKind.noConfusion⟩
  cases h : S.mem d
  · rfl
  · rw [S.kind_of_mem d h] at hk
    exact RegionKind.noConfusion hk

namespace IsProper

variable (hS : S.IsProper)
include hS

/-- A visit leads onto an exit and is marked in the open complex only. -/
theorem of_isVisit {a : Fin C.size} (hk : C.kind a = .lake) (hv : S.IsVisit a = true) :
    S.IsExit (S.openMate a) ∧ C.mark a = false ∧ S.unglue.mark a = true := by
  have ha : S.mem a = false := by
    cases h : S.mem a
    · rfl
    · rw [S.kind_of_mem a h] at hk
      exact RegionKind.noConfusion hk
  have he : S.IsExit (S.openMate a) := ⟨hv, by rw [S.openMate_openMate]; exact ha⟩
  refine ⟨he, S.openMate_openMate a ▸ hS.mark_exit he, ?_⟩
  rw [← S.mark_openMate]
  exact hS.mark_open he.1 he.2

/-- **A bypass from a vertex**: when the stay with one mark closes in the open complex to a
trivial walk, it passes beside the other copy. -/
theorem isBypass_of_isTrivialWalk (hC : C.HasSeparateCaps) {a m b : Fin C.size}
    {s₁ s₂ w : List (Fin C.size)} (hka : C.kind a = .lake) (hkb : C.kind b = .lake)
    (ha : S.IsVisit a = true) (hb : S.IsVisit b = true) (hm : S.IsOld m) (hmm : C.mark m = true)
    (hs₁ : ∀ e ∈ s₁, C.kind e = .lake ∧ C.mark e = false ∧ S.IsVisit e = false)
    (hs₂ : ∀ e ∈ s₂, C.kind e = .lake ∧ C.mark e = false ∧ S.IsVisit e = false)
    (hw : ∀ e ∈ w, S.unglue.mark e = false)
    (h : S.unglue.IsTrivialWalk (C.glue (S.openMate a) :: s₁ ++ m :: s₂ ++ b :: w)) :
    S.IsBypass a s₁ m s₂ b := by
  obtain ⟨hea, hma, -⟩ := hS.of_isVisit hka ha
  obtain ⟨heb, hmb, hDb⟩ := hS.of_isVisit hkb hb
  have hgx := hS.isExit_glue hea
  have hold : ∀ s : List (Fin C.size),
      (∀ e ∈ s, C.kind e = .lake ∧ C.mark e = false ∧ S.IsVisit e = false) →
      ∀ e ∈ s, S.IsOld e := fun s hs e he => isOld_of_lake (hs e he).1 (hs e he).2.2
  have hDs : ∀ s : List (Fin C.size),
      (∀ e ∈ s, C.kind e = .lake ∧ C.mark e = false ∧ S.IsVisit e = false) →
      ∀ e ∈ s, S.unglue.mark e = false := fun s hs e he =>
    ((hold s hs e he).mark_eq).trans (hs e he).2.1
  obtain ⟨y₀, y₁, y₂, a₀, b₀, a₁, b₁, a₂, b₂, hform⟩ :=
    IsTrivialWalk.tripod_form (C := S.unglue) (hS.mark_open hgx.1 hgx.2)
      (hm.mark_eq.trans hmm) hDb (hDs s₁ hs₁) (hDs s₂ hs₂) hw h
  rcases hform with ⟨h₀, h₁, h₂, hz₀, hz₁, hz₂, e₁, e₂⟩ | ⟨h₀, h₁, h₂, hz₀, hz₁, hz₂, e₁, e₂⟩
  · have hy₀ : S.IsExit y₀ := (hS.slide_rim hC h₀).1.1 hgx
    have hy₁ : S.IsOld y₁ := (hS.slide_of_isOld h₁).1.1 hm
    have hy₂ : S.mem y₂ = false := by
      have := ((hS.slide_rim hC h₂).2.1.1 heb).2
      rwa [S.openMate_openMate] at this
    refine hS.isBypass_of_tripod hC hea heb hm h₀ h₁ h₂ hz₀ hz₁ hz₂ ?_ ?_
    · have := congrArg hS.retract.hom e₁
      simp only [map_mul, map_inv] at this
      rw [hS.retract_faceValue (hold s₁ hs₁), hS.retract_faceCorner hy₁.1] at this
      exact this.trans (congrArg (· * _)
        (hS.retract_faceCorner ((S.mem_openTurn y₀).trans hy₀.2)))
    · have := congrArg hS.retract.hom e₂
      simp only [map_mul, map_inv] at this
      rw [hS.retract_faceValue (hold s₂ hs₂), hS.retract_faceCorner hy₂] at this
      refine this.trans (congrArg (· * _) ?_)
      exact (hS.retract_faceCorner ((S.mem_openTurn y₁).trans hy₁.2.1)).trans
        (congrArg C.faceCorner hy₁.turn_eq.symm)
  · have hy₀ : S.mem y₀ = false := by
      have := ((hS.slide_rim hC h₀).1.1 hgx).2
      rwa [show S.openMate (S.unglue.boundaryMate y₀) = y₀ from S.openMate_openMate y₀] at this
    have hy₁ : S.IsOld y₁ := isOld_openMate_iff.1 ((hS.slide_of_isOld h₁).1.1 hm)
    have hy₂ : S.IsExit y₂ := by
      have := (hS.slide_rim hC h₂).2.1.1 heb
      rwa [show S.openMate (S.unglue.boundaryMate y₂) = y₂ from S.openMate_openMate y₂] at this
    have hea' : C.boundaryMate a = S.openMate (C.glue (S.openMate a)) := by
      have := hS.boundaryMate_exit hea
      rwa [S.openMate_openMate] at this
    have heb' : C.boundaryMate b = S.openMate (C.glue (S.openMate b)) := by
      have := hS.boundaryMate_exit heb
      rwa [S.openMate_openMate] at this
    have hk : ∀ {d}, C.kind d = .lake → C.kind d ≠ .glued := fun h => by
      rw [h]; exact RegionKind.noConfusion
    have hrev : ∀ s : List (Fin C.size),
        (∀ e ∈ s, C.kind e = .lake ∧ C.mark e = false ∧ S.IsVisit e = false) →
        C.faceValue (C.revPath s) = (C.faceValue s)⁻¹ := fun s hs =>
      walkValue_revPath _ fun e he =>
        C.faceCochain.crossing_mate e (hk (hs e he).1) (hs e he).2.1
    have hby : S.IsBypass (C.boundaryMate b) (C.revPath s₂) (C.boundaryMate m) (C.revPath s₁)
        (C.boundaryMate a) := by
      have r₂ := h₂.reverse
      have r₁ := h₁.reverse
      have r₀ := h₀.reverse
      rw [boundaryMate_boundaryMate] at r₀ r₁ r₂
      refine hS.isBypass_of_tripod hC (a₀ := b₂⁻¹) (b₀ := a₂⁻¹) (a₁ := b₁⁻¹) (b₁ := a₁⁻¹)
        (a₂ := b₀⁻¹) (b₂ := a₀⁻¹) ?_ ?_ ?_ ?_ ?_ ?_ hz₁ hz₀ hz₂ ?_ ?_
      · rw [heb', S.openMate_openMate]
        exact hS.isExit_glue heb
      · rw [hea', S.openMate_openMate]
        exact hgx
      · rw [hm.boundaryMate_eq]
        exact hm.openMate
      · rw [heb', S.openMate_openMate, C.glue_glue]
        exact r₂
      · rw [hm.boundaryMate_eq]
        exact r₁
      · rw [hea']
        exact r₀
      · rw [map_inv, map_inv, hrev s₂ hs₂, ← hS.retract_faceValue (hold s₂ hs₂), ← mul_inv_rev,
          ← mul_inv_rev, ← map_mul, ← map_mul, ← mul_assoc, e₂, map_mul, map_inv,
          hS.retract_faceCorner hy₁.1, mul_inv_rev, inv_inv]
        exact congrArg (· * _) (hS.retract_faceCorner ((S.mem_openTurn y₂).trans hy₂.2))
      · rw [map_inv, map_inv, hrev s₁ hs₁, ← hS.retract_faceValue (hold s₁ hs₁), ← mul_inv_rev,
          ← mul_inv_rev, ← map_mul, ← map_mul, ← mul_assoc, e₁, map_mul, map_inv,
          hS.retract_faceCorner hy₀, mul_inv_rev, inv_inv]
        refine congrArg (· * _) ?_
        exact (hS.retract_faceCorner ((S.mem_openTurn y₁).trans hy₁.2.1)).trans
          (congrArg C.faceCorner hy₁.turn_eq.symm)
    have hrk : ∀ s : List (Fin C.size),
        (∀ e ∈ s, C.kind e = .lake ∧ C.mark e = false ∧ S.IsVisit e = false) →
        ∀ e ∈ C.revPath s, C.kind e = .lake ∧ C.mark e = false := fun s hs e he => by
      simp only [revPath, List.mem_reverse, List.mem_map] at he
      obtain ⟨u, hu, rfl⟩ := he
      exact ⟨hC u (hs u hu).1, by rw [mark_boundaryMate]; exact (hs u hu).2.1⟩
    have := hby.reverse hC ⟨hC b hkb, by rw [mark_boundaryMate]; exact hmb⟩
      ⟨hC a hka, by rw [mark_boundaryMate]; exact hma⟩ (hrk s₂ hs₂) (hrk s₁ hs₁)
    simpa [revPath_revPath, boundaryMate_boundaryMate] using this

/-- **Passing beside the other copy**: a stay with at most one mark that closes with a path in the
surface to a trivial walk of the open complex shifts to a path that misses the surface. -/
theorem exists_shift (hC : C.HasSeparateCaps) {a b : Fin C.size} {s w : List (Fin C.size)}
    (hka : C.kind a = .lake) (hkb : C.kind b = .lake) (ha : S.IsVisit a = true)
    (hb : S.IsVisit b = true) (hs : ∀ e ∈ s, C.kind e = .lake ∧ S.IsVisit e = false)
    (hcount : s.countP C.mark ≤ 1) (hw : ∀ e ∈ w, S.unglue.mark e = false)
    (h : S.unglue.IsTrivialWalk (C.glue (S.openMate a) :: s ++ b :: w)) :
    ∃ p, C.IsPath a p (C.boundaryMate b) ∧ C.Shift 1 (a :: s ++ [b]) p 1 ∧
      ∀ e ∈ p, C.kind e = .lake ∧ S.IsVisit e = false := by
  obtain ⟨hea, hma, -⟩ := hS.of_isVisit hka ha
  obtain ⟨heb, hmb, hDb⟩ := hS.of_isVisit hkb hb
  have hgx := hS.isExit_glue hea
  by_cases hunm : ∀ e ∈ s, C.mark e = false
  · have hold : ∀ e ∈ s, S.IsOld e := fun e he => isOld_of_lake (hs e he).1 (hs e he).2
    obtain ⟨α, β, hsl, hβ⟩ := IsTrivialWalk.line_form (C := S.unglue) (hS.mark_open hgx.1 hgx.2)
      hDb (fun e he => ((hold e he).mark_eq).trans (hunm e he)) hw h
    obtain ⟨p, hp, hv⟩ := (hS.slide_rim hC hsl).2.2.1 hgx
    have hp' : S.IsClearPath a p (C.boundaryMate b) := by
      rw [C.glue_glue, S.openMate_openMate] at hp
      have heb' := hS.boundaryMate_exit heb
      rw [S.openMate_openMate] at heb'
      rw [heb']
      exact hp
    refine ⟨p, hp'.1, .segment (by simpa [or_imp, forall_and] using ⟨hma, hunm, hmb⟩)
      (fun e he => (hp'.2 e he).2.1) ?_, fun e he => ⟨(hp'.2 e he).2.2, (hp'.2 e he).1⟩⟩
    have hsv : C.faceValue s = (hS.retract.hom β)⁻¹ := by
      rw [← hS.retract_faceValue hold]
      exact eq_inv_of_mul_eq_one_right (by rw [← map_mul, hβ, map_one])
    have hk : ∀ {d}, C.kind d = .lake → C.kind d ≠ .glued := fun h => by
      rw [h]; exact RegionKind.noConfusion
    have hea' := hS.boundaryMate_exit hea
    rw [S.openMate_openMate] at hea'
    have heb' := hS.boundaryMate_exit heb
    rw [S.openMate_openMate] at heb'
    change _ = C.faceValue [S.openMate (C.glue (S.openMate a))] * C.faceValue p *
      C.faceValue [S.openMate (C.glue (S.openMate b))] at hv
    rw [← hea', ← heb', faceValue_single_boundaryMate (hk hka) hma,
      faceValue_single_boundaryMate (hk hkb) hmb] at hv
    rw [List.cons_append, faceValue_cons, faceValue_append, hsv, hv]
    group
  · push Not at hunm
    obtain ⟨m, hms, hmm⟩ := hunm
    rw [Ne, Bool.not_eq_false] at hmm
    obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hms
    simp only [List.countP_append, List.countP_cons, hmm, ↓reduceIte] at hcount
    have h₁ : ∀ e ∈ s₁, C.mark e = false := fun e he => by
      cases h : C.mark e
      · rfl
      · have : 0 < s₁.countP C.mark := List.countP_pos_iff.2 ⟨e, he, h⟩
        omega
    have h₂ : ∀ e ∈ s₂, C.mark e = false := fun e he => by
      cases h : C.mark e
      · rfl
      · have : 0 < s₂.countP C.mark := List.countP_pos_iff.2 ⟨e, he, h⟩
        omega
    simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq] at hs
    obtain ⟨⟨hk₁, hkm, hk₂⟩, hv₁, hvm, hv₂⟩ := hs
    obtain ⟨σ, τ, M, A, B, hsl, hM, hkM, hvM, hA, hB, hAv, hBv⟩ :=
      hS.isBypass_of_isTrivialWalk hC hka hkb ha hb (isOld_of_lake hkm hvm) hmm
        (fun e he => ⟨hk₁ e he, h₁ e he, hv₁ e he⟩) (fun e he => ⟨hk₂ e he, h₂ e he, hv₂ e he⟩) hw
        (by simpa using h)
    refine ⟨A ++ M :: B, hA.1.append ⟨Perm.SameCycle.refl _ _, hB.1⟩, ?_, ?_⟩
    · have e : a :: (s₁ ++ m :: s₂) ++ [b] = (a :: s₁) ++ m :: (s₂ ++ [b]) := by simp
      rw [e]
      refine .crossing (by simpa using ⟨hma, h₁⟩) (fun e he => (hA.2 e he).2.1) hmm hM hsl
        (by rw [one_mul, faceValue_cons, hAv]) (.segment ?_ (fun e he => (hB.2 e he).2.1) ?_)
      · simpa [or_imp, forall_and] using ⟨h₂, hmb⟩
      · rw [faceValue_append, ← mul_assoc, hBv, mul_one]
    · simp only [List.mem_append, List.mem_cons]
      rintro e (he | rfl | he)
      exacts [⟨(hA.2 e he).2.2, (hA.2 e he).1⟩, ⟨hkM, hvM⟩, ⟨(hB.2 e he).2.2, (hB.2 e he).1⟩]

omit hS in
/-- A walk may be begun so that no stay but the last holds two marks. -/
theorem exists_rotate_visit {l : List (Fin C.size)}
    (hmark : ∀ d ∈ l, S.IsVisit d = true → C.mark d = false) (h3 : l.countP C.mark ≤ 3) :
    ∃ n, ∀ P a s b T, l.rotate n = P ++ a :: s ++ b :: T → S.IsVisit b = true →
      (∀ e ∈ s, S.IsVisit e = false) → s.countP C.mark ≤ 1 := by
  by_cases hbad : ∃ k P a s b T, l.rotate k = P ++ a :: s ++ b :: T ∧ S.IsVisit b = true ∧
      (∀ e ∈ s, S.IsVisit e = false) ∧ 2 ≤ s.countP C.mark
  · obtain ⟨k, P, a, s, b, T, hk, hb, hs, h2⟩ := hbad
    refine ⟨k + (P ++ a :: s).length, fun P' a' s' b' T' h hb' _ => ?_⟩
    rw [← List.rotate_rotate, hk, List.rotate_append_length_eq] at h
    have e₁ : ((b :: T ++ P ++ [a]) ++ s) = (P' ++ a' :: s') ++ b' :: T' := by
      rw [← h]; simp
    rcases List.append_eq_append_iff.1 e₁ with ⟨x, hx, hsx⟩ | ⟨x, hx, hsx⟩
    · rw [hs b' (by rw [hsx]; simp)] at hb'
      exact Bool.noConfusion hb'
    · have hT : s.countP C.mark ≤ (b' :: T').countP C.mark := by
        rw [hsx, List.countP_append]; omega
      have hmem : b' ∈ l.rotate k := by
        rw [hk, ← List.mem_rotate (n := (P ++ a :: s).length), List.rotate_append_length_eq, h]
        simp
      have hb'm : C.mark b' = false := hmark b' (List.mem_rotate.1 hmem) hb'
      have hall := congrArg (List.countP C.mark) e₁
      rw [← (List.rotate_perm l k).countP_eq, hk] at h3
      simp only [List.countP_append, List.countP_cons, List.countP_nil, hb'm, Bool.false_eq_true,
        ↓reduceIte] at hall hT h3
      omega
  · push Not at hbad
    exact ⟨0, fun P a s b T h hb hs => Nat.le_of_lt_succ (hbad 0 P a s b T h hb hs)⟩

omit hS in
/-- A walk begun elsewhere has trivial value too. -/
private theorem piValue_rotate_eq_one {l : List (Fin C.size)} (n : ℕ) (hv : C.piValue l = 1) :
    C.piValue (l.rotate n) = 1 := by
  rcases eq_or_ne l [] with rfl | hlne
  · simp [piValue]
  rw [← List.rotate_mod, List.rotate_eq_drop_append_take (Nat.mod_lt _
    (List.length_pos_of_ne_nil hlne)).le, piValue_append]
  rw [← List.take_append_drop (n % l.length) l, piValue_append] at hv
  exact mul_eq_one_comm.1 hv

omit hS in
/-- A list with a visit has a stay. -/
private theorem stays_snd_ne_nil {L : List (Fin C.size)} {d : Fin C.size} (hd : d ∈ L)
    (hdv : S.IsVisit d = true) : (S.stays L).2 ≠ [] := fun he => by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hd
  clear hd
  induction L₁ with
  | nil => simp [stays, hdv] at he
  | cons z L₁ ih =>
    rw [List.cons_append, stays] at he
    cases hz : S.IsVisit z <;> simp [hz] at he
    exact ih he

/-- One round of shifting off the surface. -/
theorem exists_fewer_visits (hC : C.HasSeparateCaps) (hD : S.unglue.IsPiUseful)
    {l : List (Fin C.size)} (hl : C.IsWalk l) (h3 : l.countP C.mark ≤ 3) (hv : C.piValue l = 1)
    (hvis : ∃ d ∈ l, S.IsVisit d = true) :
    ∃ n l', C.IsWalk l' ∧ C.Shift 1 (l.rotate n) l' 1 ∧
      l'.countP S.IsVisit < l.countP S.IsVisit := by
  have hk : ∀ d ∈ l, C.kind d = .lake := hl.1
  obtain ⟨n, hn⟩ := exists_rotate_visit (S := S)
    (fun d hd hdv => (hS.of_isVisit (hk d hd) hdv).2.1) h3
  obtain ⟨H, i, of, g, c, hof, hc, hpinch⟩ := hS.exists_lift hD
  set L := l.rotate n with hL
  have hLk : ∀ d ∈ L, C.kind d = .lake := fun d hd => hk d (List.mem_rotate.1 hd)
  have hne : ∀ d ∈ L, C.kind d ≠ .glued := fun d hd => by
    rw [hLk d hd]; exact RegionKind.noConfusion
  have hLv : C.piValue L = 1 := piValue_rotate_eq_one n hv
  have hstays : (S.stays L).2 ≠ [] := by
    obtain ⟨d, hd, hdv⟩ := hvis
    exact stays_snd_ne_nil (List.mem_rotate.2 hd) hdv
  have hval : of (S.stays L).1 * ((S.stays L).2.map fun x => g x.1 * of x.2).prod ∈ of.range := by
    rw [← walkValue_eq_stays hc hne, ← c.hom_walkValue]
    change c.hom (C.piValue L) ∈ _
    rw [hLv, map_one]
    exact one_mem _
  obtain ⟨p, e, h, e', k, q, w, hpq, hw, hh⟩ :=
    hpinch _ _ hstays mem_of_mem_stays hval
  obtain ⟨P, a, s, b, T, hLeq, ha, hb, hs, rfl, rfl, rfl⟩ := exists_of_stays_pair hpq
  have hcount := hn P a s b T hLeq hb hs
  have hLk' := hLk
  rw [hLeq] at hLk'
  simp only [List.cons_append, List.append_assoc, List.mem_append, List.mem_cons, or_imp,
    forall_and, forall_eq] at hLk'
  obtain ⟨hkP, hka, hks, hkb, hkT⟩ := hLk'
  obtain ⟨hea, -, hDa⟩ := hS.of_isVisit hka ha
  obtain ⟨heb, -, hDb⟩ := hS.of_isVisit hkb hb
  have hgx := hS.isExit_glue hea
  -- the closed walk in the open complex
  have hLw : C.IsWalk L := hl.rotate n
  obtain ⟨x, hx⟩ := (isWalk_iff.1 hLw).2.resolve_left (by rw [hLeq]; simp)
  rw [hLeq, List.append_assoc] at hx
  obtain ⟨z, hzP, hz⟩ := isPath_append.1 hx
  rw [show (a :: s) ++ b :: T = ((a :: s) ++ [b]) ++ T by simp] at hz
  obtain ⟨y, hzy, hyT⟩ := isPath_append.1 hz
  obtain ⟨hza, hrest⟩ := hzy
  obtain ⟨u, hsu, hub, hby⟩ := isPath_append.1 hrest
  have hold : ∀ d ∈ s, S.IsOld d := fun d hd => isOld_of_lake (hks d hd) (hs d hd)
  have hea' := hS.boundaryMate_exit hea
  rw [S.openMate_openMate] at hea'
  set W := C.glue (S.openMate a) :: s ++ b :: S.unglue.revPath w with hW
  have hwrev := hw.reverse
  have hWpath : S.unglue.IsPath (C.glue (S.openMate a)) W (C.glue (S.openMate a)) := by
    refine ⟨Perm.SameCycle.refl _ _, ?_⟩
    change S.unglue.IsPath (S.openMate (C.glue (S.openMate a))) (s ++ b :: S.unglue.revPath w) _
    rw [← hea']
    exact IsPath.append (isPath_unglue hold hsu) ⟨hub, hwrev.1⟩
  have hwm : ∀ d ∈ S.unglue.revPath w, S.unglue.mark d = false := fun d hd =>
    hS.mark_inner d (hwrev.2 d hd).1 (hwrev.2 d hd).2
  have hmem : S.mem a = false ∧ S.mem b = false := by
    constructor <;>
    · cases h : S.mem _
      · rfl
      · first
          | rw [S.kind_of_mem a h] at hka; exact RegionKind.noConfusion hka
          | rw [S.kind_of_mem b h] at hkb; exact RegionKind.noConfusion hkb
  have hWwalk : S.unglue.IsWalk W := by
    refine isWalk_iff.2 ⟨fun d hd => ?_, Or.inr ⟨_, hWpath⟩⟩
    simp only [hW, List.cons_append, List.mem_cons, List.mem_append] at hd
    rcases hd with rfl | hd | rfl | hd
    · exact S.kind_of_mem_unglue hgx.1
    · exact (S.kind_of_not_mem (hold d hd).1).trans (hks d hd)
    · exact (S.kind_of_not_mem hmem.2).trans hkb
    · exact S.kind_of_mem_unglue (hwrev.2 d hd).1
  have hWv : S.unglue.piValue W = 1 := by
    have e₁ : W = (C.glue (S.openMate a) :: s ++ [b]) ++ S.unglue.revPath w := by simp [hW]
    rw [e₁, piValue_append, hh, ← piOfFace_faceValue (S.unglue.revPath w),
      hS.faceValue_revPath hw, map_inv, piOfFace_faceValue, mul_inv_cancel]
  have hWm : W.countP S.unglue.mark ≤ 3 := by
    have h₁ : s.countP S.unglue.mark = s.countP C.mark :=
      List.countP_congr fun d hd => by rw [(hold d hd).mark_eq]
    have h₂ : (S.unglue.revPath w).countP S.unglue.mark = 0 :=
      List.countP_eq_zero.2 fun d hd => by rw [hwm d hd]; exact Bool.false_ne_true
    have h₀ := hS.mark_open hgx.1 hgx.2
    rw [hW, List.cons_append, List.countP_cons, List.countP_append, List.countP_cons, h₁, h₂,
      h₀, hDb, if_pos rfl]
    omega
  obtain ⟨seg, hseg, hshift, hsegk⟩ := hS.exists_shift hC hka hkb ha hb
    (fun d hd => ⟨hks d hd, hs d hd⟩) hcount hwm (hD W hWwalk hWm hWv)
  refine ⟨n, P ++ seg ++ T, ?_, ?_, ?_⟩
  · refine isWalk_iff.2 ⟨fun d hd => ?_, Or.inr ⟨x, ?_⟩⟩
    · simp only [List.mem_append] at hd
      rcases hd with (hd | hd) | hd
      exacts [hkP d hd, (hsegk d hd).1, hkT d hd]
    · exact (hzP.append ((hseg.congr_left hza).congr_right hby)).append hyT
  · rw [← hL, hLeq, show P ++ a :: s ++ b :: T = P ++ ((a :: s) ++ [b]) ++ T by simp]
    exact ((Shift.refl P).append hshift).append (Shift.refl T)
  · have hseg0 : seg.countP S.IsVisit = 0 :=
      List.countP_eq_zero.2 fun d hd => by rw [(hsegk d hd).2]; exact Bool.false_ne_true
    rw [← (List.rotate_perm l n).countP_eq S.IsVisit, ← hL, hLeq]
    simp only [List.countP_append, List.countP_cons, hseg0, ha, hb, ↓reduceIte]
    omega

/-- **Ungluing keeps uselessness**: if the complex cut open along a proper surface is useful, so
is the complex. -/
theorem isPiUseful (hC : C.HasSeparateCaps) (hD : S.unglue.IsPiUseful) : C.IsPiUseful := by
  intro l
  induction hN : l.countP S.IsVisit using Nat.strong_induction_on generalizing l with
  | _ N ih =>
    intro hl h3 hv
    by_cases hvis : ∃ d ∈ l, S.IsVisit d = true
    · obtain ⟨n, l', hl', hshift, hlt⟩ := hS.exists_fewer_visits hC hD hl h3 hv hvis
      have hk : ∀ d ∈ l.rotate n, C.kind d ≠ .glued := fun d hd => by
        rw [hl.1 d (List.mem_rotate.1 hd)]; exact RegionKind.noConfusion
      have hLv : C.piValue (l.rotate n) = 1 := by
        rcases eq_or_ne l [] with rfl | hlne
        · simp [piValue]
        rw [← List.rotate_mod, List.rotate_eq_drop_append_take (Nat.mod_lt _
          (List.length_pos_of_ne_nil hlne)).le, piValue_append]
        rw [← List.take_append_drop (n % l.length) l, piValue_append] at hv
        exact mul_eq_one_comm.1 hv
      have hv' : C.piValue l' = 1 := by
        have := hshift.piValue_eq hk
        rw [map_one, one_mul, mul_one, hLv] at this
        exact this.symm
      have h3' : l'.countP C.mark ≤ 3 := by
        rw [← hshift.countP_eq, (List.rotate_perm l n).countP_eq]
        exact h3
      exact IsTrivialWalk.of_rotate
        (hshift.isTrivialWalk (ih _ (hN ▸ hlt) l' rfl hl' h3' hv'))
    · push Not at hvis
      have hnv : ∀ d ∈ l, S.IsVisit d = false := fun d hd => Bool.not_eq_true _ ▸ hvis d hd
      have hold : ∀ d ∈ l, S.IsOld d := fun d hd => isOld_of_lake (hl.1 d hd) (hnv d hd)
      refine hS.isTrivialWalk_of_isOld hold (hD l ?_ ?_ ?_)
      · obtain ⟨hk, hp⟩ := isWalk_iff.1 hl
        exact isWalk_iff.2 ⟨fun d hd => (S.kind_of_not_mem (hold d hd).1).trans (hk d hd),
          hp.imp id fun ⟨x, hx⟩ => ⟨x, isPath_unglue hold hx⟩⟩
      · exact le_of_eq_of_le
          (List.countP_congr fun d hd => by rw [(hold d hd).mark_eq]) h3
      · obtain ⟨H, i, of, g, c, hof, hc, -⟩ := hS.exists_lift hD
        have hne : ∀ d ∈ l, C.kind d ≠ .glued := fun d hd => (hold d hd).2.2
        have := walkValue_eq_stays hc hne
        rw [stays_of_no_visit hnv, ← c.hom_walkValue, show C.walkValue C.piCochain.corner l = 1
          from hv, map_one] at this
        simp only [List.map_nil, List.prod_nil, mul_one] at this
        exact hof (this.symm.trans (map_one of).symm)

end IsProper

end Sheets

end NormalSurfaces.Knottedness.PatternedComplex
