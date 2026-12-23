import Canon.Lemmas.WFoam.SKTG.Isotopy.Sweep
import Mathlib.Data.Countable.Defs

/-!
# A crossing moved along an edge

A piece that passes over or under everything crosses an edge of a plane diagram on one side of a
part of the diagram that this edge enters once and leaves once. It can be moved to the other side.

## Main definitions

* `WFoamB.SKTG.pass`: the diagram with the piece.

## Main results

* `WFoamB.SKTG.isotopic_pass`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

variable {s s' : ℕ → Bool} {κ c c' : ℕ} {D d d' : Diagram Bool} {up : Bool} {p q : Port}

/-- The diagram `D` whose gap is filled by a piece that crosses one other piece, at the place `q`,
over it when `up` holds and under it otherwise. The crossing has the name `c`. -/
def pass (κ : ℕ) (up : Bool) (c : ℕ) (q : Port) (D : Diagram Bool) : Diagram Bool :=
  weave κ (fun r => if r = q then [legMark up c] else []) [pieceMark up c] D

/-- The crossing may be put next to either end of the piece that is crossed. -/
theorem relisted_pass (h : IsOpen D) (q : Port) :
    Relisted (pass κ up c q D) (pass κ up c (across D q) D) := by
  refine relisted_weave fun l hl => ?_
  obtain ⟨h1, h2, h3⟩ := h.across hl
  have e1 : l.1 = across D q ↔ l.2 = q :=
    ⟨fun e => by rw [← h1, e, h.across_across], fun e => by rw [← h2, e]⟩
  have e2 : l.2 = across D q ↔ l.1 = q :=
    ⟨fun e => by rw [← h2, e, h.across_across], fun e => by rw [← h1, e]⟩
  simp only [e1, e2]
  by_cases k1 : l.1 = q
  · have k2 : l.2 ≠ q := fun e => h3 (k1.trans e.symm)
    rw [if_pos k1, if_neg k2]
    rfl
  · rw [if_neg k1]
    split_ifs <;> rfl

theorem leads_congr (h : ∀ k ∈ names d, s k = s' k) (h' : ∀ k ∈ names d', s k = s' k)
    (H : Leads s d d') : Leads s' d d' := by
  intro f e hf he
  obtain ⟨f', e', hf', he', h1⟩ := H f e
    ⟨hf.valid, hf.relabel_eq, hf.injOn, fun k hk => (hf.sgn_eq k hk).trans (h k hk).symm⟩ he
  exact ⟨f', e', ⟨hf'.valid, hf'.relabel_eq, hf'.injOn,
    fun k hk => (hf'.sgn_eq k hk).trans (h' k hk)⟩, he', h1⟩

theorem mem_names_pass {k : ℕ} (h : k ∈ names (pass κ up c q D)) : k = c ∨ k ∈ names D := by
  have key : ∀ z ∈ (pass κ up c q D).marks, z.chord = some k → k = c ∨ k ∈ names D := by
    intro z hz hk
    rcases mem_weave hz with ⟨hz, hw, -⟩ | hz | ⟨r, hz⟩
    · exact Or.inr (mem_names hz hk)
    · rw [List.mem_singleton.1 hz, chord_pieceMark] at hk
      exact Or.inl (Option.some.inj hk).symm
    · split_ifs at hz
      · rw [List.mem_singleton.1 hz, chord_legMark] at hk
        exact Or.inl (Option.some.inj hk).symm
      · exact absurd hz List.not_mem_nil
  exact h.elim (fun h => key _ h rfl) fun h => key _ h rfl

/-- The crossing may get another name. -/
theorem leads_pass_rename (hc : c ∉ names D) (hc' : c' ∉ names D) (hs : s c' = s c) :
    Leads s (pass κ up c q D) (pass κ up c' q D) := by
  set g : ℕ → ℕ := fun k => if k = c then c' else k with hg
  have hgc : g c = c' := if_pos rfl
  have hgk : ∀ k ∈ names D, g k = k := fun k hk => if_neg fun e : k = c => hc (e ▸ hk)
  refine (leads_rename (g := g) (fun k hk k' hk' e => ?_) fun k hk => ?_).trans ?_
  · rcases mem_names_pass hk with h1 | h1 <;> rcases mem_names_pass hk' with h2 | h2
    · rw [h1, h2]
    · rw [h1, hgc, hgk _ h2] at e
      exact absurd (e.symm ▸ h2) hc'
    · rw [h2, hgc, hgk _ h1] at e
      exact absurd (e ▸ h1) hc'
    · rwa [hgk _ h1, hgk _ h2] at e
  · rcases mem_names_pass hk with h1 | h1
    · rw [h1, hgc, hs]
    · rw [hgk _ h1]
  · rw [pass, mapMarks_weave fun z hz _ _ => ?_]
    · have e1 : (fun r => (if r = q then [legMark up c] else []).map (Mark.map g)) = fun r =>
          if r = q then [legMark up c'] else [] := by
        funext r
        split_ifs <;> simp [map_legMark, hgc]
      rw [e1, List.map_singleton, map_pieceMark, hgc]
      exact Leads.refl _ _
    · rcases mark_cases hz with ⟨k, hk, rfl | rfl⟩ | rfl
      exacts [congrArg Mark.over (hgk k hk), congrArg Mark.under (hgk k hk), rfl]

theorem lay_singleton (h : IsOpen D) {b : Bool} {nm : Port → ℕ} (p : Port) :
    lay κ up b nm [p] D = pass κ up (nm p) (across D p) D := by
  have e : near up nm [p] D = fun r => if r = across D p then [legMark up (nm p)] else [] := by
    funext r
    have k : across D r ∈ [p] ↔ r = across D p :=
      List.mem_singleton.trans ⟨fun e => by rw [← e, h.across_across], fun e => by
        rw [e, h.across_across]⟩
    unfold near
    simp only [k]
    split_ifs with h1
    · rw [h1, h.across_across]
    · rfl
  unfold lay pass
  rw [e]
  cases b <;> rfl

/-- **The crossing is moved to the other side of a part of the diagram.** The part `N` is joined to
the rest at the places `p` and `q`, or falls apart; then the piece can be moved off the edge. -/
theorem leads_pass (hO : IsOpen D) (hw : Mark.wen ∈ D.marks) (hc : c ∉ names D)
    {N : Finset (ℕ ⊕ ℕ ⊕ Unit)} (hN : ∀ ν ∈ N, IsFull κ D ν) (hp : IsPlace D p)
    (hpq : leaves D q = !leaves D p) (h₀ : point p ∉ N) (h₁ : point q ∉ N)
    (H : ∀ f : Port → FreeGroup Port, (∀ r, f (across D r) = (f r)⁻¹) →
      (∀ r, point r ∈ N → ((r :: aroundPort s r).map f).prod = 1) → f p * f q = 1) :
    Leads s (pass κ up c p D) (pass κ up c q D) ∨
      Leads s (pass κ up c p D) (weave κ (fun _ => []) [] D) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ k ∈ names D, k < M := by
    refine ⟨((D.marks.filterMap Mark.chord).map (· + 1)).sum, fun k hk => ?_⟩
    obtain ⟨z, hz, e⟩ : ∃ z ∈ D.marks, z.chord = some k :=
      hk.elim (fun h => ⟨_, h, rfl⟩) fun h => ⟨_, h, rfl⟩
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map.2 ⟨k, List.mem_filterMap.2 ⟨z, hz, e⟩, rfl⟩)
  have : Countable Port :=
    inferInstanceAs (Countable ((((ℕ ⊕ ℕ) ⊕ Unit) × Bool) ⊕ ℕ ⊕ (ℕ × Leg) ⊕ ℕ))
  obtain ⟨g, hg⟩ := exists_injective_nat Port
  -- the names of the crossings of the piece, and their signs
  set nm : Port → ℕ := fun r => M + c + 1 + g r with hnm
  have hnm1 : nm.Injective := fun a b e => hg (Nat.add_left_cancel e)
  have hnmM : ∀ r, M + c < nm r := fun r => by simp only [hnm]; omega
  have hnmD : ∀ r, nm r ∉ names D := fun r h => by have := hM _ h; have := hnmM r; omega
  set b : Bool := (leaves D (across D p) == up) == s c with hb
  set s' : ℕ → Bool := Function.extend nm (fun r => (leaves D r == up) == b) s with hs'
  have hs1 : ∀ r, s' (nm r) = ((leaves D r == up) == b) := fun r => hnm1.extend_apply _ _ r
  have hs2 : ∀ k, k ≤ M + c → s' k = s k := fun k hk =>
    Function.extend_apply' _ _ _ fun ⟨r, e⟩ => by
    have := hnmM r
    omega
  have hs3 : ∀ r, r = c ∨ r ∈ names D → s' r = s r := fun r hr => hs2 r (by
    rcases hr with rfl | hr
    · omega
    · have := hM _ hr; omega)
  have hn : IsNaming s' up b nm D := ⟨hO, hw, hnm1, hnmD, hs1⟩
  have hpq' : leaves D q = leaves D (across D p) := by rw [hO.leaves_across hp, hpq]
  have hsc : ∀ r, leaves D r = leaves D (across D p) → s' (nm r) = s' c := fun r hr => by
    rw [hs1, hs3 c (Or.inl rfl), hr, hb]
    cases leaves D (across D p) <;> cases up <;> cases s c <;> rfl
  have key := leads_lay_sweep (κ := κ) hn hN (p₀ := across D p) (q₀ := across D q)
    (hO.isPlace_across hp) (fun e => ?_) (by rwa [hO.across_across]) (by rwa [hO.across_across])
    fun f hf h => ?_
  · rw [hO.across_across, lay_singleton hO, lay_singleton hO, hO.across_across] at key
    have e1 : Leads s' (pass κ up c p D) (pass κ up (nm (across D p)) p D) :=
      leads_pass_rename hc (hnmD _) (hsc _ rfl)
    have e2 : lay κ up b nm [] D = weave κ (fun _ => []) [] D := by
      have e : near up nm [] D = fun _ => [] := funext fun r => if_neg List.not_mem_nil
      unfold lay
      rw [e]
      cases b <;> rfl
    have hs4 : ∀ r, ∀ k ∈ names (pass κ up c r D), s' k = s k := fun r k hk =>
      hs3 k (mem_names_pass hk)
    refine key.imp (fun h => leads_congr (hs4 _) (hs4 _) ?_) fun h =>
      leads_congr (hs4 _) (fun k hk => hs3 k (Or.inr ?_)) (e1.trans (e2 ▸ h))
    · refine (e1.trans h).trans ((leads_pass_rename (hnmD _) hc (hsc _ hpq').symm).trans
        (leads_of_relisted ?_))
      have := relisted_pass (κ := κ) (up := up) (c := c) hO (across D q)
      rwa [hO.across_across] at this
    · have key : ∀ z ∈ (weave κ (fun _ => []) [] D).marks, z.chord = some k → k ∈ names D := by
        intro z hz hk
        rcases mem_weave hz with ⟨hz, hw, -⟩ | hz | ⟨r, hz⟩
        · exact mem_names hz hk
        · exact absurd hz List.not_mem_nil
        · exact absurd hz List.not_mem_nil
      exact hk.elim (fun h => key _ h rfl) fun h => key _ h rfl
  · have := congrArg (leaves D) (hO.across_injective e)
    simp [hpq] at this
  · have h1 := H f hf fun r hr => ?_
    · rw [hf, hf, ← mul_inv_rev, mul_eq_one_comm.1 h1, inv_one]
    · have e : aroundPort s' r = aroundPort s r := by
        have hx : ∀ {x}, IsFull κ D (Sum.inl x) → s' x = s x := fun hx =>
          hs3 _ (Or.inr (Or.inl hx.2.1))
        rcases r with ⟨(x | x) | _, i⟩ | i | ⟨v, l⟩ | c <;> simp only [aroundPort]
        exacts [by rw [hx (hN _ hr)], by rw [hx (hN _ hr)]]
      rw [← e]
      exact h r hr

theorem mem_marks_pass {z x : Mark} {i : Bool} :
    x ∈ (pass κ up c (Sum.inl (z, i)) D).marks ↔
      (x ∈ D.marks ∧ x ≠ Mark.wen ∧ x.chord ≠ some κ) ∨ (x = pieceMark up c ∧ Mark.wen ∈ D.marks) ∨
        x = legMark up c ∧ z ∈ D.marks := by
  refine (marks_dress_perm _ _ _ _).mem_iff.trans ?_
  have hcore : ∀ y, x ∈ core κ [pieceMark up c] y ↔
      (y = x ∧ x ≠ Mark.wen ∧ x.chord ≠ some κ) ∨ (x = pieceMark up c ∧ y = Mark.wen) := fun y => by
    unfold core
    split_ifs with h1 h2
    · subst h1
      simp
      tauto
    · simp [h1]
      rintro rfl
      simp [h2]
    · simp [h1]
      constructor
      · rintro rfl
        exact ⟨rfl, h1, h2⟩
      · exact fun h => h.1.symm
  simp only [List.mem_append, List.mem_flatMap, List.mem_reverse, hcore]
  constructor
  · rintro (⟨y, hy, (h | h | h) | h⟩ | ⟨ε, -, h⟩)
    · split_ifs at h with e
      · exact Or.inr (Or.inr ⟨List.mem_singleton.1 h, (Prod.mk.inj (Sum.inl.inj e)).1 ▸ hy⟩)
      · exact absurd h List.not_mem_nil
    · exact Or.inl ⟨h.1 ▸ hy, h.2⟩
    · exact Or.inr (Or.inl ⟨h.1, h.2 ▸ hy⟩)
    · split_ifs at h with e
      · exact Or.inr (Or.inr ⟨List.mem_singleton.1 h, (Prod.mk.inj (Sum.inl.inj e)).1 ▸ hy⟩)
      · exact absurd h List.not_mem_nil
    · rw [if_neg Sum.inr_ne_inl] at h
      exact absurd h List.not_mem_nil
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact Or.inl ⟨x, h, Or.inl (Or.inr (Or.inl ⟨rfl, h'⟩))⟩
    · exact Or.inl ⟨_, h', Or.inl (Or.inr (Or.inr ⟨h, rfl⟩))⟩
    · refine Or.inl ⟨z, h', ?_⟩
      cases i
      · exact Or.inl (Or.inl (by simp [h]))
      · exact Or.inr (by simp [h])

/-- The marks of `D` are different when those of both diagrams are. -/
theorem nodup_marks_of_pass {i j : Bool}
    (h₀ : (pass κ up c (Sum.inl (Mark.under κ, i)) D).marks.Nodup)
    (h₁ : (pass κ up c (Sum.inl (Mark.over κ, j)) D).marks.Nodup) : D.marks.Nodup := by
  replace h₀ := (List.nodup_append.1 ((marks_dress_perm _ _ _ _).nodup_iff.1 h₀)).1
  replace h₁ := (List.nodup_append.1 ((marks_dress_perm _ _ _ _).nodup_iff.1 h₁)).1
  refine (List.nodup_flatMap.1 h₀).2.and (List.nodup_flatMap.1 h₁).2 |>.imp_of_mem ?_
  rintro a b - - ⟨h, h'⟩ rfl
  have k : ∀ {w : List Mark}, List.Disjoint w w → w = [] := fun h =>
    List.eq_nil_iff_forall_not_mem.2 fun x hx => h hx hx
  have h := k h
  have h' := k h'
  simp only [List.append_eq_nil_iff, List.reverse_eq_nil_iff, ite_eq_right_iff, Sum.inl.injEq,
    Prod.mk.injEq, List.cons_ne_nil, imp_false, core] at h h'
  have h1 : a ≠ Mark.wen := fun e => by simp [e] at h
  have h2 : a.chord = some κ := by
    by_contra e
    simp [h1, e] at h
  rcases a with (k | k) | ⟨⟩
  · cases h2
    cases j
    exacts [h'.1.1 ⟨rfl, rfl⟩, h'.2 ⟨rfl, rfl⟩]
  · cases h2
    cases i
    exacts [h.1.1 ⟨rfl, rfl⟩, h.2 ⟨rfl, rfl⟩]
  · exact h1 rfl

/-- **A crossing is moved to the other side of a part of a plane diagram.** -/
theorem isotopic_pass {i : Bool} (h₀ : IsDiagram (pass κ up c (Sum.inl (Mark.under κ, i)) D))
    (h₁ : IsDiagram (pass κ up c (Sum.inl (Mark.over κ, !i)) D)) (hκ : D.chords.length ≤ κ)
    (hc : c ∉ names D) (hcD : c < D.chords.length) {N : Finset (ℕ ⊕ ℕ ⊕ Unit)}
    (hN : ∀ ν ∈ N, match ν with
      | Sum.inl x => x < D.chords.length ∧ x ≠ c
      | Sum.inr (Sum.inl v) => v < D.vertices.length
      | Sum.inr (Sum.inr _) => False)
    (H : ∀ f : Port → FreeGroup Port, (∀ l ∈ links D, f l.2 = (f l.1)⁻¹) →
      (∀ r, point r ∈ N → ((r :: aroundPort (sgn D) r).map f).prod = 1) →
        f (Sum.inl (Mark.under κ, i)) * f (Sum.inl (Mark.over κ, !i)) = 1) :
    Isotopic (pass κ up c (Sum.inl (Mark.under κ, i)) D)
      (pass κ up c (Sum.inl (Mark.over κ, !i)) D) := by
  have n₀ := numbers_self h₀.1
  have n₁ := numbers_self h₁.1
  have hO : IsOpen D := ⟨nodup_marks_of_pass (n₀.nodup h₀.2.2.1) (n₁.nodup h₁.2.2.1), by
    have := h₀.1.1.nodup_iff.2 (nodup_skeletonEnds _)
    rwa [pass, weave, strandEnds_dress] at this⟩
  have hlu : ∀ x : Mark, x.chord = some c → x ∉ D.marks := fun x hx h =>
    hc (mem_names h hx)
  have hm : ∀ x : Mark, x.chord = some c → x ∈ (pass κ up c (Sum.inl (Mark.under κ, i)) D).marks ∧
      x ∈ (pass κ up c (Sum.inl (Mark.over κ, !i)) D).marks := fun x hx => by
    have := h₀.1.mem_marks hcD
    have := h₁.1.mem_marks hcD
    rcases x with (k | k) | ⟨⟩ <;> cases hx
    all_goals tauto
  have hw : Mark.wen ∈ D.marks := by
    rcases mem_marks_pass.1 (hm _ (chord_pieceMark up c)).1 with h | h | h
    exacts [absurd h.1 (hlu _ (chord_pieceMark up c)), h.2,
      absurd h.1.symm (legMark_ne_pieceMark _ _ _)]
  have hu : Mark.under κ ∈ D.marks := by
    rcases mem_marks_pass.1 (hm _ (chord_legMark up c)).1 with h | h | h
    exacts [absurd h.1 (hlu _ (chord_legMark up c)), absurd h.1 (legMark_ne_pieceMark _ _ _), h.2]
  have ho : Mark.over κ ∈ D.marks := by
    rcases mem_marks_pass.1 (hm _ (chord_legMark up c)).2 with h | h | h
    exacts [absurd h.1 (hlu _ (chord_legMark up c)), absurd h.1 (legMark_ne_pieceMark _ _ _), h.2]
  have hN' : ∀ ν ∈ N, IsFull κ D ν := by
    intro ν hν
    have h := hN ν hν
    rcases ν with x | v | u
    · have hx : ∀ z : Mark, z.chord = some x →
        z ∈ (pass κ up c (Sum.inl (Mark.under κ, i)) D).marks →
          z ∈ D.marks := fun z hz hm => by
        rcases mem_marks_pass.1 hm with h1 | h1 | h1
        · exact h1.1
        · rw [h1.1, chord_pieceMark] at hz
          exact absurd (Option.some.inj hz).symm h.2
        · rw [h1.1, chord_legMark] at hz
          exact absurd (Option.some.inj hz).symm h.2
      have := h₀.1.mem_marks h.1
      exact ⟨by omega, hx _ rfl this.1, hx _ rfl this.2⟩
    · refine ⟨h, fun l => ?_⟩
      have := h₀.1.1.symm.subset (mem_skeletonEnds_leg h l)
      rwa [pass, weave, strandEnds_dress] at this
    · exact h
  replace H := fun (f : Port → FreeGroup Port) (hf : ∀ r, f (across D r) = (f r)⁻¹) =>
    H f fun l hl => (hO.across hl).1 ▸ hf l.1
  have hκN : Sum.inl κ ∉ N := fun h => by have := hN _ h; dsimp only at this; omega
  have l₀ := leads_pass (s := sgn D) (κ := κ) (up := up) (p := Sum.inl (Mark.under κ, i))
    (q := Sum.inl (Mark.over κ, !i)) hO hw hc hN' (isPlace_iff.2 (Or.inr ⟨_, hu, _, rfl⟩))
      rfl hκN hκN H
  have l₁ := leads_pass (s := sgn D) (κ := κ) (up := up) (p := Sum.inl (Mark.over κ, !i))
    (q := Sum.inl (Mark.under κ, i)) hO hw hc hN' (isPlace_iff.2 (Or.inr ⟨_, ho, _, rfl⟩))
    (Bool.not_not i).symm hκN hκN fun f hf h => mul_eq_one_comm.1 (H f hf h)
  rcases l₀ with l₀ | l₀
  · exact (l₀.isotopic n₀ h₀ n₁).2
  rcases l₁ with l₁ | l₁
  · exact (l₁.isotopic n₁ h₁ n₀).2.symm
  obtain ⟨f, e, hf, he, h⟩ := l₀ _ _ n₀ h₀
  exact h.trans _ _ _ (l₁.isotopic n₁ h₁ hf).2.symm

end WFoamB.SKTG
